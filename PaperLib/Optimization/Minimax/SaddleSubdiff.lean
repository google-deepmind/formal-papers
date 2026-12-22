/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import PaperLib.Optimization.MonotoneOperator.SaddleSubdifferential
public import Mathlib.Order.SaddlePoint

import TauCeti.Analysis.Convex.Differentiability

/-!
# Saddle-Point Subdifferential Operators and Rockafellar Monotonicity

Constrained saddle subdifferential operators `T_{X, Y, f}` on the `L²`-Hilbert direct sum
`WithLp 2 (H₁ × H₂)` of real inner product spaces `H₁` and `H₂`, saddle-point equivalences,
Rockafellar's saddle-subdifferential monotonicity theorem, Fréchet gradient singleton formulas and
separable convex-concave saddle characterizations on real Hilbert spaces, and sharpness witnesses.

Given `X ⊆ H₁`, `Y ⊆ H₂`, and a kernel `f : H₁ → H₂ → ℝ`, flipping the sign in the maximizing
variable associates to `z = (x, y)` the product of constrained partial subdifferentials
`Optimization.saddleSubdiffOn X Y f z = ∂_X(f(·, y))(x) × ∂_Y(-f(x, ·))(y)` inside
`WithLp 2 (H₁ × H₂)`, factored onto `MonotoneOperator.saddleSubdiff` via the indicator-extended
bifunction on `X × Y`. Its zero set coincides with the feasible saddle points of `f` on `X × Y`,
and `MonotoneOperator.isSetMonotone_saddleSubdiff` makes `saddleSubdiffOn X Y f` monotone on
`WithLp 2 (H₁ × H₂)` without requiring completeness of `H₁, H₂` or global convexity-concavity of
`f`.

## Main declarations

- **Extended-real saddle finiteness**:
  `Optimization.ereal_ne_bot_and_ne_top_of_saddle_bounds`,
  `Optimization.ereal_coe_toReal_of_saddle_bounds`.
- **Constrained saddle subdifferential operator**:
  `Optimization.saddleSubdiffOn`, `Optimization.saddleSubdiffOn_def`,
  `Optimization.mem_saddleSubdiffOn_iff`, `Optimization.mem_saddleSubdiffOn_toLp_iff`,
  `Optimization.saddleSubdiffOn_of_notMem_left`, `Optimization.saddleSubdiffOn_of_notMem_right`,
  `Optimization.saddleSubdiffOn_univ`, `Optimization.convex_saddleSubdiffOn`,
  `Optimization.isClosed_saddleSubdiffOn`.
- **Saddle-point characterizations and zero set**:
  `Optimization.isSaddlePointOn_iff_forall_le_and_le`,
  `Optimization.isSaddlePointOn_iff_forall_sub_nonpos`,
  `Optimization.isSaddlePointOn_iff_zero_mem_subdiffOn`,
  `Optimization.isSaddlePointOn_iff_zero_mem_saddleSubdiffOn`,
  `Optimization.isSaddlePointOn_tfae`, `Optimization.zeroSet_saddleSubdiffOn`.
- **Rockafellar's saddle-subdifferential monotonicity**:
  `Optimization.inner_sub_nonneg_of_mem_subdiffOn_saddle`,
  `Optimization.isSetMonotone_saddleSubdiffOn`,
  `Optimization.inner_sub_saddlePoint_add_nonneg`,
  `Optimization.inner_saddleSubdiffOn_sub_saddlePoint_nonneg`.
- **Gradient singleton subdifferential and separable convex-concave kernels**:
  `Optimization.hilbertSubdiff_eq_singleton_of_hasFDerivAt_innerSL`,
  `Optimization.hilbertSubdiff_eq_singleton_of_hasGradientAt`,
  `Optimization.hilbertSubdiff_eq_singleton_gradient_of_convexOn`,
  `Optimization.isSaddlePointOn_univ_sub_iff_gradient_eq_zero_of_differentiableAt`,
  `Optimization.isSaddlePointOn_univ_sub_iff_gradient_eq_zero`.
- **Non-vacuity and sign-sharpness witnesses**:
  `Optimization.quadratic_bilinear_saddleSubdiffOn_eq_singleton`,
  `Optimization.not_isSetMonotone_unnegated_bilinear_subdiff`.

## References

* Hui Ouyang, *Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems*,
  arXiv:2305.15653 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped InnerProductSpace

namespace Optimization

/-! ### 1. Extended-real saddle finiteness on `X × Y` -/

section ERealSaddleBounds

/-- Extended-real saddle finiteness on `X × Y`: if `φ(·, y)` never takes `⊥` (`-∞`) on `X` for each
`y ∈ Y` and `φ(x, ·)` never takes `⊤` (`+∞`) on `Y` for each `x ∈ X`, then `φ x y` takes neither
`⊥` nor `⊤` throughout `X × Y`. -/
theorem ereal_ne_bot_and_ne_top_of_saddle_bounds {α β : Type*} {X : Set α} {Y : Set β}
    {φ : α → β → EReal} (hbot : ∀ y ∈ Y, ∀ x ∈ X, φ x y ≠ ⊥)
    (htop : ∀ x ∈ X, ∀ y ∈ Y, φ x y ≠ ⊤) :
    ∀ x ∈ X, ∀ y ∈ Y, φ x y ≠ ⊥ ∧ φ x y ≠ ⊤ :=
  fun x hx y hy ↦ ⟨hbot y hy x hx, htop x hx y hy⟩

/-- Under the partial saddle finiteness bounds `φ(·, y) ≠ ⊥` on `X` (for `y ∈ Y`) and `φ(x, ·) ≠ ⊤`
on `Y` (for `x ∈ X`), `φ` coincides with its real representative `(φ x y).toReal` on `X × Y`. -/
theorem ereal_coe_toReal_of_saddle_bounds {α β : Type*} {X : Set α} {Y : Set β}
    {φ : α → β → EReal} (hbot : ∀ y ∈ Y, ∀ x ∈ X, φ x y ≠ ⊥)
    (htop : ∀ x ∈ X, ∀ y ∈ Y, φ x y ≠ ⊤) {x : α} (hx : x ∈ X) {y : β} (hy : y ∈ Y) :
    ((φ x y).toReal : EReal) = φ x y :=
  EReal.coe_toReal (htop x hx y hy) (hbot y hy x hx)

end ERealSaddleBounds

/-! ### 2. Order-theoretic saddle-point equivalences -/

section OrderSaddlePoint

/-- Two-sided inequality characterization of `IsSaddlePointOn` at any feasible pair
`(x₀, y₀) ∈ X × Y` over a preordered codomain: `IsSaddlePointOn X Y f x₀ y₀` holds iff `y₀`
maximizes `f x₀` on `Y` and `x₀` minimizes `fun x ↦ f x y₀` on `X`. -/
theorem isSaddlePointOn_iff_forall_le_and_le {α β γ : Type*} [Preorder γ] {X : Set α} {Y : Set β}
    {f : α → β → γ} {x₀ : α} {y₀ : β} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) :
    IsSaddlePointOn X Y f x₀ y₀ ↔ (∀ y ∈ Y, f x₀ y ≤ f x₀ y₀) ∧ (∀ x ∈ X, f x₀ y₀ ≤ f x y₀) :=
  ⟨fun h ↦ ⟨fun y hy ↦ h x₀ hx₀ y hy, fun x hx ↦ h x hx y₀ hy₀⟩,
    fun ⟨hy_le, hx_le⟩ x hx y hy ↦ (hy_le y hy).trans (hx_le x hx)⟩

/-- Difference-form characterization of `IsSaddlePointOn` over an ordered additive abelian group:
`IsSaddlePointOn X Y f x₀ y₀ ↔ ∀ x ∈ X, ∀ y ∈ Y, f x₀ y - f x y₀ ≤ 0`. -/
theorem isSaddlePointOn_iff_forall_sub_nonpos {α β γ : Type*} [AddCommGroup γ] [PartialOrder γ]
    [IsOrderedAddMonoid γ] {X : Set α} {Y : Set β} {f : α → β → γ} {x₀ : α} {y₀ : β} :
    IsSaddlePointOn X Y f x₀ y₀ ↔ ∀ x ∈ X, ∀ y ∈ Y, f x₀ y - f x y₀ ≤ 0 :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ sub_nonpos.symm

end OrderSaddlePoint

/-! ### 3. Constrained saddle subdifferential operator and Rockafellar monotonicity -/

section SaddleSubdiffOn

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Constrained Rockafellar saddle subdifferential operator `T_{X, Y, f}` on the `L²`-product
`WithLp 2 (H₁ × H₂)` of real inner product spaces `H₁` and `H₂`, factored onto
`MonotoneOperator.saddleSubdiff` of the indicator-extended bifunction on `X × Y`:
`w ∈ saddleSubdiffOn X Y f z` iff `w.fst ∈ subdiffOn X (fun x ↦ f x z.snd) z.fst` and
`w.snd ∈ subdiffOn Y (fun y ↦ -f z.fst y) z.snd`. -/
@[expose] noncomputable def saddleSubdiffOn (X : Set H₁) (Y : Set H₂) (f : H₁ → H₂ → ℝ)
    (z : WithLp 2 (H₁ × H₂)) : Set (WithLp 2 (H₁ × H₂)) :=
  open Classical in
  MonotoneOperator.saddleSubdiff
    (fun x y ↦ if x ∈ X then (if y ∈ Y then (f x y : EReal) else ⊥) else ⊤) z

@[simp, grind =]
theorem mem_saddleSubdiffOn_iff {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {z w : WithLp 2 (H₁ × H₂)} :
    w ∈ saddleSubdiffOn X Y f z ↔
      w.fst ∈ subdiffOn X (fun x ↦ f x z.snd) z.fst ∧
        w.snd ∈ subdiffOn Y (fun y ↦ -f z.fst y) z.snd := by
  classical
  rw [saddleSubdiffOn, MonotoneOperator.mem_saddleSubdiff_iff]
  change (w.fst ∈ TauCeti.subdifferential (innerₗ H₁)
      (fun x ↦ if x ∈ X then (if z.snd ∈ Y then (f x z.snd : EReal) else ⊥) else ⊤) z.fst ∧
    w.snd ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y ↦ -(if z.fst ∈ X then (if y ∈ Y then (f z.fst y : EReal) else ⊥) else ⊤)) z.snd) ↔ _
  by_cases hzx : z.fst ∈ X
  · by_cases hzy : z.snd ∈ Y
    · have h1 : (fun x ↦ if x ∈ X then (if z.snd ∈ Y then (f x z.snd : EReal) else ⊥) else ⊤) =
          fun x ↦ if x ∈ X then (f x z.snd : EReal) else ⊤ := by
        funext x; simp [hzy]
      have h2 : (fun y ↦ -(if z.fst ∈ X then (if y ∈ Y then (f z.fst y : EReal) else ⊥) else ⊤)) =
          fun y ↦ if y ∈ Y then ((-f z.fst y : ℝ) : EReal) else ⊤ := by
        funext y; by_cases hy : y ∈ Y <;> simp [hzx, hy, ← EReal.coe_neg]
      rw [h1, h2, subdiffOn_def, subdiffOn_def]
    · constructor
      · rintro ⟨_, hw2⟩
        have hbot : (-(if z.fst ∈ X then (if z.snd ∈ Y then (f z.fst z.snd : EReal) else ⊥)
            else ⊤)) = (⊤ : EReal) := by
          simp [hzx, hzy]
        exact absurd (TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hw2) (by rw [hbot]; simp)
      · rintro ⟨_, hw2⟩
        exact absurd hw2 (by simp [subdiffOn_of_notMem hzy])
  · constructor
    · rintro ⟨hw1, _⟩
      have htop : (if z.fst ∈ X then (if z.snd ∈ Y then (f z.fst z.snd : EReal) else ⊥)
          else ⊤) = (⊤ : EReal) := by simp [hzx]
      exact absurd (TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hw1) (by rw [htop]; simp)
    · rintro ⟨hw1, _⟩
      exact absurd hw1 (by simp [subdiffOn_of_notMem hzx])

/-- Definitional unfolding of `Optimization.saddleSubdiffOn`. -/
theorem saddleSubdiffOn_def (X : Set H₁) (Y : Set H₂) (f : H₁ → H₂ → ℝ)
    (z : WithLp 2 (H₁ × H₂)) :
    saddleSubdiffOn X Y f z =
      { w | w.fst ∈ subdiffOn X (fun x ↦ f x z.snd) z.fst ∧
        w.snd ∈ subdiffOn Y (fun y ↦ -f z.fst y) z.snd } :=
  Set.ext fun _ ↦ mem_saddleSubdiffOn_iff

/-- Coordinatewise `WithLp.toLp 2` membership formula for `Optimization.saddleSubdiffOn`. -/
theorem mem_saddleSubdiffOn_toLp_iff {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {x g : H₁} {y h : H₂} :
    WithLp.toLp 2 (g, h) ∈ saddleSubdiffOn X Y f (WithLp.toLp 2 (x, y)) ↔
      g ∈ subdiffOn X (fun x' ↦ f x' y) x ∧ h ∈ subdiffOn Y (fun y' ↦ -f x y') y :=
  mem_saddleSubdiffOn_iff

/-- Whenever `z.fst ∉ X`, `saddleSubdiffOn X Y f z` is empty. -/
theorem saddleSubdiffOn_of_notMem_left {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {z : WithLp 2 (H₁ × H₂)} (hz : z.fst ∉ X) : saddleSubdiffOn X Y f z = ∅ := by
  ext w; simp [subdiffOn_of_notMem hz]

/-- Whenever `z.snd ∉ Y`, `saddleSubdiffOn X Y f z` is empty. -/
theorem saddleSubdiffOn_of_notMem_right {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {z : WithLp 2 (H₁ × H₂)} (hz : z.snd ∉ Y) : saddleSubdiffOn X Y f z = ∅ := by
  ext w; simp [subdiffOn_of_notMem hz]

@[simp, grind =]
theorem saddleSubdiffOn_univ (f : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    saddleSubdiffOn Set.univ Set.univ f z =
      { w | w.fst ∈ hilbertSubdiff (fun x ↦ f x z.snd) z.fst ∧
        w.snd ∈ hilbertSubdiff (fun y ↦ -f z.fst y) z.snd } := by
  ext w; simp

/-- At every point `z`, `saddleSubdiffOn X Y f z` is a convex subset of `WithLp 2 (H₁ × H₂)`. -/
theorem convex_saddleSubdiffOn (X : Set H₁) (Y : Set H₂) (f : H₁ → H₂ → ℝ)
    (z : WithLp 2 (H₁ × H₂)) : Convex ℝ (saddleSubdiffOn X Y f z) :=
  MonotoneOperator.convex_saddleSubdiff _ z

/-- At every point `z`, `saddleSubdiffOn X Y f z` is norm-closed in `WithLp 2 (H₁ × H₂)`. -/
theorem isClosed_saddleSubdiffOn (X : Set H₁) (Y : Set H₂) (f : H₁ → H₂ → ℝ)
    (z : WithLp 2 (H₁ × H₂)) : IsClosed (saddleSubdiffOn X Y f z) :=
  MonotoneOperator.isClosed_saddleSubdiff _ z

/-- Constrained partial-subdifferential characterization of saddle points: for `x₀ ∈ X` and
`y₀ ∈ Y`, `IsSaddlePointOn X Y f x₀ y₀` holds iff `0 ∈ ∂_X(f(·, y₀))(x₀)` and
`0 ∈ ∂_Y(-f(x₀, ·))(y₀)`. -/
theorem isSaddlePointOn_iff_zero_mem_subdiffOn {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {x₀ : H₁} {y₀ : H₂} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) :
    IsSaddlePointOn X Y f x₀ y₀ ↔
      (0 : H₁) ∈ subdiffOn X (fun x ↦ f x y₀) x₀ ∧
        (0 : H₂) ∈ subdiffOn Y (fun y ↦ -f x₀ y) y₀ := by
  rw [isSaddlePointOn_iff_forall_le_and_le hx₀ hy₀, mem_subdiffOn_iff hx₀, mem_subdiffOn_iff hy₀]
  simp only [inner_zero_left, add_zero, neg_le_neg_iff]
  exact and_comm

/-- Saddle-operator zero inclusion characterization of saddle points: for `x₀ ∈ X` and `y₀ ∈ Y`,
`IsSaddlePointOn X Y f x₀ y₀` holds iff `0 ∈ saddleSubdiffOn X Y f (WithLp.toLp 2 (x₀, y₀))`. -/
theorem isSaddlePointOn_iff_zero_mem_saddleSubdiffOn {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {x₀ : H₁} {y₀ : H₂} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) :
    IsSaddlePointOn X Y f x₀ y₀ ↔
      (0 : WithLp 2 (H₁ × H₂)) ∈ saddleSubdiffOn X Y f (WithLp.toLp 2 (x₀, y₀)) := by
  rw [isSaddlePointOn_iff_zero_mem_subdiffOn hx₀ hy₀, mem_saddleSubdiffOn_iff]
  simp only [WithLp.zero_fst, WithLp.zero_snd, WithLp.toLp_fst, WithLp.toLp_snd]

/-- Five-way equivalence characterizing saddle points `(x₀, y₀) ∈ X × Y` of `f : H₁ → H₂ → ℝ` via
the saddle inequality, two-sided slice optimality, nonpositive saddle gap, constrained partial
subdifferentials, and `saddleSubdiffOn`. -/
theorem isSaddlePointOn_tfae {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ} {x₀ : H₁} {y₀ : H₂}
    (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) :
    List.TFAE [
      IsSaddlePointOn X Y f x₀ y₀,
      (∀ y ∈ Y, f x₀ y ≤ f x₀ y₀) ∧ (∀ x ∈ X, f x₀ y₀ ≤ f x y₀),
      ∀ x ∈ X, ∀ y ∈ Y, f x₀ y - f x y₀ ≤ 0,
      (0 : H₁) ∈ subdiffOn X (fun x ↦ f x y₀) x₀ ∧
        (0 : H₂) ∈ subdiffOn Y (fun y ↦ -f x₀ y) y₀,
      (0 : WithLp 2 (H₁ × H₂)) ∈ saddleSubdiffOn X Y f (WithLp.toLp 2 (x₀, y₀))] := by
  tfae_have 1 ↔ 2 := isSaddlePointOn_iff_forall_le_and_le hx₀ hy₀
  tfae_have 1 ↔ 3 := isSaddlePointOn_iff_forall_sub_nonpos
  tfae_have 1 ↔ 4 := isSaddlePointOn_iff_zero_mem_subdiffOn hx₀ hy₀
  tfae_have 4 ↔ 5 := by
    rw [mem_saddleSubdiffOn_iff]
    simp only [WithLp.zero_fst, WithLp.zero_snd, WithLp.toLp_fst, WithLp.toLp_snd]
  tfae_finish

/-- The zero set `MonotoneOperator.zeroSet (saddleSubdiffOn X Y f)` consists precisely of those
`z : WithLp 2 (H₁ × H₂)` whose coordinates lie in `X × Y` and form a saddle point of `f` on
`X × Y`. -/
theorem zeroSet_saddleSubdiffOn (X : Set H₁) (Y : Set H₂) (f : H₁ → H₂ → ℝ) :
    MonotoneOperator.zeroSet (saddleSubdiffOn X Y f) =
      { z : WithLp 2 (H₁ × H₂) | z.fst ∈ X ∧ z.snd ∈ Y ∧ IsSaddlePointOn X Y f z.fst z.snd } := by
  ext z
  rw [MonotoneOperator.mem_zeroSet_iff, mem_saddleSubdiffOn_iff, Set.mem_ofPred_eq]
  rw [WithLp.zero_fst, WithLp.zero_snd]
  constructor
  · rintro ⟨hz1, hz2⟩
    have hzx : z.fst ∈ X := by
      by_contra h
      rw [subdiffOn_of_notMem h] at hz1
      exact hz1
    have hzy : z.snd ∈ Y := by
      by_contra h
      rw [subdiffOn_of_notMem h] at hz2
      exact hz2
    exact ⟨hzx, hzy, (isSaddlePointOn_iff_zero_mem_subdiffOn hzx hzy).mpr ⟨hz1, hz2⟩⟩
  · rintro ⟨hzx, hzy, hsp⟩
    exact (isSaddlePointOn_iff_zero_mem_subdiffOn hzx hzy).mp hsp

private lemma mem_saddleSubdiff_extend_of_mem {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {x g : H₁} {y h : H₂} (hx : x ∈ X) (hy : y ∈ Y)
    (hg : g ∈ subdiffOn X (fun x' ↦ f x' y) x)
    (hh : h ∈ subdiffOn Y (fun y' ↦ -f x y') y) :
    open Classical in
    WithLp.toLp 2 (g, h) ∈ MonotoneOperator.saddleSubdiff
      (fun x' y' ↦ if x' ∈ X then (if y' ∈ Y then (f x' y' : EReal) else ⊥) else ⊤)
      (WithLp.toLp 2 (x, y)) := by
  classical
  rw [MonotoneOperator.mem_saddleSubdiff_iff, TauCeti.mem_subdifferential_iff,
    TauCeti.mem_subdifferential_iff]
  have hgx := (mem_subdiffOn_iff hx).mp hg
  have hhy := (mem_subdiffOn_iff hy).mp hh
  refine ⟨⟨by simp [hx, hy], by simp [hx, hy], fun x' ↦ ?_⟩,
    ⟨by simp [hx, hy], by simp [hx, hy], fun y' ↦ ?_⟩⟩
  · by_cases hx' : x' ∈ X
    · simp only [hx, hy, hx', ↓reduceIte, innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simpa only [real_inner_comm] using hgx x' hx'
    · simp [hx']
  · by_cases hy' : y' ∈ Y
    · simp only [hx, hy, hy', ↓reduceIte, innerₗ_apply_apply, ← EReal.coe_neg, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      simpa only [real_inner_comm] using hhy y' hy'
    · simp [hx, hy']

/-- Four-point cancellation monotonicity inequality for constrained saddle subgradients: if
`(x₁, y₁), (x₂, y₂) ∈ X × Y` with `gᵢ ∈ ∂_X(f(·, yᵢ))(xᵢ)` and `hᵢ ∈ ∂_Y(-f(xᵢ, ·))(yᵢ)`, then
`0 ≤ ⟪x₁ - x₂, g₁ - g₂⟫_ℝ + ⟪y₁ - y₂, h₁ - h₂⟫_ℝ`. -/
theorem inner_sub_nonneg_of_mem_subdiffOn_saddle {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {x₁ x₂ g₁ g₂ : H₁} {y₁ y₂ h₁ h₂ : H₂}
    (hx₁ : x₁ ∈ X) (hy₁ : y₁ ∈ Y) (hx₂ : x₂ ∈ X) (hy₂ : y₂ ∈ Y)
    (hg₁ : g₁ ∈ subdiffOn X (fun x ↦ f x y₁) x₁)
    (hh₁ : h₁ ∈ subdiffOn Y (fun y ↦ -f x₁ y) y₁)
    (hg₂ : g₂ ∈ subdiffOn X (fun x ↦ f x y₂) x₂)
    (hh₂ : h₂ ∈ subdiffOn Y (fun y ↦ -f x₂ y) y₂) :
    0 ≤ ⟪x₁ - x₂, g₁ - g₂⟫_ℝ + ⟪y₁ - y₂, h₁ - h₂⟫_ℝ := by
  have hmono := MonotoneOperator.isSetMonotone_saddleSubdiff _
    (mem_saddleSubdiff_extend_of_mem hx₁ hy₁ hg₁ hh₁)
    (mem_saddleSubdiff_extend_of_mem hx₂ hy₂ hg₂ hh₂)
  simpa only [WithLp.prod_inner_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp,
    Prod.fst_sub, Prod.snd_sub] using hmono

/-- **Rockafellar's saddle-subdifferential monotonicity theorem**: `saddleSubdiffOn X Y f` is a
monotone set-valued operator on `WithLp 2 (H₁ × H₂)` (without requiring completeness of `H₁, H₂`
or convexity-concavity assumptions on `f`). -/
theorem isSetMonotone_saddleSubdiffOn (X : Set H₁) (Y : Set H₂) (f : H₁ → H₂ → ℝ) :
    MonotoneOperator.IsSetMonotone (saddleSubdiffOn X Y f) :=
  MonotoneOperator.isSetMonotone_saddleSubdiff _

/-- Coordinate variational inequality against a saddle point `(xStar, yStar) ∈ X × Y`: for any
`(x, y) ∈ X × Y` with `g ∈ ∂_X(f(·, y))(x)` and `h ∈ ∂_Y(-f(x, ·))(y)`,
`0 ≤ ⟪x - xStar, g⟫_ℝ + ⟪y - yStar, h⟫_ℝ`. -/
theorem inner_sub_saddlePoint_add_nonneg {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {xStar x g : H₁} {yStar y h : H₂}
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (hx : x ∈ X) (hy : y ∈ Y)
    (hg : g ∈ subdiffOn X (fun x' ↦ f x' y) x)
    (hh : h ∈ subdiffOn Y (fun y' ↦ -f x y') y) :
    0 ≤ ⟪x - xStar, g⟫_ℝ + ⟪y - yStar, h⟫_ℝ := by
  obtain ⟨hg₀, hh₀⟩ := (isSaddlePointOn_iff_zero_mem_subdiffOn hxStar hyStar).mp hsp
  simpa using inner_sub_nonneg_of_mem_subdiffOn_saddle hx hy hxStar hyStar hg hh hg₀ hh₀

/-- `L²`-product variational inequality against a saddle point `(xStar, yStar) ∈ X × Y`: for any
`(x, y) ∈ X × Y` with `g ∈ ∂_X(f(·, y))(x)` and `h ∈ ∂_Y(-f(x, ·))(y)`,
`0 ≤ ⟪WithLp.toLp 2 (x, y) - WithLp.toLp 2 (xStar, yStar), WithLp.toLp 2 (g, h)⟫_ℝ`. -/
theorem inner_saddleSubdiffOn_sub_saddlePoint_nonneg {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {xStar x g : H₁} {yStar y h : H₂}
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (hx : x ∈ X) (hy : y ∈ Y)
    (hg : g ∈ subdiffOn X (fun x' ↦ f x' y) x)
    (hh : h ∈ subdiffOn Y (fun y' ↦ -f x y') y) :
    0 ≤ ⟪WithLp.toLp 2 (x, y) - WithLp.toLp 2 (xStar, yStar), WithLp.toLp 2 (g, h)⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  exact inner_sub_saddlePoint_add_nonneg hxStar hyStar hsp hx hy hg hh

end SaddleSubdiffOn

/-! ### 4. Fréchet gradient singleton subdifferentials and separable convex-concave kernels -/

section GradientCharacterization

/-- On any real inner product space `H`, if `g : H → ℝ` is globally convex and has Fréchet
derivative `innerSL ℝ v` at `x`, then `hilbertSubdiff g x = {v}`. -/
theorem hilbertSubdiff_eq_singleton_of_hasFDerivAt_innerSL {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : H → ℝ} {v x : H}
    (hg : ConvexOn ℝ Set.univ g) (hd : HasFDerivAt g (innerSL ℝ v) x) :
    hilbertSubdiff g x = {v} := by
  have hepi : Convex ℝ {p : H × ℝ | (g p.1 : EReal) ≤ p.2} := by
    classical
    simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := g)).1 hg
  ext w
  rw [hilbertSubdiff_def, Set.mem_singleton_iff]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hlin : ∀ u : H, ⟪w - v, u⟫_ℝ = 0 := fun u ↦ by
      have heq := TauCeti.hasFDerivAt_apply_eq_of_mem_subdifferential (innerₗ H) hw
        (Filter.Eventually.of_forall fun _ ↦ EReal.coe_ne_top _) hd u
      simp only [innerSL_apply_apply, innerₗ_apply_apply] at heq
      rw [inner_sub_left, heq, real_inner_comm u w, sub_self]
    have h0 := hlin (w - v)
    rw [real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w - v)]))
  · subst hw
    exact TauCeti.mem_subdifferential_of_hasFDerivAt (innerₗ H) hepi
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hd fun u ↦ by
        simp [innerₗ_apply_apply, real_inner_comm]

/-- On a real Hilbert space `H`, if `g : H → ℝ` is globally convex and `HasGradientAt g v x`, then
`hilbertSubdiff g x = {v}`. -/
theorem hilbertSubdiff_eq_singleton_of_hasGradientAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {v x : H}
    (hg : ConvexOn ℝ Set.univ g) (hgrad : HasGradientAt g v x) :
    hilbertSubdiff g x = {v} := by
  have hdual : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
    ext u; simp [InnerProductSpace.toDual_apply_apply]
  exact hilbertSubdiff_eq_singleton_of_hasFDerivAt_innerSL hg
    (hdual ▸ hgrad.hasFDerivAt)

/-- On a real Hilbert space `H`, if `g : H → ℝ` is globally convex and Fréchet differentiable at
`x`, then `hilbertSubdiff g x = {gradient g x}`. -/
theorem hilbertSubdiff_eq_singleton_gradient_of_convexOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {x : H}
    (hg : ConvexOn ℝ Set.univ g) (hd : DifferentiableAt ℝ g x) :
    hilbertSubdiff g x = {gradient g x} :=
  hilbertSubdiff_eq_singleton_of_hasGradientAt hg hd.hasGradientAt

/-- Pointwise-differentiable separable convex-concave saddle characterization on real Hilbert
spaces: if `f₁ : H₁ → ℝ` and `f₂ : H₂ → ℝ` are globally convex and differentiable at `x₀` and `y₀`
respectively, then `(x₀, y₀)` is a global saddle point of `(x, y) ↦ f₁ x - f₂ y` iff
`gradient f₁ x₀ = 0` and `gradient f₂ y₀ = 0`. -/
theorem isSaddlePointOn_univ_sub_iff_gradient_eq_zero_of_differentiableAt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {f₁ : H₁ → ℝ} {f₂ : H₂ → ℝ} {x₀ : H₁} {y₀ : H₂}
    (hf₁ : ConvexOn ℝ Set.univ f₁) (hd₁ : DifferentiableAt ℝ f₁ x₀)
    (hf₂ : ConvexOn ℝ Set.univ f₂) (hd₂ : DifferentiableAt ℝ f₂ y₀) :
    IsSaddlePointOn Set.univ Set.univ (fun x y ↦ f₁ x - f₂ y) x₀ y₀ ↔
      gradient f₁ x₀ = 0 ∧ gradient f₂ y₀ = 0 := by
  rw [isSaddlePointOn_iff_zero_mem_subdiffOn (Set.mem_univ x₀) (Set.mem_univ y₀),
    subdiffOn_univ, subdiffOn_univ]
  have hleft : (fun x ↦ f₁ x - f₂ y₀) = fun x ↦ f₁ x + (-f₂ y₀) :=
    funext fun x ↦ sub_eq_add_neg (f₁ x) (f₂ y₀)
  have hright : (fun y ↦ -(f₁ x₀ - f₂ y)) = fun y ↦ f₂ y + (-f₁ x₀) :=
    funext fun y ↦ (neg_sub (f₁ x₀) (f₂ y)).trans (sub_eq_add_neg (f₂ y) (f₁ x₀))
  rw [hleft, hright, mem_hilbertSubdiff_add_const_iff (-f₂ y₀),
    mem_hilbertSubdiff_add_const_iff (-f₁ x₀),
    hilbertSubdiff_eq_singleton_gradient_of_convexOn hf₁ hd₁,
    hilbertSubdiff_eq_singleton_gradient_of_convexOn hf₂ hd₂,
    Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, h₂.symm⟩⟩

/-- Global separable convex-concave saddle characterization on real Hilbert spaces: for globally
convex and Fréchet differentiable `f₁ : H₁ → ℝ` and `f₂ : H₂ → ℝ`, `(x₀, y₀)` is a saddle point of
`(x, y) ↦ f₁ x - f₂ y` on `Set.univ × Set.univ` iff `gradient f₁ x₀ = 0` and
`gradient f₂ y₀ = 0`. -/
theorem isSaddlePointOn_univ_sub_iff_gradient_eq_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {f₁ : H₁ → ℝ} {f₂ : H₂ → ℝ} {x₀ : H₁} {y₀ : H₂}
    (hf₁ : ConvexOn ℝ Set.univ f₁) (hd₁ : Differentiable ℝ f₁)
    (hf₂ : ConvexOn ℝ Set.univ f₂) (hd₂ : Differentiable ℝ f₂) :
    IsSaddlePointOn Set.univ Set.univ (fun x y ↦ f₁ x - f₂ y) x₀ y₀ ↔
      gradient f₁ x₀ = 0 ∧ gradient f₂ y₀ = 0 :=
  isSaddlePointOn_univ_sub_iff_gradient_eq_zero_of_differentiableAt hf₁ (hd₁ x₀) hf₂ (hd₂ y₀)

end GradientCharacterization

/-! ### 5. Non-vacuity and sign-sharpness witnesses -/

section Witnesses

private lemma hilbertSubdiff_half_norm_sq_add_inner_sub {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (y x : H) :
    hilbertSubdiff (fun u : H ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪u, y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2) x =
      {x + y} := by
  have hdiff : ∀ u g : H,
      ((1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪u, y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2) -
          ((1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2) - ⟪g, u - x⟫_ℝ =
        (1 / 2 : ℝ) * ‖u - x‖ ^ 2 + ⟪x + y - g, u - x⟫_ℝ := fun u g ↦ by
    have hsq := norm_add_sq_real x (u - x)
    rw [add_sub_cancel] at hsq
    have hlin : ⟪u, y⟫_ℝ - ⟪x, y⟫_ℝ = ⟪y, u - x⟫_ℝ := by
      rw [← inner_sub_left, real_inner_comm]
    have hg_exp : ⟪x + y - g, u - x⟫_ℝ = ⟪x, u - x⟫_ℝ + ⟪y, u - x⟫_ℝ - ⟪g, u - x⟫_ℝ := by
      rw [inner_sub_left, inner_add_left]
    linarith
  ext g
  rw [mem_hilbertSubdiff_iff, Set.mem_singleton_iff]
  refine ⟨fun hg ↦ ?_, fun hg u ↦ ?_⟩
  · have htest := hg (x - (x + y - g))
    have hval := hdiff (x - (x + y - g)) g
    have hsub : x - (x + y - g) - x = -(x + y - g) := by abel
    rw [hsub, inner_neg_right] at htest
    rw [hsub, norm_neg, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq] at hval
    have hle : ‖x + y - g‖ ^ 2 ≤ 0 := by linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x + y - g)]))).symm
  · subst hg
    have hval := hdiff u (x + y)
    rw [sub_self, inner_zero_left, add_zero] at hval
    linarith [sq_nonneg ‖u - x‖]

/-- Exact operator evaluation for the coupled quadratic-bilinear saddle kernel
`f x y = (1 / 2) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - (1 / 2) * ‖y‖ ^ 2` on any real inner product space `H`:
`saddleSubdiffOn Set.univ Set.univ f (WithLp.toLp 2 (x, y)) = {WithLp.toLp 2 (x + y, y - x)}`. -/
theorem quadratic_bilinear_saddleSubdiffOn_eq_singleton {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H) :
    saddleSubdiffOn Set.univ Set.univ
        (fun u v : H ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + ⟪u, v⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2)
        (WithLp.toLp 2 (x, y)) =
      {WithLp.toLp 2 (x + y, y - x)} := by
  have hneg : (fun v : H ↦ -((1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, v⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2)) =
      fun v : H ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 + ⟪v, -x⟫_ℝ - (1 / 2 : ℝ) * ‖-x‖ ^ 2 := by
    funext v
    rw [inner_neg_right, norm_neg, real_inner_comm v x]
    ring
  ext w
  rw [saddleSubdiffOn_univ, Set.mem_ofPred, WithLp.toLp_fst, WithLp.toLp_snd, hneg,
    hilbertSubdiff_half_norm_sq_add_inner_sub y x,
    hilbertSubdiff_half_norm_sq_add_inner_sub (-x) y,
    Set.mem_singleton_iff, Set.mem_singleton_iff, ← sub_eq_add_neg]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hw ↦ by subst hw; exact ⟨rfl, rfl⟩⟩
  exact (WithLp.equiv 2 (H × H)).injective (Prod.ext h1 h2)

/-- Nontrivial coupled quadratic-bilinear witness on `WithLp 2 (H × H)` for any nontrivial real
inner product space `H`: `saddleSubdiffOn Set.univ Set.univ f` is monotone, has unique saddle
point `MonotoneOperator.zeroSet (saddleSubdiffOn Set.univ Set.univ f) = {0}`, and admits a nonzero
pair `(z, w)` in its graph with strictly positive inner product `0 < ⟪z, w⟫_ℝ`. -/
private theorem exists_nontrivial_saddleSubdiffOn_witness {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (f : H → H → ℝ) (z w : WithLp 2 (H × H)),
      MonotoneOperator.IsSetMonotone (saddleSubdiffOn Set.univ Set.univ f) ∧
        MonotoneOperator.zeroSet (saddleSubdiffOn Set.univ Set.univ f) = {0} ∧
        z ≠ 0 ∧ w ∈ saddleSubdiffOn Set.univ Set.univ f z ∧ 0 < ⟪z, w⟫_ℝ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : H → H → ℝ := fun x y ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2
  refine ⟨f, WithLp.toLp 2 (v, 0), WithLp.toLp 2 (v, -v),
    isSetMonotone_saddleSubdiffOn Set.univ Set.univ f, ?_, ?_, ?_, ?_⟩
  · ext z
    have hz_eq : z = WithLp.toLp 2 (z.fst, z.snd) := rfl
    rw [MonotoneOperator.mem_zeroSet_iff, Set.mem_singleton_iff, hz_eq,
      quadratic_bilinear_saddleSubdiffOn_eq_singleton, Set.mem_singleton_iff]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hfst : (0 : H) = z.fst + z.snd := congrArg WithLp.fst h0
      have hsnd : (0 : H) = z.snd - z.fst := congrArg WithLp.snd h0
      have h2snd : (2 : ℝ) • z.snd = 0 := by
        rw [two_smul]
        calc z.snd + z.snd = (z.fst + z.snd) + (z.snd - z.fst) := by abel
          _ = 0 + 0 := by rw [← hfst, ← hsnd]
          _ = 0 := add_zero 0
      have hsnd0 : z.snd = 0 := (smul_eq_zero.mp h2snd).resolve_left two_ne_zero
      have hfst0 : z.fst = 0 := by
        rw [hsnd0, add_zero] at hfst
        exact hfst.symm
      rw [← hz_eq]
      exact (WithLp.equiv 2 (H × H)).injective (Prod.ext hfst0 hsnd0)
    · rw [← hz_eq] at h0
      subst h0
      simp only [WithLp.zero_fst, WithLp.zero_snd, add_zero, sub_self]
      rfl
  · intro hz0
    exact hv (congrArg WithLp.fst hz0)
  · rw [quadratic_bilinear_saddleSubdiffOn_eq_singleton]
    simp
  · rw [WithLp.prod_inner_apply]
    simp only [inner_zero_left, add_zero, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)

/-- **Sign-sharpness counterexample**: omitting the negation on the second coordinate in
`saddleSubdiffOn` destroys monotonicity on `WithLp 2 (ℝ × ℝ)` for the bilinear saddle kernel
`f x y = x * y`. -/
theorem not_isSetMonotone_unnegated_bilinear_subdiff :
    ¬ MonotoneOperator.IsSetMonotone (fun z : WithLp 2 (ℝ × ℝ) ↦
      { w : WithLp 2 (ℝ × ℝ) |
        w.fst ∈ hilbertSubdiff (fun x : ℝ ↦ x * z.snd) z.fst ∧
          w.snd ∈ hilbertSubdiff (fun y : ℝ ↦ z.fst * y) z.snd }) := by
  let U : WithLp 2 (ℝ × ℝ) → Set (WithLp 2 (ℝ × ℝ)) := fun z ↦
    { w : WithLp 2 (ℝ × ℝ) |
      w.fst ∈ hilbertSubdiff (fun x : ℝ ↦ x * z.snd) z.fst ∧
        w.snd ∈ hilbertSubdiff (fun y : ℝ ↦ z.fst * y) z.snd }
  change ¬ MonotoneOperator.IsSetMonotone U
  rw [MonotoneOperator.isSetMonotone_iff]
  intro hmono
  let z₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, -1)
  let w₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (-1, 1)
  have hw₁ : w₁ ∈ U z₁ := by
    refine ⟨mem_hilbertSubdiff_iff.mpr fun x ↦ ?_, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
    · simp only [z₁, w₁, WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply, conj_trivial]
      linarith
    · simp only [z₁, w₁, WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply, conj_trivial]
      linarith
  have hw₂ : (0 : WithLp 2 (ℝ × ℝ)) ∈ U 0 := by
    refine ⟨mem_hilbertSubdiff_iff.mpr fun x ↦ ?_, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩ <;> simp
  have hineq := hmono hw₁ hw₂
  rw [sub_zero, sub_zero, WithLp.prod_inner_apply] at hineq
  simp only [z₁, w₁, RCLike.inner_apply, conj_trivial] at hineq
  norm_num at hineq

end Witnesses

end Optimization
