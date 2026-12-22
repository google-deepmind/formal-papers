/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import PaperLib.Topology.Order.SorgenfreyLine

import PaperLib.Topology.Algebra.LawsonJointContinuity

/-!
# Ellis's Continuity Theorem for Locally Compact Semitopological Groups

A group `G` equipped with a topology in which left and right translations `x ↦ g * x` and
`x ↦ x * g` are continuous (`SeparatelyContinuousMul G`) is called a *semitopological group*.
R. Ellis (1957) proved that every locally compact (more generally, weakly locally compact)
Hausdorff semitopological group is automatically a topological group: multiplication
`G × G → G` is jointly continuous (`ContinuousMul G`) and inversion `G → G` is continuous
(`ContinuousInv G`).

This module builds on the canonical Namioka, Lawson, and Ellis theorems in
`PaperLib.Topology.Algebra.LawsonJointContinuity` to provide:

1. **Compact separate-to-joint oscillation corollaries**: uniform oscillation control on nonempty
   open subsets for separately continuous maps on compact `R₁` spaces.
2. **One-point compactification action API**: the canonical extension of right translation
   `TopologicalGroup.onePointMulRight : OnePoint G → G → OnePoint G` fixing `∞`, its homeomorphism
   structure, its joint continuity (via Lawson's theorem), and uniform equicontinuity at `1`.
3. **Multiplicative and additive Ellis continuity corollaries**: `ContinuousMul`, `ContinuousInv`,
   and `IsTopologicalGroup` (plus `@[to_additive]` counterparts) under weakly locally compact,
   locally compact, and compact Hausdorff hypotheses.
4. **Sharpness of both topological hypotheses**:
   - Dropping Hausdorffness (`T2Space`): every infinite group equipped with
     `TopologicalSpace.cofinite` (in particular `ℤ`) is `T₁`, compact, locally compact, and has
     separately continuous group operations and continuous inversion, yet fails to have jointly
     continuous multiplication.
   - Dropping local compactness (`LocallyCompactSpace`): `TopologicalSpace.SorgenfreyLine` is a
     Hausdorff (in fact `T₃.₅` and first-countable) additive group with jointly continuous addition
     whose negation is discontinuous, whence by Ellis's theorem it is not weakly locally compact.

## Main definitions

- `TopologicalGroup.onePointMulRight`, `TopologicalAddGroup.onePointAddRight`,
  `TopologicalGroup.onePointMulRightHomeomorph`,
  `TopologicalAddGroup.onePointAddRightHomeomorph`:
  canonical extension of right translation on `G` to the one-point compactification `OnePoint G`
  fixing `∞`, and its induced homeomorphism for each `g : G`.

## Main results

- `TopologicalSpace.exists_nonempty_isOpen_dist_lt_of_separatelyContinuous`,
  `TopologicalSpace.exists_nonempty_isOpen_abs_sub_lt_of_separatelyContinuous`: uniform oscillation
  control on nonempty open subsets for separately continuous maps on compact `R₁` spaces.
- `TopologicalGroup.onePointMulRight_def`, `TopologicalGroup.onePointMulRight_infty`,
  `TopologicalGroup.onePointMulRight_coe`, `TopologicalGroup.onePointMulRight_one`,
  `TopologicalGroup.onePointMulRight_mul`, `TopologicalGroup.bijective_onePointMulRight`,
  `TopologicalGroup.continuous_onePointMulRight_left`,
  `TopologicalGroup.continuous_onePointMulRight_right`,
  `TopologicalGroup.exists_nhds_one_abs_sub_onePointMulRight_lt`,
  `TopologicalGroup.continuous_onePointMulRight` (and additive counterparts): algebraic and
  topological laws and joint continuity of the extended right action on `OnePoint G`.
- `ContinuousMul.of_weaklyLocallyCompact_t2_separatelyContinuousMul`,
  `ContinuousMul.of_locallyCompact_t2_separatelyContinuousMul`,
  `ContinuousMul.of_compact_t2_separatelyContinuousMul` (and `@[to_additive]` counterparts):
  Ellis's joint continuity of multiplication.
- `ContinuousInv.of_weaklyLocallyCompact_t2_separatelyContinuousMul`,
  `ContinuousInv.of_locallyCompact_t2_separatelyContinuousMul`,
  `ContinuousInv.of_compact_t2_separatelyContinuousMul` (and `@[to_additive]` counterparts):
  Ellis's continuity of inversion.
- `IsTopologicalGroup.of_weaklyLocallyCompact_t2_separatelyContinuousMul`,
  `IsTopologicalGroup.of_locallyCompact_t2_separatelyContinuousMul`,
  `IsTopologicalGroup.of_compact_t2_separatelyContinuousMul` (and `@[to_additive]` counterparts):
  Ellis's theorem concluding `IsTopologicalGroup G`.
- `TopologicalSpace.isCompact_of_cofinite`, `TopologicalSpace.compactSpace_cofinite`,
  `TopologicalSpace.locallyCompactSpace_cofinite`, `TopologicalSpace.t1Space_cofinite`,
  `TopologicalSpace.not_t2Space_cofinite`, `TopologicalGroup.separatelyContinuousMul_cofinite`,
  `TopologicalGroup.continuousInv_cofinite`, `TopologicalGroup.not_continuousMul_cofinite`,
  `TopologicalGroup.not_isTopologicalGroup_cofinite` (and additive counterparts),
  `TopologicalAddGroup.cofinite_int_ellis_sharpness`,
  `TopologicalSpace.SorgenfreyLine.not_weaklyLocallyCompactSpace`,
  `TopologicalSpace.SorgenfreyLine.not_locallyCompactSpace`,
  `TopologicalGroup.isTopologicalGroup_multiplicative_real_ellis`,
  `TopologicalAddGroup.sorgenfreyLine_ellis_sharpness`: positive and sharpness results.

## References

- R. Ellis, *Locally compact transformation groups*, Duke Math. J. **24** (1957), no. 2,
  119–125, `doi:10.1215/s0012-7094-57-02417-1`.
- A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis
  Studies in Mathematics, Atlantis Press, 2008, `doi:10.2991/978-94-91216-35-0`.
- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Vol. I, Grundlehren der mathematischen
  Wissenschaften, Springer, 1963, `doi:10.1007/978-3-662-40409-6`, `ISBN 978-3-662-39358-1`.
* Serhii Bardyla, Pavol Zlatoš, *Schur ultrafilters and Bohr compactifications of topological
  groups*, arXiv:2409.07280 (2024) (source licensed under CC BY 4.0).

## Tags

semitopological group, topological group, Ellis's theorem, locally compact group,
one-point compactification, separate continuity, joint continuity, cofinite topology,
Sorgenfrey line
-/

public section

open Filter Function Set Topology
open scoped OnePoint

namespace TopologicalSpace

/-! ### Compact Separate-to-Joint Oscillation Lemma -/

section CompactOscillation

universe u v w

/-- Let `X` and `Y` be compact `R₁` spaces, let `Z` be a pseudometric space, and let
`F : X → Y → Z` be separately continuous (`x ↦ F x y` is continuous for each `y`, and `y ↦ F x y`
is continuous for each `x`). Then inside every nonempty open set `U₀ ⊆ X` and for every `ε > 0`,
there exists a nonempty open set `U ⊆ U₀` on which `x ↦ F x y` has oscillation strictly less than
`ε` uniformly for all `y : Y`. -/
theorem exists_nonempty_isOpen_dist_lt_of_separatelyContinuous
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [CompactSpace X] [R1Space X]
    [TopologicalSpace Y] [CompactSpace Y] [_hR1Y : R1Space Y]
    [PseudoMetricSpace Z] {F : X → Y → Z}
    (hFx : ∀ x : X, Continuous (F x)) (hFy : ∀ y : Y, Continuous fun x ↦ F x y)
    {U₀ : Set X} (hOU₀ : IsOpen U₀) (hU₀ : U₀.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ U₀ ∧
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y : Y, dist (F x₁ y) (F x₂ y) < ε :=
  exists_nonempty_isOpen_dist_lt_of_separatelyContinuous_locallyCompact_regular
    hFy hFx hOU₀ hU₀ hε

/-- Real-valued specialization of
`TopologicalSpace.exists_nonempty_isOpen_dist_lt_of_separatelyContinuous`: for compact `R₁` spaces
`X` and `Y` and a separately continuous function `F : X → Y → ℝ`, every nonempty open set
`U₀ ⊆ X` and `ε > 0` admit a nonempty open subset `U ⊆ U₀` on which `|F x₁ y - F x₂ y| < ε` holds
for all `x₁, x₂ ∈ U` and all `y : Y`. -/
theorem exists_nonempty_isOpen_abs_sub_lt_of_separatelyContinuous
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [R1Space X]
    [TopologicalSpace Y] [CompactSpace Y] [R1Space Y]
    {F : X → Y → ℝ}
    (hFx : ∀ x : X, Continuous (F x)) (hFy : ∀ y : Y, Continuous fun x ↦ F x y)
    {U₀ : Set X} (hOU₀ : IsOpen U₀) (hU₀ : U₀.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ U₀ ∧
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y : Y, |F x₁ y - F x₂ y| < ε := by
  simpa only [Real.dist_eq] using
    exists_nonempty_isOpen_dist_lt_of_separatelyContinuous hFx hFy hOU₀ hU₀ hε

end CompactOscillation

end TopologicalSpace

namespace TopologicalGroup

/-! ### Right Translation on the One-Point Compactification -/

section OnePointAction

universe u

/-- Canonical extension of right multiplication `(· * g)` on `G` to the one-point compactification
`OnePoint G`, fixing the point at infinity `∞`. -/
@[expose, to_additive TopologicalAddGroup.onePointAddRight
  /-- Canonical extension of right addition `(· + g)` on `G` to the one-point compactification
  `OnePoint G`, fixing the point at infinity `∞`. -/]
def onePointMulRight {G : Type u} [Mul G] (x : OnePoint G) (g : G) : OnePoint G :=
  OnePoint.map (· * g) x

/-- Equation lemma unfolding `onePointMulRight` to `OnePoint.map (· * g) x`. -/
@[to_additive TopologicalAddGroup.onePointAddRight_def
  /-- Equation lemma unfolding `onePointAddRight` to `OnePoint.map (· + g) x`. -/]
theorem onePointMulRight_def {G : Type u} [Mul G] :
    onePointMulRight (G := G) = fun x g ↦ OnePoint.map (· * g) x := by
  rfl

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRight_infty]
theorem onePointMulRight_infty {G : Type u} [Mul G] (g : G) :
    onePointMulRight (∞ : OnePoint G) g = ∞ := by
  simp [onePointMulRight_def]

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRight_coe]
theorem onePointMulRight_coe {G : Type u} [Mul G] (a g : G) :
    onePointMulRight (a : OnePoint G) g = ((a * g : G) : OnePoint G) := by
  simp [onePointMulRight_def]

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRight_zero]
theorem onePointMulRight_one {G : Type u} [MulOneClass G] (x : OnePoint G) :
    onePointMulRight x (1 : G) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe a => simp

/-- Right-action associativity for `onePointMulRight` in a semigroup `G`. -/
@[to_additive TopologicalAddGroup.onePointAddRight_add
  /-- Right-action associativity for `onePointAddRight` in an additive semigroup `G`. -/]
theorem onePointMulRight_mul {G : Type u} [Semigroup G] (x : OnePoint G) (g h : G) :
    onePointMulRight x (g * h) = onePointMulRight (onePointMulRight x g) h := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe a => simp [mul_assoc]

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRight_add_neg_cancel]
theorem onePointMulRight_mul_inv_cancel {G : Type u} [Group G] (x : OnePoint G) (g : G) :
    onePointMulRight (onePointMulRight x g) g⁻¹ = x := by
  rw [← onePointMulRight_mul, mul_inv_cancel, onePointMulRight_one]

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRight_neg_add_cancel]
theorem onePointMulRight_inv_mul_cancel {G : Type u} [Group G] (x : OnePoint G) (g : G) :
    onePointMulRight (onePointMulRight x g⁻¹) g = x := by
  rw [← onePointMulRight_mul, inv_mul_cancel, onePointMulRight_one]

/-- Right translation by `g : G` on `OnePoint G` is bijective for any group `G`. -/
@[to_additive TopologicalAddGroup.bijective_onePointAddRight
  /-- Right translation by `g : G` on `OnePoint G` is bijective for any additive group `G`. -/]
theorem bijective_onePointMulRight {G : Type u} [Group G] (g : G) :
    Bijective (fun x : OnePoint G ↦ onePointMulRight x g) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x ↦ onePointMulRight x g⁻¹,
      fun x ↦ onePointMulRight_mul_inv_cancel x g,
      fun x ↦ onePointMulRight_inv_mul_cancel x g⟩

/-- In a semitopological group `G`, right translation by `g : G` extends to a homeomorphism of
`OnePoint G`. -/
@[expose, to_additive TopologicalAddGroup.onePointAddRightHomeomorph
  /-- In a semitopological additive group `G`, right translation by `g : G` extends to a
  homeomorphism of `OnePoint G`. -/]
def onePointMulRightHomeomorph {G : Type u} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (g : G) : OnePoint G ≃ₜ OnePoint G :=
  (Homeomorph.mulRight g).onePointCongr

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRightHomeomorph_apply]
theorem onePointMulRightHomeomorph_apply {G : Type u} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (g : G) (x : OnePoint G) :
    onePointMulRightHomeomorph g x = onePointMulRight x g := by
  simp [onePointMulRightHomeomorph, onePointMulRight_def]

@[to_additive (attr := simp, grind =) TopologicalAddGroup.onePointAddRightHomeomorph_symm]
theorem onePointMulRightHomeomorph_symm {G : Type u} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (g : G) :
    (onePointMulRightHomeomorph g).symm = onePointMulRightHomeomorph g⁻¹ := by
  ext x
  simp [onePointMulRightHomeomorph, Homeomorph.mulRight_symm]

/-- For fixed `g : G`, `x ↦ onePointMulRight x g` is continuous on `OnePoint G`. -/
@[to_additive TopologicalAddGroup.continuous_onePointAddRight_left
  /-- For fixed `g : G`, `x ↦ onePointAddRight x g` is continuous on `OnePoint G`. -/]
theorem continuous_onePointMulRight_left {G : Type u} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (g : G) :
    Continuous (fun x : OnePoint G ↦ onePointMulRight x g) :=
  (onePointMulRightHomeomorph g).continuous.congr fun x ↦ onePointMulRightHomeomorph_apply g x

/-- For fixed `x : OnePoint G`, `g ↦ onePointMulRight x g` is continuous on `G`. -/
@[to_additive TopologicalAddGroup.continuous_onePointAddRight_right
  /-- For fixed `x : OnePoint G`, `g ↦ onePointAddRight x g` is continuous on `G`. -/]
theorem continuous_onePointMulRight_right {G : Type u} [Mul G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (x : OnePoint G) :
    Continuous (fun g : G ↦ onePointMulRight x g) := by
  induction x using OnePoint.rec with
  | infty => simpa using continuous_const
  | coe a =>
    simpa only [onePointMulRight_coe, Function.comp_def] using
      OnePoint.continuous_coe.comp (continuous_const_mul a)

/-- In a weakly locally compact Hausdorff semitopological group `G`, the extended right action
`onePointMulRight : OnePoint G × G → OnePoint G` is jointly continuous. -/
theorem continuous_onePointMulRight {G : Type u} [Group G] [TopologicalSpace G]
    [WeaklyLocallyCompactSpace G] [T2Space G] [SeparatelyContinuousMul G] :
    Continuous (fun p : OnePoint G × G ↦ onePointMulRight p.1 p.2) := by
  let actOp : MulAction Gᵐᵒᵖ (OnePoint G) :=
    { smul := fun g x ↦ onePointMulRight x g.unop
      one_smul := fun x ↦ onePointMulRight_one x
      mul_smul := fun g₁ g₂ x ↦ by
        change onePointMulRight x (g₂.unop * g₁.unop) =
          onePointMulRight (onePointMulRight x g₂.unop) g₁.unop
        exact onePointMulRight_mul x g₂.unop g₁.unop }
  have hleft : ∀ g : Gᵐᵒᵖ, Continuous (fun x : OnePoint G ↦ actOp.smul g x) :=
    fun g ↦ continuous_onePointMulRight_left g.unop
  have hright : ∀ x : OnePoint G, Continuous (fun g : Gᵐᵒᵖ ↦ actOp.smul g x) :=
    fun x ↦ (continuous_onePointMulRight_right x).comp MulOpposite.continuous_unop
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, g₀⟩
  have hlawson : ContinuousAt (fun q : Gᵐᵒᵖ × OnePoint G ↦ actOp.smul q.1 q.2)
      (MulOpposite.op g₀, x₀) :=
    @MulAction.continuousAt_smul_of_isUnit Gᵐᵒᵖ (OnePoint G) _ _ _ _ _ _ _ _
      actOp hleft hright (MulOpposite.op g₀) (Group.isUnit _) x₀
  have hswap : ContinuousAt (fun p : OnePoint G × G ↦ (MulOpposite.op p.2, p.1)) (x₀, g₀) :=
    ((MulOpposite.continuous_op.comp continuous_snd).prodMk continuous_fst).continuousAt
  exact ContinuousAt.comp' (f := fun p : OnePoint G × G ↦ (MulOpposite.op p.2, p.1))
    (g := fun q : Gᵐᵒᵖ × OnePoint G ↦ actOp.smul q.1 q.2) hlawson hswap

end OnePointAction

end TopologicalGroup

namespace TopologicalAddGroup

universe u

/-- In a weakly locally compact Hausdorff semitopological additive group `G`, the extended right
action `onePointAddRight : OnePoint G × G → OnePoint G` is jointly continuous. -/
theorem continuous_onePointAddRight {G : Type u} [AddGroup G]
    [TopologicalSpace G] [WeaklyLocallyCompactSpace G] [T2Space G] [SeparatelyContinuousAdd G] :
    Continuous (fun p : OnePoint G × G ↦ onePointAddRight p.1 p.2) := by
  let e : G ≃ₜ Multiplicative G :=
    { toEquiv := Multiplicative.ofAdd
      continuous_toFun := continuous_ofAdd
      continuous_invFun := continuous_toAdd }
  have _ : T2Space (Multiplicative G) := e.t2Space
  have heq : (fun p : OnePoint G × G ↦ onePointAddRight p.1 p.2) =
      fun p ↦ e.onePointCongr.symm
        (TopologicalGroup.onePointMulRight (e.onePointCongr p.1) (e p.2)) := by
    ext ⟨x, g⟩
    induction x using OnePoint.rec with
    | infty => simp [e]
    | coe a => simp [e]
  rw [heq]
  exact e.onePointCongr.symm.continuous.comp
    (TopologicalGroup.continuous_onePointMulRight.comp
      (e.onePointCongr.continuous.prodMap e.continuous))

end TopologicalAddGroup

attribute [to_additive existing TopologicalAddGroup.continuous_onePointAddRight]
  TopologicalGroup.continuous_onePointMulRight

namespace TopologicalGroup

section OnePointEquicontinuity

universe u

/-- In a weakly locally compact Hausdorff semitopological group `G`, for every continuous function
`φ : C(OnePoint G, ℝ)` and every `ε > 0`, there is a neighborhood `U ∈ 𝓝 (1 : G)` such that
`|φ (onePointMulRight x g) - φ x| < ε` holds uniformly for all `g ∈ U` and all `x : OnePoint G`. -/
@[to_additive TopologicalAddGroup.exists_nhds_zero_abs_sub_onePointAddRight_lt
  /-- In a weakly locally compact Hausdorff semitopological additive group `G`, for every
  continuous function `φ : C(OnePoint G, ℝ)` and every `ε > 0`, there is a neighborhood
  `U ∈ 𝓝 (0 : G)` such that `|φ (onePointAddRight x g) - φ x| < ε` holds uniformly for all
  `g ∈ U` and all `x : OnePoint G`. -/]
theorem exists_nhds_one_abs_sub_onePointMulRight_lt {G : Type u} [Group G] [TopologicalSpace G]
    [WeaklyLocallyCompactSpace G] [T2Space G] [SeparatelyContinuousMul G]
    (φ : C(OnePoint G, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ g ∈ U, ∀ x : OnePoint G, |φ (onePointMulRight x g) - φ x| < ε := by
  have hcont : Continuous (fun p : OnePoint G × G ↦ |φ (onePointMulRight p.1 p.2) - φ p.1|) :=
    ((φ.continuous.comp continuous_onePointMulRight).sub (φ.continuous.comp continuous_fst)).abs
  have hcover : ∀ x : OnePoint G, ∃ V : Set (OnePoint G), ∃ U : Set G,
      IsOpen V ∧ x ∈ V ∧ U ∈ 𝓝 (1 : G) ∧
        ∀ x' ∈ V, ∀ g ∈ U, |φ (onePointMulRight x' g) - φ x'| < ε := by
    intro x
    have hnhds : {p : OnePoint G × G | |φ (onePointMulRight p.1 p.2) - φ p.1| < ε} ∈
        𝓝 (x, (1 : G)) := by
      refine (isOpen_lt hcont continuous_const).mem_nhds ?_
      simpa using hε
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨V', hV', U, hU, hsub⟩
    obtain ⟨V, hVV', hVopen, hxV⟩ := mem_nhds_iff.mp hV'
    exact ⟨V, U, hVopen, hxV, hU, fun x' hx' g hg ↦ hsub (mk_mem_prod (hVV' hx') hg)⟩
  choose V U hVopen hxV hU hbound using hcover
  obtain ⟨F, hFcover⟩ := isCompact_univ.elim_finite_subcover V hVopen
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxV x⟩)
  refine ⟨⋂ x ∈ F, U x, (Filter.biInter_finset_mem F).mpr fun x _ ↦ hU x, fun g hg x ↦ ?_⟩
  obtain ⟨x₀, hx₀F, hxV₀⟩ := mem_iUnion₂.mp (hFcover (mem_univ x))
  exact hbound x₀ x hxV₀ g (mem_iInter₂.mp hg x₀ hx₀F)

end OnePointEquicontinuity

end TopologicalGroup

/-! ### Ellis's Continuity Theorem -/

section EllisTheorem

universe u

/-- **Ellis's theorem on multiplication (weakly locally compact form)**: in a weakly locally
compact Hausdorff group `G`, separate continuity of multiplication implies joint continuity of
multiplication. -/
@[to_additive
  /-- **Ellis's theorem on addition (weakly locally compact form)**: in a weakly locally compact
  Hausdorff additive group `G`, separate continuity of addition implies joint continuity of
  addition. -/]
theorem ContinuousMul.of_weaklyLocallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousMul G :=
  (IsTopologicalGroup.of_weaklyLocallyCompactSpace_t2Space_separatelyContinuousMul
    G).toContinuousMul

/-- **Ellis's theorem on multiplication**: every locally compact Hausdorff semitopological group
has jointly continuous multiplication. -/
@[to_additive
  /-- **Ellis's theorem on addition**: every locally compact Hausdorff semitopological additive
  group has jointly continuous addition. -/]
theorem ContinuousMul.of_locallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousMul G :=
  ContinuousMul.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

/-- Every compact Hausdorff semitopological group has jointly continuous multiplication. -/
@[to_additive
  /-- Every compact Hausdorff semitopological additive group has jointly continuous addition. -/]
theorem ContinuousMul.of_compact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousMul G :=
  ContinuousMul.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

/-- **Ellis's theorem on inversion (weakly locally compact form)**: in a weakly locally compact
Hausdorff group `G`, separate continuity of multiplication implies continuity of inversion. -/
@[to_additive
  /-- **Ellis's theorem on negation (weakly locally compact form)**: in a weakly locally compact
  Hausdorff additive group `G`, separate continuity of addition implies continuity of negation. -/]
theorem ContinuousInv.of_weaklyLocallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousInv G :=
  (IsTopologicalGroup.of_weaklyLocallyCompactSpace_t2Space_separatelyContinuousMul
    G).toContinuousInv

/-- **Ellis's theorem on inversion**: every locally compact Hausdorff semitopological group has
continuous inversion. -/
@[to_additive
  /-- **Ellis's theorem on negation**: every locally compact Hausdorff semitopological additive
  group has continuous negation. -/]
theorem ContinuousInv.of_locallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousInv G :=
  ContinuousInv.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

/-- Every compact Hausdorff semitopological group has continuous inversion. -/
@[to_additive
  /-- Every compact Hausdorff semitopological additive group has continuous negation. -/]
theorem ContinuousInv.of_compact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : ContinuousInv G :=
  ContinuousInv.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

/-- **Ellis's continuity theorem (weakly locally compact form)**: every weakly locally compact
Hausdorff semitopological group is a topological group. -/
@[to_additive
  /-- **Ellis's continuity theorem (weakly locally compact additive form)**: every weakly locally
  compact Hausdorff semitopological additive group is a topological additive group. -/]
theorem IsTopologicalGroup.of_weaklyLocallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : IsTopologicalGroup G :=
  IsTopologicalGroup.of_weaklyLocallyCompactSpace_t2Space_separatelyContinuousMul G

/-- **Ellis's continuity theorem (1957)**: every locally compact Hausdorff group with separately
continuous multiplication is a topological group. -/
@[to_additive
  /-- **Ellis's continuity theorem (additive form)**: every locally compact Hausdorff additive
  group with separately continuous addition is a topological additive group. -/]
theorem IsTopologicalGroup.of_locallyCompact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : IsTopologicalGroup G :=
  IsTopologicalGroup.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

/-- **Ellis's continuity theorem for compact groups**: every compact Hausdorff group with
separately continuous multiplication is a topological group. -/
@[to_additive
  /-- **Ellis's continuity theorem for compact additive groups**: every compact Hausdorff additive
  group with separately continuous addition is a topological additive group. -/]
theorem IsTopologicalGroup.of_compact_t2_separatelyContinuousMul
    (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [SeparatelyContinuousMul G] : IsTopologicalGroup G :=
  IsTopologicalGroup.of_weaklyLocallyCompact_t2_separatelyContinuousMul G

end EllisTheorem

/-! ### Positive and Sharpness Witnesses -/

namespace TopologicalSpace

universe u

/-- Every subset of a type equipped with `TopologicalSpace.cofinite` is compact. -/
theorem isCompact_of_cofinite {X : Type u} (s : Set X) :
    @IsCompact X TopologicalSpace.cofinite s := by
  let _ : TopologicalSpace X := TopologicalSpace.cofinite
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU hsU ↦ ?_
  by_cases hs : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hs
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hsU hx₀)
    have hfin : (s \ U i₀).Finite :=
      ((hU i₀) ⟨x₀, hi₀⟩).subset fun x hx ↦ hx.2
    have hchoose : ∀ x : X, x ∈ s \ U i₀ → ∃ i : ι, x ∈ U i :=
      fun x hx ↦ mem_iUnion.mp (hsU hx.1)
    choose idx hidx using hchoose
    classical
    refine ⟨insert i₀ (hfin.toFinset.attach.image fun x ↦
        idx x.val (hfin.mem_toFinset.mp x.property)), fun x hx ↦ ?_⟩
    simp only [Finset.set_biUnion_insert, mem_union, mem_iUnion, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    by_cases hx0 : x ∈ U i₀
    · exact Or.inl hx0
    · have hxdiff : x ∈ s \ U i₀ := ⟨hx, hx0⟩
      exact Or.inr ⟨idx x hxdiff, ⟨x, hfin.mem_toFinset.mpr hxdiff, rfl⟩, hidx x hxdiff⟩
  · rw [not_nonempty_iff_eq_empty.mp hs]
    exact ⟨∅, empty_subset _⟩

/-- Every type equipped with `TopologicalSpace.cofinite` is compact. -/
theorem compactSpace_cofinite (X : Type u) :
    @CompactSpace X TopologicalSpace.cofinite :=
  let _ : TopologicalSpace X := TopologicalSpace.cofinite
  ⟨isCompact_of_cofinite univ⟩

/-- Every type equipped with `TopologicalSpace.cofinite` is locally compact. -/
theorem locallyCompactSpace_cofinite (X : Type u) :
    @LocallyCompactSpace X TopologicalSpace.cofinite :=
  let _ : TopologicalSpace X := TopologicalSpace.cofinite
  ⟨fun _ n hn ↦ ⟨n, hn, Subset.rfl, isCompact_of_cofinite n⟩⟩

/-- Every type equipped with `TopologicalSpace.cofinite` is a `T₁` space. -/
theorem t1Space_cofinite (X : Type u) :
    @T1Space X TopologicalSpace.cofinite := by
  let _ : TopologicalSpace X := TopologicalSpace.cofinite
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  intro _
  simp

/-- An infinite type equipped with `TopologicalSpace.cofinite` is not Hausdorff (`T2Space`). -/
theorem not_t2Space_cofinite (X : Type u) [Infinite X] :
    ¬ @T2Space X TopologicalSpace.cofinite := by
  let _ : TopologicalSpace X := TopologicalSpace.cofinite
  intro ht2
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hOU, hOV, hxU, hyV, hdisj⟩ := ht2.t2 hxy
  have hfinU : Uᶜ.Finite := hOU ⟨x, hxU⟩
  have hfinV : Vᶜ.Finite := hOV ⟨y, hyV⟩
  have huniv_fin : (univ : Set X).Finite := by
    have heq : (univ : Set X) = Uᶜ ∪ Vᶜ := by
      rw [← compl_inter, disjoint_iff_inter_eq_empty.mp hdisj, compl_empty]
    exact heq ▸ hfinU.union hfinV
  exact infinite_univ huniv_fin

/-- By Ellis's continuity theorem, `TopologicalSpace.SorgenfreyLine` is not weakly locally compact:
it is a Hausdorff additive group with continuous addition whose negation is discontinuous. -/
theorem SorgenfreyLine.not_weaklyLocallyCompactSpace :
    ¬ WeaklyLocallyCompactSpace SorgenfreyLine := by
  intro hwlc
  have hneg : ContinuousNeg SorgenfreyLine :=
    ContinuousNeg.of_weaklyLocallyCompact_t2_separatelyContinuousAdd SorgenfreyLine
  exact SorgenfreyLine.not_continuous_neg hneg.continuous_neg

/-- `TopologicalSpace.SorgenfreyLine` is not locally compact. -/
theorem SorgenfreyLine.not_locallyCompactSpace :
    ¬ LocallyCompactSpace SorgenfreyLine :=
  fun _ ↦ SorgenfreyLine.not_weaklyLocallyCompactSpace inferInstance

end TopologicalSpace

namespace TopologicalGroup

section Witnesses

universe u

/-- Concrete positive witness of Ellis's continuity theorem on the nontrivial locally compact
Hausdorff group `Multiplicative ℝ`. -/
theorem isTopologicalGroup_multiplicative_real_ellis :
    Nontrivial (Multiplicative ℝ) ∧ IsTopologicalGroup (Multiplicative ℝ) :=
  ⟨inferInstance, IsTopologicalGroup.of_locallyCompact_t2_separatelyContinuousMul _⟩

/-- Every group equipped with `TopologicalSpace.cofinite` has separately continuous
multiplication. -/
@[to_additive TopologicalAddGroup.separatelyContinuousAdd_cofinite
  /-- Every additive group equipped with `TopologicalSpace.cofinite` has separately continuous
  addition. -/]
theorem separatelyContinuousMul_cofinite (G : Type u) [Group G] :
    @SeparatelyContinuousMul G TopologicalSpace.cofinite _ := by
  let _ : TopologicalSpace G := TopologicalSpace.cofinite
  refine { continuous_const_mul := ?_, continuous_mul_const := ?_ }
  · intro a
    refine { isOpen_preimage := fun U hOU ⟨x, hx⟩ ↦ ?_ }
    exact (hOU ⟨a * x, hx⟩).preimage (mul_right_injective a).injOn
  · intro a
    refine { isOpen_preimage := fun U hOU ⟨x, hx⟩ ↦ ?_ }
    exact (hOU ⟨x * a, hx⟩).preimage (mul_left_injective a).injOn

/-- Every group equipped with `TopologicalSpace.cofinite` has continuous inversion. -/
@[to_additive TopologicalAddGroup.continuousNeg_cofinite
  /-- Every additive group equipped with `TopologicalSpace.cofinite` has continuous negation. -/]
theorem continuousInv_cofinite (G : Type u) [Group G] :
    @ContinuousInv G TopologicalSpace.cofinite _ := by
  let _ : TopologicalSpace G := TopologicalSpace.cofinite
  refine { continuous_inv := { isOpen_preimage := fun U hOU ⟨x, hx⟩ ↦ ?_ } }
  exact (hOU ⟨x⁻¹, hx⟩).preimage inv_injective.injOn

/-- On any infinite group `G`, `TopologicalSpace.cofinite` fails to have jointly continuous
multiplication, showing that `[T2Space G]` cannot be weakened even to `[T1Space G]` together with
compactness and continuous inversion in Ellis's theorem. -/
@[to_additive TopologicalAddGroup.not_continuousAdd_cofinite
  /-- On any infinite additive group `G`, `TopologicalSpace.cofinite` fails to have jointly
  continuous addition, showing that `[T2Space G]` cannot be weakened even to `[T1Space G]` together
  with compactness and continuous negation in Ellis's theorem. -/]
theorem not_continuousMul_cofinite (G : Type u) [Group G] [Infinite G] :
    ¬ @ContinuousMul G TopologicalSpace.cofinite _ := by
  let _ : TopologicalSpace G := TopologicalSpace.cofinite
  have _ : T1Space G := TopologicalSpace.t1Space_cofinite G
  intro hmul
  have hclosed_anti : IsClosed {p : G × G | p.1 * p.2 = 1} :=
    (isClosed_singleton (x := (1 : G))).preimage hmul.continuous_mul
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hmem_compl : (g₀, (1 : G)) ∈ {p : G × G | p.1 * p.2 = 1}ᶜ := by
    simp [hg₀]
  obtain ⟨U, V, hOU, hOV, hg₀U, h1V, hUV⟩ :=
    isOpen_prod_iff.mp hclosed_anti.isOpen_compl g₀ 1 hmem_compl
  have hfinU : Uᶜ.Finite := hOU ⟨g₀, hg₀U⟩
  have hfinVinv : ((Inv.inv : G → G) ⁻¹' V)ᶜ.Finite :=
    (hOV ⟨1, h1V⟩).preimage inv_injective.injOn
  have hinf_inter : (U ∩ (Inv.inv : G → G) ⁻¹' V).Infinite := by
    intro hfin
    have huniv_fin : (univ : Set G).Finite := by
      have heq : (univ : Set G) =
          (U ∩ (Inv.inv : G → G) ⁻¹' V) ∪ (Uᶜ ∪ ((Inv.inv : G → G) ⁻¹' V)ᶜ) := by
        rw [← compl_inter, union_compl_self]
      exact heq ▸ hfin.union (hfinU.union hfinVinv)
    exact infinite_univ huniv_fin
  obtain ⟨x, hxU, hxinvV⟩ := hinf_inter.nonempty
  have hnot_one : x * x⁻¹ ≠ 1 := hUV (mk_mem_prod hxU hxinvV)
  exact hnot_one (mul_inv_cancel x)

/-- On any infinite group `G`, `TopologicalSpace.cofinite` is not a topological group. -/
@[to_additive TopologicalAddGroup.not_isTopologicalAddGroup_cofinite
  /-- On any infinite additive group `G`, `TopologicalSpace.cofinite` is not a topological additive
  group. -/]
theorem not_isTopologicalGroup_cofinite (G : Type u) [Group G] [Infinite G] :
    ¬ @IsTopologicalGroup G TopologicalSpace.cofinite _ :=
  fun h ↦ not_continuousMul_cofinite G h.toContinuousMul

end Witnesses

end TopologicalGroup

namespace TopologicalAddGroup

/-- Concrete sharpness witness for the Hausdorff hypothesis `[T2Space G]` in Ellis's theorem: `ℤ`
with `TopologicalSpace.cofinite` is `T₁`, compact, locally compact, has separately continuous
addition and continuous negation, yet fails to be Hausdorff and fails to have jointly continuous
addition. -/
theorem cofinite_int_ellis_sharpness :
    @T1Space ℤ TopologicalSpace.cofinite ∧
      @CompactSpace ℤ TopologicalSpace.cofinite ∧
      @LocallyCompactSpace ℤ TopologicalSpace.cofinite ∧
      @SeparatelyContinuousAdd ℤ TopologicalSpace.cofinite _ ∧
      @ContinuousNeg ℤ TopologicalSpace.cofinite _ ∧
      ¬ @T2Space ℤ TopologicalSpace.cofinite ∧
      ¬ @ContinuousAdd ℤ TopologicalSpace.cofinite _ ∧
      ¬ @IsTopologicalAddGroup ℤ TopologicalSpace.cofinite _ :=
  ⟨TopologicalSpace.t1Space_cofinite ℤ,
    TopologicalSpace.compactSpace_cofinite ℤ,
    TopologicalSpace.locallyCompactSpace_cofinite ℤ,
    separatelyContinuousAdd_cofinite ℤ,
    continuousNeg_cofinite ℤ,
    TopologicalSpace.not_t2Space_cofinite ℤ,
    not_continuousAdd_cofinite ℤ,
    not_isTopologicalAddGroup_cofinite ℤ⟩

/-- Concrete sharpness witness for the local compactness hypothesis `[LocallyCompactSpace G]` in
Ellis's theorem: `TopologicalSpace.SorgenfreyLine` is a Hausdorff additive group with jointly
continuous (hence separately continuous) addition, yet is not locally compact and has discontinuous
negation. -/
theorem sorgenfreyLine_ellis_sharpness :
    T2Space TopologicalSpace.SorgenfreyLine ∧
      ContinuousAdd TopologicalSpace.SorgenfreyLine ∧
      SeparatelyContinuousAdd TopologicalSpace.SorgenfreyLine ∧
      ¬ LocallyCompactSpace TopologicalSpace.SorgenfreyLine ∧
      ¬ ContinuousNeg TopologicalSpace.SorgenfreyLine ∧
      ¬ IsTopologicalAddGroup TopologicalSpace.SorgenfreyLine :=
  ⟨inferInstance,
    inferInstance,
    inferInstance,
    TopologicalSpace.SorgenfreyLine.not_locallyCompactSpace,
    fun h ↦ TopologicalSpace.SorgenfreyLine.not_continuous_neg h.continuous_neg,
    TopologicalSpace.SorgenfreyLine.not_isTopologicalAddGroup⟩

end TopologicalAddGroup
