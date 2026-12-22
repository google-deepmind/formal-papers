/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.GeneralizedProjection.DualityInverse
public import PaperLib.Optimization.MonotoneOperator.BanachFitzpatrick

import PaperLib.Analysis.NormedSpace.DualityMap

/-!
# Banach-Space Resolvents and Firmly Nonexpansive Type Maps

This module develops mappings of firmly nonexpansive type
(`MonotoneOperator.IsFirmlyNonexpansiveType`) and Banach-space resolvents
$J_r = (J + rA)^{-1} J$ (`MonotoneOperator.dualResolvent`) for dual monotone operators
$A : E \to \mathcal{P}(E^*)$ on smooth, strictly convex real normed spaces, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Kohsaka--Takahashi well-definedness and firm-nonexpansive-type theorem**: when $A$ is dual
  monotone and $r > 0$, $(J + rA)^{-1} J x$ is single-valued on
  `dualityMap ℝ ⁻¹' operatorRange (opAdd (ofFun (dualityMap ℝ)) (opSmul r A))`, takes values in
  `effectiveDomain A`, and satisfies `IsFirmlyNonexpansiveType C (dualResolvent A r)`.
* **Hilbert-space bridges**: `IsFirmlyNonexpansiveType Set.univ T` coincides with
  `MonotoneOperator.IsFirmlyNonexpansive T`, and `dualResolvent (toDualOp A) r` coincides with
  `MonotoneOperator.resolvent A r` for maximally monotone $A : H \to \mathcal{P}(H)$.
* **Infinite-dimensional and sharpness witnesses**: non-vacuity on `lp (fun _ : ℕ ↦ ℝ) 2` and a
  counterexample on `ℝ` at $r = -1$ showing sharpness of `0 < r`.

## Main definitions

* `MonotoneOperator.IsFirmlyNonexpansiveType`: mappings of firmly nonexpansive type on a subset.
* `MonotoneOperator.dualResolvent`: the Banach-space resolvent $J_r = (J + rA)^{-1} J$.

## Main results

* `MonotoneOperator.isFirmlyNonexpansiveType_def`, `MonotoneOperator.isFirmlyNonexpansiveType_iff`,
  `MonotoneOperator.IsFirmlyNonexpansiveType.mono`, `MonotoneOperator.isFirmlyNonexpansiveType_id`
* `MonotoneOperator.dualResolvent_def`, `MonotoneOperator.dualResolvent_eq_zero_of_not_exists`,
  `MonotoneOperator.dualResolvent_spec_of_exists`,
  `MonotoneOperator.dualResolvent_spec_of_mem_operatorRange`,
  `MonotoneOperator.dualResolvent_mem_effectiveDomain`
* `MonotoneOperator.IsDualMonotone.isFirmlyNonexpansiveType_dualResolvent`,
  `MonotoneOperator.IsDualMonotone.existsUnique_mem_opAdd_dualityMap`,
  `MonotoneOperator.IsDualMonotone.eq_dualResolvent_iff`
* `MonotoneOperator.isFirmlyNonexpansiveType_univ_iff_isFirmlyNonexpansive`,
  `MonotoneOperator.dualResolvent_toDualOp`
* `MonotoneOperator.exists_infiniteDimensional_isFirmlyNonexpansiveType_dualResolvent`,
  `MonotoneOperator.exists_isDualMonotone_not_unique_resolvent_neg`

## References

* F. Kohsaka and W. Takahashi, *Existence and approximation of fixed points of firmly
  nonexpansive-type mappings in Banach spaces*, SIAM Journal on Optimization **19** (2008),
  no. 2, 824–835.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017, ISBN 978-3-319-48310-8,
  doi:10.1007/978-3-319-48311-5.
* Changchi Huang, Jigen Peng, Yuchao Tang, *Hölder property of the resolvent of a monotone
  operator in Banach spaces*, arXiv:2510.03774 (2025) (source licensed under CC BY 4.0).

## Tags

Banach space, duality map, monotone operator, resolvent, firmly nonexpansive type
-/

public section

open Set
open scoped InnerProductSpace

namespace MonotoneOperator

/-! ### Mappings of firmly nonexpansive type -/

section FirmlyNonexpansiveType

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E]

/-- A mapping `T : E → E` is of **firmly nonexpansive type** on `C : Set E` if
`(dualityMap ℝ (T x) - dualityMap ℝ (T y)) (T x - T y) ≤
  (dualityMap ℝ x - dualityMap ℝ y) (T x - T y)` for all `x, y ∈ C`. -/
def IsFirmlyNonexpansiveType (C : Set E) (T : E → E) : Prop :=
  ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C →
    (NormedSpace.dualityMap ℝ (T x) - NormedSpace.dualityMap ℝ (T y)) (T x - T y) ≤
      (NormedSpace.dualityMap ℝ x - NormedSpace.dualityMap ℝ y) (T x - T y)

/-- Definitional unfolding of `MonotoneOperator.IsFirmlyNonexpansiveType`. -/
theorem isFirmlyNonexpansiveType_def (C : Set E) (T : E → E) :
    IsFirmlyNonexpansiveType C T =
      (∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C →
        (NormedSpace.dualityMap ℝ (T x) - NormedSpace.dualityMap ℝ (T y)) (T x - T y) ≤
          (NormedSpace.dualityMap ℝ x - NormedSpace.dualityMap ℝ y) (T x - T y)) := by
  rw [IsFirmlyNonexpansiveType]

/-- Logical equivalence characterizing `MonotoneOperator.IsFirmlyNonexpansiveType`. -/
@[simp, grind =]
theorem isFirmlyNonexpansiveType_iff {C : Set E} {T : E → E} :
    IsFirmlyNonexpansiveType C T ↔
      ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C →
        (NormedSpace.dualityMap ℝ (T x) - NormedSpace.dualityMap ℝ (T y)) (T x - T y) ≤
          (NormedSpace.dualityMap ℝ x - NormedSpace.dualityMap ℝ y) (T x - T y) := by
  rw [IsFirmlyNonexpansiveType]

/-- Restriction monotonicity for `MonotoneOperator.IsFirmlyNonexpansiveType`. -/
theorem IsFirmlyNonexpansiveType.mono {C₁ C₂ : Set E} {T : E → E} (hC : C₁ ⊆ C₂)
    (hT : IsFirmlyNonexpansiveType C₂ T) : IsFirmlyNonexpansiveType C₁ T :=
  fun _ hx _ hy ↦ hT (hC hx) (hC hy)

/-- The identity mapping is of firmly nonexpansive type on every subset `C`. -/
theorem isFirmlyNonexpansiveType_id (C : Set E) :
    IsFirmlyNonexpansiveType C (id : E → E) :=
  fun _ _ _ _ ↦ le_rfl

end FirmlyNonexpansiveType

/-! ### Banach-space resolvents and the Kohsaka–Takahashi theorem -/

section DualResolvent

section DefAndBasic

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E]

/-- The **Banach-space resolvent** $J_r(x) = (J + rA)^{-1} Jx$ of a dual operator
$A : E \to \mathcal{P}(E^*)$ at step size $r \in \mathbb{R}$, returning a chosen solution $u$ to
$Jx \in Ju + r A(u)$ when one exists and `0` otherwise. -/
noncomputable def dualResolvent (A : E → Set (StrongDual ℝ E)) (r : ℝ) (x : E) : E := by
  classical
  exact if h : ∃ u : E, NormedSpace.dualityMap ℝ x ∈
      opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A) u
    then h.choose else 0

/-- Definitional unfolding of `MonotoneOperator.dualResolvent`. -/
theorem dualResolvent_def (A : E → Set (StrongDual ℝ E)) (r : ℝ) (x : E) :
    dualResolvent A r x = by
      classical
      exact if h : ∃ u : E, NormedSpace.dualityMap ℝ x ∈
          opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A) u
        then h.choose else 0 := by
  rw [dualResolvent]

/-- Totalized-value guard: when $Jx \notin \mathrm{ran}(J + rA)$, `dualResolvent A r x = 0`. -/
theorem dualResolvent_eq_zero_of_not_exists {A : E → Set (StrongDual ℝ E)} {r : ℝ} {x : E}
    (h : ¬ ∃ u : E, NormedSpace.dualityMap ℝ x ∈
      opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A) u) :
    dualResolvent A r x = 0 := by
  classical
  rw [dualResolvent_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Whenever $Jx \in \mathrm{ran}(J + rA)$, `dualResolvent A r x` solves $Jx \in (J + rA)(u)$. -/
theorem dualResolvent_spec_of_exists {A : E → Set (StrongDual ℝ E)} {r : ℝ} {x : E}
    (h : ∃ u : E, NormedSpace.dualityMap ℝ x ∈
      opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A) u) :
    NormedSpace.dualityMap ℝ x ∈
      opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A) (dualResolvent A r x) := by
  classical
  have heq : dualResolvent A r x = h.choose := by
    simp only [dualResolvent_def, h, ↓reduceDIte]
  rw [heq]
  exact h.choose_spec

/-- Any $x$ with $Jx \in \mathrm{ran}(J + rA)$ yields $u^* \in A(J_r x)$ such that
$J(J_r x) + r u^* = Jx$. -/
theorem dualResolvent_spec_of_mem_operatorRange {A : E → Set (StrongDual ℝ E)} {r : ℝ} {x : E}
    (hx : NormedSpace.dualityMap ℝ x ∈
      operatorRange (opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A))) :
    ∃ u' ∈ A (dualResolvent A r x),
      NormedSpace.dualityMap ℝ (dualResolvent A r x) + r • u' = NormedSpace.dualityMap ℝ x := by
  have hmem := dualResolvent_spec_of_exists (mem_operatorRange_iff.mp hx)
  rcases mem_opAdd_iff.mp hmem with ⟨_, rfl, _, ⟨u', hu', rfl⟩, heq⟩
  exact ⟨u', hu', heq⟩

/-- Whenever $Jx \in \mathrm{ran}(J + rA)$, `dualResolvent A r x` lies in `effectiveDomain A`. -/
theorem dualResolvent_mem_effectiveDomain {A : E → Set (StrongDual ℝ E)} {r : ℝ} {x : E}
    (hx : NormedSpace.dualityMap ℝ x ∈
      operatorRange (opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A))) :
    dualResolvent A r x ∈ effectiveDomain A := by
  obtain ⟨u', hu', _⟩ := dualResolvent_spec_of_mem_operatorRange hx
  exact ⟨u', hu'⟩

end DefAndBasic

section MonotoneResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsSmoothNorm E]

/-- **Kohsaka--Takahashi resolvent theorem**: in a smooth real normed space, for any dual monotone
operator $A : E \to \mathcal{P}(E^*)$, $r > 0$, and subset
$C \subseteq J^{-1}(\mathrm{ran}(J + rA))$, the resolvent `dualResolvent A r` is of firmly
nonexpansive type on $C$. -/
theorem IsDualMonotone.isFirmlyNonexpansiveType_dualResolvent {A : E → Set (StrongDual ℝ E)}
    (hA : IsDualMonotone A) {r : ℝ} (hr : 0 < r) {C : Set E}
    (hC : C ⊆ NormedSpace.dualityMap ℝ ⁻¹'
      operatorRange (opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A))) :
    IsFirmlyNonexpansiveType C (dualResolvent A r) := by
  intro x hx y hy
  obtain ⟨u', hu', hux⟩ := dualResolvent_spec_of_mem_operatorRange (hC hx)
  obtain ⟨v', hv', hvy⟩ := dualResolvent_spec_of_mem_operatorRange (hC hy)
  have hdiff : (NormedSpace.dualityMap ℝ x - NormedSpace.dualityMap ℝ y) -
      (NormedSpace.dualityMap ℝ (dualResolvent A r x) -
        NormedSpace.dualityMap ℝ (dualResolvent A r y)) = r • (u' - v') := by
    rw [← hux, ← hvy, smul_sub]
    abel
  have hr_nonneg : 0 ≤ (r • (u' - v')) (dualResolvent A r x - dualResolvent A r y) := by
    rw [smul_apply, smul_eq_mul]
    exact mul_nonneg hr.le (hA hu' hv')
  rw [← hdiff, sub_apply] at hr_nonneg
  linarith

variable [StrictConvexSpace ℝ E]

/-- **Single-valuedness of $(J + rA)^{-1}$**: on a smooth, strictly convex real normed space, if
$A$ is dual monotone, $r > 0$, and $Jx \in \mathrm{ran}(J + rA)$, then there is a unique $u \in E$
satisfying $Jx \in (J + rA)(u)$. -/
theorem IsDualMonotone.existsUnique_mem_opAdd_dualityMap {A : E → Set (StrongDual ℝ E)}
    (hA : IsDualMonotone A) {r : ℝ} (hr : 0 < r) {x : E}
    (hx : NormedSpace.dualityMap ℝ x ∈
      operatorRange (opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A))) :
    ∃! u : E, NormedSpace.dualityMap ℝ x ∈
      opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A) u := by
  obtain ⟨u, hu⟩ := mem_operatorRange_iff.mp hx
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  rcases mem_opAdd_iff.mp hu with ⟨_, rfl, _, ⟨u', hu', rfl⟩, hu_eq⟩
  rcases mem_opAdd_iff.mp hv with ⟨_, rfl, _, ⟨v', hv', rfl⟩, hv_eq⟩
  by_contra hne
  have hstrict : 0 < (NormedSpace.dualityMap ℝ v - NormedSpace.dualityMap ℝ u) (v - u) := by
    simpa [NormedSpace.dualityMapP_two] using
      NormedSpace.dualityMapP_strictMono (E := E) one_lt_two hne
  have hdiff : NormedSpace.dualityMap ℝ v - NormedSpace.dualityMap ℝ u =
      -(r • (v' - u')) := by
    have h1 : NormedSpace.dualityMap ℝ v + r • v' = NormedSpace.dualityMap ℝ u + r • u' :=
      hv_eq.trans hu_eq.symm
    have h2 : NormedSpace.dualityMap ℝ v - NormedSpace.dualityMap ℝ u = r • u' - r • v' := by
      calc
        NormedSpace.dualityMap ℝ v - NormedSpace.dualityMap ℝ u
            = NormedSpace.dualityMap ℝ v + r • v' - NormedSpace.dualityMap ℝ u - r • v' := by
              abel
        _ = NormedSpace.dualityMap ℝ u + r • u' - NormedSpace.dualityMap ℝ u - r • v' := by
              rw [h1]
        _ = r • u' - r • v' := by abel
    rw [h2, smul_sub]
    abel
  have hnonpos : (NormedSpace.dualityMap ℝ v - NormedSpace.dualityMap ℝ u) (v - u) ≤ 0 := by
    rw [hdiff, neg_apply, smul_apply, smul_eq_mul]
    exact neg_nonpos.mpr (mul_nonneg hr.le (hA hv' hu'))
  linarith

/-- Characterization of `dualResolvent A r x` when $A$ is dual monotone, $r > 0$, and
$Jx \in \mathrm{ran}(J + rA)$: $u = J_r x \iff \exists u^* \in A(u),\, Ju + r u^* = Jx$. -/
theorem IsDualMonotone.eq_dualResolvent_iff {A : E → Set (StrongDual ℝ E)}
    (hA : IsDualMonotone A) {r : ℝ} (hr : 0 < r) {x u : E}
    (hx : NormedSpace.dualityMap ℝ x ∈
      operatorRange (opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A))) :
    u = dualResolvent A r x ↔
      ∃ u' ∈ A u, NormedSpace.dualityMap ℝ u + r • u' = NormedSpace.dualityMap ℝ x := by
  have huniq := hA.existsUnique_mem_opAdd_dualityMap hr hx
  have hspec := dualResolvent_spec_of_exists (mem_operatorRange_iff.mp hx)
  constructor
  · rintro rfl
    exact dualResolvent_spec_of_mem_operatorRange hx
  · rintro ⟨u', hu', heq⟩
    have hu_mem : NormedSpace.dualityMap ℝ x ∈
        opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A) u :=
      mem_opAdd_iff.mpr ⟨_, rfl, _, ⟨u', hu', rfl⟩, heq⟩
    exact huniq.unique hu_mem hspec

end MonotoneResolvent

end DualResolvent

/-! ### Hilbert-space bridges and witnesses -/

section HilbertAndWitnesses

private lemma dualityMap_eq_toDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (z : H) :
    NormedSpace.dualityMap ℝ z = InnerProductSpace.toDual ℝ H z := by
  rw [← NormedSpace.dualityMapP_two, InnerProductSpace.dualityMapP_two_eq_toDual]

private lemma dualityMap_sub_apply_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v w : H) :
    (NormedSpace.dualityMap ℝ u - NormedSpace.dualityMap ℝ v) w = ⟪u - v, w⟫_ℝ := by
  rw [← NormedSpace.dualityMapP_two, ← NormedSpace.dualityMapP_two, sub_apply,
    InnerProductSpace.dualityMapP_two_eq_toDualMap,
    InnerProductSpace.dualityMapP_two_eq_toDualMap,
    InnerProductSpace.toDualMap_apply_apply, InnerProductSpace.toDualMap_apply_apply,
    ← inner_sub_left]

/-- In a real inner product space, `IsFirmlyNonexpansiveType Set.univ T` coincides with
`IsFirmlyNonexpansive T`. -/
theorem isFirmlyNonexpansiveType_univ_iff_isFirmlyNonexpansive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H} :
    IsFirmlyNonexpansiveType Set.univ T ↔ IsFirmlyNonexpansive T := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isFirmlyNonexpansiveType_iff, isCocoercive_iff]
  constructor
  · intro h x y
    have hxy := h (Set.mem_univ x) (Set.mem_univ y)
    rw [dualityMap_sub_apply_inner, dualityMap_sub_apply_inner, real_inner_self_eq_norm_sq,
      real_inner_comm (T x - T y) (x - y)] at hxy
    simpa only [one_mul] using hxy
  · intro h x _ y _
    have hxy := h x y
    rw [one_mul] at hxy
    rw [dualityMap_sub_apply_inner, dualityMap_sub_apply_inner, real_inner_self_eq_norm_sq,
      real_inner_comm (T x - T y) (x - y)]
    exact hxy

/-- In a real Hilbert space, the Banach-space resolvent `dualResolvent (toDualOp A) r` of the
Fréchet–Riesz pushforward of a maximally monotone operator `A : H → Set H` coincides with
the Hilbert-space resolvent `MonotoneOperator.resolvent A r` for every `r > 0`. -/
theorem dualResolvent_toDualOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A) {r : ℝ} (hr : 0 < r) (x : H) :
    dualResolvent (toDualOp A) r x = resolvent A r x := by
  have hA_dual : IsDualMonotone (toDualOp A) := (isDualMonotone_toDualOp_iff).mpr hA.isSetMonotone
  obtain ⟨u, hu, heq⟩ := hA.resolvent_spec hr x
  let u' : StrongDual ℝ H := InnerProductSpace.toDual ℝ H u
  have hu' : u' ∈ toDualOp A (resolvent A r x) := mem_toDualOp_iff.mpr hu
  have hsum : NormedSpace.dualityMap ℝ (resolvent A r x) + r • u' =
      NormedSpace.dualityMap ℝ x := by
    rw [dualityMap_eq_toDual, dualityMap_eq_toDual, ← map_smul, ← map_add, heq]
  have hran : NormedSpace.dualityMap ℝ x ∈
      operatorRange (opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r (toDualOp A))) := by
    refine mem_operatorRange_iff.mpr ⟨resolvent A r x, mem_opAdd_iff.mpr ?_⟩
    exact ⟨NormedSpace.dualityMap ℝ (resolvent A r x), rfl, r • u', ⟨u', hu', rfl⟩, hsum⟩
  exact ((hA_dual.eq_dualResolvent_iff hr hran).mpr ⟨u', hu', hsum⟩).symm

/-- Genuine infinite-dimensional positive witness on $\ell^2(\mathbb{N})$ (`¬ FiniteDimensional`)
for `IsDualMonotone.isFirmlyNonexpansiveType_dualResolvent`. -/
theorem exists_infiniteDimensional_isFirmlyNonexpansiveType_dualResolvent :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 → Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))),
        IsDualMonotone A ∧
          (∀ r : ℝ, 0 < r → Set.univ ⊆ NormedSpace.dualityMap ℝ ⁻¹'
            operatorRange (opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A))) ∧
          ∀ r > 0, IsFirmlyNonexpansiveType Set.univ (dualResolvent A r) := by
  let H₂ := lp (fun _ : ℕ ↦ ℝ) 2
  let A : H₂ → Set (StrongDual ℝ H₂) := toDualOp (ofFun (id : H₂ → H₂))
  have hmax : IsMaximalMonotone (ofFun (id : H₂ → H₂)) := isMaximalMonotone_ofFun_id
  have hA : IsDualMonotone A := (isDualMonotone_toDualOp_iff).mpr hmax.isSetMonotone
  have hran : ∀ r : ℝ, 0 < r → Set.univ ⊆ NormedSpace.dualityMap ℝ ⁻¹'
      operatorRange (opAdd (ofFun (NormedSpace.dualityMap ℝ)) (opSmul r A)) := by
    intro r hr x _
    have hsum : NormedSpace.dualityMap ℝ (((1 + r)⁻¹) • x) +
        r • InnerProductSpace.toDual ℝ H₂ (((1 + r)⁻¹) • x) = NormedSpace.dualityMap ℝ x := by
      rw [dualityMap_eq_toDual, dualityMap_eq_toDual, ← map_smul, ← map_add, smul_smul, ← add_smul,
        show (1 + r)⁻¹ + r * (1 + r)⁻¹ = 1 by field_simp [(by linarith : (1 : ℝ) + r ≠ 0)],
        one_smul]
    exact mem_operatorRange_iff.mpr ⟨((1 + r)⁻¹) • x, mem_opAdd_iff.mpr
      ⟨_, rfl, _, ⟨InnerProductSpace.toDual ℝ H₂ (((1 + r)⁻¹) • x),
        mem_toDualOp_iff.mpr rfl, rfl⟩, hsum⟩⟩
  refine ⟨not_finiteDimensional_lp_two_nat, A, hA, hran, fun r hr ↦
    hA.isFirmlyNonexpansiveType_dualResolvent hr (hran r hr)⟩

/-- Sharpness witness for `0 < r` in `IsDualMonotone.existsUnique_mem_opAdd_dualityMap`: at
`r = -1` on `ℝ`, `A = ofFun (dualityMap ℝ)` is dual monotone and `J(0) ∈ (J + (-1) A)(u)` holds
for every `u : ℝ`, violating resolvent uniqueness. -/
theorem exists_isDualMonotone_not_unique_resolvent_neg :
    ∃ A : ℝ → Set (StrongDual ℝ ℝ), IsDualMonotone A ∧
      NormedSpace.dualityMap ℝ (0 : ℝ) ∈
        opAdd (ofFun (NormedSpace.dualityMap (E := ℝ) ℝ)) (opSmul (-1 : ℝ) A) (0 : ℝ) ∧
      NormedSpace.dualityMap ℝ (0 : ℝ) ∈
        opAdd (ofFun (NormedSpace.dualityMap (E := ℝ) ℝ)) (opSmul (-1 : ℝ) A) (1 : ℝ) := by
  let A : ℝ → Set (StrongDual ℝ ℝ) := ofFun (NormedSpace.dualityMap ℝ)
  have hA : IsDualMonotone A := by
    intro x fx hx y fy hy
    rw [mem_ofFun_iff] at hx hy
    subst hx; subst hy
    rw [dualityMap_sub_apply_inner, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  refine ⟨A, hA, ?_, ?_⟩ <;>
    refine mem_opAdd_iff.mpr ⟨_, rfl, _, ⟨_, rfl, rfl⟩, ?_⟩ <;>
    simp only [NormedSpace.dualityMap_zero, neg_smul, one_smul, smul_zero, add_zero, add_neg_cancel]

end HilbertAndWitnesses

end MonotoneOperator
