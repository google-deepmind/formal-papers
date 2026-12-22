/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.DeltaDerivation.Module
public import Mathlib.Algebra.Lie.Graded

/-!
# Graded $\delta$-Derivations of Graded Lie Algebras and Modules

This module develops the grading theory of $\delta$-derivations of a $G$-graded Lie algebra $L$
with values in a $G$-graded $L$-module $V$, where $G$ is an additive commutative group, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Homogeneous components of graded linear maps**: for decompositions `ℒ : G → Submodule R L`
   and `ℳ : G → Submodule R V`, `LieModule.homogeneousComponent ℒ ℳ D α` extracts the
   degree-$\alpha$ homogeneous component sending `x ∈ ℒ β` to
   `(DirectSum.decompose ℳ (D x) (β + α) : V)`.
2. **Homogeneous $\delta$-derivations**: `LieModule.homogeneousDeltaDerivationSubmodule`
   is the $R$-submodule of `LieModule.deltaDerivationSubmodule R L V δ` consisting of
   $\delta$-derivations mapping each `ℒ β` into `ℳ (β + α)` (with `-α` corresponding to the
   weight-`α` convention `ℒ β → ℳ (β - α)`).
3. **Preservation of $\delta$-derivations (finiteness-free)**: for an arbitrary `GradedLieAlgebra ℒ`
   and `GradedLieModule ℒ ℳ` with no finiteness assumptions, every homogeneous component
   `homogeneousComponent ℒ ℳ D α` of a $\delta$-derivation `D` is again a $\delta$-derivation,
   and every nonzero $\delta$-derivation admits a nonzero homogeneous component.
4. **Internal direct sum decomposition**: the submodules
   `homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α` are always independent (`iSupIndep`), and
   when `[Module.Finite R L]` (for instance, finite-dimensional over a field), they form an
   internal direct sum (`DirectSum.IsInternal`) of `LieModule.deltaDerivationSubmodule R L V δ`.

## Main definitions

* `LieModule.homogeneousComponent`: degree-`α` homogeneous component of `D : L →ₗ[R] V`.
* `LieModule.homogeneousDeltaDerivationSubmodule`: `R`-submodule of degree-`α` homogeneous
  `δ`-derivations inside `LieModule.deltaDerivationSubmodule R L V δ`.
* `LieModule.homogeneousComponentSubmodule`: projection of `deltaDerivationSubmodule R L V δ` onto
  its degree-`α` homogeneous component.
* `LieModule.decomposeDeltaDerivationEquiv`: when `[Module.Finite R L]`, linear equivalence
  identifying `deltaDerivationSubmodule R L V δ` with the external direct sum of its homogeneous
  submodules.

## Main results

* `LieModule.homogeneousComponent_apply_of_mem`, `LieModule.homogeneousComponent_neg_apply_of_mem`,
  `LieModule.homogeneousComponent_mem_of_mem`, `LieModule.homogeneousComponent_zero`,
  `LieModule.homogeneousComponent_add`, `LieModule.homogeneousComponent_sub`,
  `LieModule.homogeneousComponent_neg`, `LieModule.homogeneousComponent_smul`,
  `LieModule.homogeneousComponent_sum`, `LieModule.homogeneousComponent_eq_self_of_homogeneous`,
  `LieModule.homogeneousComponent_eq_zero_of_homogeneous_of_ne`,
  `LieModule.homogeneousComponent_homogeneousComponent`,
  `LieModule.homogeneousComponent_homogeneousComponent_of_ne`,
  `LieModule.exists_homogeneousComponent_ne_zero`,
  `LieModule.exists_finset_sum_homogeneousComponent_eq`,
  `LieModule.finite_support_homogeneousComponent`.
* `LieModule.homogeneousDeltaDerivationSubmodule_def`,
  `LieModule.mem_homogeneousDeltaDerivationSubmodule_iff`,
  `LieModule.mem_homogeneousDeltaDerivationSubmodule_neg_iff`,
  `LieModule.IsDeltaDerivation.homogeneousComponent`,
  `LieModule.homogeneousComponentSubmodule_apply`, `LieModule.homogeneousComponentSubmodule_mem`,
  `LieModule.IsDeltaDerivation.exists_homogeneousComponent_ne_zero`,
  `LieModule.iSupIndep_homogeneousDeltaDerivationSubmodule`,
  `LieModule.iSup_homogeneousDeltaDerivationSubmodule_eq_top`,
  `LieModule.isInternal_homogeneousDeltaDerivationSubmodule`,
  `LieModule.isInternal_homogeneousDeltaDerivationSubmodule_neg`,
  `LieModule.decomposeDeltaDerivationEquiv_symm_of`,
  `LieModule.decomposeDeltaDerivationEquiv_apply_coe`.

## References

* V. T. Filippov, *"On $\delta$-derivations of Lie algebras"*, *Siberian Mathematical Journal*
  (1998), doi:10.1007/bf02674132.
* P. Zusmanovich, *"On $\delta$-derivations of Lie algebras and superalgebras"*, *Journal of
  Algebra* (2010), doi:10.1016/j.jalgebra.2010.09.032, arXiv:0907.2034.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer-Verlag, New
  York, 1972, doi:10.1007/978-1-4612-6398-2.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9781139644136.
* Arezoo Zohrabi, Pasha Zusmanovich, *A $\delta$-first Whitehead Lemma*, arXiv:2211.06645 (2022)
  (source licensed under CC BY 4.0).

## Tags

Lie algebra, Lie module, graded Lie algebra, delta-derivation, homogeneous component
-/

public section

open scoped DirectSum

namespace LieModule

/-! ### 1. Homogeneous components of graded linear maps -/

section HomogeneousComponent

variable {G R L V : Type*} [AddCommGroup G] [DecidableEq G]
  [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
  (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
  (ℳ : G → Submodule R V) [DirectSum.Decomposition ℳ]

/-- The degree-`α` homogeneous component of an `R`-linear map `D : L →ₗ[R] V` between `G`-graded
modules `(L, ℒ)` and `(V, ℳ)`, sending each `x ∈ ℒ β` to
`(DirectSum.decompose ℳ (D x) (β + α) : V)`. -/
@[expose]
def homogeneousComponent (D : L →ₗ[R] V) (α : G) : L →ₗ[R] V :=
  (DirectSum.toModule R G V fun β ↦
    (ℳ (β + α)).subtype.comp
      ((DirectSum.component R G (fun γ ↦ ℳ γ) (β + α)).comp
        ((DirectSum.decomposeLinearEquiv ℳ).toLinearMap.comp
          (D.comp (ℒ β).subtype)))).comp
    (DirectSum.decomposeLinearEquiv ℒ).toLinearMap

/-- On a homogeneous element `x ∈ ℒ β`, `LieModule.homogeneousComponent ℒ ℳ D α x` is the
`(β + α)`-component of `D x` in `ℳ`. -/
theorem homogeneousComponent_apply_of_mem (D : L →ₗ[R] V) (α : G)
    {β : G} {x : L} (hx : x ∈ ℒ β) :
    homogeneousComponent ℒ ℳ D α x = (DirectSum.decompose ℳ (D x) (β + α) : V) := by
  change DirectSum.toModule R G V _ (DirectSum.decomposeLinearEquiv ℒ x) = _
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem ℒ hx,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

/-- Evaluation of the degree-`(-α)` homogeneous component on `x ∈ ℒ β` yields the
`(β - α)`-component of `D x`. -/
theorem homogeneousComponent_neg_apply_of_mem (D : L →ₗ[R] V) (α : G)
    {β : G} {x : L} (hx : x ∈ ℒ β) :
    homogeneousComponent ℒ ℳ D (-α) x = (DirectSum.decompose ℳ (D x) (β - α) : V) := by
  rw [homogeneousComponent_apply_of_mem ℒ ℳ D (-α) hx, ← sub_eq_add_neg]

/-- `LieModule.homogeneousComponent ℒ ℳ D α` maps `ℒ β` into `ℳ (β + α)`. -/
theorem homogeneousComponent_mem_of_mem (D : L →ₗ[R] V) (α : G)
    {β : G} {x : L} (hx : x ∈ ℒ β) :
    homogeneousComponent ℒ ℳ D α x ∈ ℳ (β + α) := by
  rw [homogeneousComponent_apply_of_mem ℒ ℳ D α hx]
  exact (DirectSum.decompose ℳ (D x) (β + α)).property

/-- The homogeneous component of the zero map is zero. -/
@[simp]
theorem homogeneousComponent_zero (α : G) :
    homogeneousComponent ℒ ℳ (0 : L →ₗ[R] V) α = 0 := by
  refine DirectSum.decompose_lhom_ext ℒ fun β ↦ LinearMap.ext fun x ↦ ?_
  simp [homogeneousComponent_apply_of_mem ℒ ℳ _ α x.property]

/-- Taking a homogeneous component is additive in `D`. -/
@[simp]
theorem homogeneousComponent_add (D₁ D₂ : L →ₗ[R] V) (α : G) :
    homogeneousComponent ℒ ℳ (D₁ + D₂) α =
      homogeneousComponent ℒ ℳ D₁ α + homogeneousComponent ℒ ℳ D₂ α := by
  refine DirectSum.decompose_lhom_ext ℒ fun β ↦ LinearMap.ext fun x ↦ ?_
  simp [homogeneousComponent_apply_of_mem ℒ ℳ _ α x.property]

/-- Taking a homogeneous component commutes with subtraction. -/
@[simp]
theorem homogeneousComponent_sub (D₁ D₂ : L →ₗ[R] V) (α : G) :
    homogeneousComponent ℒ ℳ (D₁ - D₂) α =
      homogeneousComponent ℒ ℳ D₁ α - homogeneousComponent ℒ ℳ D₂ α := by
  refine DirectSum.decompose_lhom_ext ℒ fun β ↦ LinearMap.ext fun x ↦ ?_
  simp [homogeneousComponent_apply_of_mem ℒ ℳ _ α x.property, DirectSum.sub_apply]

/-- Taking a homogeneous component commutes with negation. -/
@[simp]
theorem homogeneousComponent_neg (D : L →ₗ[R] V) (α : G) :
    homogeneousComponent ℒ ℳ (-D) α = -homogeneousComponent ℒ ℳ D α := by
  rw [← zero_sub D, homogeneousComponent_sub, homogeneousComponent_zero, zero_sub]

/-- Taking a homogeneous component is `R`-linear in `D`. -/
@[simp]
theorem homogeneousComponent_smul (r : R) (D : L →ₗ[R] V) (α : G) :
    homogeneousComponent ℒ ℳ (r • D) α = r • homogeneousComponent ℒ ℳ D α := by
  refine DirectSum.decompose_lhom_ext ℒ fun β ↦ LinearMap.ext fun x ↦ ?_
  simp [homogeneousComponent_apply_of_mem ℒ ℳ _ α x.property, DirectSum.smul_apply]

/-- Taking a homogeneous component commutes with finite sums. -/
theorem homogeneousComponent_sum {ι : Type*} (s : Finset ι) (f : ι → L →ₗ[R] V) (α : G) :
    homogeneousComponent ℒ ℳ (∑ i ∈ s, f i) α =
      ∑ i ∈ s, homogeneousComponent ℒ ℳ (f i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, homogeneousComponent_add, ih]

/-- A homogeneous map of degree `γ` is fixed by taking its degree-`γ` homogeneous component. -/
theorem homogeneousComponent_eq_self_of_homogeneous {D : L →ₗ[R] V} {γ : G}
    (hD : ∀ β : G, ∀ x ∈ ℒ β, D x ∈ ℳ (β + γ)) :
    homogeneousComponent ℒ ℳ D γ = D := by
  refine DirectSum.decompose_lhom_ext ℒ fun β ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, Submodule.coe_subtype,
    homogeneousComponent_apply_of_mem ℒ ℳ D γ x.property]
  exact DirectSum.decompose_of_mem_same ℳ (hD β x.val x.property)

/-- For `α ≠ γ`, the degree-`α` homogeneous component of a degree-`γ` homogeneous map vanishes. -/
theorem homogeneousComponent_eq_zero_of_homogeneous_of_ne {D : L →ₗ[R] V} {α γ : G}
    (hD : ∀ β : G, ∀ x ∈ ℒ β, D x ∈ ℳ (β + γ)) (hne : α ≠ γ) :
    homogeneousComponent ℒ ℳ D α = 0 := by
  refine DirectSum.decompose_lhom_ext ℒ fun β ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply,
    homogeneousComponent_apply_of_mem ℒ ℳ D α x.property]
  exact DirectSum.decompose_of_mem_ne ℳ (hD β x.val x.property)
    fun h ↦ hne (add_left_cancel h).symm

/-- Taking the degree-`α` homogeneous component is idempotent. -/
@[simp]
theorem homogeneousComponent_homogeneousComponent (D : L →ₗ[R] V) (α : G) :
    homogeneousComponent ℒ ℳ (homogeneousComponent ℒ ℳ D α) α =
      homogeneousComponent ℒ ℳ D α :=
  homogeneousComponent_eq_self_of_homogeneous ℒ ℳ
    (fun _ _ hx ↦ homogeneousComponent_mem_of_mem ℒ ℳ D α hx)

/-- Distinct homogeneous component projections are orthogonal. -/
theorem homogeneousComponent_homogeneousComponent_of_ne (D : L →ₗ[R] V) {α γ : G}
    (hne : α ≠ γ) :
    homogeneousComponent ℒ ℳ (homogeneousComponent ℒ ℳ D γ) α = 0 :=
  homogeneousComponent_eq_zero_of_homogeneous_of_ne ℒ ℳ
    (fun _ _ hx ↦ homogeneousComponent_mem_of_mem ℒ ℳ D γ hx) hne

/-- Finiteness-free nonvanishing: every nonzero linear map `D : L →ₗ[R] V` between `G`-graded
modules has at least one nonzero homogeneous component. -/
theorem exists_homogeneousComponent_ne_zero {D : L →ₗ[R] V} (hD : D ≠ 0) :
    ∃ α : G, homogeneousComponent ℒ ℳ D α ≠ 0 := by
  have hex : ∃ β : G, ∃ x ∈ ℒ β, D x ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (DirectSum.decompose_lhom_ext ℒ fun β ↦ LinearMap.ext fun x ↦ h β x.val x.property)
  obtain ⟨β, x, hx, hDx⟩ := hex
  have hdec : DirectSum.decompose ℳ (D x) ≠ 0 := by
    intro h0
    apply hDx
    have h1 := congrArg (DirectSum.decompose ℳ).symm h0
    simpa using h1
  obtain ⟨γ, hγ⟩ : ∃ γ : G, (DirectSum.decompose ℳ (D x) γ : V) ≠ 0 := by
    by_contra h
    push Not at h
    apply hdec
    ext γ
    exact h γ
  refine ⟨γ - β, fun h0 ↦ hγ ?_⟩
  have h1 := DFunLike.congr_fun h0 x
  rw [homogeneousComponent_apply_of_mem ℒ ℳ D (γ - β) hx, add_sub_cancel,
    LinearMap.zero_apply] at h1
  exact h1

/-- When `[Module.Finite R L]`, every linear map `D : L →ₗ[R] V` is a finite sum of its
homogeneous components. -/
theorem exists_finset_sum_homogeneousComponent_eq [Module.Finite R L] (D : L →ₗ[R] V) :
    ∃ F : Finset G, ∑ α ∈ F, homogeneousComponent ℒ ℳ D α = D := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := L)
  let F : Finset G :=
    s.biUnion fun x ↦
      (DirectSum.decompose ℒ x).support.biUnion fun β ↦
        (DirectSum.decompose ℳ (D (DirectSum.decompose ℒ x β : L))).support.image (· - β)
  refine ⟨F, LinearMap.ext fun y ↦ ?_⟩
  have hy : y ∈ Submodule.span R (s : Set L) := hs.symm ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rw [← DirectSum.sum_support_decompose ℒ x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    set xβ : L := (DirectSum.decompose ℒ x β : L)
    have hxβ : xβ ∈ ℒ β := (DirectSum.decompose ℒ x β).property
    rw [LinearMap.sum_apply]
    simp_rw [homogeneousComponent_apply_of_mem ℒ ℳ D _ hxβ]
    have hsub :
        (DirectSum.decompose ℳ (D xβ)).support.image (· - β) ⊆ F := by
      intro α hα
      refine Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr ⟨β, hβ, hα⟩⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun γ₁ _ γ₂ _ h ↦ sub_left_inj.mp h)]
      have hcongr :
          ∑ γ ∈ (DirectSum.decompose ℳ (D xβ)).support,
              (DirectSum.decompose ℳ (D xβ) (β + (γ - β)) : V) =
            ∑ γ ∈ (DirectSum.decompose ℳ (D xβ)).support,
              (DirectSum.decompose ℳ (D xβ) γ : V) :=
        Finset.sum_congr rfl fun γ _ ↦ by rw [add_sub_cancel]
      rw [hcongr]
      exact DirectSum.sum_support_decompose ℳ (D xβ)
    · intro α _ hα
      by_contra hne
      apply hα
      refine Finset.mem_image.mpr ⟨β + α, ?_, add_sub_cancel_left β α⟩
      exact DFinsupp.mem_support_iff.mpr fun h0 ↦ hne (congrArg Subtype.val h0)
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
  | smul r u _ hu => rw [map_smul, map_smul, hu]

/-- When `[Module.Finite R L]`, only finitely many homogeneous components of any linear map
`D : L →ₗ[R] V` are nonzero. -/
theorem finite_support_homogeneousComponent [Module.Finite R L] (D : L →ₗ[R] V) :
    {α : G | homogeneousComponent ℒ ℳ D α ≠ 0}.Finite := by
  obtain ⟨F, hF⟩ := exists_finset_sum_homogeneousComponent_eq ℒ ℳ D
  refine F.finite_toSet.subset fun α hα ↦ ?_
  by_contra hαF
  apply hα
  rw [← hF, homogeneousComponent_sum]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  exact homogeneousComponent_homogeneousComponent_of_ne ℒ ℳ D fun h ↦ hαF (h ▸ hγ)

end HomogeneousComponent

/-! ### 2. Homogeneous $\delta$-derivations and internal direct sum decomposition -/

section GradedDeltaDerivationSubmodule

variable {G R L V : Type*} [AddCommGroup G]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  (ℒ : G → Submodule R L) (ℳ : G → Submodule R V)

variable (R L V) in
/-- The `R`-submodule of `LieModule.deltaDerivationSubmodule R L V δ` consisting of homogeneous
`δ`-derivations of degree `α`, i.e., those mapping `ℒ β` into `ℳ (β + α)` for every `β : G`. -/
@[expose]
def homogeneousDeltaDerivationSubmodule (δ : R) (α : G) :
    Submodule R (deltaDerivationSubmodule R L V δ) where
  carrier := {D | ∀ β : G, ∀ x ∈ ℒ β, D.val x ∈ ℳ (β + α)}
  zero_mem' := fun _ _ _ ↦ by simp
  add_mem' h₁ h₂ β x hx := (ℳ (β + α)).add_mem (h₁ β x hx) (h₂ β x hx)
  smul_mem' r _ h β x hx := (ℳ (β + α)).smul_mem r (h β x hx)

variable (R L V) in
/-- Carrier set definition of `LieModule.homogeneousDeltaDerivationSubmodule`. -/
theorem homogeneousDeltaDerivationSubmodule_def (δ : R) (α : G) :
    (homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α : Set (deltaDerivationSubmodule R L V δ)) =
      {D | ∀ β : G, ∀ x ∈ ℒ β, D.val x ∈ ℳ (β + α)} := rfl

/-- Membership characterization for `LieModule.homogeneousDeltaDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_homogeneousDeltaDerivationSubmodule_iff {δ : R} {α : G}
    {D : deltaDerivationSubmodule R L V δ} :
    D ∈ homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α ↔
      ∀ β : G, ∀ x ∈ ℒ β, D.val x ∈ ℳ (β + α) := Iff.rfl

/-- Weight-`α` convention: membership in `homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ (-α)`
means mapping `ℒ β` into `ℳ (β - α)` for every `β : G`. -/
theorem mem_homogeneousDeltaDerivationSubmodule_neg_iff {δ : R} {α : G}
    {D : deltaDerivationSubmodule R L V δ} :
    D ∈ homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ (-α) ↔
      ∀ β : G, ∀ x ∈ ℒ β, D.val x ∈ ℳ (β - α) := by
  simp only [mem_homogeneousDeltaDerivationSubmodule_iff, ← sub_eq_add_neg]

end GradedDeltaDerivationSubmodule

section GradedDeltaDerivation

variable {G R L V : Type*} [AddCommGroup G] [DecidableEq G]
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  (ℒ : G → Submodule R L) (ℳ : G → Submodule R V)
  [GradedLieAlgebra ℒ] [DirectSum.Decomposition ℳ] [GradedLieModule ℒ ℳ]

omit [LieModule R L V] in
private lemma decompose_bracket_of_mem {β : G} {x : L} (hx : x ∈ ℒ β) (v : V) (μ : G) :
    (DirectSum.decompose ℳ ⁅x, v⁆ (β + μ) : V) =
      ⁅x, (DirectSum.decompose ℳ v μ : V)⁆ := by
  induction v using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | homogeneous w =>
    rename_i ν
    have hmem : ⁅x, (w : V)⁆ ∈ ℳ (β + ν) := by
      simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem (ℒ := ℒ) (ℳ :=
          ℳ) hx w.property
    by_cases hν : ν = μ
    · subst hν
      rw [DirectSum.decompose_of_mem_same ℳ hmem, DirectSum.decompose_of_mem_same ℳ w.property]
    · rw [DirectSum.decompose_of_mem_ne ℳ hmem (fun h ↦ hν (add_left_cancel h)),
        DirectSum.decompose_of_mem_ne ℳ w.property hν, lie_zero]
  | add v₁ v₂ ih₁ ih₂ =>
    simp only [lie_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ih₁, ih₂]

omit [LieModule R L V] in
/-- Every homogeneous component of a module-valued `δ`-derivation is again a `δ`-derivation,
with no finiteness assumptions on `L` or `V`. -/
theorem IsDeltaDerivation.homogeneousComponent {δ : R} {D : L →ₗ[R] V}
    (hD : IsDeltaDerivation δ D) (α : G) :
    IsDeltaDerivation δ (LieModule.homogeneousComponent ℒ ℳ D α) := by
  intro x y
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [add_lie, map_add, lie_add, ← smul_add, ih₁, ih₂]
    congr 1
    abel
  | homogeneous x =>
    rename_i β
    induction y using DirectSum.Decomposition.inductionOn ℒ with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ =>
      simp only [lie_add, map_add, add_lie, ← smul_add, ih₁, ih₂]
      congr 1
      abel
    | homogeneous y =>
      rename_i γ
      have hxy : ⁅(x : L), (y : L)⁆ ∈ ℒ (β + γ) := by
        simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem (ℒ := ℒ) (ℳ :=
            ℒ) x.property y.property
      rw [homogeneousComponent_apply_of_mem ℒ ℳ D α hxy, hD x.val y.val,
        DirectSum.decompose_smul, DirectSum.decompose_sub, DirectSum.smul_apply,
        DirectSum.sub_apply, Submodule.coe_smul_of_tower, Submodule.coe_sub]
      have h1 : (DirectSum.decompose ℳ ⁅(x : L), D y.val⁆ ((β + γ) + α) : V) =
          ⁅(x : L), LieModule.homogeneousComponent ℒ ℳ D α y.val⁆ := by
        rw [add_assoc, decompose_bracket_of_mem ℒ ℳ x.property (D y.val) (γ + α),
          homogeneousComponent_apply_of_mem ℒ ℳ D α y.property]
      have h2 : (DirectSum.decompose ℳ ⁅(y : L), D x.val⁆ ((β + γ) + α) : V) =
          ⁅(y : L), LieModule.homogeneousComponent ℒ ℳ D α x.val⁆ := by
        rw [show (β + γ) + α = γ + (β + α) by abel,
          decompose_bracket_of_mem ℒ ℳ y.property (D x.val) (β + α),
          homogeneousComponent_apply_of_mem ℒ ℳ D α x.property]
      rw [h1, h2]

/-- Projection of `LieModule.deltaDerivationSubmodule R L V δ` onto its degree-`α` homogeneous
component. -/
@[expose]
def homogeneousComponentSubmodule (δ : R) (α : G) :
    deltaDerivationSubmodule R L V δ →ₗ[R] deltaDerivationSubmodule R L V δ where
  toFun D := ⟨homogeneousComponent ℒ ℳ D.val α, D.property.homogeneousComponent ℒ ℳ α⟩
  map_add' D₁ D₂ := Subtype.ext (homogeneousComponent_add ℒ ℳ D₁.val D₂.val α)
  map_smul' r D := Subtype.ext (homogeneousComponent_smul ℒ ℳ r D.val α)

/-- Underlying linear map of `LieModule.homogeneousComponentSubmodule`. -/
@[simp, grind =]
theorem homogeneousComponentSubmodule_apply (δ : R) (α : G)
    (D : deltaDerivationSubmodule R L V δ) :
    (homogeneousComponentSubmodule ℒ ℳ δ α D : L →ₗ[R] V) = homogeneousComponent ℒ ℳ D.val α := rfl

/-- The degree-`α` homogeneous component of any `δ`-derivation lies in
`LieModule.homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α`. -/
theorem homogeneousComponentSubmodule_mem (δ : R) (α : G)
    (D : deltaDerivationSubmodule R L V δ) :
    homogeneousComponentSubmodule ℒ ℳ δ α D ∈
      homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α :=
  fun _ _ hx ↦ homogeneousComponent_mem_of_mem ℒ ℳ D.val α hx

omit [LieModule R L V] in
/-- Finiteness-free nonvanishing for graded `δ`-derivations: if `D ≠ 0` is a `δ`-derivation, then
there exists `α : G` such that `homogeneousComponent ℒ ℳ D α` is a nonzero `δ`-derivation of
degree `α`. -/
theorem IsDeltaDerivation.exists_homogeneousComponent_ne_zero {δ : R} {D : L →ₗ[R] V}
    (hD : IsDeltaDerivation δ D) (hDne : D ≠ 0) :
    ∃ α : G, LieModule.homogeneousComponent ℒ ℳ D α ≠ 0 ∧
      IsDeltaDerivation δ (LieModule.homogeneousComponent ℒ ℳ D α) := by
  obtain ⟨α, hα⟩ := LieModule.exists_homogeneousComponent_ne_zero ℒ ℳ hDne
  exact ⟨α, hα, hD.homogeneousComponent ℒ ℳ α⟩

variable (R L V) in
/-- The submodules `homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α` (`α : G`) are independent,
with no finiteness assumptions on `L` or `V`. -/
theorem iSupIndep_homogeneousDeltaDerivationSubmodule (δ : R) :
    iSupIndep fun α : G ↦ homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α := by
  rw [iSupIndep_def]
  intro α
  rw [Submodule.disjoint_def]
  intro D hDα hDne
  have hker :
      (⨆ (γ : G) (_ : γ ≠ α), homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ γ) ≤
        LinearMap.ker (homogeneousComponentSubmodule ℒ ℳ δ α) := by
    refine iSup₂_le fun γ hγα E hE ↦ ?_
    rw [LinearMap.mem_ker]
    exact Subtype.ext (homogeneousComponent_eq_zero_of_homogeneous_of_ne ℒ ℳ hE (Ne.symm hγα))
  have h0 : homogeneousComponentSubmodule ℒ ℳ δ α D = 0 := LinearMap.mem_ker.mp (hker hDne)
  have hself : homogeneousComponentSubmodule ℒ ℳ δ α D = D :=
    Subtype.ext (homogeneousComponent_eq_self_of_homogeneous ℒ ℳ hDα)
  exact hself.symm.trans h0

variable (R L V) in
/-- When `[Module.Finite R L]`, the homogeneous `δ`-derivation submodules span
`LieModule.deltaDerivationSubmodule R L V δ`. -/
theorem iSup_homogeneousDeltaDerivationSubmodule_eq_top [Module.Finite R L] (δ : R) :
    ⨆ α : G, homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α = ⊤ := by
  rw [eq_top_iff]
  intro D _
  obtain ⟨F, hF⟩ := exists_finset_sum_homogeneousComponent_eq ℒ ℳ D.val
  have hsum : ∑ α ∈ F, homogeneousComponentSubmodule ℒ ℳ δ α D = D := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, homogeneousComponentSubmodule_apply] using hF
  rw [← hsum]
  exact sum_mem fun α _ ↦
    Submodule.mem_iSup_of_mem α (homogeneousComponentSubmodule_mem ℒ ℳ δ α D)

variable (R L V) in
/-- When `[Module.Finite R L]`, the space of `δ`-derivations `deltaDerivationSubmodule R L V δ` is
the internal direct sum of its homogeneous `δ`-derivation submodules. -/
theorem isInternal_homogeneousDeltaDerivationSubmodule [Module.Finite R L] (δ : R) :
    DirectSum.IsInternal fun α : G ↦ homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ)
    (iSup_homogeneousDeltaDerivationSubmodule_eq_top R L V ℒ ℳ δ)

variable (R L V) in
/-- Weight-`α` form of `LieModule.isInternal_homogeneousDeltaDerivationSubmodule`: when
`[Module.Finite R L]`, the submodules of `δ`-derivations mapping `ℒ β` to `ℳ (β - α)` also form an
internal direct sum of `LieModule.deltaDerivationSubmodule R L V δ`. -/
theorem isInternal_homogeneousDeltaDerivationSubmodule_neg [Module.Finite R L] (δ : R) :
    DirectSum.IsInternal fun α : G ↦ homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ (-α) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · exact (iSupIndep_homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ).comp neg_injective
  · have hneg :
        (⨆ α : G, homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ (-α)) =
          ⨆ α : G, homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α :=
      (Equiv.neg G).iSup_comp
        (g := fun α : G ↦ homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α)
    rw [hneg]
    exact iSup_homogeneousDeltaDerivationSubmodule_eq_top R L V ℒ ℳ δ

variable (R L V) in
/-- When `[Module.Finite R L]`, the canonical linear equivalence decomposing a `δ`-derivation into
the direct sum of its homogeneous components. -/
@[expose]
noncomputable def decomposeDeltaDerivationEquiv [Module.Finite R L] (δ : R) :
    deltaDerivationSubmodule R L V δ ≃ₗ[R]
      ⨁ α : G, homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α :=
  (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun α : G ↦ homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α)
    (isInternal_homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ)).symm

/-- Applying the inverse of `LieModule.decomposeDeltaDerivationEquiv` to a single homogeneous
summand returns that summand. -/
@[simp]
theorem decomposeDeltaDerivationEquiv_symm_of [Module.Finite R L] (δ : R) (α : G)
    (D : homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α) :
    (decomposeDeltaDerivationEquiv R L V ℒ ℳ δ).symm
      (DirectSum.of (fun γ : G ↦ homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ γ) α D) = D.val :=
  DirectSum.coeLinearMap_of _ α D

/-- The `α`-th coordinate of `LieModule.decomposeDeltaDerivationEquiv` is the degree-`α`
homogeneous component. -/
@[simp]
theorem decomposeDeltaDerivationEquiv_apply_coe [Module.Finite R L] (δ : R)
    (D : deltaDerivationSubmodule R L V δ) (α : G) :
    ((decomposeDeltaDerivationEquiv R L V ℒ ℳ δ D α :
        homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ α) :
      deltaDerivationSubmodule R L V δ) =
      homogeneousComponentSubmodule ℒ ℳ δ α D := by
  classical
  set f := decomposeDeltaDerivationEquiv R L V ℒ ℳ δ D
  have hsum :
      D = ∑ γ ∈ f.support,
        ((f γ : homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ γ) :
          deltaDerivationSubmodule R L V δ) := by
    have h1 : (decomposeDeltaDerivationEquiv R L V ℒ ℳ δ).symm f = D :=
      (decomposeDeltaDerivationEquiv R L V ℒ ℳ δ).symm_apply_apply D
    rw [← h1]
    conv_lhs => rw [← DirectSum.sum_support_of f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    exact decomposeDeltaDerivationEquiv_symm_of ℒ ℳ δ γ (f γ)
  have hcomp : homogeneousComponentSubmodule ℒ ℳ δ α D =
      ∑ γ ∈ f.support,
        homogeneousComponentSubmodule ℒ ℳ δ α
          ((f γ : homogeneousDeltaDerivationSubmodule R L V ℒ ℳ δ γ) :
            deltaDerivationSubmodule R L V δ) := by
    conv_lhs => rw [hsum]
    exact map_sum _ _ _
  rw [hcomp]
  by_cases hα : α ∈ f.support
  · rw [Finset.sum_eq_single α]
    · exact (Subtype.ext (homogeneousComponent_eq_self_of_homogeneous ℒ ℳ (f α).property)).symm
    · intro γ _ hγα
      exact Subtype.ext
        (homogeneousComponent_eq_zero_of_homogeneous_of_ne ℒ ℳ (f γ).property (Ne.symm hγα))
    · intro hnot
      exact absurd hα hnot
  · have hfα : f α = 0 := DFinsupp.notMem_support_iff.mp hα
    rw [hfα, ZeroMemClass.coe_zero]
    symm
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    have hγα : α ≠ γ := fun h ↦ hα (h ▸ hγ)
    exact Subtype.ext (homogeneousComponent_eq_zero_of_homogeneous_of_ne ℒ ℳ (f γ).property hγα)

end GradedDeltaDerivation

end LieModule
