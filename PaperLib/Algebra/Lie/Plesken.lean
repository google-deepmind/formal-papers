/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import TauCeti.Algebra.Category.LieAlgCat.Basic

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Data.ZMod.Basic

/-!
# Plesken Lie Algebras and Group-Algebra Lie Functors

This module develops the theory of the **Plesken Lie algebra**
`MonoidAlgebra.pleskenLieAlgebra R G` of a group `G` over a commutative ring `R`
(Cohen and Taylor, 2007), together with the functorial maps on group algebras and Plesken Lie
algebras induced by group homomorphisms:

1. **Plesken generators and Lie subalgebra**: inside the group algebra `MonoidAlgebra R G` equipped
   with the associative commutator bracket `⁅x, y⁆ = x * y - y * x`, the elements
   `pleskenGen R G g = single g 1 - single g⁻¹ 1` satisfy the closed commutator identity
   `⁅ĝ, ĥ⁆ = (gh)̂ - (gh⁻¹)̂ - (g⁻¹h)̂ + (g⁻¹h⁻¹)̂`, so their `R`-linear span forms a Lie
   subalgebra `pleskenLieAlgebra R G` of `MonoidAlgebra R G`.
2. **Vanishing and abelianness criteria**: elements of order dividing `2` give zero Plesken
   generators, whence `pleskenLieAlgebra R G = ⊥` whenever every element satisfies `g⁻¹ = g` (in
   particular for any Klein four-group), while commutativity of `G` implies abelianness of
   `pleskenLieAlgebra R G`.
3. **Functoriality**: every group homomorphism `f : G →* H` induces an `R`-Lie algebra
   homomorphism `groupAlgebraLieHom R f : MonoidAlgebra R G →ₗ⁅R⁆ MonoidAlgebra R H` (injective on
   homomorphisms when `R` is nontrivial) and restricts to
   `pleskenLieHom R f : pleskenLieAlgebra R G →ₗ⁅R⁆ pleskenLieAlgebra R H`, yielding functors
   `groupAlgebraLieFunctor R` and `pleskenLieFunctor R` from `GrpCat` to `TauCeti.LieAlgCat R`,
   where `groupAlgebraLieFunctor R` is faithful over any nontrivial ring `R` whereas
   `pleskenLieFunctor R` fails to be faithful (witnessed by the Klein four-group).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `MonoidAlgebra.pleskenGen`: the Plesken generator `single g 1 - single g⁻¹ 1` in
  `MonoidAlgebra R G`.
* `MonoidAlgebra.pleskenLieAlgebra`: the Plesken Lie algebra as a `LieSubalgebra R` of
  `MonoidAlgebra R G`.
* `MonoidAlgebra.groupAlgebraLieHom`, `MonoidAlgebra.pleskenLieHom`:
  functorial Lie algebra homomorphisms induced by a group homomorphism `f : G →* H`.
* `MonoidAlgebra.pleskenProj`: the canonical surjective `R`-linear map
  `MonoidAlgebra R G →ₗ[R] pleskenLieAlgebra R G` sending `single g 1` to `pleskenGen R G g`.
* `MonoidAlgebra.groupAlgebraLieFunctor`, `MonoidAlgebra.pleskenLieFunctor`:
  functors `GrpCat.{v} ⥤ TauCeti.LieAlgCat.{max u v} R`.

## Main results

* `MonoidAlgebra.pleskenGen_eq_zero_iff`,
  `MonoidAlgebra.pleskenGen_eq_pleskenGen_iff`: vanishing and equality criteria for
  Plesken generators.
* `MonoidAlgebra.lie_pleskenGen_pleskenGen`: closed commutator formula for two Plesken
  generators.
* `MonoidAlgebra.pleskenLieAlgebra_eq_bot_of_inv_eq_self`,
  `MonoidAlgebra.pleskenLieAlgebra_eq_bot_of_isKleinFour`: vanishing of the Plesken Lie
  algebra when every element equals its inverse, and for Klein four-groups.
* `MonoidAlgebra.isLieAbelian_pleskenLieAlgebra_of_isMulCommutative`: abelianness of the
  Plesken Lie algebra for commutative groups.
* `MonoidAlgebra.groupAlgebraLieHom_injective`,
  `MonoidAlgebra.pleskenProj_surjective`,
  `MonoidAlgebra.pleskenProj_comp_groupAlgebraLieHom`: injectivity, surjectivity, and
  naturality properties.
* `MonoidAlgebra.faithful_groupAlgebraLieFunctor`,
  `MonoidAlgebra.not_faithful_pleskenLieFunctor`: faithfulness of the group-algebra Lie
  functor over nontrivial rings and non-faithfulness of the Plesken Lie functor.

## References

* A. M. Cohen and D. E. Taylor, *"On a certain Lie algebra defined by a finite group"*,
  *Amer. Math. Monthly* **114** (2007), no. 7, 633–639, doi:10.1080/00029890.2007.11920454.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics, Vol. 9, Springer-Verlag, New York–Berlin, 1972, MR323842.
* P G Romeo, Arjun S N, *On category of Lie algebras*, arXiv:2107.11753 (2021) (source licensed
  under CC BY 4.0).

## Tags

Lie algebra, group algebra, Plesken Lie algebra, functor, Klein four-group
-/

public section

universe u v w

namespace MonoidAlgebra

open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Plesken generators and bracket identities -/

section Generators

variable (R : Type u) (G : Type v) [CommRing R] [Group G]

/-- The Plesken generator `ĝ = g - g⁻¹` associated to `g : G` in `MonoidAlgebra R G`. -/
noncomputable def pleskenGen (g : G) : MonoidAlgebra R G :=
  single g 1 - single g⁻¹ 1

/-- Definitional formula for `MonoidAlgebra.pleskenGen`. -/
theorem pleskenGen_def (g : G) :
    pleskenGen R G g = single g 1 - single g⁻¹ 1 := by rfl

variable {R G}

/-- The Plesken generator at the identity element vanishes: `1̂ = 0`. -/
@[simp, grind =] theorem pleskenGen_one : pleskenGen R G (1 : G) = 0 := by
  simp [pleskenGen_def]

/-- Inverting a group element negates its Plesken generator: `(g⁻¹)̂ = -ĝ`. -/
@[simp, grind =] theorem pleskenGen_inv (g : G) :
    pleskenGen R G g⁻¹ = -pleskenGen R G g := by
  simp [pleskenGen_def, neg_sub]

/-- Any element satisfying `g * g = 1` has vanishing Plesken generator. -/
theorem pleskenGen_eq_zero_of_mul_self_eq_one {g : G} (hg : g * g = 1) :
    pleskenGen R G g = 0 := by
  have hinv : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg
  simp [pleskenGen_def, hinv]

/-- Explicit coefficient formula for `pleskenGen R G g` at `x : G`. -/
@[simp, grind =] theorem coeff_pleskenGen [DecidableEq G] (g x : G) :
    (pleskenGen R G g).coeff x =
      (if g = x then (1 : R) else 0) - (if g⁻¹ = x then (1 : R) else 0) := by
  simp [pleskenGen_def, Finsupp.single_apply, eq_comm]

/-- Over a nontrivial ring `R`, `pleskenGen R G g = 0` if and only if `g⁻¹ = g`. -/
@[simp, grind =] theorem pleskenGen_eq_zero_iff [Nontrivial R] {g : G} :
    pleskenGen R G g = 0 ↔ g⁻¹ = g := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [pleskenGen_def, h]⟩
  have hc := congrArg (fun x : MonoidAlgebra R G ↦ x.coeff g) h
  by_contra hne
  simp [coeff_pleskenGen, hne] at hc

/-- Over a ring `R` in which `(2 : R) ≠ 0`, `pleskenGen R G g = pleskenGen R G h` holds if and
only if either `g = h`, or `g⁻¹ = g` and `h⁻¹ = h`. -/
theorem pleskenGen_eq_pleskenGen_iff (h2 : (2 : R) ≠ 0) {g h : G} :
    pleskenGen R G g = pleskenGen R G h ↔ g = h ∨ (g⁻¹ = g ∧ h⁻¹ = h) := by
  classical
  have : Nontrivial R := ⟨⟨2, 0, h2⟩⟩
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hg : g⁻¹ = g
    · have hz : pleskenGen R G h = 0 := by simpa [pleskenGen_def, hg] using heq.symm
      exact Or.inr ⟨hg, pleskenGen_eq_zero_iff.mp hz⟩
    · left
      have hc := congrArg (fun x : MonoidAlgebra R G ↦ x.coeff g) heq
      by_cases h1 : h = g
      · exact h1.symm
      · by_cases h2' : h⁻¹ = g
        · have hc' : (1 : R) = -1 := by simpa [coeff_pleskenGen, hg, h1, h2'] using hc
          exact absurd (show (2 : R) = 0 from by
            calc
              (2 : R) = 1 + 1 := one_add_one_eq_two.symm
              _ = (-1) + 1 := by rw [← hc']
              _ = 0 := neg_add_cancel 1) h2
        · simp [coeff_pleskenGen, hg, h1, h2'] at hc
  · rintro (rfl | ⟨hg, hh⟩)
    · rfl
    · simp [pleskenGen_def, hg, hh]

/-- **Closed commutator identity** for Plesken generators:
`⁅ĝ, ĥ⁆ = (gh)̂ - (gh⁻¹)̂ - (g⁻¹h)̂ + (g⁻¹h⁻¹)̂`. -/
theorem lie_pleskenGen_pleskenGen (g h : G) :
    ⁅pleskenGen R G g, pleskenGen R G h⁆ =
      pleskenGen R G (g * h) - pleskenGen R G (g * h⁻¹) -
        pleskenGen R G (g⁻¹ * h) + pleskenGen R G (g⁻¹ * h⁻¹) := by
  rw [LieRing.of_associative_ring_bracket]
  simp only [pleskenGen_def, sub_mul, mul_sub, single_mul_single, one_mul, mul_inv_rev, inv_inv]
  abel

end Generators

/-! ### The Plesken Lie subalgebra -/

section Subalgebra

variable (R : Type u) (G : Type v) [CommRing R] [Group G]

private theorem pleskenSpan_lie_mem {x y : MonoidAlgebra R G}
    (hx : x ∈ Submodule.span R (Set.range (pleskenGen R G)))
    (hy : y ∈ Submodule.span R (Set.range (pleskenGen R G))) :
    ⁅x, y⁆ ∈ Submodule.span R (Set.range (pleskenGen R G)) := by
  let S := Submodule.span R (Set.range (pleskenGen R G))
  change x ∈ S at hx
  change y ∈ S at hy
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨g, rfl⟩
    induction hy using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨h, rfl⟩
      rw [lie_pleskenGen_pleskenGen]
      refine S.add_mem (S.sub_mem (S.sub_mem ?_ ?_) ?_) ?_ <;>
        exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [lie_zero]; exact S.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact S.add_mem ih₁ ih₂
    | smul c _ _ ih => rw [lie_smul]; exact S.smul_mem c ih
  | zero => rw [zero_lie]; exact S.zero_mem
  | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact S.add_mem ih₁ ih₂
  | smul c _ _ ih => rw [smul_lie]; exact S.smul_mem c ih

/-- The **Plesken Lie algebra** `L(G)` of a group `G` over a commutative ring `R`, realized as
the `R`-Lie subalgebra of `MonoidAlgebra R G` spanned by `{g - g⁻¹ | g : G}`. -/
noncomputable def pleskenLieAlgebra : LieSubalgebra R (MonoidAlgebra R G) where
  toSubmodule := Submodule.span R (Set.range (pleskenGen R G))
  lie_mem' := pleskenSpan_lie_mem R G

/-- Underlying `R`-submodule of `pleskenLieAlgebra R G`. -/
@[simp, grind =] theorem pleskenLieAlgebra_toSubmodule :
    (pleskenLieAlgebra R G : Submodule R (MonoidAlgebra R G)) =
      Submodule.span R (Set.range (pleskenGen R G)) := by rfl

variable {R G}

/-- Every Plesken generator `pleskenGen R G g` belongs to `pleskenLieAlgebra R G`. -/
@[simp] theorem pleskenGen_mem_pleskenLieAlgebra (g : G) :
    pleskenGen R G g ∈ pleskenLieAlgebra R G := by
  change pleskenGen R G g ∈ (pleskenLieAlgebra R G : Submodule R (MonoidAlgebra R G))
  rw [pleskenLieAlgebra_toSubmodule]
  exact Submodule.subset_span ⟨g, rfl⟩

/-- Membership characterization for `pleskenLieAlgebra R G`. -/
theorem mem_pleskenLieAlgebra_iff {x : MonoidAlgebra R G} :
    x ∈ pleskenLieAlgebra R G ↔ x ∈ Submodule.span R (Set.range (pleskenGen R G)) := by
  change x ∈ (pleskenLieAlgebra R G : Submodule R (MonoidAlgebra R G)) ↔ _
  rw [pleskenLieAlgebra_toSubmodule]

/-- If every element of `G` equals its inverse, the Plesken Lie algebra `pleskenLieAlgebra R G`
is trivial (`⊥`). -/
theorem pleskenLieAlgebra_eq_bot_of_inv_eq_self (hinv : ∀ g : G, g⁻¹ = g) :
    pleskenLieAlgebra R G = ⊥ := by
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.bot_toSubmodule, eq_bot_iff,
    pleskenLieAlgebra_toSubmodule, Submodule.span_le]
  rintro x ⟨g, rfl⟩
  simp [pleskenGen_def, hinv g]

/-- The Plesken Lie algebra of any Klein four-group is trivial (`⊥`). -/
theorem pleskenLieAlgebra_eq_bot_of_isKleinFour [IsKleinFour G] :
    pleskenLieAlgebra R G = ⊥ :=
  pleskenLieAlgebra_eq_bot_of_inv_eq_self (fun g ↦ IsKleinFour.inv_eq_self g)

private theorem monoidAlgebra_mul_comm_of_isMulCommutative [IsMulCommutative G]
    (x y : MonoidAlgebra R G) : x * y = y * x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp [add_mul, mul_add, ih₁, ih₂]
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => simp [add_mul, mul_add, ih₁, ih₂]
    | single h b =>
      simp [single_mul_single, IsMulCommutative.is_comm.comm g h, _root_.mul_comm a b]

/-- If `G` is commutative, then `pleskenLieAlgebra R G` is an abelian Lie algebra. -/
theorem isLieAbelian_pleskenLieAlgebra_of_isMulCommutative [IsMulCommutative G] :
    IsLieAbelian (pleskenLieAlgebra R G) where
  trivial x y := by
    apply Subtype.ext
    change ⁅(x : MonoidAlgebra R G), (y : MonoidAlgebra R G)⁆ = 0
    rw [LieRing.of_associative_ring_bracket,
      monoidAlgebra_mul_comm_of_isMulCommutative (x : MonoidAlgebra R G) y, sub_self]

end Subalgebra

/-! ### Functorial Lie algebra homomorphisms -/

section Homomorphisms

variable (R : Type u) [CommRing R]

/-- A group homomorphism `f : G →* H` induces an `R`-Lie algebra homomorphism
`MonoidAlgebra R G →ₗ⁅R⁆ MonoidAlgebra R H` (equipped with the commutator Lie brackets). -/
noncomputable def groupAlgebraLieHom {G : Type v} {H : Type w} [Group G] [Group H]
    (f : G →* H) : MonoidAlgebra R G →ₗ⁅R⁆ MonoidAlgebra R H :=
  (mapDomainAlgHom R R f).toLieHom

/-- Definitional formula for `groupAlgebraLieHom`. -/
theorem groupAlgebraLieHom_def {G : Type v} {H : Type w} [Group G] [Group H] (f : G →* H) :
    groupAlgebraLieHom R f = (mapDomainAlgHom R R f).toLieHom := by rfl

/-- Pointwise evaluation of `groupAlgebraLieHom R f` agrees with `MonoidAlgebra.mapDomain f`. -/
@[simp, grind =] theorem groupAlgebraLieHom_apply {G : Type v} {H : Type w} [Group G] [Group H]
    (f : G →* H) (x : MonoidAlgebra R G) :
    groupAlgebraLieHom R f x = mapDomain f x := by rfl

/-- Evaluation of `groupAlgebraLieHom R f` on a single term `single g a`. -/
theorem groupAlgebraLieHom_single {G : Type v} {H : Type w} [Group G] [Group H]
    (f : G →* H) (g : G) (a : R) :
    groupAlgebraLieHom R f (single g a) = single (f g) a := by
  simp [groupAlgebraLieHom_apply]

/-- Functoriality on identity: `groupAlgebraLieHom R (.id G) = LieHom.id`. -/
@[simp, grind =] theorem groupAlgebraLieHom_id (G : Type v) [Group G] :
    groupAlgebraLieHom R (MonoidHom.id G) = LieHom.id := by
  rw [groupAlgebraLieHom_def, mapDomainAlgHom_id, AlgHom.toLieHom_id]

/-- Functoriality on composition: `groupAlgebraLieHom R (g.comp f)` equals the composite. -/
@[simp, grind =] theorem groupAlgebraLieHom_comp {G : Type v} {H : Type w} {K : Type*}
    [Group G] [Group H] [Group K] (g : H →* K) (f : G →* H) :
    groupAlgebraLieHom R (g.comp f) =
      (groupAlgebraLieHom R g).comp (groupAlgebraLieHom R f) := by
  rw [groupAlgebraLieHom_def, mapDomainAlgHom_comp, AlgHom.toLieHom_comp]
  rfl

/-- Over a nontrivial commutative ring `R`, the map `f ↦ groupAlgebraLieHom R f` is injective on
group homomorphisms `G →* H`. -/
theorem groupAlgebraLieHom_injective [Nontrivial R] {G : Type v} {H : Type w}
    [Group G] [Group H] :
    Function.Injective (groupAlgebraLieHom R (G := G) (H := H)) := by
  classical
  intro f₁ f₂ h
  ext g
  have hx := congrArg (fun φ : MonoidAlgebra R G →ₗ⁅R⁆ MonoidAlgebra R H ↦
    (φ (single g (1 : R))).coeff (f₁ g)) h
  by_contra hne
  simp [groupAlgebraLieHom_apply, Ne.symm hne] at hx

/-- Action of `groupAlgebraLieHom R f` on a Plesken generator `pleskenGen R G g`. -/
theorem groupAlgebraLieHom_pleskenGen {G : Type v} {H : Type w}
    [Group G] [Group H] (f : G →* H) (g : G) :
    groupAlgebraLieHom R f (pleskenGen R G g) = pleskenGen R H (f g) := by
  rw [pleskenGen_def, map_sub, groupAlgebraLieHom_single, groupAlgebraLieHom_single, map_inv,
    pleskenGen_def]

/-- Every `groupAlgebraLieHom R f` maps `pleskenLieAlgebra R G` into `pleskenLieAlgebra R H`. -/
theorem map_pleskenLieAlgebra_le {G : Type v} {H : Type w} [Group G] [Group H] (f : G →* H) :
    (pleskenLieAlgebra R G).map (groupAlgebraLieHom R f) ≤ pleskenLieAlgebra R H := by
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule]
  change (Submodule.map (groupAlgebraLieHom R f).toLinearMap
      (pleskenLieAlgebra R G : Submodule R (MonoidAlgebra R G))) ≤
    (pleskenLieAlgebra R H : Submodule R (MonoidAlgebra R H))
  rw [Submodule.map_le_iff_le_comap, pleskenLieAlgebra_toSubmodule, Submodule.span_le]
  rintro x ⟨g, rfl⟩
  change groupAlgebraLieHom R f (pleskenGen R G g) ∈ pleskenLieAlgebra R H
  rw [groupAlgebraLieHom_pleskenGen]
  exact pleskenGen_mem_pleskenLieAlgebra (f g)

/-- A group homomorphism `f : G →* H` induces a Lie algebra homomorphism
`pleskenLieAlgebra R G →ₗ⁅R⁆ pleskenLieAlgebra R H` sending `ĝ` to `f(g)̂`. -/
noncomputable def pleskenLieHom {G : Type v} {H : Type w} [Group G] [Group H]
    (f : G →* H) : pleskenLieAlgebra R G →ₗ⁅R⁆ pleskenLieAlgebra R H where
  toFun x := ⟨groupAlgebraLieHom R f x, by
    have hx : x.val ∈ pleskenLieAlgebra R G := x.property
    have hm : groupAlgebraLieHom R f x.val ∈
        (pleskenLieAlgebra R G).map (groupAlgebraLieHom R f) :=
      ⟨x.val, hx, rfl⟩
    exact map_pleskenLieAlgebra_le R f hm⟩
  map_add' x y := Subtype.ext (map_add (groupAlgebraLieHom R f) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (groupAlgebraLieHom R f) r x.val)
  map_lie' {x y} := Subtype.ext (LieHom.map_lie (groupAlgebraLieHom R f) x.val y.val)

/-- Definitional formula for `pleskenLieHom`. -/
theorem pleskenLieHom_def {G : Type v} {H : Type w} [Group G] [Group H]
    (f : G →* H) (x : pleskenLieAlgebra R G) :
    (pleskenLieHom R f x : MonoidAlgebra R H) = groupAlgebraLieHom R f x := by rfl

/-- Coercion to `MonoidAlgebra R H` of `pleskenLieHom R f x`. -/
@[simp, grind =] theorem coe_pleskenLieHom_apply {G : Type v} {H : Type w} [Group G] [Group H]
    (f : G →* H) (x : pleskenLieAlgebra R G) :
    (pleskenLieHom R f x : MonoidAlgebra R H) = mapDomain f x := by rfl

/-- Action of `pleskenLieHom R f` on a Plesken generator. -/
@[simp, grind =] theorem pleskenLieHom_pleskenGen {G : Type v} {H : Type w} [Group G] [Group H]
    (f : G →* H) (g : G) :
    pleskenLieHom R f ⟨pleskenGen R G g, pleskenGen_mem_pleskenLieAlgebra g⟩ =
      ⟨pleskenGen R H (f g), pleskenGen_mem_pleskenLieAlgebra (f g)⟩ := by
  apply Subtype.ext
  rw [pleskenLieHom_def, groupAlgebraLieHom_pleskenGen]

/-- Functoriality of `pleskenLieHom` on the identity group homomorphism. -/
@[simp, grind =] theorem pleskenLieHom_id (G : Type v) [Group G] :
    pleskenLieHom R (MonoidHom.id G) = LieHom.id := by
  apply LieHom.ext
  intro x
  apply Subtype.ext
  rw [pleskenLieHom_def, groupAlgebraLieHom_id, LieHom.id_apply, LieHom.id_apply]

/-- Functoriality of `pleskenLieHom` on composition of group homomorphisms. -/
@[simp, grind =] theorem pleskenLieHom_comp {G : Type v} {H : Type w} {K : Type*}
    [Group G] [Group H] [Group K] (g : H →* K) (f : G →* H) :
    pleskenLieHom R (g.comp f) = (pleskenLieHom R g).comp (pleskenLieHom R f) := by
  apply LieHom.ext
  intro x
  apply Subtype.ext
  rw [pleskenLieHom_def, groupAlgebraLieHom_comp, LieHom.comp_apply, LieHom.comp_apply,
    pleskenLieHom_def, pleskenLieHom_def]

/-- Canonical `R`-linear projection `MonoidAlgebra R G →ₗ[R] pleskenLieAlgebra R G` sending the
basis vector `single g 1` to the Plesken generator `pleskenGen R G g`. -/
noncomputable def pleskenProj (G : Type v) [Group G] :
    MonoidAlgebra R G →ₗ[R] pleskenLieAlgebra R G :=
  (MonoidAlgebra.basis G R).constr R fun g ↦
    ⟨pleskenGen R G g, pleskenGen_mem_pleskenLieAlgebra g⟩

/-- Evaluation of `pleskenProj R G` on `single g a`. -/
@[simp, grind =] theorem pleskenProj_single (G : Type v) [Group G] (g : G) (a : R) :
    pleskenProj R G (single g a) =
      a • ⟨pleskenGen R G g, pleskenGen_mem_pleskenLieAlgebra g⟩ := by
  have h1 : single g a = a • (MonoidAlgebra.basis G R) g := by
    simp [MonoidAlgebra.basis_apply, smul_single]
  rw [h1, map_smul, pleskenProj, Module.Basis.constr_basis]

/-- Underlying group-algebra formula for `pleskenProj R G x`. -/
theorem pleskenProj_apply (G : Type v) [Group G] (x : MonoidAlgebra R G) :
    (pleskenProj R G x : MonoidAlgebra R G) =
      x.coeff.sum fun g a ↦ a • pleskenGen R G g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y ihx ihy =>
    rw [map_add, Submodule.coe_add, ihx, ihy, coeff_add, Finsupp.sum_add_index']
    · intro _; exact zero_smul R _
    · intro _ _ _; exact add_smul _ _ _
  | single g a =>
    rw [pleskenProj_single, SetLike.val_smul]
    simp

/-- `pleskenProj R G` is surjective onto `pleskenLieAlgebra R G`. -/
theorem pleskenProj_surjective (G : Type v) [Group G] :
    Function.Surjective (pleskenProj R G) := by
  intro y
  have hy : (y : MonoidAlgebra R G) ∈ Submodule.span R (Set.range (pleskenGen R G)) := by
    rw [← mem_pleskenLieAlgebra_iff]
    exact y.property
  suffices h : ∀ z ∈ Submodule.span R (Set.range (pleskenGen R G)),
      ∃ w : MonoidAlgebra R G, (pleskenProj R G w : MonoidAlgebra R G) = z by
    obtain ⟨w, hw⟩ := h y.val hy
    exact ⟨w, Subtype.ext hw⟩
  intro z hz
  induction hz using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨g, rfl⟩
    exact ⟨single g 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁
    obtain ⟨w₂, hw₂⟩ := ih₂
    exact ⟨w₁ + w₂, by simp [hw₁, hw₂]⟩
  | smul c _ _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨c • w, by simp [hw]⟩

/-- Naturality of `pleskenProj` with respect to group homomorphisms. -/
theorem pleskenProj_comp_groupAlgebraLieHom {G : Type v} {H : Type w} [Group G] [Group H]
    (f : G →* H) :
    (pleskenProj R H).comp (groupAlgebraLieHom R f).toLinearMap =
      (pleskenLieHom R f).toLinearMap.comp (pleskenProj R G) := by
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  simp only [LinearMap.comp_apply, lsingle_apply, LieHom.coe_toLinearMap,
    groupAlgebraLieHom_single, pleskenProj_single, map_smul, SetLike.val_smul,
    pleskenLieHom_pleskenGen]

end Homomorphisms

/-! ### Functors `GrpCat ⥤ TauCeti.LieAlgCat R` -/

section Functors

variable (R : Type u) [CommRing R]

/-- The functor `GrpCat.{v} ⥤ TauCeti.LieAlgCat.{max u v} R` sending a group `G` to its group
algebra `MonoidAlgebra R G` with the commutator Lie bracket. -/
@[expose] noncomputable def groupAlgebraLieFunctor :
    GrpCat.{v} ⥤ TauCeti.LieAlgCat.{max u v} R where
  obj G := TauCeti.LieAlgCat.of R (MonoidAlgebra R G)
  map {G H} f := TauCeti.LieAlgCat.ofHom (groupAlgebraLieHom R f.hom)
  map_id G := by
    apply TauCeti.LieAlgCat.hom_ext
    rw [TauCeti.LieAlgCat.hom_ofHom, TauCeti.LieAlgCat.hom_id, GrpCat.hom_id,
      groupAlgebraLieHom_id]
    rfl
  map_comp f g := by
    apply TauCeti.LieAlgCat.hom_ext
    rw [TauCeti.LieAlgCat.hom_ofHom, TauCeti.LieAlgCat.hom_comp, TauCeti.LieAlgCat.hom_ofHom,
      TauCeti.LieAlgCat.hom_ofHom, GrpCat.hom_comp, groupAlgebraLieHom_comp]

/-- Object formula for `groupAlgebraLieFunctor R`. -/
theorem groupAlgebraLieFunctor_obj (G : GrpCat.{v}) :
    (groupAlgebraLieFunctor R).obj G = TauCeti.LieAlgCat.of R (MonoidAlgebra R G) := rfl

/-- Morphism formula for `groupAlgebraLieFunctor R`. -/
@[simp, grind =] theorem groupAlgebraLieFunctor_map {G H : GrpCat.{v}} (f : G ⟶ H) :
    (groupAlgebraLieFunctor R).map f =
      TauCeti.LieAlgCat.ofHom (groupAlgebraLieHom R f.hom) := rfl

/-- Over any nontrivial commutative ring `R`, `groupAlgebraLieFunctor R` is faithful. -/
theorem faithful_groupAlgebraLieFunctor [Nontrivial R] :
    (groupAlgebraLieFunctor.{u, v} R).Faithful where
  map_injective {G H f₁ f₂} h := by
    apply GrpCat.hom_ext
    apply groupAlgebraLieHom_injective R
    change TauCeti.LieAlgCat.Hom.hom ((groupAlgebraLieFunctor R).map f₁) =
      TauCeti.LieAlgCat.Hom.hom ((groupAlgebraLieFunctor R).map f₂)
    exact congrArg TauCeti.LieAlgCat.Hom.hom h

/-- The functor `GrpCat.{v} ⥤ TauCeti.LieAlgCat.{max u v} R` sending a group `G` to its Plesken
Lie algebra `pleskenLieAlgebra R G`. -/
@[expose] noncomputable def pleskenLieFunctor :
    GrpCat.{v} ⥤ TauCeti.LieAlgCat.{max u v} R where
  obj G := TauCeti.LieAlgCat.of R (pleskenLieAlgebra R G)
  map {G H} f := TauCeti.LieAlgCat.ofHom (pleskenLieHom R f.hom)
  map_id G := by
    apply TauCeti.LieAlgCat.hom_ext
    rw [TauCeti.LieAlgCat.hom_ofHom, TauCeti.LieAlgCat.hom_id, GrpCat.hom_id, pleskenLieHom_id]
    rfl
  map_comp f g := by
    apply TauCeti.LieAlgCat.hom_ext
    rw [TauCeti.LieAlgCat.hom_ofHom, TauCeti.LieAlgCat.hom_comp, TauCeti.LieAlgCat.hom_ofHom,
      TauCeti.LieAlgCat.hom_ofHom, GrpCat.hom_comp, pleskenLieHom_comp]

/-- Object formula for `pleskenLieFunctor R`. -/
theorem pleskenLieFunctor_obj (G : GrpCat.{v}) :
    (pleskenLieFunctor R).obj G = TauCeti.LieAlgCat.of R (pleskenLieAlgebra R G) := rfl

/-- Morphism formula for `pleskenLieFunctor R`. -/
@[simp, grind =] theorem pleskenLieFunctor_map {G H : GrpCat.{v}} (f : G ⟶ H) :
    (pleskenLieFunctor R).map f = TauCeti.LieAlgCat.ofHom (pleskenLieHom R f.hom) := rfl

/-- The Plesken Lie functor `pleskenLieFunctor.{u, v} R` is not faithful over any commutative ring
`R`, as witnessed by the identity and trivial endomorphisms of the Klein four-group. -/
theorem not_faithful_pleskenLieFunctor :
    ¬ (pleskenLieFunctor.{u, v} R).Faithful := by
  intro hf
  let K4 := GrpCat.of (ULift.{v} (Multiplicative (ZMod 2 × ZMod 2)))
  have hinv : ∀ g : K4, g⁻¹ = g := by
    intro ⟨g⟩
    exact congrArg ULift.up (IsKleinFour.inv_eq_self g)
  have hbot : pleskenLieAlgebra R K4 = ⊥ := pleskenLieAlgebra_eq_bot_of_inv_eq_self hinv
  have hsub : Subsingleton (pleskenLieAlgebra R K4) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : (x : MonoidAlgebra R K4) ∈ (⊥ : LieSubalgebra R (MonoidAlgebra R K4)) :=
      hbot ▸ x.property
    have hy : (y : MonoidAlgebra R K4) ∈ (⊥ : LieSubalgebra R (MonoidAlgebra R K4)) :=
      hbot ▸ y.property
    rw [LieSubalgebra.mem_bot] at hx hy
    exact hx.trans hy.symm
  have hmap : (pleskenLieFunctor.{u, v} R).map (𝟙 K4) =
      (pleskenLieFunctor.{u, v} R).map (1 : K4 ⟶ K4) := by
    apply TauCeti.LieAlgCat.hom_ext
    apply LieHom.ext
    intro x
    exact hsub.elim _ _
  have heq : (𝟙 K4 : K4 ⟶ K4) = (1 : K4 ⟶ K4) := hf.map_injective hmap
  let a : K4 := ULift.up (Multiplicative.ofAdd (1, 0))
  have ha : (𝟙 K4 : K4 ⟶ K4) a = (1 : K4 ⟶ K4) a := congrArg (fun φ : K4 ⟶ K4 ↦ φ a) heq
  rw [GrpCat.id_apply, GrpCat.one_apply] at ha
  have ha0 : (1 : ZMod 2) = 0 := congrArg (fun x : K4 ↦ (Multiplicative.toAdd x.down).1) ha
  exact one_ne_zero ha0

end Functors

end MonoidAlgebra
