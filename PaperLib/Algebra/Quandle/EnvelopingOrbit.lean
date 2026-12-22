module

public import PaperLib.Algebra.Quandle.EnvelopingGroup
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Tactic.Group

/-!
# Orbit Abelianization and Central Generator Powers in Enveloping Groups of Racks

This module generalizes the abelianization isomorphism for universal enveloping groups from
connected racks to arbitrary racks `R`, and establishes centrality and orbit invariance of
inner-automorphism-order powers of generators in enveloping groups of finite racks.

## Main declarations

- `ShelfEquiv.instFinite`: finiteness of the shelf automorphism group `S ≃◃ S` when `Finite S`.
- `Rack.abelianization_of_toEnvelGroup_eq_of_mem_orbit`,
  `Rack.abelianization_of_toEnvelGroup_out`: equality in `Abelianization (EnvelGroup R)` for
  generators lying in the same `Rack.innerAutSubgroup R`-orbit.
- `Rack.abelianizationEnvelGroupEquiv`, `Rack.abelianizationEnvelGroupEquiv_of`,
  `Rack.abelianizationEnvelGroupEquiv_symm_ofAdd`,
  `Rack.abelianizationEnvelGroupEquiv_symm_single`: canonical group isomorphism
  `Abelianization (EnvelGroup R) ≃* Multiplicative (Orbit →₀ ℤ)` indexed by the
  `Rack.innerAutSubgroup R`-orbits of `R`.
- `Rack.abelianizationEnvelGroupEquivCongr`, `Rack.abelianizationEnvelGroupEquivPi`:
  orbit-reindexing isomorphism into `Multiplicative (ι →₀ ℤ)` and finite-product specialization
  into `Multiplicative (ι → ℤ)` when `[Fintype ι]`.
- `Rack.orderOf_innerAut_pos`, `Rack.toEnvelGroup_pow_orderOf_ne_one`,
  `Rack.conj_toEnvelGroup_pow`, `Rack.conj_toEnvelGroup_zpow`,
  `Rack.toEnvelGroup_pow_mem_center_of_innerAut_pow_eq_one`,
  `Rack.toEnvelGroup_pow_orderOf_mem_center`: positivity of `orderOf (innerAut x)` and
  nontriviality of `toEnvelGroup R x ^ orderOf (innerAut x)` on finite racks, power conjugation
  identities, and the Lebed--Vendramin centrality theorem
  `toEnvelGroup R x ^ orderOf (innerAut x) ∈ Subgroup.center (EnvelGroup R)`.
- `Rack.orderOf_innerAut_eq_of_mem_orbit`, `Rack.toEnvelGroup_pow_eq_of_mem_orbit`,
  `Rack.IsConnected.orderOf_innerAut_eq`, `Rack.IsConnected.toEnvelGroup_pow_orderOf_eq`:
  orbit invariance of `orderOf (innerAut x)` and of the central element
  `toEnvelGroup R x ^ orderOf (innerAut x)`.
- `Quandle.orderOf_innerAut_dihedral_four`, `Quandle.dihedral_four_toEnvelGroup_sq_mem_center`,
  `Quandle.dihedral_four_orderOf_innerAut`, `Quandle.dihedralFourOrbitEquivZModTwo`,
  `Quandle.abelianizationEnvelGroupDihedralFourEquiv`,
  `Quandle.nontrivial_abelianization_envelGroup_dihedral_four`: concrete `Dihedral 4`
  computations and two-orbit abelianization witnesses.

## References

* Adrien Clément, *Structure groups and second homology groups of linear Alexander quandles*,
  arXiv:2510.00830 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Quandles

/-! ### Finiteness of Shelf Automorphisms -/

namespace ShelfEquiv

/-- The shelf automorphism group `S ≃◃ S` of any finite shelf `S` is finite. -/
instance instFinite {S : Type*} [Shelf S] [Finite S] : Finite (S ≃◃ S) :=
  Finite.of_injective (toPermHom S) (toPermHom_injective S)

end ShelfEquiv

/-! ### Orbit Abelianization of the Enveloping Group -/

namespace Rack

section AbelianizationOrbit

variable {R : Type*} [Rack R]

private theorem abelianization_of_eq_of_isConj {G : Type*} [Group G] {a b : G}
    (h : IsConj a b) : Group.Abelianization.of a = Group.Abelianization.of b := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  simp only [map_mul, map_inv]
  rw [mul_right_comm, mul_inv_cancel, one_mul]

/-- Generators in the same `Rack.innerAutSubgroup R`-orbit have the same image in
`Abelianization (EnvelGroup R)`. -/
theorem abelianization_of_toEnvelGroup_eq_of_mem_orbit {x y : R}
    (h : ∃ g : innerAutSubgroup R, g • x = y) :
    Group.Abelianization.of (toEnvelGroup R x) = Group.Abelianization.of (toEnvelGroup R y) :=
  abelianization_of_eq_of_isConj (isConj_toEnvelGroup_of_mem_orbit h)

/-- Any element `x : R` and the chosen representative `(Quotient.mk _ x).out` of its
`Rack.innerAutSubgroup R`-orbit map to the same element of `Abelianization (EnvelGroup R)`. -/
theorem abelianization_of_toEnvelGroup_out (x : R) :
    Group.Abelianization.of
      (toEnvelGroup R (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x).out) =
      Group.Abelianization.of (toEnvelGroup R x) := by
  have hrel :
      MulAction.orbitRel (innerAutSubgroup R) R
        (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x).out x :=
    Quotient.mk_out x
  exact (abelianization_of_toEnvelGroup_eq_of_mem_orbit (MulAction.orbitRel_apply.mp hrel)).symm

variable (R) in
private noncomputable def orbitBasisShelfHom :
    R →◃
      Quandle.Conj (Multiplicative (MulAction.orbitRel.Quotient (innerAutSubgroup R) R →₀ ℤ))
    where
  toFun x :=
    Multiplicative.ofAdd
      (Finsupp.single (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x) (1 : ℤ))
  map_act' {x y} := by
    classical
    have horb :
        Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) (x ◃ y) =
          Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) y :=
      Quotient.sound ⟨⟨innerAut x, innerAut_mem_innerAutSubgroup x⟩, rfl⟩
    change Multiplicative.ofAdd
        (Finsupp.single (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) (x ◃ y))
          (1 : ℤ)) =
      Multiplicative.ofAdd
        (Finsupp.single (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x) (1 : ℤ)) *
      Multiplicative.ofAdd
        (Finsupp.single (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) y) (1 : ℤ)) *
      (Multiplicative.ofAdd
        (Finsupp.single (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x)
          (1 : ℤ)))⁻¹
    rw [horb, mul_right_comm, mul_inv_cancel, one_mul]

variable (R) in
private noncomputable def abelianizationEnvelGroupFwd :
    Group.Abelianization (EnvelGroup R) →*
      Multiplicative (MulAction.orbitRel.Quotient (innerAutSubgroup R) R →₀ ℤ) :=
  Group.Abelianization.lift (toEnvelGroup.map (orbitBasisShelfHom R))

variable (R) in
private noncomputable def abelianizationEnvelGroupInv :
    Multiplicative (MulAction.orbitRel.Quotient (innerAutSubgroup R) R →₀ ℤ) →*
      Group.Abelianization (EnvelGroup R) where
  toFun m := m.toAdd.prod fun 𝒪 k ↦ Group.Abelianization.of (toEnvelGroup R 𝒪.out) ^ k
  map_one' := by
    change ((0 : MulAction.orbitRel.Quotient (innerAutSubgroup R) R →₀ ℤ).prod
      fun 𝒪 k ↦ Group.Abelianization.of (toEnvelGroup R 𝒪.out) ^ k) = 1
    exact Finsupp.prod_zero_index
  map_mul' m₁ m₂ := by
    change ((m₁.toAdd + m₂.toAdd).prod
      fun 𝒪 k ↦ Group.Abelianization.of (toEnvelGroup R 𝒪.out) ^ k) = _
    exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _)

variable (R) in
/-- Canonical group isomorphism between `Abelianization (EnvelGroup R)` and the free abelian
group on the `Rack.innerAutSubgroup R`-orbits of `R`, sending
`Abelianization.of (toEnvelGroup R x)` to the basis element of the orbit of `x`. -/
noncomputable def abelianizationEnvelGroupEquiv :
    Group.Abelianization (EnvelGroup R) ≃*
      Multiplicative (MulAction.orbitRel.Quotient (innerAutSubgroup R) R →₀ ℤ) :=
  { abelianizationEnvelGroupFwd R with
    invFun := abelianizationEnvelGroupInv R
    left_inv := fun z ↦ by
      have h : (abelianizationEnvelGroupInv R).comp (abelianizationEnvelGroupFwd R) =
          MonoidHom.id (Group.Abelianization (EnvelGroup R)) := by
        apply Group.Abelianization.hom_ext
        ext x
        have hfwd : abelianizationEnvelGroupFwd R (Group.Abelianization.of (toEnvelGroup R x)) =
            Multiplicative.ofAdd
              (Finsupp.single (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x)
                (1 : ℤ)) := by
          simp only [abelianizationEnvelGroupFwd, Group.Abelianization.lift_apply_of,
            toEnvelGroup.map_toEnvelGroup]
          rfl
        change abelianizationEnvelGroupInv R
            (abelianizationEnvelGroupFwd R (Group.Abelianization.of (toEnvelGroup R x))) =
          Group.Abelianization.of (toEnvelGroup R x)
        rw [hfwd]
        change (Finsupp.single (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x)
            (1 : ℤ)).prod (fun 𝒪 k ↦ Group.Abelianization.of (toEnvelGroup R 𝒪.out) ^ k) = _
        rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]
        exact abelianization_of_toEnvelGroup_out x
      exact DFunLike.congr_fun h z
    right_inv := fun m ↦ by
      induction m using Multiplicative.rec with
      | ofAdd v =>
        change abelianizationEnvelGroupFwd R
            (v.prod fun 𝒪 k ↦ Group.Abelianization.of (toEnvelGroup R 𝒪.out) ^ k) =
          Multiplicative.ofAdd v
        induction v using Finsupp.induction_linear with
        | zero =>
          rw [Finsupp.prod_zero_index, map_one, ofAdd_zero]
        | add f g ihf ihg =>
          rw [Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ _ _ ↦ zpow_add _ _ _),
            map_mul, ihf, ihg, ofAdd_add]
        | single 𝒪 k =>
          rw [Finsupp.prod_single_index (zpow_zero _), map_zpow]
          have hfwd :
              abelianizationEnvelGroupFwd R (Group.Abelianization.of (toEnvelGroup R 𝒪.out)) =
                Multiplicative.ofAdd (Finsupp.single 𝒪 (1 : ℤ)) := by
            simp only [abelianizationEnvelGroupFwd, Group.Abelianization.lift_apply_of,
              toEnvelGroup.map_toEnvelGroup]
            change Multiplicative.ofAdd
                (Finsupp.single
                  (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) 𝒪.out) (1 : ℤ)) =
              Multiplicative.ofAdd (Finsupp.single 𝒪 (1 : ℤ))
            rw [Quotient.out_eq]
          rw [hfwd]
          apply Multiplicative.toAdd.injective
          rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd]
          classical
          ext 𝒪'
          change FunLike.evalAddMonoidHom _ 𝒪' (k • Finsupp.single 𝒪 (1 : ℤ)) =
            Finsupp.single 𝒪 k 𝒪'
          rw [map_zsmul, FunLike.evalAddMonoidHom_apply]
          by_cases h𝒪 : 𝒪 = 𝒪' <;> simp [h𝒪] }

/-- Evaluation of `Rack.abelianizationEnvelGroupEquiv R` on the abelianized generator
`Abelianization.of (toEnvelGroup R x)`. -/
@[simp, grind =]
theorem abelianizationEnvelGroupEquiv_of (x : R) :
    abelianizationEnvelGroupEquiv R (Group.Abelianization.of (toEnvelGroup R x)) =
      Multiplicative.ofAdd
        (Finsupp.single (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x) (1 : ℤ)) := by
  change abelianizationEnvelGroupFwd R (Group.Abelianization.of (toEnvelGroup R x)) = _
  simp only [abelianizationEnvelGroupFwd, Group.Abelianization.lift_apply_of,
    toEnvelGroup.map_toEnvelGroup]
  rfl

/-- Explicit inverse formula for `Rack.abelianizationEnvelGroupEquiv R` on
`Multiplicative.ofAdd v`. -/
theorem abelianizationEnvelGroupEquiv_symm_ofAdd
    (v : MulAction.orbitRel.Quotient (innerAutSubgroup R) R →₀ ℤ) :
    (abelianizationEnvelGroupEquiv R).symm (Multiplicative.ofAdd v) =
      v.prod fun 𝒪 k ↦ Group.Abelianization.of (toEnvelGroup R 𝒪.out) ^ k := by
  rfl

/-- Evaluation of `(Rack.abelianizationEnvelGroupEquiv R).symm` on a single orbit
basis element. -/
@[simp, grind =]
theorem abelianizationEnvelGroupEquiv_symm_single
    (𝒪 : MulAction.orbitRel.Quotient (innerAutSubgroup R) R) (k : ℤ) :
    (abelianizationEnvelGroupEquiv R).symm (Multiplicative.ofAdd (Finsupp.single 𝒪 k)) =
      Group.Abelianization.of (toEnvelGroup R 𝒪.out) ^ k := by
  change (Finsupp.single 𝒪 k).prod
      (fun 𝒪' m ↦ Group.Abelianization.of (toEnvelGroup R 𝒪'.out) ^ m) = _
  exact Finsupp.prod_single_index (zpow_zero _)

/-- Evaluation of `(Rack.abelianizationEnvelGroupEquiv R).symm` on the basis element of the
orbit of `x : R`. -/
theorem abelianizationEnvelGroupEquiv_symm_single_mk (x : R) (k : ℤ) :
    (abelianizationEnvelGroupEquiv R).symm
        (Multiplicative.ofAdd
          (Finsupp.single (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x) k)) =
      Group.Abelianization.of (toEnvelGroup R x) ^ k := by
  rw [abelianizationEnvelGroupEquiv_symm_single, abelianization_of_toEnvelGroup_out]

/-- Evaluation of `(Rack.abelianizationEnvelGroupEquiv R).symm` on an orbit `𝒪` given any
representative `x : R` of `𝒪`. -/
theorem abelianizationEnvelGroupEquiv_symm_single_of_eq {x : R}
    {𝒪 : MulAction.orbitRel.Quotient (innerAutSubgroup R) R}
    (hx : Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x = 𝒪) (k : ℤ) :
    (abelianizationEnvelGroupEquiv R).symm (Multiplicative.ofAdd (Finsupp.single 𝒪 k)) =
      Group.Abelianization.of (toEnvelGroup R x) ^ k := by
  subst hx
  exact abelianizationEnvelGroupEquiv_symm_single_mk x k

section OrbitReindex

variable {ι : Type*} (e : MulAction.orbitRel.Quotient (innerAutSubgroup R) R ≃ ι)

/-- Reindexing `Rack.abelianizationEnvelGroupEquiv R` along an equivalence
`e : MulAction.orbitRel.Quotient (innerAutSubgroup R) R ≃ ι` into `Multiplicative (ι →₀ ℤ)`. -/
noncomputable def abelianizationEnvelGroupEquivCongr :
    Group.Abelianization (EnvelGroup R) ≃* Multiplicative (ι →₀ ℤ) :=
  (abelianizationEnvelGroupEquiv R).trans (AddEquiv.toMultiplicative (Finsupp.domCongr e))

/-- Definitional unfolding of `Rack.abelianizationEnvelGroupEquivCongr`. -/
theorem abelianizationEnvelGroupEquivCongr_def :
    abelianizationEnvelGroupEquivCongr e =
      (abelianizationEnvelGroupEquiv R).trans
        (AddEquiv.toMultiplicative (Finsupp.domCongr e)) := by
  rfl

/-- Evaluation of `Rack.abelianizationEnvelGroupEquivCongr e` on a generator
`Abelianization.of (toEnvelGroup R x)`. -/
@[simp, grind =]
theorem abelianizationEnvelGroupEquivCongr_of (x : R) :
    abelianizationEnvelGroupEquivCongr e (Group.Abelianization.of (toEnvelGroup R x)) =
      Multiplicative.ofAdd
        (Finsupp.single (e (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x))
          (1 : ℤ)) := by
  simp only [abelianizationEnvelGroupEquivCongr, MulEquiv.trans_apply,
    abelianizationEnvelGroupEquiv_of]
  apply Multiplicative.toAdd.injective
  change Finsupp.domCongr e
      (Finsupp.single (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x) (1 : ℤ)) =
    Finsupp.single (e (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x)) (1 : ℤ)
  classical
  ext i
  simp [Finsupp.domCongr_apply]

/-- Explicit inverse formula for `Rack.abelianizationEnvelGroupEquivCongr e` on
`Multiplicative.ofAdd v`. -/
theorem abelianizationEnvelGroupEquivCongr_symm_ofAdd (v : ι →₀ ℤ) :
    (abelianizationEnvelGroupEquivCongr e).symm (Multiplicative.ofAdd v) =
      v.prod fun i k ↦ Group.Abelianization.of (toEnvelGroup R (e.symm i).out) ^ k := by
  classical
  change (abelianizationEnvelGroupEquiv R).symm
      (Multiplicative.ofAdd ((Finsupp.domCongr e).symm v)) = _
  rw [abelianizationEnvelGroupEquiv_symm_ofAdd, Finsupp.domCongr_symm]
  change (Finsupp.equivMapDomain e.symm v).prod
      (fun 𝒪 k ↦ Group.Abelianization.of (toEnvelGroup R 𝒪.out) ^ k) = _
  rw [Finsupp.prod_equivMapDomain]

/-- Evaluation of `(Rack.abelianizationEnvelGroupEquivCongr e).symm` on a single basis
element. -/
@[simp, grind =]
theorem abelianizationEnvelGroupEquivCongr_symm_single (i : ι) (k : ℤ) :
    (abelianizationEnvelGroupEquivCongr e).symm (Multiplicative.ofAdd (Finsupp.single i k)) =
      Group.Abelianization.of (toEnvelGroup R (e.symm i).out) ^ k := by
  rw [abelianizationEnvelGroupEquivCongr_symm_ofAdd, Finsupp.prod_single_index (zpow_zero _)]

/-- Evaluation of `(Rack.abelianizationEnvelGroupEquivCongr e).symm` on a basis element `i : ι`
using a chosen representative `x : R` whose orbit maps to `i`. -/
theorem abelianizationEnvelGroupEquivCongr_symm_single_of_eq {x : R} {i : ι}
    (hx : e (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x) = i) (k : ℤ) :
    (abelianizationEnvelGroupEquivCongr e).symm (Multiplicative.ofAdd (Finsupp.single i k)) =
      Group.Abelianization.of (toEnvelGroup R x) ^ k := by
  rw [abelianizationEnvelGroupEquivCongr_symm_single]
  have hmk : Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x = e.symm i :=
    e.eq_symm_apply.mpr hx
  rw [← hmk, abelianization_of_toEnvelGroup_out]

end OrbitReindex

section OrbitReindexPi

variable {ι : Type*} [Fintype ι] (e : MulAction.orbitRel.Quotient (innerAutSubgroup R) R ≃ ι)

/-- Finite-orbit specialization of `Rack.abelianizationEnvelGroupEquivCongr` into
`Multiplicative (ι → ℤ)` when `[Fintype ι]`. -/
noncomputable def abelianizationEnvelGroupEquivPi :
    Group.Abelianization (EnvelGroup R) ≃* Multiplicative (ι → ℤ) :=
  (abelianizationEnvelGroupEquivCongr e).trans
    (AddEquiv.toMultiplicative Finsupp.addEquivFunOnFinite)

/-- Definitional unfolding of `Rack.abelianizationEnvelGroupEquivPi`. -/
theorem abelianizationEnvelGroupEquivPi_def :
    abelianizationEnvelGroupEquivPi e =
      (abelianizationEnvelGroupEquivCongr e).trans
        (AddEquiv.toMultiplicative Finsupp.addEquivFunOnFinite) := by
  rfl

/-- Evaluation of `Rack.abelianizationEnvelGroupEquivPi e` on a generator
`Abelianization.of (toEnvelGroup R x)`. -/
@[simp, grind =]
theorem abelianizationEnvelGroupEquivPi_of (x : R) :
    abelianizationEnvelGroupEquivPi e (Group.Abelianization.of (toEnvelGroup R x)) =
      Multiplicative.ofAdd
        ⇑(Finsupp.single (e (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x))
          (1 : ℤ)) := by
  simp only [abelianizationEnvelGroupEquivPi, MulEquiv.trans_apply,
    abelianizationEnvelGroupEquivCongr_of]
  rfl

/-- Value of `(abelianizationEnvelGroupEquivPi e (Abelianization.of (toEnvelGroup R x))).toAdd`
at the orbit coordinate of `x`. -/
theorem abelianizationEnvelGroupEquivPi_of_apply_self (x : R) :
    (abelianizationEnvelGroupEquivPi e (Group.Abelianization.of (toEnvelGroup R x))).toAdd
        (e (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x)) = 1 := by
  classical
  rw [abelianizationEnvelGroupEquivPi_of, toAdd_ofAdd, Finsupp.single_eq_same]

/-- Value of `(abelianizationEnvelGroupEquivPi e (Abelianization.of (toEnvelGroup R x))).toAdd`
at any coordinate `i` distinct from the orbit of `x`. -/
theorem abelianizationEnvelGroupEquivPi_of_apply_ne (x : R) {i : ι}
    (hi : i ≠ e (Quotient.mk (MulAction.orbitRel (innerAutSubgroup R) R) x)) :
    (abelianizationEnvelGroupEquivPi e (Group.Abelianization.of (toEnvelGroup R x))).toAdd i =
      0 := by
  classical
  rw [abelianizationEnvelGroupEquivPi_of, toAdd_ofAdd, Finsupp.single_eq_of_ne hi]

/-- Explicit inverse formula for `Rack.abelianizationEnvelGroupEquivPi e` on
`Multiplicative.ofAdd f`. -/
theorem abelianizationEnvelGroupEquivPi_symm_ofAdd (f : ι → ℤ) :
    (abelianizationEnvelGroupEquivPi e).symm (Multiplicative.ofAdd f) =
      ∏ i : ι, Group.Abelianization.of (toEnvelGroup R (e.symm i).out) ^ f i := by
  change (abelianizationEnvelGroupEquivCongr e).symm
      (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm f)) = _
  rw [abelianizationEnvelGroupEquivCongr_symm_ofAdd,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ zpow_zero _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]

end OrbitReindexPi

end AbelianizationOrbit

/-! ### Finite-Rack Centrality of Generator Powers -/

section CentralPowers

variable {R : Type*} [Rack R]

/-- For every finite rack `R` and `x : R`, the inner automorphism `Rack.innerAut x` has positive
finite order. -/
theorem orderOf_innerAut_pos [Finite R] (x : R) : 0 < orderOf (innerAut x) :=
  orderOf_pos (innerAut x)

/-- For every finite rack `R` and `x : R`, the generator power
`toEnvelGroup R x ^ orderOf (innerAut x)` is nontrivial in `EnvelGroup R`. -/
theorem toEnvelGroup_pow_orderOf_ne_one [Finite R] (x : R) :
    toEnvelGroup R x ^ orderOf (innerAut x) ≠ 1 := by
  rw [ne_eq, toEnvelGroup_pow_eq_one_iff]
  exact (orderOf_innerAut_pos x).ne'

/-- Conjugating a generator `toEnvelGroup R y` by `(toEnvelGroup R x) ^ k` applies
`(innerAut x ^ k)` to `y`. -/
theorem conj_toEnvelGroup_pow (x y : R) (k : ℕ) :
    toEnvelGroup R x ^ k * toEnvelGroup R y * (toEnvelGroup R x ^ k)⁻¹ =
      toEnvelGroup R ((innerAut x ^ k) y) := by
  rw [conj_toEnvelGroup, map_pow, envelAutAction_toEnvelGroup]

/-- Conjugating a generator `toEnvelGroup R y` by an integer power `(toEnvelGroup R x) ^ k`
applies `(innerAut x ^ k)` to `y`. -/
theorem conj_toEnvelGroup_zpow (x y : R) (k : ℤ) :
    toEnvelGroup R x ^ k * toEnvelGroup R y * (toEnvelGroup R x ^ k)⁻¹ =
      toEnvelGroup R ((innerAut x ^ k) y) := by
  rw [conj_toEnvelGroup, map_zpow, envelAutAction_toEnvelGroup]

/-- Whenever `(innerAut x) ^ n = 1`, the power `toEnvelGroup R x ^ n` lies in the center of
`EnvelGroup R`. -/
theorem toEnvelGroup_pow_mem_center_of_innerAut_pow_eq_one {x : R} {n : ℕ}
    (hn : innerAut x ^ n = 1) : toEnvelGroup R x ^ n ∈ Subgroup.center (EnvelGroup R) := by
  rw [Subgroup.mem_center_iff]
  intro w
  have hw : w ∈ Subgroup.closure (Set.range (toEnvelGroup R)) := by
    rw [EnvelGroup.closure_range_toEnvelGroup]
    trivial
  induction hw using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨y, rfl⟩ := hu
    have hconj : toEnvelGroup R x ^ n * toEnvelGroup R y * (toEnvelGroup R x ^ n)⁻¹ =
        toEnvelGroup R y := by
      rw [conj_toEnvelGroup_pow, hn, ShelfEquiv.one_apply]
    exact (mul_inv_eq_iff_eq_mul.mp hconj).symm
  | one =>
    simp
  | mul u v _ _ ihu ihv =>
    calc
      (u * v) * toEnvelGroup R x ^ n = u * (v * toEnvelGroup R x ^ n) := by rw [mul_assoc]
      _ = u * (toEnvelGroup R x ^ n * v) := by rw [ihv]
      _ = (u * toEnvelGroup R x ^ n) * v := by rw [← mul_assoc]
      _ = (toEnvelGroup R x ^ n * u) * v := by rw [ihu]
      _ = toEnvelGroup R x ^ n * (u * v) := by rw [mul_assoc]
  | inv u _ ihu =>
    calc
      u⁻¹ * toEnvelGroup R x ^ n = u⁻¹ * (toEnvelGroup R x ^ n * u) * u⁻¹ := by group
      _ = u⁻¹ * (u * toEnvelGroup R x ^ n) * u⁻¹ := by rw [ihu]
      _ = toEnvelGroup R x ^ n * u⁻¹ := by group

/-- For any rack `R` and `x : R`, the generator power `toEnvelGroup R x ^ orderOf (innerAut x)`
is central in `EnvelGroup R` (and nontrivial when `R` is finite). -/
theorem toEnvelGroup_pow_orderOf_mem_center (x : R) :
    toEnvelGroup R x ^ orderOf (innerAut x) ∈ Subgroup.center (EnvelGroup R) :=
  toEnvelGroup_pow_mem_center_of_innerAut_pow_eq_one (pow_orderOf_eq_one (innerAut x))

/-- The order of `Rack.innerAut x` is constant on every `Rack.innerAutSubgroup R`-orbit. -/
theorem orderOf_innerAut_eq_of_mem_orbit {x y : R}
    (h : ∃ g : innerAutSubgroup R, g • x = y) :
    orderOf (innerAut x) = orderOf (innerAut y) := by
  obtain ⟨⟨g, _⟩, rfl⟩ := h
  refine SemiconjBy.orderOf_eq g ?_
  have hconj := conj_innerAut g x
  change g * innerAut x * g⁻¹ = innerAut (g x) at hconj
  exact mul_inv_eq_iff_eq_mul.mp hconj

/-- The central element `toEnvelGroup R x ^ orderOf (innerAut x)` is invariant along every
`Rack.innerAutSubgroup R`-orbit. -/
theorem toEnvelGroup_pow_eq_of_mem_orbit {x y : R}
    (h : ∃ g : innerAutSubgroup R, g • x = y) :
    toEnvelGroup R x ^ orderOf (innerAut x) = toEnvelGroup R y ^ orderOf (innerAut y) := by
  obtain ⟨w, hw⟩ := isConj_iff.mp (isConj_toEnvelGroup_of_mem_orbit h)
  rw [← orderOf_innerAut_eq_of_mem_orbit h, ← hw, conj_pow]
  have hcen :
      w * toEnvelGroup R x ^ orderOf (innerAut x) =
        toEnvelGroup R x ^ orderOf (innerAut x) * w :=
    Subgroup.mem_center_iff.mp (toEnvelGroup_pow_orderOf_mem_center x) w
  rw [hcen, mul_inv_cancel_right]

/-- In a connected rack `R`, `orderOf (Rack.innerAut x)` is independent of `x : R`. -/
theorem IsConnected.orderOf_innerAut_eq (hR : IsConnected R) (x y : R) :
    orderOf (innerAut x) = orderOf (innerAut y) :=
  orderOf_innerAut_eq_of_mem_orbit ((isConnected_iff.mp hR).2 x y)

/-- In a connected rack `R`, the central power `toEnvelGroup R x ^ orderOf (innerAut x)` is
independent of `x : R`. -/
theorem IsConnected.toEnvelGroup_pow_orderOf_eq (hR : IsConnected R) (x y : R) :
    toEnvelGroup R x ^ orderOf (innerAut x) = toEnvelGroup R y ^ orderOf (innerAut y) :=
  toEnvelGroup_pow_eq_of_mem_orbit ((isConnected_iff.mp hR).2 x y)

end CentralPowers

end Rack

/-! ### Concrete Non-Vacuity and `Dihedral 4` Examples -/

namespace Quandle

/-- In `Quandle.Dihedral 4`, `Rack.innerAut (Dihedral.ofZMod 0)` has order `2`. -/
theorem orderOf_innerAut_dihedral_four :
    orderOf (Rack.innerAut (Dihedral.ofZMod (0 : ZMod 4))) = 2 := by
  have hsq : Rack.innerAut (Dihedral.ofZMod (0 : ZMod 4)) ^ 2 = 1 :=
    (Rack.isInvolutory_iff_innerAut_sq_eq_one.mp (isInvolutory_dihedral 4)) _
  rw [orderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨hsq, fun m hm hmpos ↦ ?_⟩
  have hm1 : m = 1 := by omega
  subst hm1
  rw [pow_one]
  intro h1
  have heval := congrArg
    (fun α : Dihedral 4 ≃◃ Dihedral 4 ↦ Dihedral.toZMod (α (Dihedral.ofZMod 1))) h1
  simp only [Rack.innerAut_apply, Dihedral.toZMod_act, Dihedral.toZMod_ofZMod,
    ShelfEquiv.one_apply] at heval
  exact absurd heval (by decide)

/-- In `Quandle.Dihedral 4`, `(Rack.toEnvelGroup (Dihedral 4) (Dihedral.ofZMod 0)) ^ 2` lies in
the center of `Rack.EnvelGroup (Dihedral 4)`. -/
theorem dihedral_four_toEnvelGroup_sq_mem_center :
    Rack.toEnvelGroup (Dihedral 4) (Dihedral.ofZMod (0 : ZMod 4)) ^ 2 ∈
      Subgroup.center (Rack.EnvelGroup (Dihedral 4)) := by
  rw [← orderOf_innerAut_dihedral_four]
  exact Rack.toEnvelGroup_pow_orderOf_mem_center (Dihedral.ofZMod (0 : ZMod 4))

/-- In `Quandle.Dihedral 4`, `Rack.innerAut (Dihedral.ofZMod 0)` has order `2`, and
`(Rack.toEnvelGroup (Dihedral 4) (Dihedral.ofZMod 0)) ^ 2` lies in the center of
`Rack.EnvelGroup (Dihedral 4)`. -/
theorem dihedral_four_orderOf_innerAut :
    orderOf (Rack.innerAut (Dihedral.ofZMod (0 : ZMod 4))) = 2 ∧
      Rack.toEnvelGroup (Dihedral 4) (Dihedral.ofZMod (0 : ZMod 4)) ^ 2 ∈
        Subgroup.center (Rack.EnvelGroup (Dihedral 4)) :=
  ⟨orderOf_innerAut_dihedral_four, dihedral_four_toEnvelGroup_sq_mem_center⟩

private theorem dihedralFourParity_eq_of_mem_orbit {x y : Dihedral 4}
    (h : MulAction.orbitRel (Rack.innerAutSubgroup (Dihedral 4)) (Dihedral 4) x y) :
    (dihedralFourParityHom x).val = (dihedralFourParityHom y).val := by
  obtain ⟨⟨g, hg⟩, hxy⟩ := (MulAction.orbitRel_apply.mp h)
  obtain ⟨g', hg'm, hg'⟩ := Rack.exists_innerAutSubgroup_map dihedralFourParityHom hg
  have htriv : g' (dihedralFourParityHom y) = dihedralFourParityHom y :=
    Rack.innerAutSubgroup_trivial_smul ⟨g', hg'm⟩ _
  have hx : dihedralFourParityHom x = dihedralFourParityHom (g y) := congrArg _ hxy.symm
  rw [hx, hg', htriv]

private def dihedralFourParityOrbitFun :
    MulAction.orbitRel.Quotient (Rack.innerAutSubgroup (Dihedral 4)) (Dihedral 4) → ZMod 2 :=
  Quotient.lift (fun x ↦ (dihedralFourParityHom x).val) fun _ _ h ↦
    dihedralFourParity_eq_of_mem_orbit h

/-- Equivalence identifying the two `Rack.innerAutSubgroup (Dihedral 4)`-orbits of
`Quandle.Dihedral 4` with `ZMod 2`. -/
def dihedralFourOrbitEquivZModTwo :
    MulAction.orbitRel.Quotient (Rack.innerAutSubgroup (Dihedral 4)) (Dihedral 4) ≃ ZMod 2 where
  toFun := dihedralFourParityOrbitFun
  invFun p :=
    if p = 0 then
      Quotient.mk _ (Dihedral.ofZMod (0 : ZMod 4))
    else
      Quotient.mk _ (Dihedral.ofZMod (1 : ZMod 4))
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x =>
      change (if (dihedralFourParityHom x).val = 0 then _ else _) = Quotient.mk _ x
      have h02 :
          Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup (Dihedral 4)) (Dihedral 4))
              (Dihedral.ofZMod (0 : ZMod 4)) =
            Quotient.mk _ (Dihedral.ofZMod (2 : ZMod 4)) := by
        refine Quotient.sound ?_
        refine ⟨⟨Rack.innerAut (Dihedral.ofZMod 1), Rack.innerAut_mem_innerAutSubgroup _⟩, ?_⟩
        ext
        simp only [Subgroup.smul_def, ShelfEquiv.smul_def, Rack.innerAut_apply,
          Dihedral.ofZMod_act, Dihedral.toZMod_ofZMod]
        decide
      have h13 :
          Quotient.mk (MulAction.orbitRel (Rack.innerAutSubgroup (Dihedral 4)) (Dihedral 4))
              (Dihedral.ofZMod (1 : ZMod 4)) =
            Quotient.mk _ (Dihedral.ofZMod (3 : ZMod 4)) := by
        refine Quotient.sound ?_
        refine ⟨⟨Rack.innerAut (Dihedral.ofZMod 0), Rack.innerAut_mem_innerAutSubgroup _⟩, ?_⟩
        ext
        simp only [Subgroup.smul_def, ShelfEquiv.smul_def, Rack.innerAut_apply,
          Dihedral.ofZMod_act, Dihedral.toZMod_ofZMod]
        decide
      have hx : x = Dihedral.ofZMod (Dihedral.toZMod x) := (Dihedral.ofZMod_toZMod x).symm
      rw [hx]
      generalize Dihedral.toZMod x = a
      rcases (by decide : ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) a with
        rfl | rfl | rfl | rfl
      · split_ifs with h
        · rfl
        · exact absurd (by decide : (((0 : ZMod 4).val : ZMod 2)) = 0) h
      · split_ifs with h
        · exact absurd h (by decide : (((1 : ZMod 4).val : ZMod 2)) ≠ 0)
        · rfl
      · split_ifs with h
        · exact h02
        · exact absurd (by decide : (((2 : ZMod 4).val : ZMod 2)) = 0) h
      · split_ifs with h
        · exact absurd h (by decide : (((3 : ZMod 4).val : ZMod 2)) ≠ 0)
        · exact h13
  right_inv p := by
    dsimp only
    rcases (by decide : ∀ q : ZMod 2, q = 0 ∨ q = 1) p with rfl | rfl
    · split_ifs with h
      · change (((0 : ZMod 4).val : ZMod 2)) = 0
        decide
      · exact absurd rfl h
    · split_ifs with h
      · exact absurd h (by decide)
      · change (((1 : ZMod 4).val : ZMod 2)) = 1
        decide

/-- Evaluation of `Quandle.dihedralFourOrbitEquivZModTwo` on the orbit class of `x`. -/
@[simp, grind =]
theorem dihedralFourOrbitEquivZModTwo_mk (x : Dihedral 4) :
    dihedralFourOrbitEquivZModTwo (Quotient.mk _ x) = (dihedralFourParityHom x).val := by
  rfl

/-- The abelianization of `Rack.EnvelGroup (Dihedral 4)` is isomorphic to
`Multiplicative (ZMod 2 → ℤ)`. -/
noncomputable def abelianizationEnvelGroupDihedralFourEquiv :
    Group.Abelianization (Rack.EnvelGroup (Dihedral 4)) ≃* Multiplicative (ZMod 2 → ℤ) :=
  Rack.abelianizationEnvelGroupEquivPi dihedralFourOrbitEquivZModTwo

/-- Definitional unfolding of `Quandle.abelianizationEnvelGroupDihedralFourEquiv`. -/
theorem abelianizationEnvelGroupDihedralFourEquiv_def :
    abelianizationEnvelGroupDihedralFourEquiv =
      Rack.abelianizationEnvelGroupEquivPi dihedralFourOrbitEquivZModTwo := by
  rfl

/-- `Abelianization (Rack.EnvelGroup (Dihedral 4))` distinguishes the even and odd orbits
(`0` and `1`) of `Quandle.Dihedral 4`. -/
theorem nontrivial_abelianization_envelGroup_dihedral_four :
    Group.Abelianization.of (Rack.toEnvelGroup (Dihedral 4) (Dihedral.ofZMod (0 : ZMod 4))) ≠
      Group.Abelianization.of (Rack.toEnvelGroup (Dihedral 4) (Dihedral.ofZMod (1 : ZMod 4))) := by
  intro h
  have hmap :=
    congrArg
      (fun z ↦ (abelianizationEnvelGroupDihedralFourEquiv z).toAdd (0 : ZMod 2)) h
  have h0 :
      (abelianizationEnvelGroupDihedralFourEquiv
        (Group.Abelianization.of
          (Rack.toEnvelGroup (Dihedral 4) (Dihedral.ofZMod (0 : ZMod 4))))).toAdd
          (0 : ZMod 2) = 1 := by
    simp [abelianizationEnvelGroupDihedralFourEquiv, dihedralFourOrbitEquivZModTwo,
      dihedralFourParityOrbitFun]
  have h1 :
      (abelianizationEnvelGroupDihedralFourEquiv
        (Group.Abelianization.of
          (Rack.toEnvelGroup (Dihedral 4) (Dihedral.ofZMod (1 : ZMod 4))))).toAdd
          (0 : ZMod 2) = 0 := by
    refine Rack.abelianizationEnvelGroupEquivPi_of_apply_ne dihedralFourOrbitEquivZModTwo
      (Dihedral.ofZMod (1 : ZMod 4)) ?_
    change (0 : ZMod 2) ≠ (dihedralFourParityHom (Dihedral.ofZMod (1 : ZMod 4))).val
    decide
  rw [h0, h1] at hmap
  exact one_ne_zero hmap

end Quandle

end
