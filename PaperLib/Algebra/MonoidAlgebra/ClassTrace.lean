module

public import PaperLib.Algebra.Algebra.CyclicQuotient
public import PaperLib.Algebra.Algebra.Central.GroupAlgebra
public import PaperLib.GroupTheory.Geometric.WreathProduct.Amenability
public import PaperLib.GroupTheory.Geometric.WreathProduct.Base
public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import PaperLib.GroupTheory.Geometric.WreathProduct.ICC
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Nilpotent
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Quotient
public import TauCeti.Algebra.MonoidAlgebra.Basic
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis

import TauCeti.Algebra.Group.Conj

/-!
# Conjugacy-Class Projections, Universal Hattori–Stallings Trace, and the FC-Center

This module develops the conjugacy-class projection calculus, the universal Hattori–Stallings trace
isomorphism, and Passman's finite-conjugacy-center structure theorem for the group algebra `R[G]`
of an arbitrary (possibly infinite, nonabelian) group `G`, building on
`TauCeti.Algebra.MonoidAlgebra`, `TauCeti.RepresentationTheory.CharacterTable.ClassSum`,
`PaperLib.Algebra.Algebra.CyclicQuotient`, and
`PaperLib.GroupTheory.Geometric.WreathProduct`:

1. **Universal conjugacy-class trace and finite conjugacy-class sums (`def:ma-class-trace`)**:
   defines the surjective `R`-linear projection
   `MonoidAlgebra.classTraceLinearMap R G : R[G] →ₗ[R] (ConjClasses G →₀ R)` sending `single g r`
   to `Finsupp.single (ConjClasses.mk g) r`, characterizes finite conjugacy classes via the
   finite-conjugacy center `Group.fcCenter G` (`ConjClasses.finite_carrier_iff`,
   `ConjClasses.finite_carrier_mk_iff`), and defines the finite conjugacy-class sum
   `MonoidAlgebra.fcClassSum R C : R[G]` for `C : {C : ConjClasses G // C.carrier.Finite}` with
   compatibility bridge `MonoidAlgebra.fcClassSum_eq_classSum` to `TauCeti.classSum`.
2. **Traciality and coordinate identities (`lem:ma-class-trace-properties`)**: proves symmetry on
   monomial products and general elements (`MonoidAlgebra.classTraceLinearMap_mul_comm`), group
   conjugation invariance (`MonoidAlgebra.classTraceLinearMap_conj`), vanishing on the commutator
   submodule `TauCeti.commutatorSubmodule R R[G]`, recovery of the identity coefficient at
   `ConjClasses.mk 1` (`MonoidAlgebra.classTraceLinearMap_mk_one`), and recovery of
   `TauCeti.MonoidAlgebra.augmentation` by summing coordinates
   (`MonoidAlgebra.sum_classTraceLinearMap_eq_augmentation`).
3. **Hattori–Stallings universal trace isomorphism (`thm:ma-hattori-stallings`)**: identifies
   `LinearMap.ker (MonoidAlgebra.classTraceLinearMap R G)` with
   `TauCeti.commutatorSubmodule R R[G]` over any commutative ring `R` and constructs the canonical
   `R`-linear equivalence `MonoidAlgebra.cyclicQuotientClassTraceEquiv R G` between
   `TauCeti.cyclicQuotient R R[G]` (`HH₀(R[G])`) and `ConjClasses G →₀ R`, natural in `G`.
4. **Passman's FC-center theorem and finite-class-sum basis (`thm:ma-center-fc-basis`)**: over any
   commutative semiring `R`, characterizes central elements of `R[G]` by conjugacy-constant
   coefficients (`MonoidAlgebra.mem_center_iff_coeff_conj`), proves central elements are supported
   in `Group.fcCenter G` (`PaperLib.MonoidAlgebra.support_subset_fcCenter_of_mem_center`,
   `MonoidAlgebra.center_le_range_fcCenter`), constructs the `R`-linear equivalence
   `MonoidAlgebra.centerEquivFinsuppFCClass R G` onto
   `{C : ConjClasses G // C.carrier.Finite} →₀ R`,
   and equips `Subalgebra.center R R[G]` with the canonical `R`-module basis
   `MonoidAlgebra.fcClassSumBasis R G`.
5. **Scalar-center and ICC group-algebra characterizations (`cor:ma-icc-center`)** and
   **domain-authentic witnesses (`rem:ma-class-trace-witnesses`)**: characterizes when
   `Subalgebra.center R R[G] = ⊥` via `Group.fcCenter G = ⊥` and `Group.IsICC G`, and separates
   finite nonabelian (`Equiv.Perm (Fin 3)`) from infinite ICC (lamplighter group
   `StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)`) group rings over
   `ℤ`.

## Main declarations

* `ConjClasses.carrier_mk`, `ConjClasses.finite_carrier_mk_iff`, `ConjClasses.finite_carrier_iff`,
  `ConjClasses.mk_eq_mk_one_iff`: carrier and FC-center finiteness characterizations for conjugacy
  classes.
* `MonoidAlgebra.classTraceLinearMap`, `MonoidAlgebra.fcClassSum`: universal conjugacy-class trace
  and finite conjugacy-class sums for arbitrary groups.
* `MonoidAlgebra.classTraceLinearMap_mul_comm`, `MonoidAlgebra.classTraceLinearMap_conj`,
  `MonoidAlgebra.commutatorSubmodule_le_ker_classTraceLinearMap`,
  `MonoidAlgebra.classTraceLinearMap_mk_one`,
  `MonoidAlgebra.sum_classTraceLinearMap_eq_augmentation`: traciality and coordinate identities.
* `MonoidAlgebra.single_sub_single_mem_commutatorSubmodule_of_isConj`,
  `MonoidAlgebra.ker_classTraceLinearMap_eq_commutatorSubmodule`,
  `MonoidAlgebra.mem_commutatorSubmodule_iff_classTraceLinearMap_eq_zero`,
  `MonoidAlgebra.cyclicQuotientOfConjClasses`, `MonoidAlgebra.cyclicQuotientClassTraceEquiv`,
  `MonoidAlgebra.cyclicQuotientClassTraceEquiv_map`: Hattori–Stallings trace kernel and isomorphism.
* `MonoidAlgebra.mem_center_iff_coeff_conj`, `MonoidAlgebra.mem_center_iff_coeff_eq_of_isConj`,
  `PaperLib.MonoidAlgebra.support_subset_fcCenter_of_mem_center`,
  `MonoidAlgebra.center_le_range_fcCenter`, `MonoidAlgebra.fcClassSum_mem_center`,
  `MonoidAlgebra.fcClassSumCenter`, `MonoidAlgebra.centerToFinsuppFCClass`,
  `MonoidAlgebra.finsuppFCClassToCenter`, `MonoidAlgebra.centerEquivFinsuppFCClass`,
  `MonoidAlgebra.fcClassSumBasis`: Passman's FC-center support theorem and finite-class-sum basis
  of `Subalgebra.center R R[G]`.
* `MonoidAlgebra.center_eq_bot_of_fcCenter_eq_bot`, `MonoidAlgebra.center_eq_bot_of_isICC`,
  `MonoidAlgebra.center_eq_bot_iff_fcCenter_eq_bot`, `MonoidAlgebra.center_eq_bot_iff_isICC`:
  scalar-center characterizations for trivial FC-center and ICC groups.
* `MonoidAlgebra.center_perm_fin_three_ne_bot`,
  `MonoidAlgebra.fcClassSum_swap_mem_center_and_notMem_bot`,
  `MonoidAlgebra.center_lamplighter_eq_bot`,
  `MonoidAlgebra.lamplighter_inr_cyclicQuotient_witness`: finite nonabelian (`S₃`) and infinite ICC
  (lamplighter) witnesses over `ℤ`.
-/

public section

/-! ### 1. Finite Conjugacy Classes, Universal Class Trace, and Finite Class Sums -/

namespace ConjClasses

section Group

variable {G : Type*} [Group G]

/-- The carrier of the conjugacy class `ConjClasses.mk g` equals `conjugatesOf g`. -/
theorem carrier_mk (g : G) : (ConjClasses.mk g).carrier = conjugatesOf g := by
  ext x
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
  rfl

/-- The conjugacy class of `g` has finite carrier if and only if `g` belongs to the FC-center
`Group.fcCenter G`. -/
@[simp, grind =]
theorem finite_carrier_mk_iff {g : G} :
    (ConjClasses.mk g).carrier.Finite ↔ g ∈ Group.fcCenter G := by
  rw [carrier_mk, Group.mem_fcCenter_iff]

/-- A conjugacy class `C` has finite carrier if and only if every element of `C.carrier` belongs
to `Group.fcCenter G`. -/
theorem finite_carrier_iff {C : ConjClasses G} :
    C.carrier.Finite ↔ ∀ g ∈ C.carrier, g ∈ Group.fcCenter G := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [finite_carrier_mk_iff]
  refine ⟨fun hg x hx ↦ ?_, fun h ↦ h g ConjClasses.mem_carrier_mk⟩
  have hconj : IsConj x g := ConjClasses.mk_eq_mk_iff_isConj.mp
    (ConjClasses.mem_carrier_iff_mk_eq.mp hx)
  exact Group.mem_fcCenter_iff.mpr (hconj.conjugatesOf_eq ▸ Group.mem_fcCenter_iff.mp hg)

/-- An element `g : G` has conjugacy class `ConjClasses.mk 1` if and only if `g = 1`. -/
@[simp]
theorem mk_eq_mk_one_iff {g : G} :
    ConjClasses.mk g = ConjClasses.mk (1 : G) ↔ g = 1 := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]

end Group

end ConjClasses

namespace MonoidAlgebra

section ClassTraceDef

variable (R G : Type*) [Semiring R] [Group G]

/-- The **universal conjugacy-class trace** (or **Hattori–Stallings trace**)
`MonoidAlgebra R G →ₗ[R] (ConjClasses G →₀ R)`, sending each monomial `single g r` to
`Finsupp.single (ConjClasses.mk g) r`. -/
noncomputable def classTraceLinearMap : MonoidAlgebra R G →ₗ[R] (ConjClasses G →₀ R) :=
  (Finsupp.lmapDomain R R (ConjClasses.mk : G → ConjClasses G)).comp
    (coeffLinearEquiv R).toLinearMap

/-- Explicit `Finsupp.lmapDomain` composition formula for `MonoidAlgebra.classTraceLinearMap`. -/
theorem classTraceLinearMap_def :
    classTraceLinearMap R G =
      (Finsupp.lmapDomain R R (ConjClasses.mk : G → ConjClasses G)).comp
        (coeffLinearEquiv R).toLinearMap := by
  rfl

variable {R G}

/-- `classTraceLinearMap` maps `single g r` to `Finsupp.single (ConjClasses.mk g) r`. -/
@[simp, grind =]
theorem classTraceLinearMap_single (g : G) (r : R) :
    classTraceLinearMap R G (single g r) = Finsupp.single (ConjClasses.mk g) r := by
  simp [classTraceLinearMap]

/-- `classTraceLinearMap` maps the group basis element `of R G g` to
`Finsupp.single (ConjClasses.mk g) 1`. -/
theorem classTraceLinearMap_of (g : G) :
    classTraceLinearMap R G (of R G g) = Finsupp.single (ConjClasses.mk g) 1 := by
  rw [of_apply, classTraceLinearMap_single]

/-- Coordinate formula for `classTraceLinearMap`: the coordinate at a conjugacy class `C` is the
sum of `x.coeff g` over all `g ∈ x.coeff.support` with `ConjClasses.mk g = C`. -/
theorem classTraceLinearMap_apply [DecidableEq (ConjClasses G)] (x : MonoidAlgebra R G)
    (C : ConjClasses G) :
    classTraceLinearMap R G x C =
      ∑ g ∈ x.coeff.support with ConjClasses.mk g = C, x.coeff g := by
  obtain ⟨g₀, rfl⟩ := ConjClasses.exists_rep C
  change (Finsupp.mapDomain ConjClasses.mk x.coeff) (ConjClasses.mk g₀) = _
  exact Finsupp.mapDomain_apply_eq_sum ConjClasses.mk x.coeff

/-- Over any semiring `R` and group `G`, `classTraceLinearMap R G` is surjective. -/
theorem classTraceLinearMap_surjective :
    Function.Surjective (classTraceLinearMap R G) :=
  (Finsupp.mapDomain_surjective ConjClasses.mk_surjective).comp (coeffLinearEquiv R).surjective

/-- Evaluating `classTraceLinearMap R G x` at the identity conjugacy class `ConjClasses.mk 1`
recovers the identity coefficient `x.coeff 1`. -/
@[simp, grind =]
theorem classTraceLinearMap_mk_one (x : MonoidAlgebra R G) :
    classTraceLinearMap R G x (ConjClasses.mk 1) = x.coeff 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_apply, hx, hy, coeff_add, add_apply]
  | single g r =>
    classical
    rw [classTraceLinearMap_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    simp [eq_comm (a := (1 : G))]

/-- Summing all coordinates of `classTraceLinearMap R G x` recovers the augmentation
`TauCeti.MonoidAlgebra.augmentation R G x`. -/
theorem sum_classTraceLinearMap_eq_augmentation (x : MonoidAlgebra R G) :
    (classTraceLinearMap R G x).sum (fun _ r ↦ r) = MonoidAlgebra.augmentation R G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hx, hy, map_add]
  | single g r =>
    rw [classTraceLinearMap_single, Finsupp.sum_single_index rfl,
      MonoidAlgebra.augmentation_single]

/-- Naturality of `classTraceLinearMap` along a group homomorphism `f : G →* H`. -/
theorem classTraceLinearMap_mapDomain {H : Type*} [Group H] (f : G →* H) (x : MonoidAlgebra R G) :
    classTraceLinearMap R H (mapDomain f x) =
      Finsupp.mapDomain (ConjClasses.map f) (classTraceLinearMap R G x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, map_add, Finsupp.mapDomain_add, hx, hy]
  | single g r => simp

end ClassTraceDef

section FCClassSum

variable (R : Type*) [Semiring R] {G : Type*} [Group G]

/-- The **finite conjugacy-class sum** `∑_{g ∈ C} 1_R · g` in `MonoidAlgebra R G` attached to a
finite conjugacy class `C : {C : ConjClasses G // C.carrier.Finite}` of an arbitrary group `G`. -/
noncomputable def fcClassSum (C : {C : ConjClasses G // C.carrier.Finite}) : MonoidAlgebra R G :=
  ∑ g ∈ C.property.toFinset, single g (1 : R)

/-- Explicit finite-sum definition of `MonoidAlgebra.fcClassSum`. -/
theorem fcClassSum_def (C : {C : ConjClasses G // C.carrier.Finite}) :
    fcClassSum R C = ∑ g ∈ C.property.toFinset, single g (1 : R) := by
  rfl

variable {R}

/-- The coefficient of `fcClassSum R C` at `g : G` is `1` if `ConjClasses.mk g = C.1` and `0`
otherwise. -/
@[simp, grind =]
theorem coeff_fcClassSum [DecidableEq (ConjClasses G)]
    (C : {C : ConjClasses G // C.carrier.Finite}) (g : G) :
    (fcClassSum R C).coeff g = if ConjClasses.mk g = C.val then 1 else 0 := by
  classical
  rw [fcClassSum_def, coeff_sum, sum_apply]
  simp only [coeff_single, Finsupp.single_apply]
  by_cases hg : ConjClasses.mk g = C.val
  · rw [ite_eq_left hg, Finset.sum_eq_single g]
    · simp
    · intro b _ hbg
      exact ite_eq_right hbg.symm
    · intro hnot
      exact absurd (C.property.mem_toFinset.mpr (ConjClasses.mem_carrier_iff_mk_eq.mpr hg)) hnot
  · rw [ite_eq_right hg]
    refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun hbg ↦ hg ?_
    rw [hbg, ← ConjClasses.mem_carrier_iff_mk_eq]
    exact C.property.mem_toFinset.mp hb

/-- The finite conjugacy-class sum of the identity class `ConjClasses.mk 1` is `1`. -/
@[simp]
theorem fcClassSum_mk_one :
    fcClassSum R ⟨ConjClasses.mk (1 : G),
      ConjClasses.finite_carrier_mk_iff.mpr (one_mem (Group.fcCenter G))⟩ = 1 := by
  classical
  ext g
  simp [one_def, Finsupp.single_apply]

/-- On a finite group `G`, `fcClassSum R C` agrees with `TauCeti.classSum R C.1`. -/
theorem fcClassSum_eq_classSum [Fintype G] [DecidableEq G]
    (C : {C : ConjClasses G // C.carrier.Finite}) :
    fcClassSum R C = TauCeti.classSum R C.val := by
  ext g
  rw [coeff_fcClassSum, TauCeti.classSum_coeff]

end FCClassSum

/-! ### 2. Traciality and Commutator Vanishing -/

section Traciality

variable {R G : Type*} [CommSemiring R] [Group G]

/-- Over a commutative semiring `R`, `classTraceLinearMap R G` is symmetric on products of
monomials `single g r` and `single h s`. -/
theorem classTraceLinearMap_single_mul_single (g h : G) (r s : R) :
    classTraceLinearMap R G (single g r * single h s) =
      classTraceLinearMap R G (single h s * single g r) := by
  rw [single_mul_single, single_mul_single, classTraceLinearMap_single,
    classTraceLinearMap_single, mul_comm r s]
  exact congrArg (Finsupp.single · (s * r))
    (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, by simp [mul_assoc]⟩))

/-- Over a commutative semiring `R`, `classTraceLinearMap R G` is tracial:
`classTraceLinearMap R G (x * y) = classTraceLinearMap R G (y * x)` for all `x, y : R[G]`. -/
theorem classTraceLinearMap_mul_comm (x y : MonoidAlgebra R G) :
    classTraceLinearMap R G (x * y) = classTraceLinearMap R G (y * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => rw [add_mul, mul_add, map_add, map_add, hx₁, hx₂]
  | single g r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => rw [mul_add, add_mul, map_add, map_add, hy₁, hy₂]
    | single h s => exact classTraceLinearMap_single_mul_single g h r s

/-- Conjugating `x : R[G]` by any group basis unit `single u 1` leaves `classTraceLinearMap R G x`
unchanged. -/
@[simp]
theorem classTraceLinearMap_conj (u : G) (x : MonoidAlgebra R G) :
    classTraceLinearMap R G (single u 1 * x * single u⁻¹ 1) = classTraceLinearMap R G x := by
  rw [classTraceLinearMap_mul_comm (single u 1 * x) (single u⁻¹ 1), ← mul_assoc,
    single_mul_single, inv_mul_cancel, mul_one, ← one_def, one_mul]

end Traciality

/-! ### 3. Hattori–Stallings Universal Trace Isomorphism -/

section HattoriStallings

variable {R G : Type*} [CommRing R] [Group G]

/-- Over a commutative ring `R`, the commutator submodule `[R[G], R[G]]_R` is contained in the
kernel of `classTraceLinearMap R G`. -/
theorem commutatorSubmodule_le_ker_classTraceLinearMap :
    TauCeti.commutatorSubmodule R (MonoidAlgebra R G) ≤
      LinearMap.ker (classTraceLinearMap R G) :=
  (TauCeti.commutatorSubmodule_le_ker_iff (classTraceLinearMap R G)).mpr
    classTraceLinearMap_mul_comm

/-- Over a commutative ring `R`, `classTraceLinearMap R G` vanishes on every element of
`TauCeti.commutatorSubmodule R (MonoidAlgebra R G)`. -/
theorem classTraceLinearMap_eq_zero_of_mem_commutatorSubmodule {x : MonoidAlgebra R G}
    (hx : x ∈ TauCeti.commutatorSubmodule R (MonoidAlgebra R G)) :
    classTraceLinearMap R G x = 0 :=
  commutatorSubmodule_le_ker_classTraceLinearMap hx

/-- If `g, h : G` are conjugate, then `single g r - single h r` is an additive commutator in `R[G]`
and hence belongs to `TauCeti.commutatorSubmodule R (MonoidAlgebra R G)`. -/
theorem single_sub_single_mem_commutatorSubmodule_of_isConj {g h : G} (r : R)
    (hgh : IsConj g h) :
    single g r - single h r ∈ TauCeti.commutatorSubmodule R (MonoidAlgebra R G) := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp hgh.symm
  have hcomm := TauCeti.mul_sub_mul_mem_commutatorSubmodule R (MonoidAlgebra R G)
    (single (u * h) r) (single u⁻¹ 1)
  simpa [single_mul_single, mul_assoc] using hcomm

variable (R G) in
/-- Well-defined map sending each conjugacy class `ConjClasses.mk g` to the cyclic class of
`single g 1` in `TauCeti.cyclicQuotient R (MonoidAlgebra R G)`. -/
private noncomputable def cyclicQuotientRep :
    ConjClasses G → TauCeti.cyclicQuotient R (MonoidAlgebra R G) :=
  Quotient.lift (fun g ↦ TauCeti.cyclicQuotientMk R (MonoidAlgebra R G) (single g 1))
    fun _ _ hgh ↦ TauCeti.cyclicQuotientMk_eq_iff.mpr
      (single_sub_single_mem_commutatorSubmodule_of_isConj 1 hgh)

@[simp]
private theorem cyclicQuotientRep_mk (g : G) :
    cyclicQuotientRep R G (ConjClasses.mk g) =
      TauCeti.cyclicQuotientMk R (MonoidAlgebra R G) (single g 1) := by
  rfl

variable (R G) in
/-- Explicit `R`-linear inverse `(ConjClasses G →₀ R) →ₗ[R] TauCeti.cyclicQuotient R R[G]` sending
`Finsupp.single (ConjClasses.mk g) r` to `TauCeti.cyclicQuotientMk R R[G] (single g r)`. -/
noncomputable def cyclicQuotientOfConjClasses :
    (ConjClasses G →₀ R) →ₗ[R] TauCeti.cyclicQuotient R (MonoidAlgebra R G) :=
  Finsupp.lsum R fun C : ConjClasses G ↦ LinearMap.toSpanSingleton R _ (cyclicQuotientRep R G C)

@[simp, grind =]
theorem cyclicQuotientOfConjClasses_single (g : G) (r : R) :
    cyclicQuotientOfConjClasses R G (Finsupp.single (ConjClasses.mk g) r) =
      TauCeti.cyclicQuotientMk R (MonoidAlgebra R G) (single g r) := by
  simp [cyclicQuotientOfConjClasses, ← map_smul]

variable (R G) in
/-- **Hattori–Stallings Universal Trace Isomorphism**: over any commutative ring `R` and arbitrary
group `G`, `classTraceLinearMap R G` descends to a canonical `R`-linear equivalence between the
cyclic quotient `TauCeti.cyclicQuotient R R[G] = R[G] ⧸ [R[G], R[G]]_R` and the free `R`-module
`ConjClasses G →₀ R` on the conjugacy classes of `G`. -/
noncomputable def cyclicQuotientClassTraceEquiv :
    TauCeti.cyclicQuotient R (MonoidAlgebra R G) ≃ₗ[R] (ConjClasses G →₀ R) :=
  LinearEquiv.ofLinearMap
    (TauCeti.cyclicQuotientLift (classTraceLinearMap R G) classTraceLinearMap_mul_comm)
    (cyclicQuotientOfConjClasses R G)
    (Finsupp.lhom_ext' fun C ↦ LinearMap.ext fun r ↦ by
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
      simp)
    (TauCeti.cyclicQuotient_hom_ext fun x ↦ by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [LinearMap.comp_apply, map_add] at hx hy ⊢
        rw [hx, hy]
      | single g r => simp)

/-- Underlying forward `LinearMap` of `cyclicQuotientClassTraceEquiv`. -/
theorem cyclicQuotientClassTraceEquiv_toLinearMap :
    (cyclicQuotientClassTraceEquiv R G).toLinearMap =
      TauCeti.cyclicQuotientLift (classTraceLinearMap R G) classTraceLinearMap_mul_comm := by
  rfl

/-- Underlying inverse `LinearMap` of `cyclicQuotientClassTraceEquiv`. -/
theorem cyclicQuotientClassTraceEquiv_symm_toLinearMap :
    (cyclicQuotientClassTraceEquiv R G).symm.toLinearMap =
      cyclicQuotientOfConjClasses R G := by
  rfl

/-- Evaluating `cyclicQuotientClassTraceEquiv R G` on `cyclicQuotientMk R R[G] x` yields
`classTraceLinearMap R G x`. -/
@[simp, grind =]
theorem cyclicQuotientClassTraceEquiv_mk (x : MonoidAlgebra R G) :
    cyclicQuotientClassTraceEquiv R G (TauCeti.cyclicQuotientMk R (MonoidAlgebra R G) x) =
      classTraceLinearMap R G x := by
  change (cyclicQuotientClassTraceEquiv R G).toLinearMap _ = _
  rw [cyclicQuotientClassTraceEquiv_toLinearMap, TauCeti.cyclicQuotientLift_mk]

/-- The inverse of `cyclicQuotientClassTraceEquiv R G` sends `Finsupp.single (ConjClasses.mk g) r`
to the cyclic class of `single g r`. -/
@[simp, grind =]
theorem cyclicQuotientClassTraceEquiv_symm_single (g : G) (r : R) :
    (cyclicQuotientClassTraceEquiv R G).symm (Finsupp.single (ConjClasses.mk g) r) =
      TauCeti.cyclicQuotientMk R (MonoidAlgebra R G) (single g r) :=
  cyclicQuotientOfConjClasses_single g r

/-- **Hattori–Stallings Trace Kernel Theorem**: over any commutative ring `R` and group `G`, the
kernel of `classTraceLinearMap R G` equals `TauCeti.commutatorSubmodule R (MonoidAlgebra R G)`. -/
theorem ker_classTraceLinearMap_eq_commutatorSubmodule :
    LinearMap.ker (classTraceLinearMap R G) =
      TauCeti.commutatorSubmodule R (MonoidAlgebra R G) := by
  refine le_antisymm (fun x hx ↦ ?_) commutatorSubmodule_le_ker_classTraceLinearMap
  rw [LinearMap.mem_ker] at hx
  rw [← TauCeti.cyclicQuotientMk_eq_zero_iff]
  refine (cyclicQuotientClassTraceEquiv R G).injective ?_
  rw [cyclicQuotientClassTraceEquiv_mk, hx, map_zero]

/-- An element `x : R[G]` belongs to `[R[G], R[G]]_R` if and only if
`classTraceLinearMap R G x = 0`. -/
@[simp, grind =]
theorem mem_commutatorSubmodule_iff_classTraceLinearMap_eq_zero {x : MonoidAlgebra R G} :
    x ∈ TauCeti.commutatorSubmodule R (MonoidAlgebra R G) ↔ classTraceLinearMap R G x = 0 := by
  rw [← ker_classTraceLinearMap_eq_commutatorSubmodule, LinearMap.mem_ker]

/-- Naturality of `cyclicQuotientClassTraceEquiv` along a group homomorphism `f : G →* H`. -/
theorem cyclicQuotientClassTraceEquiv_map {H : Type*} [Group H] (f : G →* H)
    (q : TauCeti.cyclicQuotient R (MonoidAlgebra R G)) :
    cyclicQuotientClassTraceEquiv R H (TauCeti.cyclicQuotientMap R (mapDomainAlgHom R R f) q) =
      Finsupp.mapDomain (ConjClasses.map f) (cyclicQuotientClassTraceEquiv R G q) := by
  obtain ⟨x, rfl⟩ := TauCeti.cyclicQuotientMk_surjective R (MonoidAlgebra R G) q
  simp only [TauCeti.cyclicQuotientMk_def, Submodule.mkQ_apply]
  rw [TauCeti.cyclicQuotientMap_mk]
  simp only [← Submodule.mkQ_apply, ← TauCeti.cyclicQuotientMk_def,
    cyclicQuotientClassTraceEquiv_mk, mapDomainAlgHom_apply, classTraceLinearMap_mapDomain]

end HattoriStallings

/-! ### 4. Passman's FC-Center Theorem and Finite-Class-Sum Basis of the Center -/

section CenterFCBasis

variable {R G : Type*} [CommSemiring R] [Group G]

/-- Over a commutative semiring `R`, an element `z : R[G]` lies in the center
`Subalgebra.center R R[G]` if and only if its coefficients are invariant under group conjugation:
`z.coeff (x * g * x⁻¹) = z.coeff g` for all `x, g : G`. -/
theorem mem_center_iff_coeff_conj {z : MonoidAlgebra R G} :
    z ∈ Subalgebra.center R (MonoidAlgebra R G) ↔ ∀ x g : G, z.coeff (x * g * x⁻¹) = z.coeff g := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hz x g
    have h := congrArg (fun a : MonoidAlgebra R G ↦ a.coeff (x * g)) (hz (single x 1))
    simpa [mul_assoc] using h.symm
  · intro h a
    induction a using MonoidAlgebra.induction_on with
    | of x =>
      ext y
      rw [of_apply]
      have hy := h x (x⁻¹ * y)
      simpa [mul_assoc] using hy.symm
    | add a₁ a₂ ha₁ ha₂ => rw [add_mul, mul_add, ha₁, ha₂]
    | smul r a ha => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ha]

/-- Conjugacy-relation form of `mem_center_iff_coeff_conj`: `z ∈ Subalgebra.center R R[G]` if and
only if `z.coeff g = z.coeff h` whenever `IsConj g h`. -/
theorem mem_center_iff_coeff_eq_of_isConj {z : MonoidAlgebra R G} :
    z ∈ Subalgebra.center R (MonoidAlgebra R G) ↔
      ∀ ⦃g h : G⦄, IsConj g h → z.coeff g = z.coeff h := by
  rw [mem_center_iff_coeff_conj]
  refine ⟨fun hz g h hgh ↦ ?_, fun hz x g ↦ (hz (isConj_iff.mpr ⟨x, rfl⟩)).symm⟩
  obtain ⟨x, rfl⟩ := isConj_iff.mp hgh
  exact (hz x g).symm

/-- The center `Subalgebra.center R R[G]` is contained in the image of the canonical `R`-algebra
embedding `R[Group.fcCenter G] →ₐ[R] R[G]`. -/
theorem center_le_range_fcCenter :
    Subalgebra.center R (MonoidAlgebra R G) ≤
      (mapDomainAlgHom R R (Group.fcCenter G).subtype).range := by
  intro z hz
  have hsupp : (z.coeff.support : Set G) ⊆ Set.range (Group.fcCenter G).subtype := by
    intro g hg
    exact ⟨⟨g, PaperLib.MonoidAlgebra.support_subset_fcCenter_of_mem_center hz hg⟩, rfl⟩
  exact ⟨comapDomain (Group.fcCenter G).subtype Subtype.val_injective z,
    mapDomain_comapDomain hsupp Subtype.val_injective⟩

variable (R) in
/-- Every finite conjugacy-class sum `fcClassSum R C` belongs to `Subalgebra.center R R[G]`. -/
theorem fcClassSum_mem_center (C : {C : ConjClasses G // C.carrier.Finite}) :
    fcClassSum R C ∈ Subalgebra.center R (MonoidAlgebra R G) := by
  classical
  rw [mem_center_iff_coeff_conj]
  intro x g
  have hconj : ConjClasses.mk (x * g * x⁻¹) = ConjClasses.mk g :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨x, rfl⟩).symm
  rw [coeff_fcClassSum, coeff_fcClassSum, hconj]

variable (R) in
/-- A finite conjugacy-class sum bundled as an element of `Subalgebra.center R (MonoidAlgebra R G)`.
-/
noncomputable def fcClassSumCenter (C : {C : ConjClasses G // C.carrier.Finite}) :
    Subalgebra.center R (MonoidAlgebra R G) :=
  ⟨fcClassSum R C, fcClassSum_mem_center R C⟩

/-- Explicit subtype construction of `MonoidAlgebra.fcClassSumCenter`. -/
theorem fcClassSumCenter_def (C : {C : ConjClasses G // C.carrier.Finite}) :
    fcClassSumCenter R C = ⟨fcClassSum R C, fcClassSum_mem_center R C⟩ := by
  rfl

@[simp, grind =]
theorem coe_fcClassSumCenter (C : {C : ConjClasses G // C.carrier.Finite}) :
    (fcClassSumCenter R C : MonoidAlgebra R G) = fcClassSum R C := by
  rfl

@[simp]
theorem fcClassSumCenter_mk_one :
    fcClassSumCenter R ⟨ConjClasses.mk (1 : G),
      ConjClasses.finite_carrier_mk_iff.mpr (one_mem (Group.fcCenter G))⟩ = 1 := by
  apply Subtype.ext
  exact fcClassSum_mk_one

/-- Candidate finite support of finite conjugacy classes where `z ∈ Z(R[G])` can be nonzero. -/
private noncomputable def centerFCClassFinset (z : Subalgebra.center R (MonoidAlgebra R G)) :
    Finset {C : ConjClasses G // C.carrier.Finite} := by
  classical
  exact z.val.coeff.support.attach.image fun g ↦
    ⟨ConjClasses.mk g.val,
      ConjClasses.finite_carrier_mk_iff.mpr
        (PaperLib.MonoidAlgebra.support_subset_fcCenter_of_mem_center z.property g.property)⟩

private theorem mem_centerFCClassFinset_of_ne_zero (z : Subalgebra.center R (MonoidAlgebra R G))
    (C : {C : ConjClasses G // C.carrier.Finite})
    (hC : TauCeti.centerToConjClasses z C.val ≠ 0) :
    C ∈ centerFCClassFinset z := by
  classical
  obtain ⟨g, hg⟩ := ConjClasses.exists_rep C.val
  have hgz : z.val.coeff g ≠ 0 := by
    rwa [← hg, TauCeti.centerToConjClasses_mk] at hC
  refine Finset.mem_image.mpr ⟨⟨g, Finsupp.mem_support_iff.mpr hgz⟩, Finset.mem_attach _ _, ?_⟩
  exact Subtype.ext hg

variable (R G) in
/-- The `R`-linear map reading the common coefficient of `z : Subalgebra.center R R[G]` on each
finite conjugacy class as a finitely supported function
`{C : ConjClasses G // C.carrier.Finite} →₀ R`. -/
noncomputable def centerToFinsuppFCClass :
    Subalgebra.center R (MonoidAlgebra R G) →ₗ[R]
      ({C : ConjClasses G // C.carrier.Finite} →₀ R) where
  toFun z := Finsupp.onFinset (centerFCClassFinset z)
    (fun C ↦ TauCeti.centerToConjClasses z C.val)
    (mem_centerFCClassFinset_of_ne_zero z)
  map_add' z w := by
    ext C
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep C.val
    simp [← hg]
  map_smul' r z := by
    ext C
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep C.val
    simp [← hg]

@[simp]
theorem centerToFinsuppFCClass_apply (z : Subalgebra.center R (MonoidAlgebra R G))
    (C : {C : ConjClasses G // C.carrier.Finite}) :
    centerToFinsuppFCClass R G z C = TauCeti.centerToConjClasses z C.val := by
  rfl

variable (R G) in
/-- The `R`-linear map assembling a finitely supported function on finite conjugacy classes into a
central element `∑_C f(C) • fcClassSumCenter R C` of `R[G]`. -/
noncomputable def finsuppFCClassToCenter :
    ({C : ConjClasses G // C.carrier.Finite} →₀ R) →ₗ[R]
      Subalgebra.center R (MonoidAlgebra R G) :=
  Finsupp.lsum R fun C ↦ LinearMap.toSpanSingleton R _ (fcClassSumCenter R C)

@[simp]
theorem finsuppFCClassToCenter_single (C : {C : ConjClasses G // C.carrier.Finite}) (r : R) :
    finsuppFCClassToCenter R G (Finsupp.single C r) = r • fcClassSumCenter R C := by
  simp [finsuppFCClassToCenter]

private theorem coeff_finsuppFCClassToCenter_of_mem_fcCenter
    (f : {C : ConjClasses G // C.carrier.Finite} →₀ R) {g : G} (hg : g ∈ Group.fcCenter G) :
    (finsuppFCClassToCenter R G f : MonoidAlgebra R G).coeff g =
      f ⟨ConjClasses.mk g, ConjClasses.finite_carrier_mk_iff.mpr hg⟩ := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ =>
    rw [map_add, Subalgebra.coe_add, coeff_add, add_apply, hf₁, hf₂, add_apply]
  | single C r =>
    rw [finsuppFCClassToCenter_single, Subalgebra.coe_smul, coeff_smul_apply,
      coe_fcClassSumCenter, coeff_fcClassSum, smul_eq_mul, Finsupp.single_apply]
    by_cases hC : C = ⟨ConjClasses.mk g, ConjClasses.finite_carrier_mk_iff.mpr hg⟩
    · subst hC
      simp
    · have hne : ConjClasses.mk g ≠ C.val := fun h ↦ hC (Subtype.ext h.symm)
      simp [Ne.symm hC, hne]

private theorem coeff_finsuppFCClassToCenter_of_notMem_fcCenter
    (f : {C : ConjClasses G // C.carrier.Finite} →₀ R) {g : G} (hg : g ∉ Group.fcCenter G) :
    (finsuppFCClassToCenter R G f : MonoidAlgebra R G).coeff g = 0 := by
  by_contra hne
  exact hg (PaperLib.MonoidAlgebra.support_subset_fcCenter_of_mem_center
    (finsuppFCClassToCenter R G f).property (Finsupp.mem_support_iff.mpr hne))

variable (R G) in
/-- **Passman's Center Decomposition Isomorphism**: over any commutative semiring `R` and arbitrary
group `G`, reading coefficients on finite conjugacy classes gives a canonical `R`-linear
equivalence between `Subalgebra.center R (MonoidAlgebra R G)` and
`{C : ConjClasses G // C.carrier.Finite} →₀ R`. -/
noncomputable def centerEquivFinsuppFCClass :
    Subalgebra.center R (MonoidAlgebra R G) ≃ₗ[R]
      ({C : ConjClasses G // C.carrier.Finite} →₀ R) :=
  LinearEquiv.ofLinearMap
    (centerToFinsuppFCClass R G)
    (finsuppFCClassToCenter R G)
    (Finsupp.lhom_ext' fun C ↦ LinearMap.ext fun r ↦ by
      ext D
      obtain ⟨g, hg⟩ := ConjClasses.exists_rep D.val
      have hfin : g ∈ Group.fcCenter G := ConjClasses.finite_carrier_mk_iff.mp (hg ▸ D.property)
      have hD : (⟨ConjClasses.mk g, ConjClasses.finite_carrier_mk_iff.mpr hfin⟩ :
          {C : ConjClasses G // C.carrier.Finite}) = D := Subtype.ext hg
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
        centerToFinsuppFCClass_apply, ← hg, TauCeti.centerToConjClasses_mk,
        coeff_finsuppFCClassToCenter_of_mem_fcCenter _ hfin, hD])
    (LinearMap.ext fun z ↦ Subtype.ext <| by
      ext g
      change (finsuppFCClassToCenter R G (centerToFinsuppFCClass R G z) :
          MonoidAlgebra R G).coeff g = z.val.coeff g
      by_cases hg : g ∈ Group.fcCenter G
      · rw [coeff_finsuppFCClassToCenter_of_mem_fcCenter _ hg,
          centerToFinsuppFCClass_apply, TauCeti.centerToConjClasses_mk]
      · rw [coeff_finsuppFCClassToCenter_of_notMem_fcCenter _ hg]
        symm
        by_contra hne
        exact hg (PaperLib.MonoidAlgebra.support_subset_fcCenter_of_mem_center z.property
          (Finsupp.mem_support_iff.mpr hne)))

/-- Evaluating `centerEquivFinsuppFCClass R G z` at `C` reads `TauCeti.centerToConjClasses z C.1`.
-/
@[simp, grind =]
theorem centerEquivFinsuppFCClass_apply (z : Subalgebra.center R (MonoidAlgebra R G))
    (C : {C : ConjClasses G // C.carrier.Finite}) :
    centerEquivFinsuppFCClass R G z C = TauCeti.centerToConjClasses z C.val := by
  rfl

/-- Evaluating `centerEquivFinsuppFCClass R G z` at the finite conjugacy class of `g` returns
`z.1.coeff g`. -/
theorem centerEquivFinsuppFCClass_apply_mk (z : Subalgebra.center R (MonoidAlgebra R G))
    {g : G} (hg : (ConjClasses.mk g).carrier.Finite) :
    centerEquivFinsuppFCClass R G z ⟨ConjClasses.mk g, hg⟩ = z.val.coeff g := by
  rw [centerEquivFinsuppFCClass_apply, TauCeti.centerToConjClasses_mk]

/-- The inverse of `centerEquivFinsuppFCClass R G` maps `Finsupp.single C r` to
`r • fcClassSumCenter R C`. -/
@[simp, grind =]
theorem centerEquivFinsuppFCClass_symm_single
    (C : {C : ConjClasses G // C.carrier.Finite}) (r : R) :
    (centerEquivFinsuppFCClass R G).symm (Finsupp.single C r) = r • fcClassSumCenter R C :=
  finsuppFCClassToCenter_single C r

variable (R G) in
/-- **Finite Conjugacy-Class Sum Basis**: for any commutative semiring `R` and arbitrary group `G`,
the family `{fcClassSumCenter R C}` indexed by finite conjugacy classes
`{C : ConjClasses G // C.carrier.Finite}` forms a canonical `R`-module basis of
`Subalgebra.center R (MonoidAlgebra R G)`. -/
noncomputable def fcClassSumBasis :
    Module.Basis {C : ConjClasses G // C.carrier.Finite} R
      (Subalgebra.center R (MonoidAlgebra R G)) :=
  Module.Basis.ofRepr (centerEquivFinsuppFCClass R G)

/-- The `C`-th vector of `fcClassSumBasis R G` is `fcClassSumCenter R C`. -/
@[simp, grind =]
theorem fcClassSumBasis_apply (C : {C : ConjClasses G // C.carrier.Finite}) :
    fcClassSumBasis R G C = fcClassSumCenter R C := by
  change (centerEquivFinsuppFCClass R G).symm (Finsupp.single C 1) = fcClassSumCenter R C
  rw [centerEquivFinsuppFCClass_symm_single, one_smul]

/-- The `C`-th coordinate of `z` in `fcClassSumBasis R G` is `TauCeti.centerToConjClasses z C.1`.
-/
@[simp, grind =]
theorem fcClassSumBasis_repr_apply (z : Subalgebra.center R (MonoidAlgebra R G))
    (C : {C : ConjClasses G // C.carrier.Finite}) :
    (fcClassSumBasis R G).repr z C = TauCeti.centerToConjClasses z C.val := by
  rfl

end CenterFCBasis

/-! ### 5. Scalar-Center Characterization and ICC Group Algebras -/

section ICCCenter

variable {R G : Type*} [CommSemiring R] [Group G]

/-- If `Group.fcCenter G = ⊥`, then the center of `MonoidAlgebra R G` consists solely of scalar
multiples of `1` (`Subalgebra.center R R[G] = ⊥`). -/
theorem center_eq_bot_of_fcCenter_eq_bot (hfc : Group.fcCenter G = ⊥) :
    Subalgebra.center R (MonoidAlgebra R G) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Algebra.mem_bot]
  refine ⟨z.coeff 1, ?_⟩
  ext g
  rw [coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_single]
  by_cases hg1 : g = 1
  · subst hg1
    simp
  · rw [Finsupp.single_eq_of_ne hg1]
    symm
    by_contra hne
    have hmem : g ∈ Group.fcCenter G :=
      PaperLib.MonoidAlgebra.support_subset_fcCenter_of_mem_center hz
        (Finsupp.mem_support_iff.mpr hne)
    rw [hfc, Subgroup.mem_bot] at hmem
    exact hg1 hmem

/-- Every infinite-conjugacy-class (`Group.IsICC`) group `G` has scalar group-algebra center
`Subalgebra.center R (MonoidAlgebra R G) = ⊥`. -/
theorem center_eq_bot_of_isICC [Group.IsICC G] :
    Subalgebra.center R (MonoidAlgebra R G) = ⊥ :=
  center_eq_bot_of_fcCenter_eq_bot (Group.isICC_iff_fcCenter_eq_bot.mp ‹Group.IsICC G›)

/-- Over a nontrivial commutative semiring `R`, `Subalgebra.center R R[G] = ⊥` if and only if
`Group.fcCenter G = ⊥`. -/
@[simp]
theorem center_eq_bot_iff_fcCenter_eq_bot [Nontrivial R] :
    Subalgebra.center R (MonoidAlgebra R G) = ⊥ ↔ Group.fcCenter G = ⊥ := by
  refine ⟨fun hbot ↦ eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr ?_,
    center_eq_bot_of_fcCenter_eq_bot⟩
  by_contra hg1
  have hmem : fcClassSum R ⟨ConjClasses.mk g, ConjClasses.finite_carrier_mk_iff.mpr hg⟩ ∈
      (⊥ : Subalgebra R (MonoidAlgebra R G)) :=
    hbot ▸ fcClassSum_mem_center R ⟨ConjClasses.mk g, ConjClasses.finite_carrier_mk_iff.mpr hg⟩
  rw [Algebra.mem_bot] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hcoeff := congrArg (fun x : MonoidAlgebra R G ↦ x.coeff g) hr
  classical
  rw [coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_single,
    Finsupp.single_eq_of_ne hg1, coeff_fcClassSum, ite_eq_left rfl] at hcoeff
  exact zero_ne_one hcoeff

/-- For a nontrivial group `G` and nontrivial commutative semiring `R`, the group algebra `R[G]`
has scalar center `Subalgebra.center R R[G] = ⊥` if and only if `G` is an ICC group. -/
theorem center_eq_bot_iff_isICC [Nontrivial G] [Nontrivial R] :
    Subalgebra.center R (MonoidAlgebra R G) = ⊥ ↔ Group.IsICC G := by
  rw [center_eq_bot_iff_fcCenter_eq_bot, Group.isICC_iff_fcCenter_eq_bot]

end ICCCenter

/-! ### 6. Domain-Authentic Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- **Finite nonabelian witness (`S₃`)**: the integral group ring `ℤ[Equiv.Perm (Fin 3)]` has a
strictly non-scalar center (`Subalgebra.center ℤ ℤ[S₃] ≠ ⊥`). -/
theorem center_perm_fin_three_ne_bot :
    Subalgebra.center ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) ≠ ⊥ := by
  rw [Ne, center_eq_bot_iff_fcCenter_eq_bot, Group.fcCenter_eq_top_of_finite]
  intro htop
  have hswap : Equiv.swap (0 : Fin 3) 1 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) :=
    htop ▸ Subgroup.mem_top _
  rw [Subgroup.mem_bot] at hswap
  have h0 := Equiv.Perm.ext_iff.mp hswap 0
  simp at h0

/-- Explicit transposition class-sum witness in `ℤ[Equiv.Perm (Fin 3)]`: the class sum of
`Equiv.swap 0 1` lies in `Subalgebra.center ℤ ℤ[S₃]` and not in the scalar subalgebra `⊥`. -/
theorem fcClassSum_swap_mem_center_and_notMem_bot :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let C : {C : ConjClasses (Equiv.Perm (Fin 3)) // C.carrier.Finite} :=
      ⟨ConjClasses.mk σ, Set.toFinite _⟩
    fcClassSum ℤ C ∈ Subalgebra.center ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) ∧
      fcClassSum ℤ C ∉ (⊥ : Subalgebra ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))) := by
  intro σ C
  refine ⟨fcClassSum_mem_center ℤ C, fun hbot ↦ ?_⟩
  rw [Algebra.mem_bot] at hbot
  obtain ⟨r, hr⟩ := hbot
  have hσ1 : σ ≠ 1 := by
    intro h
    have h0 := Equiv.Perm.ext_iff.mp h 0
    simp [σ] at h0
  have hcoeff := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) ↦ x.coeff σ) hr
  rw [coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_single,
    Finsupp.single_eq_of_ne hσ1, coeff_fcClassSum, ite_eq_left rfl] at hcoeff
  exact zero_ne_one hcoeff

/-- **Infinite ICC witness (lamplighter group `(ℤ/2ℤ) ≀ ℤ`)**: the center of the integral group
ring of `StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)` is reduced
to scalar multiples of `1`. -/
theorem center_lamplighter_eq_bot :
    Subalgebra.center ℤ
      (MonoidAlgebra ℤ
        (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ))) = ⊥ :=
  center_eq_bot_of_isICC

/-- **Hattori–Stallings separation witness on the lamplighter group**: although
`Z(ℤ[(ℤ/2ℤ) ≀ ℤ]) = ⊥`, the shift elements `SemidirectProduct.inr (Multiplicative.ofAdd 1)` and
`SemidirectProduct.inr (Multiplicative.ofAdd 2)` define nonzero and distinct cyclic classes in
`TauCeti.cyclicQuotient ℤ ℤ[(ℤ/2ℤ) ≀ ℤ]`. -/
theorem lamplighter_inr_cyclicQuotient_witness :
    let g₁ : StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ) :=
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
    let g₂ : StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ) :=
      SemidirectProduct.inr (Multiplicative.ofAdd (2 : ℤ))
    TauCeti.cyclicQuotientMk ℤ
        (MonoidAlgebra ℤ
          (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)))
        (single g₁ 1) ≠ 0 ∧
      TauCeti.cyclicQuotientMk ℤ
        (MonoidAlgebra ℤ
          (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)))
        (single g₂ 1) ≠ 0 ∧
      TauCeti.cyclicQuotientMk ℤ
        (MonoidAlgebra ℤ
          (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)))
        (single g₁ 1) ≠
      TauCeti.cyclicQuotientMk ℤ
        (MonoidAlgebra ℤ
          (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)))
        (single g₂ 1) := by
  intro g₁ g₂
  let G := StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have htr := congrArg (cyclicQuotientClassTraceEquiv ℤ G) h0
    rw [cyclicQuotientClassTraceEquiv_mk, map_zero, classTraceLinearMap_single] at htr
    exact one_ne_zero (Finsupp.single_eq_same.symm.trans
      (congrArg (fun f : ConjClasses G →₀ ℤ ↦ f (ConjClasses.mk g₁)) htr))
  · intro h0
    have htr := congrArg (cyclicQuotientClassTraceEquiv ℤ G) h0
    rw [cyclicQuotientClassTraceEquiv_mk, map_zero, classTraceLinearMap_single] at htr
    exact one_ne_zero (Finsupp.single_eq_same.symm.trans
      (congrArg (fun f : ConjClasses G →₀ ℤ ↦ f (ConjClasses.mk g₂)) htr))
  · intro heq
    have htr := congrArg (cyclicQuotientClassTraceEquiv ℤ G) heq
    rw [cyclicQuotientClassTraceEquiv_mk, cyclicQuotientClassTraceEquiv_mk,
      classTraceLinearMap_single, classTraceLinearMap_single] at htr
    have hmk : ConjClasses.mk g₁ = ConjClasses.mk g₂ := by
      classical
      by_contra hne
      have heval := congrArg (fun f : ConjClasses G →₀ ℤ ↦ f (ConjClasses.mk g₁)) htr
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at heval
      exact one_ne_zero heval
    have hconj : IsConj (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (2 : ℤ)) := by
      have hmap := SemidirectProduct.rightHom.map_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
      simpa only [g₁, g₂, SemidirectProduct.rightHom_inr] using hmap
    have heqZ : (1 : ℤ) = 2 := Multiplicative.ofAdd.injective (isConj_iff_eq.mp hconj)
    omega

end Witnesses

end MonoidAlgebra
