module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.CohomologicalUnit
public import TauCeti.CategoryTheory.AInfinity.Cohomology
public import TauCeti.CategoryTheory.AInfinity.DG.Basic
public import TauCeti.CategoryTheory.AInfinity.FullSubcategory.Basic
public import TauCeti.CategoryTheory.AInfinity.Functor.Comp
public import TauCeti.CategoryTheory.AInfinity.Functor.HomotopyCategory
public import TauCeti.CategoryTheory.AInfinity.Opposite

import TauCeti.Algebra.Module.GradedModule.Prod
import TauCeti.LinearAlgebra.TensorCoalgebra.Degenerate

/-!
# Strict and Cohomological Unitality and Permanence for `A∞` Categories and Functors

This module develops strict and cohomological units for `A∞` categories and strictly unital `A∞`
functors, proving their permanence across endomorphism `A∞` algebras, induced pullbacks along
arbitrary object maps, full subcategories, opposites, differential graded categories, and functor
compositions, together with sharpness witnesses over nontrivial commutative rings.

## Main declarations

- `TauCeti.AInfinityCategory.strictlyUnital_iff`,
  `TauCeti.AInfinityCategory.StrictUnit.cohomologicalUnits`,
  `TauCeti.AInfinityCategory.StrictlyUnital.cohomologicallyUnital`,
  `TauCeti.DGCategory.cohomologicallyUnital_toAInfinityCategory`: every strict unit family is a
  family of cohomological units, so strictly unital and differential graded categories are
  cohomologically unital.
- `TauCeti.AInfinityCategory.StrictUnit.homAlgebra`,
  `TauCeti.AInfinityCategory.CohomologicalUnits.homAlgebra`: restriction of categorical units to
  endomorphism `A∞` algebras.
- `TauCeti.AInfinityCategory.CohomologicalUnits.induced`,
  `TauCeti.AInfinityCategory.StrictUnit.induced`,
  `TauCeti.AInfinityCategory.CohomologicalUnits.op`,
  `TauCeti.AInfinityCategory.StrictUnit.op`: permanence of cohomological and strict units along
  induced pullbacks (for arbitrary object maps) and opposite categories.
- `TauCeti.AInfinityFunctor.IsStrictlyUnital`, `TauCeti.AInfinityFunctor.IsStrictlyUnital.isUnital`,
  `TauCeti.AInfinityFunctor.isStrictlyUnital_iff_component`,
  `TauCeti.AInfinityStrictFunctor.isStrictlyUnital_toAInfinityFunctor_iff`,
  `TauCeti.AInfinityFunctor.IsStrictlyUnital.comp`: strictly unital `A∞` functors and closure under
  identity and composition.
- `TauCeti.AInfinityAlgebra.acyclicTwoTermGrading`,
  `TauCeti.AInfinityAlgebra.acyclicTwoTermDiff`,
  `TauCeti.AInfinityAlgebra.acyclicTwoTerm`: reusable two-term acyclic `A∞` algebra on `R × R`
  concentrated in degrees `-1` and `0` with `m₁(a, b) = (0, a)` and `mₙ = 0` for `n ≠ 1`.
- `TauCeti.AInfinityCategory.exists_cohomologicallyUnital_not_strictlyUnital_nontrivial`: sharpness
  witness exhibiting a cohomologically unital `A∞` category admitting no strict unit over any
  nontrivial commutative ring.
- `TauCeti.AInfinityFunctor.exists_isStrictlyUnital_and_not_isStrictlyUnital_nontrivial`:
  nontriviality witness exhibiting both a strictly unital and a non-strictly-unital endofunctor of
  a strictly unital `A∞` category over any nontrivial commutative ring.

## References

* Xabier García-Martínez, Andrea Montoli, Diana Rodelo, Tim Van der Linden, *A comparison
  between weakly protomodular and protomodular objects in unital categories*, arXiv:2409.19076
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Opposite

namespace TauCeti

universe u₁ u₂ u₃ v₁ v₂ v₃ w

open GradedLinearQuiver GradedLinearQuiver.InducedQuiver ReducedTensorWords

/-! ### Multilinear Helper Lemmas on Total Morphism Modules -/

section MultilinearHelpers

variable {R : Type w} [CommRing R]

private theorem apply_eq_zero_of_domDomRestrict_eq_zero {M N : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ M) N) {x : Fin n → M} {i : Fin n} {u₀ : M}
    (hi : x i = u₀) [DecidablePred fun j : Fin n ↦ j ≠ i]
    (hrest : f.domDomRestrict (fun j ↦ j ≠ i) (fun _ ↦ u₀) = 0) : f x = 0 := by
  have hx : x = fun j ↦ if _ : j ≠ i then x j else u₀ := funext fun j ↦ by
    by_cases hj : j ≠ i
    · simp [hj]
    · rw [not_not] at hj
      subst hj
      simp [hi]
  have hval := MultilinearMap.congr_fun hrest (fun j : {j : Fin n // j ≠ i} ↦ x j.val)
  rw [MultilinearMap.domDomRestrict_apply, zero_apply] at hval
  rwa [← hx] at hval

private theorem multilinear_eq_zero_of_eq_homInclusion {Q : Type u₁}
    [GradedLinearQuiver.{u₁, v₁, w} R Q] {N : Type*} [AddCommMonoid N] [Module R N] {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R Q) N)
    {U : Q} {u : homModule (R := R) U U} {x : Fin n → TotalHom R Q} {i : Fin n}
    (hi : x i = homInclusion U U u)
    (h : ∀ (s t : Fin n → Q) (g : ∀ j, homModule (R := R) (s j) (t j)),
      homInclusion (s i) (t i) (g i) = homInclusion U U u →
        f (fun j ↦ homInclusion (s j) (t j) (g j)) = 0) :
    f x = 0 := by
  classical
  refine apply_eq_zero_of_domDomRestrict_eq_zero f hi ?_
  refine MultilinearMap.directSum_ext fun p ↦ MultilinearMap.ext fun y ↦ ?_
  rw [MultilinearMap.compLinearMap_apply, MultilinearMap.domDomRestrict_apply,
    MultilinearMap.zero_compLinearMap, zero_apply]
  let s : Fin n → Q := fun j ↦ if hj : j ≠ i then (p ⟨j, hj⟩).1 else U
  let t : Fin n → Q := fun j ↦ if hj : j ≠ i then (p ⟨j, hj⟩).2 else U
  let v : Fin n → TotalHom R Q := fun j ↦
    if hj : j ≠ i then
      DirectSum.lof R (Q × Q) (fun q ↦ homModule (R := R) q.1 q.2) (p ⟨j, hj⟩) (y ⟨j, hj⟩)
    else homInclusion U U u
  have hv : ∀ j : Fin n, v j ∈ LinearMap.range (homInclusion (R := R) (s j) (t j)) := fun j ↦ by
    by_cases hj : j ≠ i
    · have hvj : v j = homInclusion (p ⟨j, hj⟩).1 (p ⟨j, hj⟩).2 (y ⟨j, hj⟩) := by
        dsimp only [v]
        rw [dite_eq_left hj, ← homInclusion_eq_lof]
      rw [hvj, show s j = (p ⟨j, hj⟩).1 from dite_eq_left hj,
        show t j = (p ⟨j, hj⟩).2 from dite_eq_left hj]
      exact LinearMap.mem_range_self _ _
    · rw [show v j = homInclusion U U u from dite_eq_right hj,
        show s j = U from dite_eq_right hj, show t j = U from dite_eq_right hj]
      exact LinearMap.mem_range_self _ _
  have hv_eq : v = fun j ↦ homInclusion (s j) (t j) (hv j).choose :=
    funext fun j ↦ (hv j).choose_spec.symm
  change f v = 0
  rw [hv_eq]
  exact h s t (fun j ↦ (hv j).choose) ((hv i).choose_spec.trans (by simp [v]))

private theorem pathCompatible_eq_zero_of_eq_homInclusion {Q : Type u₁} {Q' : Type u₂}
    [GradedLinearQuiver.{u₁, v₁, w} R Q] [GradedLinearQuiver.{u₂, v₂, w} R Q'] {φ : Q → Q'}
    {n : ℕ} {f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R Q) (TotalHom R Q')}
    (hf : IsPathCompatible φ f) {U : Q} {u : homModule (R := R) U U}
    {x : Fin n → TotalHom R Q} {i : Fin n} (hi : x i = homInclusion U U u)
    (hchain : ∀ (X : Fin (n + 1) → Q)
      (g : ∀ j : Fin n, homModule (R := R) (X j.rev.castSucc) (X j.rev.succ)),
        homInclusion (X i.rev.castSucc) (X i.rev.succ) (g i) = homInclusion U U u →
          f (fun j ↦ homInclusion (X j.rev.castSucc) (X j.rev.succ) (g j)) = 0) :
    f x = 0 := by
  refine multilinear_eq_zero_of_eq_homInclusion f hi fun s t g hgi ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos i).ne'
  by_cases hc : ∀ k : Fin m, t k.succ = s k.castSucc
  · let X : Fin (m + 2) → Q := Fin.snoc (fun k ↦ s k.rev) (t 0)
    have hsX : s = fun j ↦ X j.rev.castSucc := funext fun j ↦ by simp [X]
    have htX : t = fun j ↦ X j.rev.succ := funext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [X]
      | succ k => simp [X, Fin.rev_succ, Fin.succ_castSucc, -Fin.castSucc_succ, hc]
    have hgX : ∀ j : Fin (m + 1), homInclusion (s j) (t j) (g j) ∈
        LinearMap.range (homInclusion (R := R) (X j.rev.castSucc) (X j.rev.succ)) := fun j ↦ by
      rw [← congrFun hsX j, ← congrFun htX j]
      exact LinearMap.mem_range_self _ _
    have hfun : (fun j ↦ homInclusion (s j) (t j) (g j)) =
        fun j ↦ homInclusion (X j.rev.castSucc) (X j.rev.succ) (hgX j).choose :=
      funext fun j ↦ (hgX j).choose_spec.symm
    rw [hfun]
    exact hchain X (fun j ↦ (hgX j).choose) ((hgX i).choose_spec.trans hgi)
  · push Not at hc
    obtain ⟨k, hne⟩ := hc
    exact hf.eq_zero_of_ne s t g k.castSucc k.succ (by simp) hne

end MultilinearHelpers

/-! ### Part 1: Strict versus Cohomological Units and Permanence across Constructions -/

namespace AInfinityCategory

section Units

variable {R : Type w} [CommRing R] {C : Type u₁} [GradedLinearQuiver.{u₁, v₁, w} R C]
  {𝒞 : AInfinityCategory R C} {e : ∀ X : C, homModule (R := R) X X}

/-- An `A∞` category is strictly unital if and only if it admits a family of strict identities. -/
theorem strictlyUnital_iff (𝒞 : AInfinityCategory R C) :
    𝒞.StrictlyUnital ↔ ∃ e : ∀ X : C, homModule (R := R) X X, 𝒞.StrictUnit e :=
  Iff.rfl

/-- Every family of strict units in an `A∞` category is a family of cohomological units. -/
theorem StrictUnit.cohomologicalUnits (h : 𝒞.StrictUnit e) : 𝒞.CohomologicalUnits e where
  cycle X := 𝒞.mem_homCyclesZero.mpr ⟨h.degree_zero X, h.homDifferential_eq_zero X⟩
  left_unit X Y f _ := by rw [h.binary_left, sub_self]; exact zero_mem _
  right_unit X Y f _ := by rw [h.binary_right, sub_self]; exact zero_mem _

/-- Every strictly unital `A∞` category is cohomologically unital. -/
theorem StrictlyUnital.cohomologicallyUnital (h : 𝒞.StrictlyUnital) :
    𝒞.CohomologicallyUnital :=
  let ⟨e, he⟩ := h; 𝒞.cohomologicallyUnital_iff.mpr ⟨e, he.cohomologicalUnits⟩

private theorem homAlgebra_m_two (𝒞 : AInfinityCategory R C) (X : C)
    (a b : homModule (R := R) X X) :
    (𝒞.homAlgebra X X).m 2 ![a, b] = 𝒞.comp X X X a b :=
  homInclusion_injective X X <| by
    rw [𝒞.homInclusion_m_homAlgebra, 𝒞.homInclusion_comp]
    exact congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)

/-- Restricting a family of strict units of `𝒞` to an object `X` yields a strict unit of the
endomorphism `A∞` algebra `𝒞.homAlgebra X X`. -/
theorem StrictUnit.homAlgebra (h : 𝒞.StrictUnit e) (X : C) :
    (𝒞.homAlgebra X X).StrictUnit (e X) where
  degree_zero := 𝒞.homAlgebra_grading X X ▸ h.degree_zero X
  binary_left f := (homAlgebra_m_two 𝒞 X (e X) f).trans (h.binary_left X X f)
  binary_right f := (homAlgebra_m_two 𝒞 X f (e X)).trans (h.binary_right X X f)
  higher n hn x := fun ⟨i, hi⟩ ↦ homInclusion_injective X X <| by
    rw [𝒞.homInclusion_m_homAlgebra, map_zero]
    exact h.m_eq_zero_of_eq_unit hn _ (X := X) (i := i) (by rw [hi])

/-- Restricting a family of cohomological units of `𝒞` to an object `X` yields a cohomological unit
of the endomorphism `A∞` algebra `𝒞.homAlgebra X X`. -/
theorem CohomologicalUnits.homAlgebra (h : 𝒞.CohomologicalUnits e) (X : C) :
    (𝒞.homAlgebra X X).CohomologicalUnit (e X) where
  degree_zero := 𝒞.homAlgebra_grading X X ▸ (𝒞.mem_homCyclesZero.mp (h.cycle X)).1
  cycle := 𝒞.mem_homAlgebra_cycles.mpr (𝒞.mem_homCyclesZero.mp (h.cycle X)).2
  left_unit f hf := by
    rw [𝒞.homAlgebra_boundaries, homAlgebra_m_two]
    exact h.left_unit X X f (𝒞.mem_homAlgebra_cycles.mp hf)
  right_unit f hf := by
    rw [𝒞.homAlgebra_boundaries, homAlgebra_m_two]
    exact h.right_unit X X f (𝒞.mem_homAlgebra_cycles.mp hf)

end Units

section Induced

variable {R : Type w} [CommRing R] {C : Type u₁} [GradedLinearQuiver.{u₁, v₁, w} R C]
  {D : Type u₂} {𝒞 : AInfinityCategory R C} {e : ∀ X : C, homModule (R := R) X X}

/-- Closed degree-zero morphisms of an induced `A∞` category coincide with those of the ambient
category between the images of the objects. -/
@[simp]
theorem homCyclesZero_induced (𝒞 : AInfinityCategory R C) (F : D → C)
    (X Y : InducedQuiver C F) :
    (𝒞.induced F).homCyclesZero X Y = 𝒞.homCyclesZero (F X.obj) (F Y.obj) := by
  ext f
  simp [InducedQuiver.grading_eq]

/-- Exact morphisms of an induced `A∞` category coincide with those of the ambient category between
the images of the objects. -/
@[simp]
theorem range_homDifferential_induced (𝒞 : AInfinityCategory R C) (F : D → C)
    (X Y : InducedQuiver C F) :
    LinearMap.range ((𝒞.induced F).homDifferential X Y) =
      LinearMap.range (𝒞.homDifferential (F X.obj) (F Y.obj)) := by
  congr 1
  exact LinearMap.ext (𝒞.homDifferential_induced F X Y)

/-- Along any map of objects `F : D → C`, a family of cohomological units of `𝒞` pulls back to a
family of cohomological units of `𝒞.induced F`. -/
theorem CohomologicalUnits.induced (h : 𝒞.CohomologicalUnits e) (F : D → C) :
    (𝒞.induced F).CohomologicalUnits (fun X ↦ e (F X.obj)) where
  cycle X := by simpa using h.cycle (F X.obj)
  left_unit X Y f hf := by simpa using h.left_unit (F X.obj) (F Y.obj) f (by simpa using hf)
  right_unit X Y f hf := by simpa using h.right_unit (F X.obj) (F Y.obj) f (by simpa using hf)

/-- Along any map of objects `F : D → C`, the `A∞` category induced from a cohomologically unital
`A∞` category is cohomologically unital. -/
theorem CohomologicallyUnital.induced (h : 𝒞.CohomologicallyUnital) (F : D → C) :
    (𝒞.induced F).CohomologicallyUnital :=
  let ⟨_, he⟩ := 𝒞.cohomologicallyUnital_iff.mp h
  (𝒞.induced F).cohomologicallyUnital_iff.mpr ⟨_, he.induced F⟩

/-- Along any map of objects `F : D → C`, a family of strict units of `𝒞` pulls back to a family of
strict units of `𝒞.induced F`. -/
theorem StrictUnit.induced (h : 𝒞.StrictUnit e) (F : D → C) :
    (𝒞.induced F).StrictUnit (fun X ↦ e (F X.obj)) where
  degree_zero X := h.degree_zero (F X.obj)
  binary_left X Y f := (𝒞.comp_induced F X Y Y _ f).trans (h.binary_left (F X.obj) (F Y.obj) f)
  binary_right X Y f := (𝒞.comp_induced F X X Y f _).trans (h.binary_right (F X.obj) (F Y.obj) f)
  higher n hn x := by
    rintro ⟨i, U, hi⟩
    refine pathCompatible_eq_zero_of_eq_homInclusion ((𝒞.induced F).isPathCompatible_m n) hi
      fun X g hgi ↦ ?_
    rw [𝒞.induced_m_homInclusion F X g]
    have hzero : 𝒞.m n (fun j ↦ homInclusion (F (X j.rev.castSucc).obj) (F (X j.rev.succ).obj)
        (g j)) = 0 := by
      refine h.m_eq_zero_of_eq_unit hn _ (i := i) (X := F U.obj) ?_
      simpa only [totalHomMap_homInclusion] using congrArg (totalHomMap R F) hgi
    rw [hzero, map_zero, map_zero]

/-- Along any map of objects `F : D → C`, the `A∞` category induced from a strictly unital `A∞`
category is strictly unital. -/
theorem StrictlyUnital.induced (h : 𝒞.StrictlyUnital) (F : D → C) :
    (𝒞.induced F).StrictlyUnital :=
  let ⟨_, he⟩ := h; ⟨_, he.induced F⟩

/-- A family of strict units restricts to any full `A∞` subcategory. -/
theorem StrictUnit.fullSubcategory (h : 𝒞.StrictUnit e) (P : C → Prop) :
    (𝒞.fullSubcategory P).StrictUnit (fun X ↦ e X.obj) :=
  h.induced Subtype.val

/-- Every full `A∞` subcategory of a strictly unital `A∞` category is strictly unital. -/
theorem StrictlyUnital.fullSubcategory (h : 𝒞.StrictlyUnital) (P : C → Prop) :
    (𝒞.fullSubcategory P).StrictlyUnital :=
  h.induced Subtype.val

end Induced

section Opposite

variable {R : Type w} [CommRing R] {C : Type u₁} [GradedLinearQuiver.{u₁, v₁, w} R C]
  {𝒞 : AInfinityCategory R C} {e : ∀ X : C, homModule (R := R) X X}

/-- Closed degree-zero morphisms in `𝒞.op` from `op Y` to `op X` coincide with closed degree-zero
morphisms in `𝒞` from `X` to `Y`. -/
@[simp]
theorem homCyclesZero_op (𝒞 : AInfinityCategory R C) (X Y : C) :
    𝒞.op.homCyclesZero (Opposite.op Y) (Opposite.op X) = 𝒞.homCyclesZero X Y := by
  ext f
  simp

/-- Exact morphisms in `𝒞.op` from `op Y` to `op X` coincide with exact morphisms in `𝒞` from `X`
to `Y`. -/
@[simp]
theorem range_homDifferential_op (𝒞 : AInfinityCategory R C) (X Y : C) :
    LinearMap.range (𝒞.op.homDifferential (Opposite.op Y) (Opposite.op X)) =
      LinearMap.range (𝒞.homDifferential X Y) := by
  congr 1
  exact LinearMap.ext (𝒞.homDifferential_op X Y)

private theorem comp_op_of_mem_zero_left {X Y Z : C} {f : homModule (R := R) X Y}
    (hf : f ∈ (grading (R := R) X Y).piece 0) (g : homModule (R := R) Y Z) :
    𝒞.op.comp (Opposite.op Z) (Opposite.op Y) (Opposite.op X) f g = 𝒞.comp X Y Z g f := by
  have hlin : 𝒞.op.comp (Opposite.op Z) (Opposite.op Y) (Opposite.op X) f =
      (𝒞.comp X Y Z).flip f :=
    (grading (R := R) Y Z).linearMap_ext fun q y hy ↦ by
      rw [LinearMap.flip_apply, 𝒞.comp_op hf hy, zero_mul, negOnePowCast_zero, one_smul]
  exact LinearMap.congr_fun hlin g

private theorem comp_op_of_mem_zero_right {X Y Z : C} (f : homModule (R := R) X Y)
    {g : homModule (R := R) Y Z} (hg : g ∈ (grading (R := R) Y Z).piece 0) :
    𝒞.op.comp (Opposite.op Z) (Opposite.op Y) (Opposite.op X) f g = 𝒞.comp X Y Z g f := by
  have hlin : (𝒞.op.comp (Opposite.op Z) (Opposite.op Y) (Opposite.op X)).flip g =
      𝒞.comp X Y Z g :=
    (grading (R := R) X Y).linearMap_ext fun p x hx ↦ by
      rw [LinearMap.flip_apply, 𝒞.comp_op hx hg, mul_zero, negOnePowCast_zero, one_smul]
  exact LinearMap.congr_fun hlin f

/-- A family of cohomological units of `𝒞` gives a family of cohomological units of `𝒞.op`. -/
theorem CohomologicalUnits.op (h : 𝒞.CohomologicalUnits e) :
    𝒞.op.CohomologicalUnits (fun X ↦ e X.unop) where
  cycle X := by induction X with | op X => exact (𝒞.homCyclesZero_op X X).symm ▸ h.cycle X
  left_unit X Y f hf := by
    induction X with | op X =>
    induction Y with | op Y =>
    rw [comp_op_of_mem_zero_left (𝒞 := 𝒞) (X := Y) (Y := Y) (Z := X)
      (𝒞.mem_homCyclesZero.mp (h.cycle Y)).1 f, range_homDifferential_op]
    exact h.right_unit Y X f (by simpa using hf)
  right_unit X Y f hf := by
    induction X with | op X =>
    induction Y with | op Y =>
    rw [comp_op_of_mem_zero_right (𝒞 := 𝒞) (X := Y) (Y := X) (Z := X) f
      (𝒞.mem_homCyclesZero.mp (h.cycle X)).1, range_homDifferential_op]
    exact h.left_unit Y X f (by simpa using hf)

/-- A family of cohomological units of `𝒞.op` gives a family of cohomological units of `𝒞`. -/
theorem CohomologicalUnits.of_op {e' : ∀ X : Cᵒᵖ, homModule (R := R) X X}
    (h : 𝒞.op.CohomologicalUnits e') :
    𝒞.CohomologicalUnits (fun X ↦ e' (Opposite.op X)) where
  cycle X := by simpa using h.cycle (Opposite.op X)
  left_unit X Y f hf := by
    have hr := h.right_unit (Opposite.op Y) (Opposite.op X) f (by simpa using hf)
    rwa [comp_op_of_mem_zero_right (𝒞 := 𝒞) (X := X) (Y := Y) (Z := Y) f
      ((𝒞.op.mem_homCyclesZero).mp (h.cycle (Opposite.op Y))).1, range_homDifferential_op] at hr
  right_unit X Y f hf := by
    have hl := h.left_unit (Opposite.op Y) (Opposite.op X) f (by simpa using hf)
    rwa [comp_op_of_mem_zero_left (𝒞 := 𝒞) (X := X) (Y := X) (Z := Y)
      ((𝒞.op.mem_homCyclesZero).mp (h.cycle (Opposite.op X))).1 f, range_homDifferential_op] at hl

/-- `e` is a family of cohomological units of `𝒞` if and only if `fun X ↦ e X.unop` is a family of
cohomological units of `𝒞.op`. -/
@[simp]
theorem cohomologicalUnits_op_iff :
    𝒞.op.CohomologicalUnits (fun X ↦ e X.unop) ↔ 𝒞.CohomologicalUnits e :=
  ⟨CohomologicalUnits.of_op, CohomologicalUnits.op⟩

/-- The opposite `A∞` category `𝒞.op` is cohomologically unital if and only if `𝒞` is. -/
@[simp]
theorem cohomologicallyUnital_op_iff (𝒞 : AInfinityCategory R C) :
    𝒞.op.CohomologicallyUnital ↔ 𝒞.CohomologicallyUnital := by
  rw [cohomologicallyUnital_iff, cohomologicallyUnital_iff]
  exact ⟨fun ⟨_, he'⟩ ↦ ⟨_, he'.of_op⟩, fun ⟨_, he⟩ ↦ ⟨_, he.op⟩⟩

/-- A family of strict units of `𝒞` gives a family of strict units of `𝒞.op`. -/
theorem StrictUnit.op (h : 𝒞.StrictUnit e) :
    𝒞.op.StrictUnit (fun X ↦ e X.unop) where
  degree_zero X := h.degree_zero X.unop
  binary_left X Y f := by
    induction X with | op X =>
    induction Y with | op Y =>
    rw [comp_op_of_mem_zero_left (𝒞 := 𝒞) (X := Y) (Y := Y) (Z := X) (h.degree_zero Y) f]
    exact h.binary_right Y X f
  binary_right X Y f := by
    induction X with | op X =>
    induction Y with | op Y =>
    rw [comp_op_of_mem_zero_right (𝒞 := 𝒞) (X := Y) (Y := X) (Z := X) f (h.degree_zero X)]
    exact h.binary_left Y X f
  higher n hn x := by
    rintro ⟨i, U, hi⟩
    classical
    refine apply_eq_zero_of_domDomRestrict_eq_zero (𝒞.op.m n) hi ?_
    refine InternalGrading.multilinearMap_ext (fun _ ↦ totalGrading R Cᵒᵖ) fun d y hy ↦ ?_
    rw [MultilinearMap.domDomRestrict_apply, zero_apply]
    let deg : ℕ → ℤ := fun k ↦
      if hk : k < n then (if hki : (⟨k, hk⟩ : Fin n) ≠ i then d ⟨⟨k, hk⟩, hki⟩ else 0) else 0
    rw [𝒞.op_m_apply deg _ fun j ↦ by
      by_cases hj : j = i
      · subst hj
        have hdeg : homInclusion U U (e U.unop) ∈ (totalGrading R Cᵒᵖ).piece 0 := by
          rw [homInclusion_mem_totalGrading_piece_iff]
          exact h.degree_zero U.unop
        simpa [deg] using hdeg
      · simpa [deg, hj] using hy ⟨j, hj⟩]
    rw [h.m_eq_zero_of_eq_unit hn _ (i := i.rev) (X := U.unop)
      (by simp [opTotalHomEquiv_symm_homInclusion]), map_zero, smul_zero]

/-- A family of strict units of `𝒞.op` gives a family of strict units of `𝒞`. -/
theorem StrictUnit.of_op {e' : ∀ X : Cᵒᵖ, homModule (R := R) X X}
    (h : 𝒞.op.StrictUnit e') :
    𝒞.StrictUnit (fun X ↦ e' (Opposite.op X)) where
  degree_zero X := h.degree_zero (Opposite.op X)
  binary_left X Y f := by
    have hr := h.binary_right (Opposite.op Y) (Opposite.op X) f
    rwa [comp_op_of_mem_zero_right (𝒞 := 𝒞) (X := X) (Y := Y) (Z := Y) f
      (h.degree_zero (Opposite.op Y))] at hr
  binary_right X Y f := by
    have hl := h.binary_left (Opposite.op Y) (Opposite.op X) f
    rwa [comp_op_of_mem_zero_left (𝒞 := 𝒞) (X := X) (Y := X) (Z := Y)
      (h.degree_zero (Opposite.op X)) f] at hl
  higher n hn x := by
    rintro ⟨i, U, hi⟩
    classical
    let u₀ : TotalHom R C := homInclusion U U (e' (Opposite.op U))
    have hu₀ : u₀ ∈ (totalGrading R C).piece 0 :=
      (homInclusion_mem_totalGrading_piece_iff _ _).mpr (h.degree_zero (Opposite.op U))
    refine apply_eq_zero_of_domDomRestrict_eq_zero (𝒞.m n) hi ?_
    refine InternalGrading.multilinearMap_ext (fun _ ↦ totalGrading R C) fun d y hy ↦ ?_
    rw [MultilinearMap.domDomRestrict_apply, zero_apply]
    let z : Fin n → TotalHom R C := fun j ↦ if hj : j ≠ i then y ⟨j, hj⟩ else u₀
    let deg : ℕ → ℤ := fun k ↦
      if hk : k < n then (if hki : (⟨k, hk⟩ : Fin n) ≠ i then d ⟨⟨k, hk⟩, hki⟩ else 0) else 0
    let zop : Fin n → TotalHom R Cᵒᵖ := fun j ↦ opTotalHomEquiv R C (z j.rev)
    let degRev : ℕ → ℤ := fun k ↦ deg (n - 1 - k)
    have hzop : ∀ j : Fin n, zop j ∈ (totalGrading R Cᵒᵖ).piece (degRev j) := fun j ↦ by
      rw [opTotalHomEquiv_mem_totalGrading_piece_iff]
      change z j.rev ∈ (totalGrading R C).piece (deg (n - 1 - j))
      rw [show n - 1 - (j : ℕ) = (j.rev : ℕ) by rw [Fin.val_rev]; omega]
      by_cases hj : j.rev ≠ i
      · rw [show deg j.rev = d ⟨j.rev, hj⟩ from
          (dite_eq_left j.rev.isLt).trans (dite_eq_left hj)]
        dsimp only [z]; rw [dite_eq_left hj]; exact hy ⟨j.rev, hj⟩
      · rw [show deg j.rev = 0 from (dite_eq_left j.rev.isLt).trans (dite_eq_right hj)]
        dsimp only [z]; rw [dite_eq_right hj]; exact hu₀
    have hop := 𝒞.op_m_apply degRev zop hzop
    have hop_zero : 𝒞.op.m n zop = 0 := by
      refine h.m_eq_zero_of_eq_unit hn zop (i := i.rev) (X := Opposite.op U) ?_
      dsimp only [zop, z, u₀]
      rw [Fin.rev_rev, dite_eq_right (not_not.mpr rfl), opTotalHomEquiv_homInclusion]
    rw [hop_zero, show (fun j : Fin n ↦ (opTotalHomEquiv R C).symm (zop j.rev)) = z from
      funext fun j ↦ by simp [zop]] at hop
    exact (opTotalHomEquiv R C).injective
      (((negOnePowCast_smul_eq_zero_iff (R := R) _ _).mp hop.symm).trans (map_zero _).symm)

/-- `e` is a family of strict units of `𝒞` if and only if `fun X ↦ e X.unop` is a family of strict
units of `𝒞.op`. -/
@[simp]
theorem strictUnit_op_iff :
    𝒞.op.StrictUnit (fun X ↦ e X.unop) ↔ 𝒞.StrictUnit e :=
  ⟨StrictUnit.of_op, StrictUnit.op⟩

/-- The opposite `A∞` category `𝒞.op` is strictly unital if and only if `𝒞` is. -/
@[simp]
theorem strictlyUnital_op_iff (𝒞 : AInfinityCategory R C) :
    𝒞.op.StrictlyUnital ↔ 𝒞.StrictlyUnital :=
  ⟨fun ⟨_, he'⟩ ↦ ⟨_, he'.of_op⟩, fun ⟨_, he⟩ ↦ ⟨_, he.op⟩⟩

end Opposite

end AInfinityCategory

namespace DGCategory

variable (R : Type v₁) [CommRing R] (C : Type u₁) [DGCategory R C]

/-- The identities of a differential graded category form a family of cohomological units of its
associated `A∞` category. -/
theorem cohomologicalUnits_toAInfinityCategory :
    (toAInfinityCategory R C).CohomologicalUnits fun X ↦ homLof X X 0 (dgId R X) :=
  (strictUnit_toAInfinityCategory (R := R) (C := C)).cohomologicalUnits

/-- The `A∞` category associated to any differential graded category is cohomologically unital. -/
theorem cohomologicallyUnital_toAInfinityCategory :
    (toAInfinityCategory R C).CohomologicallyUnital :=
  (strictlyUnital_toAInfinityCategory (R := R) (C := C)).cohomologicallyUnital

end DGCategory

/-! ### Part 2: Strictly Unital and Cohomologically Unital `A∞` Functors -/

namespace AInfinityFunctor

section StrictlyUnital

variable {R : Type w} [CommRing R]
  {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [GradedLinearQuiver.{u₁, v₁, w} R C]
  [GradedLinearQuiver.{u₂, v₂, w} R D] [GradedLinearQuiver.{u₃, v₃, w} R E]
  {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D} {𝒟 : AInfinityCategory R E}

private def IsStrictlyUnitalAux (ℱ : AInfinityFunctor ℬ 𝒞)
    (eB : ∀ X : C, homModule (R := R) X X) (eC : ∀ Y : D, homModule (R := R) Y Y) : Prop :=
  (∀ X : C, ℱ.map X X (eB X) = eC (ℱ.obj X)) ∧
    ∀ ⦃n : ℕ⦄, n ≠ 1 → ∀ (x : Fin n → TotalHom R C),
      (∃ i U, x i = homInclusion U U (eB U)) → ℱ.toAInfinityHom.component n x = 0

/-- An `A∞` functor `ℱ : ℬ ⟶ 𝒞` is **strictly unital** with respect to strict unit families
`hB : ℬ.StrictUnit eB` and `hC : 𝒞.StrictUnit eC` if its arity-one Hom maps carry each `eB X` to
`eC (ℱ.obj X)` and every total component of arity `n ≠ 1` vanishes whenever one of its inputs is an
included strict unit `homInclusion U U (eB U)`. -/
def IsStrictlyUnital (ℱ : AInfinityFunctor ℬ 𝒞)
    {eB : ∀ X : C, homModule (R := R) X X} {eC : ∀ Y : D, homModule (R := R) Y Y} :=
  fun (_ : ℬ.StrictUnit eB) (_ : 𝒞.StrictUnit eC) ↦ IsStrictlyUnitalAux ℱ eB eC

/-- Defining characterization of `TauCeti.AInfinityFunctor.IsStrictlyUnital`. -/
theorem isStrictlyUnital_def (ℱ : AInfinityFunctor ℬ 𝒞)
    {eB : ∀ X : C, homModule (R := R) X X} {eC : ∀ Y : D, homModule (R := R) Y Y}
    (hB : ℬ.StrictUnit eB) (hC : 𝒞.StrictUnit eC) :
    ℱ.IsStrictlyUnital hB hC ↔
      (∀ X : C, ℱ.map X X (eB X) = eC (ℱ.obj X)) ∧
        ∀ ⦃n : ℕ⦄, n ≠ 1 → ∀ (x : Fin n → TotalHom R C),
          (∃ i U, x i = homInclusion U U (eB U)) → ℱ.toAInfinityHom.component n x = 0 :=
  Iff.rfl

namespace IsStrictlyUnital

variable {ℱ : AInfinityFunctor ℬ 𝒞}
  {eB : ∀ X : C, homModule (R := R) X X} {eC : ∀ Y : D, homModule (R := R) Y Y}
  {hB : ℬ.StrictUnit eB} {hC : 𝒞.StrictUnit eC}

/-- The arity-one Hom map of a strictly unital `A∞` functor sends each source strict unit `eB X` to
`eC (ℱ.obj X)`. -/
theorem map_unit (hℱ : ℱ.IsStrictlyUnital hB hC) (X : C) :
    ℱ.map X X (eB X) = eC (ℱ.obj X) :=
  hℱ.1 X

/-- Every total component of arity `n ≠ 1` of a strictly unital `A∞` functor vanishes on tuples
containing an included source strict unit. -/
theorem toAInfinityHom_component_eq_zero (hℱ : ℱ.IsStrictlyUnital hB hC) {n : ℕ} (hn : n ≠ 1)
    (x : Fin n → TotalHom R C) (hx : ∃ i U, x i = homInclusion U U (eB U)) :
    ℱ.toAInfinityHom.component n x = 0 :=
  hℱ.2 hn x hx

/-- Every path component of arity `n ≠ 1` of a strictly unital `A∞` functor vanishes along any
composable string `X : Fin (n + 1) → C` when one input is an included strict unit. -/
theorem component_eq_zero (hℱ : ℱ.IsStrictlyUnital hB hC) {n : ℕ} (hn : n ≠ 1)
    (X : Fin (n + 1) → C)
    (f : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ))
    {i : Fin n} {U : C}
    (hi : homInclusion (X i.rev.castSucc) (X i.rev.succ) (f i) = homInclusion U U (eB U)) :
    ℱ.component X f = 0 := by
  apply homInclusion_injective (C := InducedQuiver D ℱ.obj) ⟨X 0⟩ ⟨X (Fin.last n)⟩
  rw [ℱ.homInclusion_component, map_zero]
  exact hℱ.toAInfinityHom_component_eq_zero hn _ ⟨i, U, hi⟩

/-- Every strictly unital `A∞` functor is cohomologically unital. -/
theorem isUnital (hℱ : ℱ.IsStrictlyUnital hB hC) : ℱ.IsUnital := by
  rw [ℱ.isUnital_iff hB.cohomologicalUnits hC.cohomologicalUnits]
  intro X
  rw [hℱ.map_unit X, sub_self]
  exact zero_mem _

end IsStrictlyUnital

/-- Characterization of strict unitality of `ℱ` in terms of its unary Hom maps on strict units and
vanishing of higher path components `ℱ.component X` along composable object strings. -/
theorem isStrictlyUnital_iff_component (ℱ : AInfinityFunctor ℬ 𝒞)
    {eB : ∀ X : C, homModule (R := R) X X} {eC : ∀ Y : D, homModule (R := R) Y Y}
    (hB : ℬ.StrictUnit eB) (hC : 𝒞.StrictUnit eC) :
    ℱ.IsStrictlyUnital hB hC ↔
      (∀ X : C, ℱ.map X X (eB X) = eC (ℱ.obj X)) ∧
        ∀ ⦃n : ℕ⦄, n ≠ 1 → ∀ (X : Fin (n + 1) → C)
          (f : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ))
          (i : Fin n) (U : C),
            homInclusion (X i.rev.castSucc) (X i.rev.succ) (f i) = homInclusion U U (eB U) →
              ℱ.component X f = 0 := by
  refine ⟨fun hℱ ↦ ⟨hℱ.map_unit, fun n hn X f i U hi ↦ hℱ.component_eq_zero hn X f hi⟩, ?_⟩
  rintro ⟨hmap, hcomp⟩
  refine ⟨hmap, fun n hn x ⟨i, U, hi⟩ ↦ ?_⟩
  refine pathCompatible_eq_zero_of_eq_homInclusion (ℱ.isPathCompatible_component n) hi
    fun X g hgi ↦ ?_
  rw [← ℱ.homInclusion_component X g, hcomp hn X g i U hgi, map_zero]

/-- The identity `A∞` functor is strictly unital with respect to any strict unit family. -/
@[simp]
theorem isStrictlyUnital_id {eB : ∀ X : C, homModule (R := R) X X} (hB : ℬ.StrictUnit eB) :
    (AInfinityFunctor.id ℬ).IsStrictlyUnital hB hB := by
  refine ⟨fun X ↦ id_map_apply ℬ (eB X), fun n hn x _ ↦ ?_⟩
  change ((AInfinityStrictFunctor.id ℬ).totalHom.toAInfinityHom.component n) x = 0
  rw [AInfinityStrictHom.component_toAInfinityHom_eq_zero _ hn, zero_apply]

private theorem taylor_of_tprod_eq_component_twist {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ℳ : AInfinityAlgebra R M} {𝒩 : AInfinityAlgebra R N}
    (f : AInfinityHom ℳ 𝒩) (n : {n : ℕ // 0 < n}) (x : Fin n.val → M) :
    f.taylor (of R M n (PiTensorProduct.tprod R x)) =
      f.component n.val fun i ↦ ℳ.grading.koszulTwist ((n.val : ℤ) - 1 - i) (x i) := by
  rw [f.component_apply n.val n.property]
  simp only [InternalGrading.koszulTwist_koszulTwist]

private theorem IsStrictlyUnital.taylor_of_tprod_eq_zero
    {ℱ : AInfinityFunctor ℬ 𝒞}
    {eB : ∀ X : C, homModule (R := R) X X} {eC : ∀ Y : D, homModule (R := R) Y Y}
    {hB : ℬ.StrictUnit eB} {hC : 𝒞.StrictUnit eC}
    (hℱ : ℱ.IsStrictlyUnital hB hC) (U : C)
    (n : {n : ℕ // 0 < n}) (hn : n.val ≠ 1) (x : Fin n.val → TotalHom R C)
    (hx : ∃ i, x i = homInclusion U U (eB U)) :
    ℱ.toAInfinityHom.taylor (of R _ n (PiTensorProduct.tprod R x)) = 0 := by
  rw [taylor_of_tprod_eq_component_twist]
  obtain ⟨i, hi⟩ := hx
  have hdeg : homInclusion U U (eB U) ∈ ℬ.toAInfinityAlgebra.grading.piece 0 := by
    rw [ℬ.grading_eq, homInclusion_mem_totalGrading_piece_iff]; exact hB.degree_zero U
  exact hℱ.toAInfinityHom_component_eq_zero hn _
    ⟨i, U, by rw [hi, ℬ.toAInfinityAlgebra.grading.koszulTwist_apply_of_mem_zero hdeg]⟩

private theorem IsStrictlyUnital.inducedHom_taylor_of_tprod_eq_zero
    {𝒢 : AInfinityFunctor 𝒞 𝒟} {ℱ : AInfinityFunctor ℬ 𝒞}
    {eC : ∀ Y : D, homModule (R := R) Y Y} {eD : ∀ Z : E, homModule (R := R) Z Z}
    {hC : 𝒞.StrictUnit eC} {hD : 𝒟.StrictUnit eD}
    (h𝒢 : 𝒢.IsStrictlyUnital hC hD) (U : C)
    (n : {n : ℕ // 0 < n}) (hn : n.val ≠ 1) (x : Fin n.val → TotalHom R (InducedQuiver D ℱ.obj))
    (hx : ∃ i, x i =
      homInclusion (R := R) (C := InducedQuiver D ℱ.obj) ⟨U⟩ ⟨U⟩ (eC (ℱ.obj U))) :
    (𝒢.inducedHom ℱ.obj).taylor (of R _ n (PiTensorProduct.tprod R x)) = 0 := by
  rw [taylor_of_tprod_eq_component_twist]
  obtain ⟨i, hi⟩ := hx
  have hdeg : homInclusion (R := R) (C := InducedQuiver D ℱ.obj) ⟨U⟩ ⟨U⟩ (eC (ℱ.obj U)) ∈
      (𝒞.induced ℱ.obj).toAInfinityAlgebra.grading.piece 0 := by
    rw [(𝒞.induced ℱ.obj).grading_eq, homInclusion_mem_totalGrading_piece_iff]
    exact hC.degree_zero (ℱ.obj U)
  have hyi : (𝒞.induced ℱ.obj).toAInfinityAlgebra.grading.koszulTwist ((n.val : ℤ) - 1 - i) (x i) =
      homInclusion (R := R) (C := InducedQuiver D ℱ.obj) ⟨U⟩ ⟨U⟩ (eC (ℱ.obj U)) := by
    rw [hi, (𝒞.induced ℱ.obj).toAInfinityAlgebra.grading.koszulTwist_apply_of_mem_zero hdeg]
  refine pathCompatible_eq_zero_of_eq_homInclusion
    (𝒢.isPathCompatible_component_inducedHom ℱ.obj n.val) hyi fun X g hgi ↦ ?_
  rw [𝒢.component_inducedHom_homInclusion ℱ.obj X g]
  have hmap : homInclusion (ℱ.obj (X i.rev.castSucc).obj) (ℱ.obj (X i.rev.succ).obj) (g i) =
      homInclusion (ℱ.obj U) (ℱ.obj U) (eC (ℱ.obj U)) := by
    simpa only [totalHomMap_homInclusion] using congrArg (totalHomMap R ℱ.obj) hgi
  rw [h𝒢.component_eq_zero hn (fun k ↦ ℱ.obj (X k).obj) g hmap, map_zero]

/-- Strictly unital `A∞` functors are closed under composition. -/
theorem IsStrictlyUnital.comp
    {𝒢 : AInfinityFunctor 𝒞 𝒟} {ℱ : AInfinityFunctor ℬ 𝒞}
    {eB : ∀ X : C, homModule (R := R) X X} {eC : ∀ Y : D, homModule (R := R) Y Y}
    {eD : ∀ Z : E, homModule (R := R) Z Z}
    {hB : ℬ.StrictUnit eB} {hC : 𝒞.StrictUnit eC} {hD : 𝒟.StrictUnit eD}
    (h𝒢 : 𝒢.IsStrictlyUnital hC hD) (hℱ : ℱ.IsStrictlyUnital hB hC) :
    (𝒢.comp ℱ).IsStrictlyUnital hB hD := by
  refine ⟨fun X ↦ ?_, fun n hn x hx ↦ ?_⟩
  · rw [comp_map_apply, hℱ.map_unit, h𝒢.map_unit]
    rfl
  · rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp
    · obtain ⟨i, U, hi⟩ := hx
      let y : Fin n → TotalHom R C :=
        fun j ↦ ℬ.toAInfinityAlgebra.grading.koszulTwist ((n : ℤ) - 1 - j) (x j)
      have hdeg : homInclusion U U (eB U) ∈ ℬ.toAInfinityAlgebra.grading.piece 0 := by
        rw [ℬ.grading_eq, homInclusion_mem_totalGrading_piece_iff]
        exact hB.degree_zero U
      have hy : ∃ j, y j = homInclusion U U (eB U) :=
        ⟨i, by
          dsimp only [y]
          rw [hi, ℬ.toAInfinityAlgebra.grading.koszulTwist_apply_of_mem_zero hdeg]⟩
      have hz := of_tprod_mem_degenerateWords (R := R) ⟨n, hnpos⟩ y hy
      have hletter : ℱ.toAInfinityHom.taylor (ofLetter R _ (homInclusion U U (eB U))) =
          homInclusion (R := R) (C := InducedQuiver D ℱ.obj) ⟨U⟩ ⟨U⟩ (eC (ℱ.obj U)) := by
        rw [← AInfinityHom.linearPart_apply, ← ℱ.homInclusion_map, hℱ.map_unit]
      have hbar : ℱ.toAInfinityHom.barMap (of R _ ⟨n, hnpos⟩ (PiTensorProduct.tprod R y)) ∈
          degenerateWords R _
            (homInclusion (R := R) (C := InducedQuiver D ℱ.obj) ⟨U⟩ ⟨U⟩ (eC (ℱ.obj U))) := by
        rw [ℱ.toAInfinityHom.barMap_eq_coalgHom]
        exact coalgHom_mem_degenerateWords ℱ.toAInfinityHom.taylor hletter
          (hℱ.taylor_of_tprod_eq_zero U) hz
      change (((𝒢.inducedHom ℱ.obj).comp ℱ.toAInfinityHom).component n) x = 0
      rw [AInfinityHom.component_apply _ n hnpos, AInfinityHom.taylor_comp, LinearMap.comp_apply,
        apply_eq_comp_letter_of_mem_degenerateWords (𝒢.inducedHom ℱ.obj).taylor
          (h𝒢.inducedHom_taylor_of_tprod_eq_zero U) hbar,
        ← LinearMap.comp_apply (letter R _), ← ℱ.toAInfinityHom.taylor_def,
        hℱ.taylor_of_tprod_eq_zero U ⟨n, hnpos⟩ hn y hy, map_zero, map_zero]

end StrictlyUnital

end AInfinityFunctor

namespace AInfinityStrictFunctor

variable {R : Type w} [CommRing R] {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₁, v₁, w} R C] [GradedLinearQuiver.{u₂, v₂, w} R D]
  {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D}

/-- A strict functor `F : ℬ ⟶ 𝒞`, regarded as an `A∞` functor, is strictly unital with respect to
`hB` and `hC` if and only if its Hom maps send each `eB X` to `eC (F.obj X)`. -/
@[grind =]
theorem isStrictlyUnital_toAInfinityFunctor_iff (F : AInfinityStrictFunctor ℬ 𝒞)
    {eB : ∀ X : C, homModule (R := R) X X} {eC : ∀ Y : D, homModule (R := R) Y Y}
    (hB : ℬ.StrictUnit eB) (hC : 𝒞.StrictUnit eC) :
    F.toAInfinityFunctor.IsStrictlyUnital hB hC ↔
      ∀ X : C, F.map X X (eB X) = eC (F.obj X) := by
  rw [AInfinityFunctor.isStrictlyUnital_def]
  simp only [toAInfinityFunctor_map]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun n hn x _ ↦ ?_⟩⟩
  change (F.totalHom.toAInfinityHom.component n) x = 0
  rw [AInfinityStrictHom.component_toAInfinityHom_eq_zero _ hn, zero_apply]

end AInfinityStrictFunctor

/-! ### Part 3: Two-Term Acyclic `A∞` Algebra and Unitality Sharpness Witness -/

namespace AInfinityAlgebra

section AcyclicTwoTerm

/-- The internal `ℤ`-grading on `R × R` placing the first factor in degree `-1` and the second
factor in degree `0`. -/
noncomputable def acyclicTwoTermGrading (R : Type w) [CommRing R] :
    InternalGrading R (R × R) ℤ :=
  ((InternalGrading.ofDecomposition (trivialGrading R R)).shift 1).prod
    (InternalGrading.ofDecomposition (trivialGrading R R))

/-- Membership characterization for the degree `p` piece of `acyclicTwoTermGrading R`. -/
@[grind =]
theorem mem_acyclicTwoTermGrading_iff {R : Type w} [CommRing R] {p : ℤ} {x : R × R} :
    x ∈ (acyclicTwoTermGrading R).piece p ↔
      (p = -1 ∨ x.1 = 0) ∧ (p = 0 ∨ x.2 = 0) := by
  rw [acyclicTwoTermGrading, InternalGrading.prod_piece, Submodule.mem_prod,
    InternalGrading.shift_piece, InternalGrading.ofDecomposition_piece,
    mem_trivialGrading_iff, mem_trivialGrading_iff]
  refine and_congr (or_congr ?_ Iff.rfl) Iff.rfl
  exact ⟨eq_neg_of_add_eq_zero_left, fun hp ↦ by rw [hp, neg_add_cancel]⟩

/-- The degree-one differential `(a, b) ↦ (0, a)` on `R × R`. -/
def acyclicTwoTermDiff (R : Type w) [CommRing R] : (R × R) →ₗ[R] R × R :=
  LinearMap.inr R R R ∘ₗ LinearMap.fst R R R

/-- Evaluation of `acyclicTwoTermDiff R` on a pair `x : R × R`. -/
@[simp]
theorem acyclicTwoTermDiff_apply {R : Type w} [CommRing R] (x : R × R) :
    acyclicTwoTermDiff R x = (0, x.1) := by
  rfl

private noncomputable def acyclicTwoTermOps (R : Type w) [CommRing R] :
    ∀ n : ℕ, MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ R × R) (R × R)
  | 0 => 0
  | 1 => MultilinearMap.ofSubsingleton (RingHom.id R) (R × R) (R × R) (0 : Fin 1)
      (acyclicTwoTermDiff R)
  | _ + 2 => 0

private theorem isHomogeneous_acyclicTwoTermOps (R : Type w) [CommRing R] (n : ℕ) :
    MultilinearMap.IsHomogeneous (acyclicTwoTermOps R n)
      (fun _ ↦ (acyclicTwoTermGrading R).piece) (acyclicTwoTermGrading R).piece (2 - n) := by
  rw [MultilinearMap.isHomogeneous_def]
  intro d x hx
  match n with
  | 0 => exact zero_mem _
  | 1 =>
    have hx0 := (mem_acyclicTwoTermGrading_iff (R := R)).mp (hx 0)
    change (0, (x 0).1) ∈ (acyclicTwoTermGrading R).piece (∑ i : Fin 1, d i + (2 - (1 : ℕ)))
    rw [Fin.sum_univ_one, mem_acyclicTwoTermGrading_iff]
    exact ⟨Or.inr rfl, hx0.1.imp_left fun hd0 ↦ by omega⟩
  | _ + 2 => exact zero_mem _

private theorem stasheffSum_acyclicTwoTermOps (R : Type w) [CommRing R] (n : ℕ)
    (d : ℕ → ℤ) (x : ℕ → R × R) :
    AInfinity.stasheffSum (acyclicTwoTermOps R) d x n = 0 := by
  match n with
  | 0 => exact AInfinity.stasheffSum_zero _ _ _
  | 1 => rw [AInfinity.stasheffSum_one]; rfl
  | m + 2 =>
    rw [AInfinity.stasheffSum_def]
    refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_range] at hp
    rw [Finset.mem_Icc] at hs
    rcases eq_or_ne s 1 with rfl | hs1
    · exact AInfinity.stasheffTerm_eq_zero_of_outer_eq_zero _ _ _ (by
        rw [show p + 1 + (m + 2 - p - 1) = m + 2 by omega]; rfl)
    · exact AInfinity.stasheffTerm_eq_zero_of_inner_eq_zero _ _ _ (by
        obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩; rfl)

/-- The two-term acyclic `A∞` algebra on `R × R` concentrated in degrees `-1` and `0`, with unary
differential `m₁ (a, b) = (0, a)` and vanishing operations `mₙ = 0` for all `n ≠ 1`. -/
noncomputable def acyclicTwoTerm (R : Type w) [CommRing R] : AInfinityAlgebra R (R × R) :=
  AInfinityAlgebra.ofStasheff (acyclicTwoTermGrading R) (acyclicTwoTermOps R)
    (show acyclicTwoTermOps R 0 = 0 from rfl)
    (fun n _ ↦ isHomogeneous_acyclicTwoTermOps R n)
    (AInfinity.suspensionTaylor (acyclicTwoTermGrading R) (acyclicTwoTermOps R))
    (AInfinity.isSuspension_suspensionTaylor _ _)
    (fun n _ d x _ ↦ stasheffSum_acyclicTwoTermOps R n d x)

/-- The internal grading of `acyclicTwoTerm R` is `acyclicTwoTermGrading R`. -/
@[simp]
theorem acyclicTwoTerm_grading (R : Type w) [CommRing R] :
    (acyclicTwoTerm R).grading = acyclicTwoTermGrading R := by
  rw [acyclicTwoTerm, AInfinityAlgebra.ofStasheff_grading]

/-- The unary operation of `acyclicTwoTerm R` sends `x` to `(0, x.1)`. -/
@[simp]
theorem acyclicTwoTerm_m_one {R : Type w} [CommRing R] (x : R × R) :
    (acyclicTwoTerm R).m 1 ![x] = (0, x.1) := by
  rw [acyclicTwoTerm, AInfinityAlgebra.ofStasheff_m]; rfl

/-- The differential of `acyclicTwoTerm R` is `acyclicTwoTermDiff R`. -/
@[simp]
theorem acyclicTwoTerm_differential (R : Type w) [CommRing R] :
    (acyclicTwoTerm R).differential = acyclicTwoTermDiff R :=
  LinearMap.ext fun x ↦ by rw [AInfinityAlgebra.differential_apply, acyclicTwoTerm_m_one]; rfl

/-- Every operation of `acyclicTwoTerm R` of arity `n + 2` vanishes identically. -/
theorem acyclicTwoTerm_m_add_two (R : Type w) [CommRing R] (n : ℕ) :
    (acyclicTwoTerm R).m (n + 2) = 0 := by
  rw [acyclicTwoTerm, AInfinityAlgebra.ofStasheff_m]; rfl

/-- Every operation of `acyclicTwoTerm R` of arity `n ≥ 2` vanishes identically. -/
theorem acyclicTwoTerm_m_of_two_le (R : Type w) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (acyclicTwoTerm R).m n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact acyclicTwoTerm_m_add_two R k

/-- Every operation of `acyclicTwoTerm R` of arity `n ≠ 1` vanishes identically. -/
@[simp]
theorem acyclicTwoTerm_m_eq_zero_of_ne_one (R : Type w) [CommRing R] {n : ℕ} (hn : n ≠ 1) :
    (acyclicTwoTerm R).m n = 0 := by
  match n with
  | 0 => exact (acyclicTwoTerm R).m_zero
  | 1 => exact absurd rfl hn
  | k + 2 => exact acyclicTwoTerm_m_add_two R k

/-- The binary operation of `acyclicTwoTerm R` vanishes identically. -/
theorem acyclicTwoTerm_m_two {R : Type w} [CommRing R] (x y : R × R) :
    (acyclicTwoTerm R).m 2 ![x, y] = 0 := by
  rw [acyclicTwoTerm_m_add_two R 0]; rfl

end AcyclicTwoTerm

end AInfinityAlgebra

section SharpnessWitnesses

/-- Over any nontrivial commutative ring `R`, there exists a cohomologically unital `A∞` category
over `R` that admits no strict unit. -/
theorem AInfinityCategory.exists_cohomologicallyUnital_not_strictlyUnital_nontrivial
    (R : Type w) [CommRing R] [Nontrivial R] :
    ∃ (C : Type) (_ : GradedLinearQuiver.{0, w, w} R C) (𝒞 : AInfinityCategory R C),
      𝒞.CohomologicallyUnital ∧ ¬ 𝒞.StrictlyUnital := by
  let 𝒜 := AInfinityAlgebra.acyclicTwoTerm R
  let 𝒞 := AInfinitySingleObj.aInfinityCategory 𝒜
  refine ⟨AInfinitySingleObj 𝒜, inferInstance, 𝒞, ?_, ?_⟩
  · have hunit (X Y : AInfinitySingleObj 𝒜) (f : homModule (R := R) X Y)
        (hf : 𝒞.homDifferential X Y f = 0) (g : R × R) (hg : g = 0) :
        g - f ∈ LinearMap.range (𝒞.homDifferential X Y) := by
      rw [AInfinitySingleObj.homDifferential_aInfinityCategory,
        AInfinityAlgebra.acyclicTwoTerm_m_one] at hf
      have hf1 : f.1 = 0 := (Prod.mk.inj hf).2
      rw [hg, zero_sub]
      refine ⟨(-f.2, 0), ?_⟩
      rw [AInfinitySingleObj.homDifferential_aInfinityCategory,
        AInfinityAlgebra.acyclicTwoTerm_m_one]
      exact Prod.ext (by change (0 : R) = -f.1; rw [hf1, neg_zero]) rfl
    refine 𝒞.cohomologicallyUnital_iff.mpr ⟨fun _ ↦ (0 : R × R),
      ⟨fun _ ↦ (𝒞.homCyclesZero _ _).zero_mem, fun X Y f hf ↦ hunit X Y f hf _ ?_,
        fun X Y f hf ↦ hunit X Y f hf _ ?_⟩⟩ <;>
      rw [AInfinitySingleObj.comp_aInfinityCategory, AInfinityAlgebra.acyclicTwoTerm_m_two]
  · intro hstrict
    obtain ⟨e, he⟩ := (AInfinitySingleObj.strictlyUnital_aInfinityCategory_iff 𝒜).mp hstrict
    have hbin := he.binary_left ((0 : R), (1 : R))
    rw [AInfinityAlgebra.acyclicTwoTerm_m_two] at hbin
    exact zero_ne_one (congrArg Prod.snd hbin)

/-- Over any nontrivial commutative ring `R`, there exist a strictly unital `A∞` category `𝒞` with
strict unit `he` and endofunctors `ℱ 𝒢 : AInfinityFunctor 𝒞 𝒞` such that `ℱ` is strictly unital
with respect to `he` while `𝒢` is not. -/
theorem AInfinityFunctor.exists_isStrictlyUnital_and_not_isStrictlyUnital_nontrivial
    (R : Type w) [CommRing R] [Nontrivial R] :
    ∃ (C : Type) (_ : GradedLinearQuiver.{0, w, w} R C) (𝒞 : AInfinityCategory R C)
      (e : ∀ X : C, homModule (R := R) X X) (he : 𝒞.StrictUnit e)
      (ℱ 𝒢 : AInfinityFunctor 𝒞 𝒞),
      ℱ.IsStrictlyUnital he he ∧ ¬ 𝒢.IsStrictlyUnital he he := by
  let hDG : IsDGAlgebra (trivialGrading R R) (0 : R →ₗ[R] R) := isDGAlgebra_trivialGrading R
  let 𝒜 : AInfinityAlgebra R R := hDG.toIsNonUnitalDGAlgebra.toAInfinityAlgebra
  let 𝒞 := AInfinitySingleObj.aInfinityCategory 𝒜
  let he : 𝒞.StrictUnit (fun _ ↦ (1 : R)) := AInfinitySingleObj.strictUnit 𝒜 hDG.strictUnit_one
  let zFun : AInfinityStrictFunctor 𝒞 𝒞 :=
    { obj := fun X ↦ X
      map := fun _ _ ↦ 0
      map_mem' := fun _ _ {_ _} _ ↦ zero_mem _
      map_m' := fun {n} X f ↦ by
        rcases n with _ | n
        · simp
        · simp only [LinearMap.zero_apply, map_zero]
          rw [MultilinearMap.map_coord_zero _ (0 : Fin (n + 1)) rfl, map_zero] }
  refine ⟨AInfinitySingleObj 𝒜, inferInstance, 𝒞, fun _ ↦ (1 : R), he,
    AInfinityFunctor.id 𝒞, zFun.toAInfinityFunctor, AInfinityFunctor.isStrictlyUnital_id he, ?_⟩
  intro hsu
  have h := (zFun.isStrictlyUnital_toAInfinityFunctor_iff he he).mp hsu (AInfinitySingleObj.star 𝒜)
  exact zero_ne_one h

end SharpnessWitnesses

end TauCeti
