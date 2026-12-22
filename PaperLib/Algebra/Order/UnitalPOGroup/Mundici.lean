module

public import PaperLib.Algebra.EffectAlgebra.Category
public import PaperLib.Algebra.Order.UnitalPOGroup.Defs
public import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Mundici Interval Functor, Universal Group of an Effect Algebra, and Internal Adjunction

This module constructs Mundici's interval effect algebra `Order.POInterval` and functor
`Order.mundiciFunctor : Order.POGUnitCat ⥤ Order.EffectCat`, the universal partially ordered
abelian group `Order.universalGroup` (`Gr(E)`) of an effect algebra `E`, left-adjoint functor
`Order.universalGroupFunctor`, adjunction
`Order.universalGroupAdjunction : Order.universalGroupFunctor ⊣ Order.mundiciFunctor`, finite
orthosum generation `Order.universalGroup.unit_listOrthoSum`, identification of `Gr(2)` with
`(ULift ℤ, up 1)` (`Order.universalGroupTwoIso`), internal generalized effect algebra hom
equivalence `Order.geaHomEquivUniversalHom`, and principal interval cutting isomorphism
`Order.intervalUniversalHomIso`, proved under standard Lean axioms.

## Main declarations

- `Order.POInterval`, `Order.POInterval.instEffectAlgebra`,
  `Order.POInterval.listOrthoSum_iff_sum_eq`, `Order.POInterval.mapHom`,
  `Order.POInterval.maxUnitSubgroupIso`, `Order.mundiciPointedFunctor`, `Order.mundiciFunctor`,
  `Order.mundiciMaxUnitSubgroupIso`: interval effect algebras `[0, x]`, orthosums, and functors.
- `Order.universalGroup`, `Order.universalGroup.ofGr`,
  `Order.universalGroup.addSubgroup_closure_range_ofGr_eq_top`,
  `Order.universalGroup.nonneg_iff_exists_list_ofGr`, `Order.universalGroup.unitHom`,
  `Order.universalGroup.liftOrderHom`, `Order.universalGroup.liftPointed`,
  `Order.universalGroup.lift`, `Order.universalGroup.homEquivPointed`,
  `Order.universalGroup.homEquiv`, `Order.universalGroup.mapHom`,
  `Order.universalGroup.unit_listOrthoSum`, `Order.universalGroupFunctor`,
  `Order.universalGroupAdjunction`, `Order.universalGroupTwoIso`,
  `Order.universalGroupTwoInitial`: universal group `Gr(E)`, adjunction `Gr ⊣ Γ`, and `Gr(2)`.
- `Order.UnitalPOGHomGEA`, `Order.UnitalPOGHomGEA.instGeneralizedEffectAlgebra`,
  `Order.geaHomEquivUniversalHom`, `Order.mundiciAdjunctionBarHom`,
  `Order.mundiciAdjunctionBar`, `Order.intervalUniversalHomIso`: internal GEA hom `[A, B]_GEA`,
  `GEAHom E (Γ(B)) ≃ [Gr(E), B]_GEA`, and `[0, h̄] ≃ Γ([Gr(E), B]_h)`.

## References

* Dominik Lachman, *Tensor Product in the Category of Effect Algebras*, arXiv:2503.01365 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

open CategoryTheory

universe u v

/-! ### Mundici Interval Effect Algebras and Functor -/

section IntervalEffectAlgebra

/-- The Mundici interval `[0, P.point] = { a : P // 0 ≤ a ∧ a ≤ P.point }` of a pointed
partially ordered abelian group `P`, forming a canonical effect algebra. -/
@[ext]
structure POInterval (P : PointedPOGroup.{u}) : Type u where
  /-- The underlying group element in `P`. -/
  val : P
  /-- Nonnegativity `0 ≤ val`. -/
  nonneg : 0 ≤ val
  /-- Upper bound `val ≤ P.point`. -/
  le_point : val ≤ P.point

namespace POInterval

open GeneralizedEffectAlgebra EffectAlgebra

/-- Coercion from `POInterval P` to the ambient group `P`. -/
instance instCoeOut (P : PointedPOGroup.{u}) : CoeOut (POInterval P) P where
  coe := val

private lemma dite_oadd_eq_some_iff {P : PointedPOGroup.{u}} {x y z : POInterval P} :
    @dite (Option (POInterval P)) (x.val + y.val ≤ P.point) (Classical.propDecidable _)
        (fun h ↦ some ⟨x.val + y.val, add_nonneg x.nonneg y.nonneg, h⟩) (fun _ ↦ none) =
      some z ↔ x.val + y.val ≤ P.point ∧ z.val = x.val + y.val := by
  classical
  split_ifs with h
  · exact ⟨fun hz ↦ by obtain rfl := Option.some.inj hz; exact ⟨h, rfl⟩,
      fun ⟨_, hval⟩ ↦ congrArg some (POInterval.ext hval.symm)⟩
  · exact ⟨False.elim, fun ⟨h', _⟩ ↦ (h h').elim⟩

private lemma assoc_left_iff {P : PointedPOGroup.{u}} (a b c s : POInterval P) :
    ((@dite (Option (POInterval P)) (a.val + b.val ≤ P.point) (Classical.propDecidable _)
        (fun h ↦ some ⟨a.val + b.val, add_nonneg a.nonneg b.nonneg, h⟩)
        (fun _ ↦ none)).bind fun ab ↦
      @dite (Option (POInterval P)) (ab.val + c.val ≤ P.point) (Classical.propDecidable _)
        (fun h ↦ some ⟨ab.val + c.val, add_nonneg ab.nonneg c.nonneg, h⟩)
        (fun _ ↦ none)) = some s ↔
      a.val + b.val + c.val ≤ P.point ∧ s.val = a.val + b.val + c.val := by
  simp only [Option.bind_eq_some_iff, dite_oadd_eq_some_iff]
  refine ⟨fun ⟨ab, ⟨_, habv⟩, hs, hval⟩ ↦ by rw [habv] at hs hval; exact ⟨hs, hval⟩,
    fun ⟨hs, hval⟩ ↦ ?_⟩
  have hab : a.val + b.val ≤ P.point := (le_add_of_nonneg_right c.nonneg).trans hs
  exact ⟨⟨a.val + b.val, add_nonneg a.nonneg b.nonneg, hab⟩, ⟨hab, rfl⟩, hs, hval⟩

private lemma assoc_right_iff {P : PointedPOGroup.{u}} (a b c s : POInterval P) :
    ((@dite (Option (POInterval P)) (b.val + c.val ≤ P.point) (Classical.propDecidable _)
        (fun h ↦ some ⟨b.val + c.val, add_nonneg b.nonneg c.nonneg, h⟩)
        (fun _ ↦ none)).bind fun bc ↦
      @dite (Option (POInterval P)) (a.val + bc.val ≤ P.point) (Classical.propDecidable _)
        (fun h ↦ some ⟨a.val + bc.val, add_nonneg a.nonneg bc.nonneg, h⟩)
        (fun _ ↦ none)) = some s ↔
      a.val + b.val + c.val ≤ P.point ∧ s.val = a.val + b.val + c.val := by
  simp only [Option.bind_eq_some_iff, dite_oadd_eq_some_iff, add_assoc]
  refine ⟨fun ⟨bc, ⟨_, hbcv⟩, hs, hval⟩ ↦ by rw [hbcv] at hs hval; exact ⟨hs, hval⟩,
    fun ⟨hs, hval⟩ ↦ ?_⟩
  have hbc : b.val + c.val ≤ P.point := (le_add_of_nonneg_left a.nonneg).trans hs
  exact ⟨⟨b.val + c.val, add_nonneg b.nonneg c.nonneg, hbc⟩, ⟨hbc, rfl⟩, hs, hval⟩

/-- Canonical `EffectAlgebra` instance on the Mundici interval `POInterval P`. -/
noncomputable instance instEffectAlgebra (P : PointedPOGroup.{u}) :
    EffectAlgebra (POInterval P) where
  zero := ⟨0, le_rfl, P.point_nonneg⟩
  one := ⟨P.point, P.point_nonneg, le_rfl⟩
  oadd? x y :=
    @dite (Option (POInterval P)) (x.val + y.val ≤ P.point) (Classical.propDecidable _)
      (fun h ↦ some ⟨x.val + y.val, add_nonneg x.nonneg y.nonneg, h⟩) (fun _ ↦ none)
  compl x := ⟨P.point - x.val, sub_nonneg.mpr x.le_point, sub_le_self P.point x.nonneg⟩
  oadd?_comm a b := Option.ext fun s ↦ by
    rw [dite_oadd_eq_some_iff, dite_oadd_eq_some_iff, add_comm a.val b.val]
  oadd?_assoc a b c := Option.ext fun s ↦ by
    exact (assoc_left_iff a b c s).trans (assoc_right_iff a b c s).symm
  zero_oadd? a := by
    refine dite_oadd_eq_some_iff.mpr ⟨?_, ?_⟩
    · change 0 + a.val ≤ P.point; simpa using a.le_point
    · change a.val = 0 + a.val; simp
  oadd?_cancel {a b c s} hab hac := POInterval.ext <| by
    exact add_left_cancel ((Iff.mp dite_oadd_eq_some_iff hab).2.symm.trans
      (Iff.mp dite_oadd_eq_some_iff hac).2)
  eq_zero_of_oadd?_eq_zero {a b} hab := POInterval.ext <| by
    exact le_antisymm
      ((le_add_of_nonneg_right b.nonneg).trans (Iff.mp dite_oadd_eq_some_iff hab).2.symm.le)
      a.nonneg
  oadd?_eq_one_iff a b := by
    rw [dite_oadd_eq_some_iff]
    refine ⟨fun ⟨_, h1⟩ ↦ POInterval.ext (eq_sub_of_add_eq' ?_), fun hb ↦ ?_⟩
    · change a.val + b.val = P.point; exact h1.symm
    · subst hb
      refine ⟨?_, ?_⟩
      · change a.val + (P.point - a.val) ≤ P.point; abel_nf; exact le_rfl
      · change P.point = a.val + (P.point - a.val); abel
  ortho_one_iff a := by
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨s, hs⟩
      have hle := (dite_oadd_eq_some_iff.mp hs).1
      change a.val + P.point ≤ P.point at hle
      exact POInterval.ext (le_antisymm (add_le_iff_nonpos_left.mp hle) a.nonneg)
    · rintro rfl
      refine ⟨⟨P.point, P.point_nonneg, le_rfl⟩, dite_oadd_eq_some_iff.mpr ⟨?_, ?_⟩⟩
      · change 0 + P.point ≤ P.point; simp
      · change P.point = 0 + P.point; simp

@[simp, grind =] theorem coe_zero (P : PointedPOGroup.{u}) :
    ((0 : POInterval P) : P) = 0 := by rfl

@[simp, grind =] theorem coe_one (P : PointedPOGroup.{u}) :
    ((1 : POInterval P) : P) = P.point := by rfl

@[simp, grind =] theorem coe_compl {P : PointedPOGroup.{u}} (x : POInterval P) :
    ((EffectAlgebra.compl x : POInterval P) : P) = P.point - x := by rfl

@[simp, grind =] theorem oadd?_eq_some_iff {P : PointedPOGroup.{u}} {x y z : POInterval P} :
    oadd? x y = some z ↔ (x : P) + y ≤ P.point ∧ (z : P) = x + y := by
  exact dite_oadd_eq_some_iff

@[simp, grind =] theorem ortho_iff {P : PointedPOGroup.{u}} {x y : POInterval P} :
    Ortho x y ↔ (x : P) + y ≤ P.point := by
  rw [ortho_def, Option.isSome_iff_exists]
  exact ⟨fun ⟨_, hz⟩ ↦ (oadd?_eq_some_iff.mp hz).1,
    fun h ↦ ⟨⟨x.val + y.val, add_nonneg x.nonneg y.nonneg, h⟩, oadd?_eq_some_iff.mpr ⟨h, rfl⟩⟩⟩

@[simp, grind =] theorem coe_oadd {P : PointedPOGroup.{u}} {x y : POInterval P}
    (h : Ortho x y) : ((oadd x y : POInterval P) : P) = x + y := by
  have hle : (x : P) + y ≤ P.point := ortho_iff.mp h
  have hopt : oadd? x y = some ⟨x.val + y.val, add_nonneg x.nonneg y.nonneg, hle⟩ :=
    oadd?_eq_some_iff.mpr ⟨hle, rfl⟩
  rw [oadd_def, hopt, Option.getD_some]

@[simp, grind =] theorem le_iff {P : PointedPOGroup.{u}} {x y : POInterval P} :
    x ≤ y ↔ (x : P) ≤ y := by
  constructor
  · rintro ⟨c, hc⟩; rw [(oadd?_eq_some_iff.mp hc).2]; exact le_add_of_nonneg_right c.nonneg
  · intro hxy
    refine ⟨⟨(y : P) - x, sub_nonneg.mpr hxy, (sub_le_self (y : P) x.nonneg).trans y.le_point⟩,
      oadd?_eq_some_iff.mpr ⟨by simpa [add_sub_cancel] using y.le_point, by simp⟩⟩

@[simp, grind =] theorem coe_osub {P : PointedPOGroup.{u}} {x y : POInterval P} (h : y ≤ x) :
    ((osub x y : POInterval P) : P) = (x : P) - y := by
  have hopt :
      oadd? y ⟨(x : P) - y, sub_nonneg.mpr (le_iff.mp h),
        (sub_le_self (x : P) y.nonneg).trans x.le_point⟩ = some x :=
    oadd?_eq_some_iff.mpr ⟨by simpa [add_sub_cancel] using x.le_point, by simp⟩
  exact congrArg val (osub_eq_of_oadd hopt)

/-- Finite list orthosum characterization in `POInterval P`: `ListOrthoSum xs s` holds if and
only if the ambient group sum of `xs` equals `s.val`. -/
theorem listOrthoSum_iff_sum_eq {P : PointedPOGroup.{u}} {xs : List (POInterval P)}
    {s : POInterval P} : ListOrthoSum xs s ↔ (xs.map POInterval.val).sum = s.val := by
  induction xs generalizing s with
  | nil =>
    rw [listOrthoSum_nil_iff, List.map_nil, List.sum_nil]
    exact ⟨fun h ↦ by subst h; rw [coe_zero], fun h ↦ POInterval.ext ((coe_zero P).trans h).symm⟩
  | cons x xs ih =>
    rw [listOrthoSum_cons_iff, List.map_cons, List.sum_cons]
    constructor
    · rintro ⟨t, ht, hxt, rfl⟩; rw [coe_oadd hxt, ih.mp ht]
    · intro hsum
      have ht_nonneg : 0 ≤ (xs.map POInterval.val).sum :=
        List.sum_nonneg fun a ha ↦ by obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact y.nonneg
      have ht_le : (xs.map POInterval.val).sum ≤ P.point :=
        (le_add_of_nonneg_left x.nonneg).trans (hsum.symm ▸ s.le_point)
      let t : POInterval P := ⟨(xs.map POInterval.val).sum, ht_nonneg, ht_le⟩
      have hxt : Ortho x t := ortho_iff.mpr (by simpa [t, hsum] using s.le_point)
      refine ⟨t, ih.mpr rfl, hxt, POInterval.ext ?_⟩
      rw [coe_oadd hxt]; exact hsum.symm

/-- Functorial action of a morphism `PointedPOGroupHom P Q` on interval effect algebras. -/
def mapHom {P Q : PointedPOGroup.{u}} (f : PointedPOGroupHom P Q) :
    EffectAlgebraHom (POInterval P) (POInterval Q) where
  toFun x :=
    ⟨f x.val, by simpa using OrderHomClass.mono f x.nonneg,
      by rw [← f.map_point]; exact OrderHomClass.mono f x.le_point⟩
  map_oadd?_some' {x y s} h := by
    obtain ⟨_, hs⟩ := oadd?_eq_some_iff.mp h
    have hs_le : f x.val + f y.val ≤ Q.point := by
      rw [← map_add f x.val y.val, ← hs, ← f.map_point]; exact OrderHomClass.mono f s.le_point
    exact oadd?_eq_some_iff.mpr ⟨hs_le, by rw [← map_add f, ← hs]⟩
  map_one' := POInterval.ext <| by dsimp only; rw [coe_one, coe_one, f.map_point]

@[simp, grind =] theorem mapHom_coe {P Q : PointedPOGroup.{u}} (f : PointedPOGroupHom P Q)
    (x : POInterval P) : ((mapHom f x : POInterval Q) : Q) = f x := by rfl

@[simp] theorem mapHom_id (P : PointedPOGroup.{u}) :
    mapHom (PointedPOGroupHom.id P) = EffectAlgebraHom.id := by
  ext x; rw [mapHom_coe, EffectAlgebraHom.id_apply, PointedPOGroupHom.id_apply]

@[simp] theorem mapHom_comp {P Q R : PointedPOGroup.{u}} (g : PointedPOGroupHom Q R)
    (f : PointedPOGroupHom P Q) : mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by
  ext x; rw [mapHom_coe, EffectAlgebraHom.comp_apply, mapHom_coe, mapHom_coe,
    PointedPOGroupHom.comp_apply]

/-- Natural effect algebra isomorphism between the interval `[0, x]` in the maximal order-unit
subgroup `P.maxUnitSubgroup` and `POInterval P`. -/
noncomputable def maxUnitSubgroupIso (P : PointedPOGroup.{u}) :
    EffectAlgebraIso (POInterval P.maxUnitSubgroup.toPointedPOGroup) (POInterval P) :=
  EffectAlgebraIso.ofEffectAlgebraHom
    { toFun := fun x ↦ ⟨x.val.val, x.nonneg,
        (Subtype.coe_le_coe.mpr x.le_point).trans_eq P.coe_maxUnitSubgroup_unit⟩
      map_oadd?_some' := fun {x y s} h ↦ by
        obtain ⟨hle, hs⟩ := oadd?_eq_some_iff.mp h
        exact oadd?_eq_some_iff.mpr
          ⟨(Subtype.coe_le_coe.mpr hle).trans_eq P.coe_maxUnitSubgroup_unit,
            congrArg Subtype.val hs⟩
      map_one' := POInterval.ext <| by
        dsimp only; rw [coe_one, coe_one, P.coe_maxUnitSubgroup_unit] }
    { toFun := fun y ↦
        ⟨⟨y.val, P.mem_boundedSubgroup_iff.mpr
            ⟨1, (by simpa using (neg_nonpos.mpr P.point_nonneg).trans y.nonneg),
              (by simpa using y.le_point)⟩⟩,
          y.nonneg, by
            change y.val ≤ (P.maxUnitSubgroup.unit : P)
            rw [P.coe_maxUnitSubgroup_unit]; exact y.le_point⟩
      map_oadd?_some' := fun {x y s} h ↦ by
        obtain ⟨hle, hs⟩ := oadd?_eq_some_iff.mp h
        refine oadd?_eq_some_iff.mpr ⟨?_, Subtype.ext hs⟩
        change x.val + y.val ≤ (P.maxUnitSubgroup.unit : P)
        rw [P.coe_maxUnitSubgroup_unit]; exact hle
      map_one' := POInterval.ext <| Subtype.ext <| by
        dsimp only; rw [coe_one, coe_one, P.coe_maxUnitSubgroup_unit] }
    (fun _ ↦ POInterval.ext (Subtype.ext rfl))
    (fun _ ↦ POInterval.ext rfl)

@[simp, grind =] theorem maxUnitSubgroupIso_coe (P : PointedPOGroup.{u})
    (x : POInterval P.maxUnitSubgroup.toPointedPOGroup) :
    ((maxUnitSubgroupIso P x : POInterval P) : P) = x.val.val := by
  dsimp only [maxUnitSubgroupIso]; rw [EffectAlgebraIso.ofEffectAlgebraHom_apply]; rfl

@[simp, grind =] theorem maxUnitSubgroupIso_symm_coe (P : PointedPOGroup.{u})
    (y : POInterval P) : (((maxUnitSubgroupIso P).symm y :
      POInterval P.maxUnitSubgroup.toPointedPOGroup) : P.maxUnitSubgroup).val = y := by
  rw [← maxUnitSubgroupIso_coe P ((maxUnitSubgroupIso P).symm y),
    EffectAlgebraIso.apply_symm_apply]

end POInterval

/-- Mundici's interval effect algebra functor `POGPointedCat.{u} ⥤ EffectCat.{u}`. -/
@[expose] noncomputable def mundiciPointedFunctor : POGPointedCat.{u} ⥤ EffectCat.{u} where
  obj P := EffectCat.of (POInterval P)
  map f := EffectCat.ofHom (POInterval.mapHom f.hom)
  map_id P := EffectCat.hom_ext (POInterval.mapHom_id P)
  map_comp f g := EffectCat.hom_ext (POInterval.mapHom_comp g.hom f.hom)

@[simp] theorem mundiciPointedFunctor_obj (P : POGPointedCat.{u}) :
    mundiciPointedFunctor.obj P = EffectCat.of (POInterval P) := by rfl

@[simp] theorem mundiciPointedFunctor_map {P Q : POGPointedCat.{u}} (f : P ⟶ Q) :
    mundiciPointedFunctor.map f = EffectCat.ofHom (POInterval.mapHom f.hom) := by rfl

/-- Mundici's interval effect algebra functor `Γ : POGUnitCat.{u} ⥤ EffectCat.{u}` sending a
unital partially ordered abelian group `(A, u)` to `[0, u]`. -/
@[expose] noncomputable def mundiciFunctor : POGUnitCat.{u} ⥤ EffectCat.{u} :=
  POGUnitCat.inclusion ⋙ mundiciPointedFunctor

theorem mundiciFunctor_obj (A : POGUnitCat.{u}) :
    mundiciFunctor.obj A = EffectCat.of (POInterval A.toPointedPOGroup) := by rfl

theorem mundiciFunctor_map {A B : POGUnitCat.{u}} (f : A ⟶ B) :
    mundiciFunctor.map f = EffectCat.ofHom (POInterval.mapHom f.hom.toPointedPOGroupHom) := by rfl

/-- Auxiliary definition `maxUnitSubgroupIsoObj`. -/
@[expose] noncomputable def maxUnitSubgroupIsoObj (P : POGPointedCat.{u}) :
    EffectAlgebraIso ↑((POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).obj P)
      ↑(mundiciPointedFunctor.{u}.obj P) :=
  POInterval.maxUnitSubgroupIso P

/-- Auxiliary definition `maxUnitSubgroupComponent`. -/
@[expose] noncomputable def maxUnitSubgroupComponent (P : POGPointedCat.{u}) :
    (POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).obj P ≅
      mundiciPointedFunctor.{u}.obj P :=
  EffectCat.isoMk (maxUnitSubgroupIsoObj P)

private lemma maxUnitSubgroupComponent_hom_val (P : POGPointedCat.{u})
    (x : ↑((POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u}).obj P)) :
    POInterval.val ((maxUnitSubgroupComponent P).hom x) = (POInterval.val x).val := by
  dsimp only [maxUnitSubgroupComponent]
  rw [EffectCat.isoMk_hom_apply]
  exact POInterval.maxUnitSubgroupIso_coe P x

private lemma mundiciFunctor_map_val {A B : POGUnitCat.{u}} (g : A ⟶ B)
    (x : ↑(mundiciFunctor.obj A)) :
    POInterval.val (mundiciFunctor.map g x) = g (POInterval.val x) :=
  let x' : POInterval A.toPointedPOGroup := x
  show (POInterval.mapHom g.hom.toPointedPOGroupHom x').val = g x'.val from by
    rw [POInterval.mapHom_coe, UnitalPOGroupHom.toPointedPOGroupHom_apply]

private lemma mundiciPointedFunctor_map_val {P Q : POGPointedCat.{u}} (f : P ⟶ Q)
    (x : ↑(mundiciPointedFunctor.obj P)) :
    POInterval.val (mundiciPointedFunctor.map f x) = f (POInterval.val x) :=
  let x' : POInterval P := x
  show (POInterval.mapHom f.hom x').val = f x'.val from
    POInterval.mapHom_coe f.hom x'

/-- Natural isomorphism `POGUnitCat.maxUnitSubgroup ⋙ mundiciFunctor ≅ mundiciPointedFunctor`
expressing that Mundici's interval depends only on the maximal order-unit subgroup. -/
@[expose] noncomputable def mundiciMaxUnitSubgroupIso :
    POGUnitCat.maxUnitSubgroup.{u} ⋙ mundiciFunctor.{u} ≅ mundiciPointedFunctor.{u} :=
  NatIso.ofComponents maxUnitSubgroupComponent fun {P Q} f ↦ EffectCat.ext fun x ↦
    POInterval.ext <| by
      rw [Functor.comp_map, EffectCat.comp_apply, EffectCat.comp_apply,
        maxUnitSubgroupComponent_hom_val, mundiciFunctor_map_val,
        mundiciPointedFunctor_map_val, maxUnitSubgroupComponent_hom_val]
      exact POGUnitCat.maxUnitSubgroup_map_apply f (POInterval.val x)

end IntervalEffectAlgebra

/-! ### Universal Group `Gr(E)`, Adjunction `Gr ⊣ Γ`, and Generation -/

section UniversalGroup

private def relSet (E : Type u) [EffectAlgebra E] : Set (FreeAddCommGroup E) :=
  { z | ∃ a b : E, GeneralizedEffectAlgebra.Ortho a b ∧
    z = FreeAddCommGroup.of (GeneralizedEffectAlgebra.oadd a b) -
      FreeAddCommGroup.of a - FreeAddCommGroup.of b }

private def relSubgroup (E : Type u) [EffectAlgebra E] : AddSubgroup (FreeAddCommGroup E) :=
  AddSubgroup.closure (relSet E)

private abbrev RelQuot (E : Type u) [EffectAlgebra E] : Type u :=
  FreeAddCommGroup E ⧸ relSubgroup E

private def of₁ (E : Type u) [EffectAlgebra E] (a : E) : RelQuot E :=
  QuotientAddGroup.mk' (relSubgroup E) (FreeAddCommGroup.of a)

private lemma of₁_oadd {E : Type u} [EffectAlgebra E] {a b : E}
    (h : GeneralizedEffectAlgebra.Ortho a b) :
    of₁ E (GeneralizedEffectAlgebra.oadd a b) = of₁ E a + of₁ E b := by
  have hmem : FreeAddCommGroup.of (GeneralizedEffectAlgebra.oadd a b) -
      FreeAddCommGroup.of a - FreeAddCommGroup.of b ∈ relSubgroup E :=
    AddSubgroup.subset_closure ⟨a, b, h, rfl⟩
  have hq : QuotientAddGroup.mk' (relSubgroup E)
      (FreeAddCommGroup.of (GeneralizedEffectAlgebra.oadd a b) -
        (FreeAddCommGroup.of a + FreeAddCommGroup.of b)) = 0 := by
    rw [sub_add_eq_sub_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hmem
  rw [map_sub, map_add] at hq
  exact sub_eq_zero.mp hq

private lemma of₁_zero (E : Type u) [EffectAlgebra E] : of₁ E 0 = 0 := by
  have h := of₁_oadd (E := E) (GeneralizedEffectAlgebra.ortho_zero_left (0 : E))
  rw [GeneralizedEffectAlgebra.oadd_zero_left] at h
  exact add_eq_left.mp h.symm

private def posWedge (E : Type u) [EffectAlgebra E] : AddSubmonoid (RelQuot E) :=
  AddSubmonoid.closure (Set.range (of₁ E))

private def pointedKer (E : Type u) [EffectAlgebra E] : AddSubgroup (RelQuot E) where
  carrier := { z | z ∈ posWedge E ∧ -z ∈ posWedge E }
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun {a b} ⟨ha, hna⟩ ⟨hb, hnb⟩ ↦
    ⟨add_mem ha hb, by rw [neg_add]; exact add_mem hna hnb⟩
  neg_mem' := fun {a} ⟨ha, hna⟩ ↦ ⟨hna, by simpa using ha⟩

private abbrev PosQuot (E : Type u) [EffectAlgebra E] : Type u :=
  RelQuot E ⧸ pointedKer E

private def universalCone (E : Type u) [EffectAlgebra E] : AddSubmonoid (PosQuot E) :=
  (posWedge E).map (QuotientAddGroup.mk' (pointedKer E))

private lemma isPointed_universalCone (E : Type u) [EffectAlgebra E] :
    (universalCone E).IsPointed := by
  rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hz_eq⟩
  have hsum_zero : QuotientAddGroup.mk' (pointedKer E) (z₁ + z₂) = 0 := by
    rw [map_add, show QuotientAddGroup.mk' (pointedKer E) z₂ =
      -QuotientAddGroup.mk' (pointedKer E) z₁ from hz_eq, add_neg_cancel]
  have hsum_mem : z₁ + z₂ ∈ pointedKer E :=
    (QuotientAddGroup.eq_zero_iff (N := pointedKer E) (z₁ + z₂)).mp hsum_zero
  have hz₁_neg : -z₁ ∈ posWedge E := by
    have heq : -z₁ = z₂ + -(z₁ + z₂) := by abel
    rw [heq]
    exact add_mem hz₂ hsum_mem.2
  exact (QuotientAddGroup.eq_zero_iff (N := pointedKer E) z₁).mpr ⟨hz₁, hz₁_neg⟩

private instance instFactIsPointedUniversalCone (E : Type u) [EffectAlgebra E] :
    Fact (universalCone E).IsPointed :=
  ⟨isPointed_universalCone E⟩

private def ofGrAux (E : Type u) [EffectAlgebra E] (a : E) :
    Order.WithCone (universalCone E) :=
  Order.WithCone.toCone (universalCone E) (QuotientAddGroup.mk' (pointedKer E) (of₁ E a))

private lemma ofGrAux_oadd {E : Type u} [EffectAlgebra E] {a b : E}
    (h : GeneralizedEffectAlgebra.Ortho a b) :
    ofGrAux E (GeneralizedEffectAlgebra.oadd a b) = ofGrAux E a + ofGrAux E b := by
  simp only [ofGrAux, of₁_oadd h, map_add]

private lemma ofGrAux_nonneg (E : Type u) [EffectAlgebra E] (a : E) : 0 ≤ ofGrAux E a := by
  rw [Order.WithCone.nonneg_iff_mem]
  exact ⟨of₁ E a, AddSubmonoid.subset_closure ⟨a, rfl⟩, rfl⟩

private lemma ofGrAux_le_one (E : Type u) [EffectAlgebra E] (a : E) :
    ofGrAux E a ≤ ofGrAux E 1 := by
  have h1 : ofGrAux E 1 = ofGrAux E a + ofGrAux E (EffectAlgebra.compl a) := by
    rw [← ofGrAux_oadd (EffectAlgebra.ortho_compl_self a), EffectAlgebra.oadd_compl_self]
  rw [← sub_nonneg, h1, add_sub_cancel_left]
  exact ofGrAux_nonneg E (EffectAlgebra.compl a)

private lemma quotFreeMap_surjective (E : Type u) [EffectAlgebra E] :
    Function.Surjective
      ((Order.WithCone.toCone (universalCone E)).toAddMonoidHom.comp
        ((QuotientAddGroup.mk' (pointedKer E)).comp (QuotientAddGroup.mk' (relSubgroup E)))) :=
  (Order.WithCone.toCone (universalCone E)).surjective.comp
    ((QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _))

private lemma addSubgroup_closure_range_ofGrAux_eq_top (E : Type u) [EffectAlgebra E] :
    AddSubgroup.closure (Set.range (ofGrAux E)) = ⊤ := by
  suffices h : ∀ x : Order.WithCone (universalCone E),
      x ∈ AddSubgroup.closure (Set.range (ofGrAux E)) from eq_top_iff.mpr fun x _ ↦ h x
  intro x
  obtain ⟨w, rfl⟩ := quotFreeMap_surjective E x
  induction w using FreeAddCommGroup.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of a => exact AddSubgroup.subset_closure ⟨a, rfl⟩
  | neg _ ha => rw [map_neg]; exact neg_mem ha
  | add _ _ hx₁ hx₂ => rw [map_add]; exact add_mem hx₁ hx₂

private lemma isOrderUnit_ofGrAux_one (E : Type u) [EffectAlgebra E] :
    Order.IsOrderUnit (ofGrAux E 1) := by
  refine Order.IsOrderUnit.of_forall_exists_le_nsmul (ofGrAux_nonneg E 1) fun x ↦ ?_
  obtain ⟨w, rfl⟩ := quotFreeMap_surjective E x
  induction w using FreeAddCommGroup.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of a => exact ⟨1, by rw [one_nsmul]; exact ofGrAux_le_one E a⟩
  | neg a _ => exact ⟨0, by rw [zero_nsmul, map_neg]; exact neg_nonpos.mpr (ofGrAux_nonneg E a)⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨n₁, hn₁⟩ := ih₁
    obtain ⟨n₂, hn₂⟩ := ih₂
    exact ⟨n₁ + n₂, by rw [map_add, add_nsmul]; exact add_le_add hn₁ hn₂⟩

private noncomputable def liftOrderHomAux {E : Type u} [EffectAlgebra E] {P : PointedPOGroup.{v}}
    (f : EffectAlgebraHom E (POInterval P)) : Order.WithCone (universalCone E) →+o P :=
  let φ₀ : FreeAddCommGroup E →+ P := FreeAddCommGroup.lift (fun a : E ↦ (f a : P))
  have hrel : relSubgroup E ≤ φ₀.ker := by
    rw [relSubgroup, AddSubgroup.closure_le]
    rintro _ ⟨a, b, hab, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub,
      FreeAddCommGroup.lift_apply_of _ (GeneralizedEffectAlgebra.oadd a b),
      FreeAddCommGroup.lift_apply_of _ a, FreeAddCommGroup.lift_apply_of _ b,
      f.map_oadd hab, POInterval.coe_oadd (f.map_ortho hab)]
    abel
  let φ₁ : RelQuot E →+ P := QuotientAddGroup.lift (relSubgroup E) φ₀ hrel
  have hwedge : ∀ z ∈ posWedge E, 0 ≤ φ₁ z := fun z hz ↦ by
    induction hz using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      change 0 ≤ φ₀ (FreeAddCommGroup.of a)
      rw [FreeAddCommGroup.lift_apply_of]
      exact (f a).nonneg
    | zero => rw [map_zero]
    | add _ _ _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  have hker : pointedKer E ≤ φ₁.ker := by
    rintro z ⟨hz, hnz⟩
    rw [AddMonoidHom.mem_ker]
    exact le_antisymm (neg_nonneg.mp (by rw [← map_neg]; exact hwedge (-z) hnz)) (hwedge z hz)
  let φ₂ : PosQuot E →+ P := QuotientAddGroup.lift (pointedKer E) φ₁ hker
  { toAddMonoidHom := φ₂.comp (Order.WithCone.ofCone (universalCone E)).toAddMonoidHom
    monotone' := fun x y hxy ↦ by
      rw [Order.WithCone.le_iff_sub_mem] at hxy
      rcases hxy with ⟨z, hz, hz_eq⟩
      rw [← sub_nonneg]
      change 0 ≤ φ₂ (Order.WithCone.ofCone (universalCone E) y) -
        φ₂ (Order.WithCone.ofCone (universalCone E) x)
      rw [← map_sub, ← hz_eq]
      exact hwedge z hz }

/-- The universal partially ordered abelian group `Gr(E)` associated to an effect algebra `E`,
equipped with the distinguished order unit given by the image of `1 : E`. -/
noncomputable def universalGroup (E : Type u) [EffectAlgebra E] : UnitalPOGroup.{u} where
  carrier := Order.WithCone (universalCone E)
  unit := ofGrAux E 1
  isOrderUnit_unit := isOrderUnit_ofGrAux_one E

namespace universalGroup

open GeneralizedEffectAlgebra EffectAlgebra

/-- Canonical map `E → Gr(E)` sending each effect to its class in `universalGroup E`. -/
noncomputable def ofGr (E : Type u) [EffectAlgebra E] (a : E) : universalGroup E :=
  ofGrAux E a

@[simp, grind =] theorem ofGr_zero (E : Type u) [EffectAlgebra E] : ofGr E 0 = 0 := by
  change Order.WithCone.toCone (universalCone E)
      (QuotientAddGroup.mk' (pointedKer E) (of₁ E 0)) = 0
  rw [of₁_zero, map_zero, map_zero]

@[grind =] theorem ofGr_oadd {E : Type u} [EffectAlgebra E] {a b : E} (h : Ortho a b) :
    ofGr E (oadd a b) = ofGr E a + ofGr E b := by exact ofGrAux_oadd h

@[simp] theorem ofGr_nonneg (E : Type u) [EffectAlgebra E] (a : E) : 0 ≤ ofGr E a := by
  exact ofGrAux_nonneg E a

@[simp] theorem ofGr_le_unit (E : Type u) [EffectAlgebra E] (a : E) :
    ofGr E a ≤ (universalGroup E).unit := by exact ofGrAux_le_one E a

@[simp, grind =] theorem ofGr_one_eq_unit (E : Type u) [EffectAlgebra E] :
    ofGr E 1 = (universalGroup E).unit := by rfl

@[simp, grind =] theorem ofGr_compl (E : Type u) [EffectAlgebra E] (a : E) :
    ofGr E (compl a) = (universalGroup E).unit - ofGr E a := by
  have h1 : ofGr E 1 = ofGr E a + ofGr E (compl a) := by
    rw [← ofGr_oadd (ortho_compl_self a), oadd_compl_self]
  rw [← ofGr_one_eq_unit, h1, add_sub_cancel_left]

/-- The image of `E` generates `universalGroup E` as an additive subgroup. -/
theorem addSubgroup_closure_range_ofGr_eq_top (E : Type u) [EffectAlgebra E] :
    AddSubgroup.closure (Set.range (ofGr E)) = ⊤ := by
  exact addSubgroup_closure_range_ofGrAux_eq_top E

/-- Pointwise extensionality on `Set.range (ofGr E)` for additive homomorphisms out of
`universalGroup E`. -/
theorem eq_of_eq_on_ofGr {E : Type u} [EffectAlgebra E] {F₁ F₂ G : Type*} [AddGroup G]
    [FunLike F₁ (universalGroup E) G] [AddMonoidHomClass F₁ (universalGroup E) G]
    [FunLike F₂ (universalGroup E) G] [AddMonoidHomClass F₂ (universalGroup E) G]
    (g₁ : F₁) (g₂ : F₂) (h : ∀ a : E, g₁ (ofGr E a) = g₂ (ofGr E a))
    (x : universalGroup E) : g₁ x = g₂ x := by
  let m₁ : universalGroup E →+ G := AddMonoidHom.ofClass g₁
  let m₂ : universalGroup E →+ G := AddMonoidHom.ofClass g₂
  have hloc : AddSubgroup.closure (Set.range (ofGr E)) ≤ AddMonoidHom.eqLocus m₁ m₂ := by
    rw [AddSubgroup.closure_le]; rintro _ ⟨a, rfl⟩; exact h a
  rw [addSubgroup_closure_range_ofGr_eq_top E, top_le_iff] at hloc
  have hx : x ∈ AddMonoidHom.eqLocus m₁ m₂ := by rw [hloc]; trivial
  exact hx

/-- Characterization of the positive cone of `universalGroup E` as finite sums of elements in
the range of `ofGr E`. -/
theorem nonneg_iff_exists_list_ofGr (E : Type u) [EffectAlgebra E] {x : universalGroup E} :
    0 ≤ x ↔ ∃ as : List E, x = (as.map (ofGr E)).sum := by
  constructor
  · intro hx
    obtain ⟨z, hz, hzx⟩ := (Order.WithCone.nonneg_iff_mem (C := universalCone E) (x := x)).mp hx
    have hx_eq : x = Order.WithCone.toCone (universalCone E)
        (QuotientAddGroup.mk' (pointedKer E) z) :=
      (Order.WithCone.ofCone (universalCone E)).injective (by simpa using hzx.symm)
    suffices h : ∀ z ∈ posWedge E, ∃ as : List E,
        Order.WithCone.toCone (universalCone E) (QuotientAddGroup.mk' (pointedKer E) z) =
          (as.map (ofGr E)).sum from
      let ⟨as, has⟩ := h z hz; ⟨as, hx_eq.trans has⟩
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      refine ⟨[a], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; rfl
    | zero => exact ⟨[], by simp; rfl⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨as₁, has₁⟩ := ih₁; obtain ⟨as₂, has₂⟩ := ih₂
      refine ⟨as₁ ++ as₂, ?_⟩
      rw [map_add, map_add, List.map_append, List.sum_append, ← has₁, ← has₂]; rfl
  · rintro ⟨as, rfl⟩
    exact List.sum_nonneg fun y hy ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy; exact ofGr_nonneg E a

/-- Canonical unit effect algebra morphism `E → POInterval (universalGroup E).toPointedPOGroup`
sending `a ↦ ofGr E a`. -/
noncomputable def unitHom (E : Type u) [EffectAlgebra E] :
    EffectAlgebraHom E (POInterval (universalGroup E).toPointedPOGroup) where
  toFun a := ⟨ofGr E a, ofGr_nonneg E a, ofGr_le_unit E a⟩
  map_oadd?_some' {a b s} h := by
    obtain ⟨hab, hs⟩ := oadd?_eq_some_iff.mp h
    refine POInterval.oadd?_eq_some_iff.mpr ⟨?_, ?_⟩
    · change ofGr E a + ofGr E b ≤ (universalGroup E).unit
      rw [← ofGr_oadd hab, hs]; exact ofGr_le_unit E s
    · change ofGr E s = ofGr E a + ofGr E b; rw [← hs, ofGr_oadd hab]
  map_one' := POInterval.ext <| by
    change ofGr E 1 = ((1 : POInterval (universalGroup E).toPointedPOGroup) : universalGroup E)
    rw [POInterval.coe_one, ofGr_one_eq_unit]

@[simp, grind =] theorem unitHom_coe (E : Type u) [EffectAlgebra E] (a : E) :
    ((unitHom E a : POInterval (universalGroup E).toPointedPOGroup) : universalGroup E) =
      ofGr E a := by rfl

/-- Universe-polymorphic universal lift of `f : EffectAlgebraHom E (POInterval P)` into any
pointed partially ordered abelian group `P : PointedPOGroup.{v}`, returning an ordered additive
group homomorphism `universalGroup E →+o P`. -/
noncomputable def liftOrderHom {E : Type u} [EffectAlgebra E] {P : PointedPOGroup.{v}}
    (f : EffectAlgebraHom E (POInterval P)) : universalGroup E →+o P :=
  liftOrderHomAux f

@[simp, grind =] theorem liftOrderHom_ofGr {E : Type u} [EffectAlgebra E] {P : PointedPOGroup.{v}}
    (f : EffectAlgebraHom E (POInterval P)) (a : E) :
    liftOrderHom f (ofGr E a) = f a := by
  change FreeAddCommGroup.lift (fun x : E ↦ (f x : P)) (FreeAddCommGroup.of a) = (f a : P)
  exact FreeAddCommGroup.lift_apply_of (fun x : E ↦ (f x : P)) a

@[simp, grind =] theorem liftOrderHom_unit {E : Type u} [EffectAlgebra E] {P : PointedPOGroup.{v}}
    (f : EffectAlgebraHom E (POInterval P)) :
    liftOrderHom f (universalGroup E).unit = P.point := by
  rw [← ofGr_one_eq_unit, liftOrderHom_ofGr, f.map_one, POInterval.coe_one]

/-- Uniqueness of `liftOrderHom`: any `OrderAddMonoidHom` agreeing with `f` on `ofGr E` equals
`liftOrderHom f`. -/
theorem liftOrderHom_unique {E : Type u} [EffectAlgebra E] {P : PointedPOGroup.{v}}
    (f : EffectAlgebraHom E (POInterval P)) (g : universalGroup E →+o P)
    (hg : ∀ a : E, g (ofGr E a) = f a) : g = liftOrderHom f :=
  OrderAddMonoidHom.ext <| eq_of_eq_on_ofGr g (liftOrderHom f) fun a ↦
    (hg a).trans (liftOrderHom_ofGr f a).symm

/-- Universal lift of `f : EffectAlgebraHom E (POInterval P)` into a `PointedPOGroupHom`
from `(universalGroup E).toPointedPOGroup` to `P`. -/
noncomputable def liftPointed {E : Type u} [EffectAlgebra E] {P : PointedPOGroup.{u}}
    (f : EffectAlgebraHom E (POInterval P)) :
    PointedPOGroupHom (universalGroup E).toPointedPOGroup P where
  toOrderAddMonoidHom := liftOrderHom f
  map_point' := liftOrderHom_unit f

@[simp, grind =] theorem liftPointed_ofGr {E : Type u} [EffectAlgebra E] {P : PointedPOGroup.{u}}
    (f : EffectAlgebraHom E (POInterval P)) (a : E) :
    liftPointed f (ofGr E a) = f a := by exact liftOrderHom_ofGr f a

/-- Uniqueness of the universal pointed homomorphism `liftPointed f`. -/
theorem liftPointed_unique {E : Type u} [EffectAlgebra E] {P : PointedPOGroup.{u}}
    (f : EffectAlgebraHom E (POInterval P))
    (g : PointedPOGroupHom (universalGroup E).toPointedPOGroup P)
    (hg : ∀ a : E, g (ofGr E a) = f a) : g = liftPointed f :=
  PointedPOGroupHom.ext <| eq_of_eq_on_ofGr g (liftPointed f) fun a ↦
    (hg a).trans (liftPointed_ofGr f a).symm

/-- Universal lift of `f : EffectAlgebraHom E (POInterval A.toPointedPOGroup)` into a unital
homomorphism `UnitalPOGroupHom (universalGroup E) A`. -/
noncomputable def lift {E : Type u} [EffectAlgebra E] {A : UnitalPOGroup.{u}}
    (f : EffectAlgebraHom E (POInterval A.toPointedPOGroup)) :
    UnitalPOGroupHom (universalGroup E) A where
  toOrderAddMonoidHom := liftOrderHom f
  map_unit' := liftOrderHom_unit f

@[simp, grind =] theorem lift_ofGr {E : Type u} [EffectAlgebra E] {A : UnitalPOGroup.{u}}
    (f : EffectAlgebraHom E (POInterval A.toPointedPOGroup)) (a : E) :
    lift f (ofGr E a) = f a := by exact liftOrderHom_ofGr f a

/-- Uniqueness of the universal unital homomorphism `lift f`. -/
theorem lift_unique {E : Type u} [EffectAlgebra E] {A : UnitalPOGroup.{u}}
    (f : EffectAlgebraHom E (POInterval A.toPointedPOGroup))
    (g : UnitalPOGroupHom (universalGroup E) A)
    (hg : ∀ a : E, g (ofGr E a) = f a) : g = lift f :=
  UnitalPOGroupHom.ext <| eq_of_eq_on_ofGr g (lift f) fun a ↦
    (hg a).trans (lift_ofGr f a).symm

/-- Universal equivalence between `EffectAlgebraHom E (POInterval P)` and
`PointedPOGroupHom (universalGroup E).toPointedPOGroup P`. -/
@[expose]
noncomputable def homEquivPointed (E : Type u) [EffectAlgebra E] (P : PointedPOGroup.{u}) :
    EffectAlgebraHom E (POInterval P) ≃
      PointedPOGroupHom (universalGroup E).toPointedPOGroup P where
  toFun := liftPointed
  invFun g := (POInterval.mapHom g).comp (unitHom E)
  left_inv f := by
    ext a
    rw [EffectAlgebraHom.comp_apply, POInterval.mapHom_coe, unitHom_coe, liftPointed_ofGr]
  right_inv g := (liftPointed_unique _ g fun a ↦ by
    rw [EffectAlgebraHom.comp_apply, POInterval.mapHom_coe, unitHom_coe]).symm

/-- Universal equivalence between `EffectAlgebraHom E (POInterval A.toPointedPOGroup)` and
`UnitalPOGroupHom (universalGroup E) A`. -/
@[expose] noncomputable def homEquiv (E : Type u) [EffectAlgebra E] (A : UnitalPOGroup.{u}) :
    EffectAlgebraHom E (POInterval A.toPointedPOGroup) ≃
      UnitalPOGroupHom (universalGroup E) A where
  toFun := lift
  invFun g := (POInterval.mapHom g.toPointedPOGroupHom).comp (unitHom E)
  left_inv f := by
    ext a; rw [EffectAlgebraHom.comp_apply, POInterval.mapHom_coe, unitHom_coe,
      UnitalPOGroupHom.toPointedPOGroupHom_apply, lift_ofGr]
  right_inv g := (lift_unique _ g fun a ↦ by
    rw [EffectAlgebraHom.comp_apply, POInterval.mapHom_coe, unitHom_coe,
      UnitalPOGroupHom.toPointedPOGroupHom_apply]).symm

/-- Functorial action of `EffectAlgebraHom E F` on universal groups `Gr(E) → Gr(F)`. -/
noncomputable def mapHom {E F : Type u} [EffectAlgebra E] [EffectAlgebra F]
    (f : EffectAlgebraHom E F) : UnitalPOGroupHom (universalGroup E) (universalGroup F) :=
  lift ((unitHom F).comp f)

@[simp, grind =] theorem mapHom_ofGr {E F : Type u} [EffectAlgebra E] [EffectAlgebra F]
    (f : EffectAlgebraHom E F) (a : E) : mapHom f (ofGr E a) = ofGr F (f a) := by
  change lift ((unitHom F).comp f) (ofGr E a) = ofGr F (f a)
  rw [lift_ofGr, EffectAlgebraHom.comp_apply, unitHom_coe]

@[simp] theorem mapHom_id (E : Type u) [EffectAlgebra E] :
    mapHom (EffectAlgebraHom.id : EffectAlgebraHom E E) =
      UnitalPOGroupHom.id (universalGroup E) :=
  (lift_unique _ (UnitalPOGroupHom.id (universalGroup E)) fun a ↦ by
    rw [EffectAlgebraHom.comp_apply, EffectAlgebraHom.id_apply, unitHom_coe,
      UnitalPOGroupHom.id_apply]).symm

@[simp] theorem mapHom_comp {E F G : Type u} [EffectAlgebra E] [EffectAlgebra F] [EffectAlgebra G]
    (g : EffectAlgebraHom F G) (f : EffectAlgebraHom E F) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) :=
  (lift_unique _ ((mapHom g).comp (mapHom f)) fun a ↦ by
    rw [UnitalPOGroupHom.comp_apply, mapHom_ofGr, mapHom_ofGr, EffectAlgebraHom.comp_apply,
      EffectAlgebraHom.comp_apply, unitHom_coe]).symm

/-- Every element of `[0, unit]` in `universalGroup E` is a finite orthogonal sum of elements in
the image of `unitHom E: E → POInterval (universalGroup E)`. -/
theorem unit_listOrthoSum (E : Type u) [EffectAlgebra E]
    (y : POInterval (universalGroup E).toPointedPOGroup) :
    ∃ as : List E, ListOrthoSum (as.map (unitHom E)) y := by
  obtain ⟨as, has⟩ := (nonneg_iff_exists_list_ofGr E).mp y.nonneg
  refine ⟨as, POInterval.listOrthoSum_iff_sum_eq.mpr ?_⟩
  rw [List.map_map]; exact has.symm

end universalGroup

/-- The universal group functor `Gr : EffectCat.{u} ⥤ POGUnitCat.{u}`. -/
@[expose] noncomputable def universalGroupFunctor : EffectCat.{u} ⥤ POGUnitCat.{u} where
  obj E := universalGroup E
  map f := POGUnitCat.ofHom (universalGroup.mapHom f.hom)
  map_id E := POGUnitCat.ext fun x ↦ by
    change (universalGroup.mapHom (𝟙 E : E ⟶ E).hom) x = x
    rw [EffectCat.hom_id, universalGroup.mapHom_id, UnitalPOGroupHom.id_apply]
  map_comp f g := POGUnitCat.ext fun x ↦ by
    change (universalGroup.mapHom (f ≫ g).hom) x =
      (universalGroup.mapHom g.hom) ((universalGroup.mapHom f.hom) x)
    rw [EffectCat.hom_comp, universalGroup.mapHom_comp, UnitalPOGroupHom.comp_apply]

@[simp] theorem universalGroupFunctor_obj (E : EffectCat.{u}) :
    universalGroupFunctor.obj E = universalGroup E := by rfl

@[simp] theorem universalGroupFunctor_map {E F : EffectCat.{u}} (f : E ⟶ F) :
    universalGroupFunctor.map f = POGUnitCat.ofHom (universalGroup.mapHom f.hom) := by rfl

/-- Mundici's adjunction `universalGroupFunctor.{u} ⊣ mundiciFunctor.{u}` (`Gr ⊣ Γ`). -/
noncomputable def universalGroupAdjunction :
    universalGroupFunctor.{u} ⊣ mundiciFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun E A ↦
        { toFun := fun g ↦
            let gh : UnitalPOGroupHom (universalGroup E) A := g.hom
            EffectCat.ofHom ((POInterval.mapHom gh.toPointedPOGroupHom).comp
              (universalGroup.unitHom E))
          invFun := fun f ↦ POGUnitCat.ofHom (universalGroup.lift f.hom)
          left_inv := fun g ↦ POGUnitCat.ext fun x ↦ by
            dsimp only [universalGroupFunctor] at g x ⊢
            let gh : UnitalPOGroupHom (universalGroup E) A := g.hom
            let fh : EffectAlgebraHom E (POInterval A.toPointedPOGroup) :=
              (POInterval.mapHom gh.toPointedPOGroupHom).comp (universalGroup.unitHom E)
            change universalGroup.lift fh x = gh x
            exact universalGroup.eq_of_eq_on_ofGr (universalGroup.lift fh) gh (fun a ↦ by
              rw [universalGroup.lift_ofGr]
              change ((POInterval.mapHom gh.toPointedPOGroupHom).comp
                (universalGroup.unitHom E) a : A) = gh (universalGroup.ofGr E a)
              rw [EffectAlgebraHom.comp_apply, POInterval.mapHom_coe, universalGroup.unitHom_coe,
                UnitalPOGroupHom.toPointedPOGroupHom_apply]) x
          right_inv := fun f ↦ EffectCat.ext fun a ↦ POInterval.ext <| by
            let fh : EffectAlgebraHom E (POInterval A.toPointedPOGroup) := f.hom
            change ((POInterval.mapHom (universalGroup.lift fh).toPointedPOGroupHom).comp
              (universalGroup.unitHom E) a : A) = (fh a : A)
            rw [EffectAlgebraHom.comp_apply, POInterval.mapHom_coe, universalGroup.unitHom_coe,
              UnitalPOGroupHom.toPointedPOGroupHom_apply, universalGroup.lift_ofGr] }
      homEquiv_naturality_left_symm := fun {E' E A} g f ↦ POGUnitCat.ext fun x ↦ by
        let fh : EffectAlgebraHom E (POInterval A.toPointedPOGroup) := f.hom
        let fg : EffectAlgebraHom E' (POInterval A.toPointedPOGroup) := (g ≫ f).hom
        let compHom : UnitalPOGroupHom (universalGroup E') A :=
          (universalGroup.lift fh).comp (universalGroup.mapHom g.hom)
        change universalGroup.lift fg x = compHom x
        exact universalGroup.eq_of_eq_on_ofGr (universalGroup.lift fg) compHom (fun a ↦ by
          rw [universalGroup.lift_ofGr, UnitalPOGroupHom.comp_apply, universalGroup.mapHom_ofGr,
            universalGroup.lift_ofGr]
          exact congrArg POInterval.val (EffectCat.comp_apply g f a)) x
      homEquiv_naturality_right := fun {E A B} g h ↦ EffectCat.ext fun a ↦ POInterval.ext <| by
        rw [EffectCat.comp_apply, mundiciFunctor_map_val]
        let gh : UnitalPOGroupHom (universalGroup E) B := (g ≫ h).hom
        let g0 : UnitalPOGroupHom (universalGroup E) A := g.hom
        change ((POInterval.mapHom gh.toPointedPOGroupHom).comp
            (universalGroup.unitHom E) a).val =
          h ((POInterval.mapHom g0.toPointedPOGroupHom).comp
            (universalGroup.unitHom E) a).val
        rw [EffectAlgebraHom.comp_apply, EffectAlgebraHom.comp_apply, POInterval.mapHom_coe,
          POInterval.mapHom_coe, universalGroup.unitHom_coe,
          UnitalPOGroupHom.toPointedPOGroupHom_apply,
          UnitalPOGroupHom.toPointedPOGroupHom_apply]
        exact POGUnitCat.comp_apply g h (universalGroup.ofGr E a) }

@[simp] theorem universalGroupAdjunction_unit_app (E : EffectCat.{u}) :
    universalGroupAdjunction.unit.app E = EffectCat.ofHom (universalGroup.unitHom E) := by
  rw [universalGroupAdjunction, Adjunction.mkOfHomEquiv_unit_app]
  refine EffectCat.ext fun a ↦ POInterval.ext ?_
  dsimp only
  let idh : UnitalPOGroupHom (universalGroup E) (universalGroup E) :=
    POGUnitCat.Hom.hom (𝟙 (universalGroupFunctor.obj E))
  change ((POInterval.mapHom idh.toPointedPOGroupHom).comp (universalGroup.unitHom E) a).val =
    ((EffectCat.ofHom (universalGroup.unitHom E)) a).val
  rw [EffectAlgebraHom.comp_apply, POInterval.mapHom_coe, universalGroup.unitHom_coe,
    UnitalPOGroupHom.toPointedPOGroupHom_apply, EffectCat.ofHom_apply,
    universalGroup.unitHom_coe]
  exact POGUnitCat.id_apply (universalGroupFunctor.obj E) (universalGroup.ofGr E a)

@[simp] theorem universalGroupAdjunction_counit_app (A : POGUnitCat.{u}) :
    universalGroupAdjunction.counit.app A =
      POGUnitCat.ofHom (universalGroup.lift EffectAlgebraHom.id) := by
  rw [universalGroupAdjunction, Adjunction.mkOfHomEquiv_counit_app]
  rfl

section CanonicalTwoObj
open scoped EffectAlgebra.Instances

/-- Canonical isomorphism `Gr(twoObj.{u}) ≅ (ULift.{u} ℤ, up 1)` in `POGUnitCat.{u}`. -/
noncomputable def universalGroupTwoIso :
    (universalGroup (ULift.{u} Bool) : POGUnitCat.{u}) ≅ uliftIntUnitalPOGroup.{u} where
  hom := POGUnitCat.ofHom (universalGroup.lift
    (EffectAlgebraHom.uliftBoolHom (POInterval uliftIntUnitalPOGroup.toPointedPOGroup)))
  inv := POGUnitCat.ofHom (UnitalPOGroupHom.uliftIntHom (universalGroup (ULift.{u} Bool)))
  hom_inv_id := POGUnitCat.ext fun x ↦ by
    let g1 : UnitalPOGroupHom (universalGroup (ULift.{u} Bool))
        (universalGroup (ULift.{u} Bool)) :=
      (UnitalPOGroupHom.uliftIntHom (universalGroup (ULift.{u} Bool))).comp
        (universalGroup.lift
          (EffectAlgebraHom.uliftBoolHom (POInterval uliftIntUnitalPOGroup.toPointedPOGroup)))
    change g1 x = x
    exact universalGroup.eq_of_eq_on_ofGr g1 (UnitalPOGroupHom.id _) (fun b ↦ by
      rw [UnitalPOGroupHom.comp_apply, universalGroup.lift_ofGr, UnitalPOGroupHom.id_apply]
      rcases b with ⟨_ | _⟩
      · rw [EffectAlgebraHom.uliftBoolHom_false, POInterval.coe_zero, map_zero,
          ← EffectAlgebra.uliftBool_zero, universalGroup.ofGr_zero]
      · rw [EffectAlgebraHom.uliftBoolHom_true, POInterval.coe_one, ← EffectAlgebra.uliftBool_one,
          universalGroup.ofGr_one_eq_unit, UnitalPOGroup.point_toPointedPOGroup,
          UnitalPOGroupHom.map_unit]) x
  inv_hom_id := POGUnitCat.uliftIntInitial.hom_ext _ _

@[simp, grind =] theorem universalGroupTwoIso_hom_ofGr_false :
    universalGroupTwoIso.{u}.hom (universalGroup.ofGr (ULift.{u} Bool) ⟨false⟩) = 0 := by
  change universalGroup.lift _ (universalGroup.ofGr (ULift.{u} Bool) ⟨false⟩) = 0
  rw [universalGroup.lift_ofGr, EffectAlgebraHom.uliftBoolHom_false, POInterval.coe_zero]

@[simp, grind =] theorem universalGroupTwoIso_hom_ofGr_true :
    universalGroupTwoIso.{u}.hom (universalGroup.ofGr (ULift.{u} Bool) ⟨true⟩) =
      uliftIntUnitalPOGroup.{u}.unit := by
  change universalGroup.lift _ (universalGroup.ofGr (ULift.{u} Bool) ⟨true⟩) = _
  rw [universalGroup.lift_ofGr, EffectAlgebraHom.uliftBoolHom_true, POInterval.coe_one]

@[simp, grind =] theorem universalGroupTwoIso_inv_apply (k : ULift.{u} ℤ) :
    universalGroupTwoIso.{u}.inv k = k.down • (universalGroup (ULift.{u} Bool)).unit := by
  exact UnitalPOGroupHom.uliftIntHom_apply (universalGroup (ULift.{u} Bool)) k

/-- `universalGroupFunctor.obj EffectCat.twoObj.{u}` is initial in `POGUnitCat.{u}`. -/
@[expose] noncomputable def universalGroupTwoInitial :
    Limits.IsInitial (universalGroupFunctor.obj EffectCat.twoObj.{u}) :=
  POGUnitCat.uliftIntInitial.ofIso universalGroupTwoIso.{u}.symm

end CanonicalTwoObj

end UniversalGroup

/-! ### Internal Generalized Effect Algebra Hom `[A, B]_GEA` and Interval Adjunction -/

section InternalGEA

open GeneralizedEffectAlgebra EffectAlgebra

/-- Sub-unital monotone additive group homomorphisms `A →+o B` satisfying `g A.unit ≤ B.unit`,
carrying a canonical generalized effect algebra structure `[A, B]_GEA`. -/
structure UnitalPOGHomGEA (A : UnitalPOGroup.{u}) (B : UnitalPOGroup.{v}) : Type (max u v) where
  /-- The underlying monotone additive group homomorphism `A →+o B`. -/
  toOrderAddMonoidHom : A →+o B
  /-- Sub-unital bound `toOrderAddMonoidHom A.unit ≤ B.unit`. -/
  map_unit_le' : toOrderAddMonoidHom A.unit ≤ B.unit

namespace UnitalPOGHomGEA

/-- Coercion of `UnitalPOGHomGEA A B` to functions `A → B`. -/
instance instFunLike {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}} :
    FunLike (UnitalPOGHomGEA A B) A B where
  coe g := g.toOrderAddMonoidHom
  coe_injective g₁ g₂ h := by cases g₁; cases g₂; congr 1; exact DFunLike.coe_injective h

/-- Additive monoid homomorphism class instance on `UnitalPOGHomGEA A B`. -/
instance instAddMonoidHomClass {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}} :
    AddMonoidHomClass (UnitalPOGHomGEA A B) A B where
  map_add g := map_add g.toOrderAddMonoidHom
  map_zero g := map_zero g.toOrderAddMonoidHom

/-- Order-preserving homomorphism class instance on `UnitalPOGHomGEA A B`. -/
instance instOrderHomClass {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}} :
    OrderHomClass (UnitalPOGHomGEA A B) A B where
  map_rel g _ _ h := g.toOrderAddMonoidHom.monotone' h

@[ext] theorem ext {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}} {g₁ g₂ : UnitalPOGHomGEA A B}
    (h : ∀ a : A, g₁ a = g₂ a) : g₁ = g₂ := DFunLike.ext g₁ g₂ h

@[simp, grind =] theorem mk_apply {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}} (g : A →+o B)
    (hg : g A.unit ≤ B.unit) (a : A) : (UnitalPOGHomGEA.mk g hg) a = g a := by rfl

@[simp, grind =] theorem toOrderAddMonoidHom_apply {A : UnitalPOGroup.{u}}
    {B : UnitalPOGroup.{v}} (g : UnitalPOGHomGEA A B) (a : A) :
    g.toOrderAddMonoidHom a = g a := by rfl

theorem map_unit_le {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    (g : UnitalPOGHomGEA A B) : g A.unit ≤ B.unit := by exact g.map_unit_le'

private lemma map_nonneg_of_nonneg {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    (g : UnitalPOGHomGEA A B) {a : A} (ha : 0 ≤ a) : 0 ≤ g a := by
  simpa using OrderHomClass.mono g ha

private lemma dite_oadd_eq_some_iff {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    {g₁ g₂ g₃ : UnitalPOGHomGEA A B} :
    @dite (Option (UnitalPOGHomGEA A B)) (g₁ A.unit + g₂ A.unit ≤ B.unit)
        (Classical.propDecidable _)
        (fun h ↦ some ⟨g₁.toOrderAddMonoidHom + g₂.toOrderAddMonoidHom, h⟩) (fun _ ↦ none) =
      some g₃ ↔ g₁ A.unit + g₂ A.unit ≤ B.unit ∧ ∀ a : A, g₃ a = g₁ a + g₂ a := by
  classical
  split_ifs with h
  · exact ⟨fun hg ↦ by obtain rfl := Option.some.inj hg; exact ⟨h, fun _ ↦ rfl⟩,
      fun ⟨_, hval⟩ ↦ congrArg some (ext fun a ↦ (hval a).symm)⟩
  · exact ⟨False.elim, fun ⟨h', _⟩ ↦ (h h').elim⟩

private lemma assoc_left_iff {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    (g₁ g₂ g₃ s : UnitalPOGHomGEA A B) :
    ((@dite (Option (UnitalPOGHomGEA A B)) (g₁ A.unit + g₂ A.unit ≤ B.unit)
        (Classical.propDecidable _)
        (fun h ↦ some ⟨g₁.toOrderAddMonoidHom + g₂.toOrderAddMonoidHom, h⟩)
        (fun _ ↦ none)).bind fun g₁₂ ↦
      @dite (Option (UnitalPOGHomGEA A B)) (g₁₂ A.unit + g₃ A.unit ≤ B.unit)
        (Classical.propDecidable _)
        (fun h ↦ some ⟨g₁₂.toOrderAddMonoidHom + g₃.toOrderAddMonoidHom, h⟩)
        (fun _ ↦ none)) = some s ↔
      g₁ A.unit + g₂ A.unit + g₃ A.unit ≤ B.unit ∧ ∀ a : A, s a = g₁ a + g₂ a + g₃ a := by
  simp only [Option.bind_eq_some_iff, dite_oadd_eq_some_iff]
  refine ⟨fun ⟨g₁₂, ⟨_, hg₁₂⟩, hs_le, hs_val⟩ ↦
      ⟨by simpa [hg₁₂] using hs_le, fun a ↦ by rw [hs_val a, hg₁₂ a]⟩,
    fun ⟨hle, hval⟩ ↦ ?_⟩
  have h12 : g₁ A.unit + g₂ A.unit ≤ B.unit :=
    (le_add_of_nonneg_right (map_nonneg_of_nonneg g₃ A.isOrderUnit_unit.nonneg)).trans hle
  exact ⟨⟨g₁.toOrderAddMonoidHom + g₂.toOrderAddMonoidHom, h12⟩, ⟨h12, fun _ ↦ rfl⟩, hle, hval⟩

private lemma assoc_right_iff {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    (g₁ g₂ g₃ s : UnitalPOGHomGEA A B) :
    ((@dite (Option (UnitalPOGHomGEA A B)) (g₂ A.unit + g₃ A.unit ≤ B.unit)
        (Classical.propDecidable _)
        (fun h ↦ some ⟨g₂.toOrderAddMonoidHom + g₃.toOrderAddMonoidHom, h⟩)
        (fun _ ↦ none)).bind fun g₂₃ ↦
      @dite (Option (UnitalPOGHomGEA A B)) (g₁ A.unit + g₂₃ A.unit ≤ B.unit)
        (Classical.propDecidable _)
        (fun h ↦ some ⟨g₁.toOrderAddMonoidHom + g₂₃.toOrderAddMonoidHom, h⟩)
        (fun _ ↦ none)) = some s ↔
      g₁ A.unit + g₂ A.unit + g₃ A.unit ≤ B.unit ∧ ∀ a : A, s a = g₁ a + g₂ a + g₃ a := by
  simp only [Option.bind_eq_some_iff, dite_oadd_eq_some_iff]
  refine ⟨fun ⟨g₂₃, ⟨_, hg₂₃⟩, hs_le, hs_val⟩ ↦
      ⟨by rw [add_assoc]; simpa [hg₂₃] using hs_le, fun a ↦ by rw [hs_val a, hg₂₃ a, add_assoc]⟩,
    fun ⟨hle, hval⟩ ↦ ?_⟩
  have h23 : g₂ A.unit + g₃ A.unit ≤ B.unit :=
    (le_add_of_nonneg_left (map_nonneg_of_nonneg g₁ A.isOrderUnit_unit.nonneg)).trans
      (by simpa [add_assoc] using hle)
  exact ⟨⟨g₂.toOrderAddMonoidHom + g₃.toOrderAddMonoidHom, h23⟩, ⟨h23, fun _ ↦ rfl⟩,
    by simpa [add_assoc] using hle, fun a ↦ by rw [hval a, add_assoc]; rfl⟩

/-- Canonical `GeneralizedEffectAlgebra` instance on `UnitalPOGHomGEA A B`. -/
noncomputable instance instGeneralizedEffectAlgebra {A : UnitalPOGroup.{u}}
    {B : UnitalPOGroup.{v}} : GeneralizedEffectAlgebra (UnitalPOGHomGEA A B) where
  zero := ⟨0, B.isOrderUnit_unit.nonneg⟩
  oadd? g₁ g₂ :=
    @dite (Option (UnitalPOGHomGEA A B)) (g₁ A.unit + g₂ A.unit ≤ B.unit)
      (Classical.propDecidable _)
      (fun h ↦ some ⟨g₁.toOrderAddMonoidHom + g₂.toOrderAddMonoidHom, h⟩) (fun _ ↦ none)
  oadd?_comm g₁ g₂ := by
    exact Option.ext fun s ↦ by
      rw [dite_oadd_eq_some_iff, dite_oadd_eq_some_iff, add_comm (g₁ A.unit) (g₂ A.unit)]
      exact and_congr_right fun _ ↦ forall_congr' fun a ↦ by rw [add_comm (g₁ a) (g₂ a)]
  oadd?_assoc g₁ g₂ g₃ := by
    exact Option.ext fun s ↦
      (assoc_left_iff g₁ g₂ g₃ s).trans (assoc_right_iff g₁ g₂ g₃ s).symm
  zero_oadd? g := by
    exact dite_oadd_eq_some_iff.mpr
      ⟨by change (0 : A →+o B) A.unit + g A.unit ≤ B.unit; simpa using g.map_unit_le,
       fun a ↦ by change g a = (0 : A →+o B) a + g a; simp⟩
  oadd?_cancel {g₁ g₂ g₃ s} h12 h13 := by
    exact ext fun a ↦ add_left_cancel ((Iff.mp dite_oadd_eq_some_iff h12).2 a |>.symm.trans
      ((Iff.mp dite_oadd_eq_some_iff h13).2 a))
  eq_zero_of_oadd?_eq_zero {g₁ g₂} h12 := by
    obtain ⟨_, hs0⟩ := Iff.mp dite_oadd_eq_some_iff h12
    have hnonneg : ∀ a : A, 0 ≤ a → g₁ a = 0 := fun a ha ↦ le_antisymm
      ((le_add_of_nonneg_right (map_nonneg_of_nonneg g₂ ha)).trans (hs0 a).symm.le)
      (map_nonneg_of_nonneg g₁ ha)
    ext a; obtain ⟨n, hlo, _⟩ := A.isOrderUnit_unit.2 a
    have h1 := hnonneg (a + n • A.unit) (neg_le_iff_add_nonneg.mp hlo)
    have h2 := hnonneg (n • A.unit) (nsmul_nonneg A.isOrderUnit_unit.nonneg n)
    rwa [map_add, h2, add_zero] at h1

@[simp, grind =] theorem zero_apply {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}} (a : A) :
    (0 : UnitalPOGHomGEA A B) a = 0 := by rfl

@[simp, grind =] theorem oadd?_eq_some_iff {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    {g₁ g₂ g₃ : UnitalPOGHomGEA A B} :
    oadd? g₁ g₂ = some g₃ ↔ g₁ A.unit + g₂ A.unit ≤ B.unit ∧ ∀ a : A, g₃ a = g₁ a + g₂ a := by
  exact dite_oadd_eq_some_iff

@[simp, grind =] theorem ortho_iff {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    {g₁ g₂ : UnitalPOGHomGEA A B} : Ortho g₁ g₂ ↔ g₁ A.unit + g₂ A.unit ≤ B.unit := by
  rw [ortho_def, Option.isSome_iff_exists]
  exact ⟨fun ⟨_, hg⟩ ↦ (oadd?_eq_some_iff.mp hg).1,
    fun h ↦ ⟨⟨g₁.toOrderAddMonoidHom + g₂.toOrderAddMonoidHom, h⟩,
      oadd?_eq_some_iff.mpr ⟨h, fun _ ↦ rfl⟩⟩⟩

@[simp, grind =] theorem oadd_apply {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    {g₁ g₂ : UnitalPOGHomGEA A B} (h : Ortho g₁ g₂) (a : A) : oadd g₁ g₂ a = g₁ a + g₂ a := by
  have hle : g₁ A.unit + g₂ A.unit ≤ B.unit := ortho_iff.mp h
  have hopt : oadd? g₁ g₂ = some ⟨g₁.toOrderAddMonoidHom + g₂.toOrderAddMonoidHom, hle⟩ :=
    oadd?_eq_some_iff.mpr ⟨hle, fun _ ↦ rfl⟩
  rw [oadd_def, hopt, Option.getD_some]; rfl

private def subOrderHom {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    (g₂ g₁ : UnitalPOGHomGEA A B) (hle : ∀ a : A, 0 ≤ a → g₁ a ≤ g₂ a) : A →+o B where
  toAddMonoidHom :=
    g₂.toOrderAddMonoidHom.toAddMonoidHom - g₁.toOrderAddMonoidHom.toAddMonoidHom
  monotone' := fun x y hxy ↦ by
    change g₂ x - g₁ x ≤ g₂ y - g₁ y
    have hsub : 0 ≤ g₂ (y - x) - g₁ (y - x) := sub_nonneg.mpr (hle (y - x) (sub_nonneg.mpr hxy))
    rw [map_sub, map_sub] at hsub
    rw [← sub_nonneg]
    have hid : (g₂ y - g₁ y) - (g₂ x - g₁ x) = (g₂ y - g₂ x) - (g₁ y - g₁ x) := by abel
    rwa [hid]

/-- Characterization of the algebraic order on `UnitalPOGHomGEA A B` via pointwise comparison
on `A⁺`. -/
@[simp, grind =] theorem le_iff {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    {g₁ g₂ : UnitalPOGHomGEA A B} : g₁ ≤ g₂ ↔ ∀ a : A, 0 ≤ a → g₁ a ≤ g₂ a := by
  constructor
  · rintro ⟨d, hd⟩ a ha
    rw [(oadd?_eq_some_iff.mp hd).2 a]
    exact le_add_of_nonneg_right (map_nonneg_of_nonneg d ha)
  · intro hle
    have hd_unit : subOrderHom g₂ g₁ hle A.unit ≤ B.unit :=
      (sub_le_self (g₂ A.unit) (map_nonneg_of_nonneg g₁ A.isOrderUnit_unit.nonneg)).trans
        g₂.map_unit_le
    refine ⟨⟨subOrderHom g₂ g₁ hle, hd_unit⟩, oadd?_eq_some_iff.mpr ⟨?_, fun a ↦ ?_⟩⟩
    · change g₁ A.unit + (g₂ A.unit - g₁ A.unit) ≤ B.unit
      simpa [add_sub_cancel] using g₂.map_unit_le
    · change g₂ a = g₁ a + (g₂ a - g₁ a); simp

@[simp, grind =] theorem osub_apply {A : UnitalPOGroup.{u}} {B : UnitalPOGroup.{v}}
    {g₁ g₂ : UnitalPOGHomGEA A B} (h : g₁ ≤ g₂) (a : A) : osub g₂ g₁ a = g₂ a - g₁ a := by
  have hle := le_iff.mp h
  have hd_unit : subOrderHom g₂ g₁ hle A.unit ≤ B.unit :=
    (sub_le_self (g₂ A.unit) (map_nonneg_of_nonneg g₁ A.isOrderUnit_unit.nonneg)).trans
      g₂.map_unit_le
  have hopt : oadd? g₁ ⟨subOrderHom g₂ g₁ hle, hd_unit⟩ = some g₂ := oadd?_eq_some_iff.mpr
    ⟨by change g₁ A.unit + (g₂ A.unit - g₁ A.unit) ≤ B.unit
        simpa [add_sub_cancel] using g₂.map_unit_le,
     fun x ↦ by change g₂ x = g₁ x + (g₂ x - g₁ x); simp⟩
  rw [osub_eq_of_oadd hopt]; rfl

end UnitalPOGHomGEA

/-- View a unital homomorphism `h : UnitalPOGroupHom A B` as a sub-unital element of
`UnitalPOGHomGEA A B`. -/
def UnitalPOGroupHom.toUnitalPOGHomGEA {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B) :
    UnitalPOGHomGEA A B :=
  ⟨h.toOrderAddMonoidHom, h.map_unit'.le⟩

@[simp, grind =] theorem UnitalPOGroupHom.toUnitalPOGHomGEA_apply {A B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom A B) (a : A) : h.toUnitalPOGHomGEA a = h a := by rfl

private noncomputable def geaHomRestrict {E : Type u} [EffectAlgebra E] (B : UnitalPOGroup.{v})
    (f : GEAHom E (POInterval B.toPointedPOGroup)) :
    EffectAlgebraHom E (POInterval (PointedPOGroup.of B (f 1 : B) (f 1).nonneg)) where
  toFun a :=
    ⟨(f a : B), (f a).nonneg, POInterval.le_iff.mp (f.monotone (EffectAlgebra.le_one a))⟩
  map_oadd?_some' {a b s} h := by
    obtain ⟨_, hs⟩ := POInterval.oadd?_eq_some_iff.mp (f.map_oadd?_eq_some h)
    have hle : (f a : B) + (f b : B) ≤ (f 1 : B) := by
      rw [← hs]; exact POInterval.le_iff.mp (f.monotone (EffectAlgebra.le_one s))
    exact POInterval.oadd?_eq_some_iff.mpr ⟨hle, hs⟩
  map_one' := POInterval.ext <| by
    change (f 1 : B) = ((1 : POInterval (PointedPOGroup.of B (f 1 : B) (f 1).nonneg)) : B)
    rw [POInterval.coe_one]

private lemma geaHomRestrict_coe {E : Type u} [EffectAlgebra E] (B : UnitalPOGroup.{v})
    (f : GEAHom E (POInterval B.toPointedPOGroup)) (a : E) :
    ((geaHomRestrict B f a :
      POInterval (PointedPOGroup.of B (f 1 : B) (f 1).nonneg)) : B) = f a := rfl

private noncomputable def geaHomToUniversalHom {E : Type u} [EffectAlgebra E]
    (B : UnitalPOGroup.{v}) (f : GEAHom E (POInterval B.toPointedPOGroup)) :
    UnitalPOGHomGEA (universalGroup E) B where
  toOrderAddMonoidHom := universalGroup.liftOrderHom (geaHomRestrict B f)
  map_unit_le' := by rw [universalGroup.liftOrderHom_unit]; exact (f 1).le_point

private lemma geaHomToUniversalHom_ofGr {E : Type u} [EffectAlgebra E] (B : UnitalPOGroup.{v})
    (f : GEAHom E (POInterval B.toPointedPOGroup)) (a : E) :
    geaHomToUniversalHom B f (universalGroup.ofGr E a) = f a := by
  change universalGroup.liftOrderHom (geaHomRestrict B f) (universalGroup.ofGr E a) = (f a : B)
  rw [universalGroup.liftOrderHom_ofGr, geaHomRestrict_coe]

private noncomputable def universalHomToGEAHom {E : Type u} [EffectAlgebra E]
    (B : UnitalPOGroup.{v}) (g : UnitalPOGHomGEA (universalGroup E) B) :
    GEAHom E (POInterval B.toPointedPOGroup) where
  toFun a :=
    ⟨g (universalGroup.ofGr E a),
      by simpa using OrderHomClass.mono g (universalGroup.ofGr_nonneg E a),
      (OrderHomClass.mono g (universalGroup.ofGr_le_unit E a)).trans g.map_unit_le⟩
  map_oadd?_some' {a b s} h := by
    obtain ⟨hab, hs⟩ := oadd?_eq_some_iff.mp h
    have hsum : g (universalGroup.ofGr E a) + g (universalGroup.ofGr E b) =
        g (universalGroup.ofGr E s) := by
      rw [← hs, universalGroup.ofGr_oadd hab, map_add]
    have hle : g (universalGroup.ofGr E a) + g (universalGroup.ofGr E b) ≤ B.unit := by
      rw [hsum]
      exact (OrderHomClass.mono g (universalGroup.ofGr_le_unit E s)).trans g.map_unit_le
    exact POInterval.oadd?_eq_some_iff.mpr ⟨hle, hsum.symm⟩

private lemma universalHomToGEAHom_apply_coe {E : Type u} [EffectAlgebra E]
    (B : UnitalPOGroup.{v}) (g : UnitalPOGHomGEA (universalGroup E) B) (a : E) :
    ((universalHomToGEAHom B g a : POInterval B.toPointedPOGroup) : B) =
      g (universalGroup.ofGr E a) := rfl

/-- Internal generalized effect algebra isomorphism:
`GEAHom E (POInterval B.toPointedPOGroup) ≃ [Gr(E), B]_GEA`. -/
noncomputable def geaHomEquivUniversalHom (E : Type u) [EffectAlgebra E]
    (B : UnitalPOGroup.{v}) :
    GEAIso (GEAHom E (POInterval B.toPointedPOGroup))
      (UnitalPOGHomGEA (universalGroup E) B) :=
  GEAIso.ofGEAHom
    { toFun := geaHomToUniversalHom B
      map_oadd?_some' := fun {f₁ f₂ f₃} h ↦ by
        obtain ⟨h_ortho, h_eq⟩ := GEAHom.oadd?_eq_some_iff_forall.mp h
        have h1_le : geaHomToUniversalHom B f₁ (universalGroup E).unit +
            geaHomToUniversalHom B f₂ (universalGroup E).unit ≤ B.unit := by
          rw [← universalGroup.ofGr_one_eq_unit, geaHomToUniversalHom_ofGr,
            geaHomToUniversalHom_ofGr]
          exact POInterval.ortho_iff.mp (h_ortho 1)
        refine UnitalPOGHomGEA.oadd?_eq_some_iff.mpr ⟨h1_le, fun x ↦ ?_⟩
        exact universalGroup.eq_of_eq_on_ofGr (geaHomToUniversalHom B f₃).toOrderAddMonoidHom
          ((geaHomToUniversalHom B f₁).toOrderAddMonoidHom +
            (geaHomToUniversalHom B f₂).toOrderAddMonoidHom)
          (fun a ↦ by
            change geaHomToUniversalHom B f₃ (universalGroup.ofGr E a) =
              geaHomToUniversalHom B f₁ (universalGroup.ofGr E a) +
                geaHomToUniversalHom B f₂ (universalGroup.ofGr E a)
            rw [geaHomToUniversalHom_ofGr, geaHomToUniversalHom_ofGr, geaHomToUniversalHom_ofGr,
              h_eq a, POInterval.coe_oadd (h_ortho a)]) x }
    { toFun := universalHomToGEAHom B
      map_oadd?_some' := fun {g₁ g₂ g₃} h ↦ by
        obtain ⟨hle, hsum⟩ := UnitalPOGHomGEA.oadd?_eq_some_iff.mp h
        refine GEAHom.oadd?_eq_some_iff_forall.mpr ⟨fun a ↦ ?_, fun a ↦ ?_⟩
        · rw [POInterval.ortho_iff, universalHomToGEAHom_apply_coe,
            universalHomToGEAHom_apply_coe]
          exact (add_le_add (OrderHomClass.mono g₁ (universalGroup.ofGr_le_unit E a))
            (OrderHomClass.mono g₂ (universalGroup.ofGr_le_unit E a))).trans hle
        · apply POInterval.ext
          rw [universalHomToGEAHom_apply_coe,
            POInterval.coe_oadd (POInterval.ortho_iff.mpr <|
              (add_le_add (OrderHomClass.mono g₁ (universalGroup.ofGr_le_unit E a))
                (OrderHomClass.mono g₂ (universalGroup.ofGr_le_unit E a))).trans hle),
            universalHomToGEAHom_apply_coe, universalHomToGEAHom_apply_coe, hsum] }
    (fun f ↦ by ext a; exact geaHomToUniversalHom_ofGr B f a)
    (fun g ↦ UnitalPOGHomGEA.ext <| universalGroup.eq_of_eq_on_ofGr
      (geaHomToUniversalHom B (universalHomToGEAHom B g)) g fun a ↦
        geaHomToUniversalHom_ofGr B (universalHomToGEAHom B g) a)

@[simp, grind =]
theorem geaHomEquivUniversalHom_ofGr (E : Type u) [EffectAlgebra E] (B : UnitalPOGroup.{v})
    (f : GEAHom E (POInterval B.toPointedPOGroup)) (a : E) :
    geaHomEquivUniversalHom E B f (universalGroup.ofGr E a) = f a := by
  dsimp only [geaHomEquivUniversalHom]
  rw [GEAIso.ofGEAHom_apply]
  exact geaHomToUniversalHom_ofGr B f a

@[simp, grind =]
theorem geaHomEquivUniversalHom_symm_coe (E : Type u) [EffectAlgebra E] (B : UnitalPOGroup.{v})
    (g : UnitalPOGHomGEA (universalGroup E) B) (a : E) :
    (((geaHomEquivUniversalHom E B).symm g a : POInterval B.toPointedPOGroup) : B) =
      g (universalGroup.ofGr E a) := by
  have h := congrArg (fun k : UnitalPOGHomGEA (universalGroup E) B ↦
    k (universalGroup.ofGr E a)) ((geaHomEquivUniversalHom E B).apply_symm_apply g)
  rw [← geaHomEquivUniversalHom_ofGr E B ((geaHomEquivUniversalHom E B).symm g) a]
  exact h

/-- Naturality of `geaHomEquivUniversalHom` in the first argument `E`. -/
theorem geaHomEquivUniversalHom_comp_left {E₁ E₂ : Type u} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (B : UnitalPOGroup.{v}) (φ : EffectAlgebraHom E₁ E₂)
    (f : GEAHom E₂ (POInterval B.toPointedPOGroup)) (x : universalGroup E₁) :
    geaHomEquivUniversalHom E₁ B (f.comp φ.toGEAHom) x =
      geaHomEquivUniversalHom E₂ B f (universalGroup.mapHom φ x) :=
  universalGroup.eq_of_eq_on_ofGr (geaHomEquivUniversalHom E₁ B (f.comp φ.toGEAHom))
    ((geaHomEquivUniversalHom E₂ B f).toOrderAddMonoidHom.comp
      (universalGroup.mapHom φ).toOrderAddMonoidHom)
    (fun a ↦ by
      change geaHomEquivUniversalHom E₁ B (f.comp φ.toGEAHom) (universalGroup.ofGr E₁ a) =
        geaHomEquivUniversalHom E₂ B f (universalGroup.mapHom φ (universalGroup.ofGr E₁ a))
      rw [geaHomEquivUniversalHom_ofGr, universalGroup.mapHom_ofGr, geaHomEquivUniversalHom_ofGr,
        GEAHom.comp_apply, EffectAlgebraHom.toGEAHom_apply]) x

/-- Naturality of `geaHomEquivUniversalHom` in the second argument `B`. -/
theorem geaHomEquivUniversalHom_comp_right (E : Type u) [EffectAlgebra E]
    {B₁ B₂ : UnitalPOGroup.{v}} (ψ : UnitalPOGroupHom B₁ B₂)
    (f : GEAHom E (POInterval B₁.toPointedPOGroup)) (x : universalGroup E) :
    geaHomEquivUniversalHom E B₂ ((POInterval.mapHom ψ.toPointedPOGroupHom).toGEAHom.comp f) x =
      ψ (geaHomEquivUniversalHom E B₁ f x) :=
  universalGroup.eq_of_eq_on_ofGr
    (geaHomEquivUniversalHom E B₂ ((POInterval.mapHom ψ.toPointedPOGroupHom).toGEAHom.comp f))
    (ψ.toOrderAddMonoidHom.comp (geaHomEquivUniversalHom E B₁ f).toOrderAddMonoidHom)
    (fun a ↦ by
      change geaHomEquivUniversalHom E B₂
          ((POInterval.mapHom ψ.toPointedPOGroupHom).toGEAHom.comp f) (universalGroup.ofGr E a) =
        ψ (geaHomEquivUniversalHom E B₁ f (universalGroup.ofGr E a))
      rw [geaHomEquivUniversalHom_ofGr, geaHomEquivUniversalHom_ofGr, GEAHom.comp_apply,
        EffectAlgebraHom.toGEAHom_apply, POInterval.mapHom_coe,
        UnitalPOGroupHom.toPointedPOGroupHom_apply]) x

/-- The unital adjoint transpose `h̄ : E → POInterval B.toPointedPOGroup` of
`h : UnitalPOGroupHom (universalGroup E) B` as an `EffectAlgebraHom`. -/
noncomputable def mundiciAdjunctionBarHom (E : Type u) [EffectAlgebra E] {B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom (universalGroup E) B) :
    EffectAlgebraHom E (POInterval B.toPointedPOGroup) :=
  (POInterval.mapHom h.toPointedPOGroupHom).comp (universalGroup.unitHom E)

@[simp, grind =]
theorem mundiciAdjunctionBarHom_coe (E : Type u) [EffectAlgebra E] {B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom (universalGroup E) B) (a : E) :
    ((mundiciAdjunctionBarHom E h a : POInterval B.toPointedPOGroup) : B) =
      h (universalGroup.ofGr E a) := by
  change ((POInterval.mapHom h.toPointedPOGroupHom).comp (universalGroup.unitHom E) a : B) = _
  rw [EffectAlgebraHom.comp_apply, POInterval.mapHom_coe, universalGroup.unitHom_coe,
    UnitalPOGroupHom.toPointedPOGroupHom_apply]

/-- The adjoint transpose `h̄` viewed as a `GEAHom E (POInterval B.toPointedPOGroup)` so that
its lower interval `GeneralizedEffectAlgebra.Interval (mundiciAdjunctionBar E h)` is
well-typed. -/
noncomputable def mundiciAdjunctionBar (E : Type u) [EffectAlgebra E] {B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom (universalGroup E) B) : GEAHom E (POInterval B.toPointedPOGroup) :=
  (mundiciAdjunctionBarHom E h).toGEAHom

@[simp, grind =]
theorem mundiciAdjunctionBar_coe (E : Type u) [EffectAlgebra E] {B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom (universalGroup E) B) (a : E) :
    ((mundiciAdjunctionBar E h a : POInterval B.toPointedPOGroup) : B) =
      h (universalGroup.ofGr E a) := by
  rw [mundiciAdjunctionBar, EffectAlgebraHom.toGEAHom_apply, mundiciAdjunctionBarHom_coe]

private lemma geaHomEquivUniversalHom_mundiciAdjunctionBar (E : Type u) [EffectAlgebra E]
    {B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom (universalGroup E) B) :
    geaHomEquivUniversalHom E B (mundiciAdjunctionBar E h) = h.toUnitalPOGHomGEA :=
  UnitalPOGHomGEA.ext <| universalGroup.eq_of_eq_on_ofGr
    (geaHomEquivUniversalHom E B (mundiciAdjunctionBar E h)) h.toUnitalPOGHomGEA fun a ↦ by
      rw [geaHomEquivUniversalHom_ofGr, mundiciAdjunctionBar_coe,
        UnitalPOGroupHom.toUnitalPOGHomGEA_apply]

private noncomputable def intervalGEAToBounded {A B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom A B) (g : GeneralizedEffectAlgebra.Interval h.toUnitalPOGHomGEA) :
    POInterval (UnitalPOGHomInterval h).toPointedPOGroup :=
  let g0 : POGHom A B := POGHom.ofAddMonoidHom g.val.toOrderAddMonoidHom.toAddMonoidHom
  have hg0_nonneg : 0 ≤ g0 := POGHom.nonneg_iff.mpr fun a ha ↦ by
    rw [POGHom.ofAddMonoidHom_apply]; exact UnitalPOGHomGEA.map_nonneg_of_nonneg g.val ha
  have hg0_le : g0 ≤ h.toPOGHom := POGHom.le_iff.mpr fun a ha ↦ by
    rw [POGHom.ofAddMonoidHom_apply, UnitalPOGroupHom.toPOGHom_apply]
    exact (UnitalPOGHomGEA.le_iff.mp g.le_top) a ha
  ⟨UnitalPOGHomInterval.mkOfBound h g0
      ⟨1, (by simpa using hg0_nonneg.trans' (neg_nonpos.mpr h.toPOGHom_nonneg)),
        (by simpa using hg0_le)⟩,
    UnitalPOGHomInterval.nonneg_iff.mpr fun a ha ↦ by
      rw [UnitalPOGHomInterval.mkOfBound_apply, POGHom.ofAddMonoidHom_apply]
      exact UnitalPOGHomGEA.map_nonneg_of_nonneg g.val ha,
    UnitalPOGHomInterval.le_iff.mpr fun a ha ↦ by
      rw [UnitalPOGHomInterval.mkOfBound_apply, POGHom.ofAddMonoidHom_apply,
        UnitalPOGroup.point_toPointedPOGroup, UnitalPOGHomInterval.unit_apply]
      exact (UnitalPOGHomGEA.le_iff.mp g.le_top) a ha⟩

private lemma intervalGEAToBounded_coe {A B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom A B) (g : GeneralizedEffectAlgebra.Interval h.toUnitalPOGHomGEA)
    (a : A) :
    ((intervalGEAToBounded h g : POInterval (UnitalPOGHomInterval h).toPointedPOGroup) :
      UnitalPOGHomInterval h) a = g.val a := by
  dsimp only [intervalGEAToBounded]
  rw [UnitalPOGHomInterval.mkOfBound_apply, POGHom.ofAddMonoidHom_apply]; rfl

private def intervalValOrderHom {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B)
    (u : POInterval (UnitalPOGHomInterval h).toPointedPOGroup) : A →+o B where
  toFun a := u.val a
  map_zero' := map_zero u.val
  map_add' a b := map_add u.val a b
  monotone' _ _ hxy := by
    rw [← sub_nonneg, ← map_sub u.val]
    exact (UnitalPOGHomInterval.nonneg_iff.mp u.nonneg) _ (sub_nonneg.mpr hxy)

private def boundedToIntervalGEA {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B)
    (u : POInterval (UnitalPOGHomInterval h).toPointedPOGroup) :
    GeneralizedEffectAlgebra.Interval h.toUnitalPOGHomGEA :=
  have hu_le : ∀ a : A, 0 ≤ a → intervalValOrderHom h u a ≤ h a := fun a ha ↦ by
    have hu := (UnitalPOGHomInterval.le_iff.mp u.le_point) a ha
    rwa [UnitalPOGroup.point_toPointedPOGroup, UnitalPOGHomInterval.unit_apply] at hu
  ⟨⟨intervalValOrderHom h u, (hu_le A.unit A.isOrderUnit_unit.nonneg).trans h.map_unit'.le⟩,
    UnitalPOGHomGEA.le_iff.mpr hu_le⟩

private lemma boundedToIntervalGEA_apply {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B)
    (u : POInterval (UnitalPOGHomInterval h).toPointedPOGroup) (a : A) :
    (boundedToIntervalGEA h u).val a = u.val a := rfl

private lemma interval_one_val {E : Type*} [GeneralizedEffectAlgebra E] (a : E) :
    (@OfNat.ofNat (Interval a) 1 (@One.toOfNat1 _ EffectAlgebra.toOne)).val = a :=
  le_antisymm
    (@Interval.le_top E _ a (@OfNat.ofNat (Interval a) 1 (@One.toOfNat1 _ EffectAlgebra.toOne)))
    (Interval.le_iff.mp (EffectAlgebra.le_one ⟨a, le_rfl⟩))

private noncomputable def intervalUnitalPOGHomGEAIso {A B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom A B) :
    EffectAlgebraIso (Interval h.toUnitalPOGHomGEA)
      (POInterval (UnitalPOGHomInterval h).toPointedPOGroup) :=
  EffectAlgebraIso.ofEffectAlgebraHom
    { toFun := intervalGEAToBounded h
      map_oadd?_some' := fun {g₁ g₂ g₃} hg ↦ by
        obtain ⟨_, hs⟩ := UnitalPOGHomGEA.oadd?_eq_some_iff.mp (Interval.oadd?_eq_some_iff.mp hg)
        refine POInterval.oadd?_eq_some_iff.mpr ⟨?_, UnitalPOGHomInterval.ext fun a ↦ by
          rw [UnitalPOGHomInterval.add_apply, intervalGEAToBounded_coe, intervalGEAToBounded_coe,
            intervalGEAToBounded_coe, hs a]⟩
        rw [UnitalPOGHomInterval.le_iff]; intro a ha
        rw [UnitalPOGHomInterval.add_apply, intervalGEAToBounded_coe, intervalGEAToBounded_coe,
          ← hs a, UnitalPOGroup.point_toPointedPOGroup, UnitalPOGHomInterval.unit_apply]
        exact (UnitalPOGHomGEA.le_iff.mp g₃.le_top) a ha
      map_one' := POInterval.ext <| UnitalPOGHomInterval.ext fun a ↦ by
        rw [intervalGEAToBounded_coe, POInterval.coe_one, UnitalPOGroup.point_toPointedPOGroup,
          UnitalPOGHomInterval.unit_apply, interval_one_val,
          UnitalPOGroupHom.toUnitalPOGHomGEA_apply] }
    { toFun := boundedToIntervalGEA h
      map_oadd?_some' := fun {u₁ u₂ u₃} hu ↦ by
        obtain ⟨hle, hs⟩ := POInterval.oadd?_eq_some_iff.mp hu
        refine Interval.oadd?_eq_some_iff.mpr (UnitalPOGHomGEA.oadd?_eq_some_iff.mpr ⟨?_, ?_⟩)
        · rw [boundedToIntervalGEA_apply, boundedToIntervalGEA_apply]
          have hle_u := (UnitalPOGHomInterval.le_iff.mp hle) A.unit A.isOrderUnit_unit.nonneg
          rwa [UnitalPOGroup.point_toPointedPOGroup, UnitalPOGHomInterval.unit_apply,
            UnitalPOGHomInterval.add_apply, h.map_unit] at hle_u
        · intro a
          rw [boundedToIntervalGEA_apply, boundedToIntervalGEA_apply, boundedToIntervalGEA_apply]
          exact congrArg (fun f : UnitalPOGHomInterval h ↦ f a) hs
      map_one' := Interval.ext <| UnitalPOGHomGEA.ext fun a ↦ by
        rw [boundedToIntervalGEA_apply, POInterval.coe_one, UnitalPOGroup.point_toPointedPOGroup,
          UnitalPOGHomInterval.unit_apply, interval_one_val,
          UnitalPOGroupHom.toUnitalPOGHomGEA_apply] }
    (fun _ ↦ Interval.ext (UnitalPOGHomGEA.ext fun a ↦ by
      rw [EffectAlgebraHom.coe_mk, GEAHom.coe_mk, boundedToIntervalGEA_apply,
        EffectAlgebraHom.coe_mk, GEAHom.coe_mk, intervalGEAToBounded_coe]))
    (fun _ ↦ POInterval.ext (UnitalPOGHomInterval.ext fun a ↦ by
      rw [EffectAlgebraHom.coe_mk, GEAHom.coe_mk, intervalGEAToBounded_coe,
        EffectAlgebraHom.coe_mk, GEAHom.coe_mk, boundedToIntervalGEA_apply]))

private lemma intervalUnitalPOGHomGEAIso_apply {A B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom A B) (g : Interval h.toUnitalPOGHomGEA) (a : A) :
    ((intervalUnitalPOGHomGEAIso h g : POInterval (UnitalPOGHomInterval h).toPointedPOGroup) :
      UnitalPOGHomInterval h) a = g.val a := by
  dsimp only [intervalUnitalPOGHomGEAIso]
  rw [EffectAlgebraIso.ofEffectAlgebraHom_apply]
  exact intervalGEAToBounded_coe h g a

private noncomputable def intervalCast {E : Type*} [GeneralizedEffectAlgebra E] {a b : E}
    (hab : a = b) : EffectAlgebraIso (Interval a) (Interval b) := by
  subst hab; exact EffectAlgebraIso.refl (Interval a)

private lemma intervalCast_val {E : Type*} [GeneralizedEffectAlgebra E] {a b : E}
    (hab : a = b) (u : Interval a) : (intervalCast hab u).val = u.val := by
  subst hab; exact congrArg Interval.val (EffectAlgebraIso.refl_apply u)

/-- Principal interval cutting isomorphism: the lower interval `[0, h̄]` in
`GEAHom E (POInterval B.toPointedPOGroup)` is isomorphic as an effect algebra to
`POInterval (UnitalPOGHomInterval h).toPointedPOGroup` (`Γ([Gr(E), B]_h)`). -/
noncomputable def intervalUniversalHomIso (E : Type u) [EffectAlgebra E] {B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom (universalGroup E) B) :
    EffectAlgebraIso (Interval (mundiciAdjunctionBar E h))
      (POInterval (UnitalPOGHomInterval h).toPointedPOGroup) :=
  ((geaHomEquivUniversalHom E B).intervalEffectAlgebraIso (mundiciAdjunctionBar E h)).trans
    ((intervalCast (geaHomEquivUniversalHom_mundiciAdjunctionBar E h)).trans
      (intervalUnitalPOGHomGEAIso h))

@[simp, grind =]
theorem intervalUniversalHomIso_apply_ofGr (E : Type u) [EffectAlgebra E]
    {B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom (universalGroup E) B)
    (f : Interval (mundiciAdjunctionBar E h)) (a : E) :
    ((intervalUniversalHomIso E h f : POInterval (UnitalPOGHomInterval h).toPointedPOGroup) :
      UnitalPOGHomInterval h) (universalGroup.ofGr E a) = (f.val a : B) := by
  rw [intervalUniversalHomIso, EffectAlgebraIso.trans_apply, EffectAlgebraIso.trans_apply,
    intervalUnitalPOGHomGEAIso_apply, intervalCast_val, GEAIso.intervalEffectAlgebraIso_coe,
    geaHomEquivUniversalHom_ofGr]

@[simp, grind =]
theorem intervalUniversalHomIso_symm_coe (E : Type u) [EffectAlgebra E]
    {B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom (universalGroup E) B)
    (u : POInterval (UnitalPOGHomInterval h).toPointedPOGroup) (a : E) :
    ((((intervalUniversalHomIso E h).symm u : Interval (mundiciAdjunctionBar E h)) :
      GEAHom E (POInterval B.toPointedPOGroup)) a : B) =
      u.val (universalGroup.ofGr E a) := by
  have heq := intervalUniversalHomIso_apply_ofGr E h ((intervalUniversalHomIso E h).symm u) a
  rw [EffectAlgebraIso.apply_symm_apply] at heq; exact heq.symm

theorem intervalUniversalHomIso_toPOGHom_apply (E : Type u) [EffectAlgebra E]
    {B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom (universalGroup E) B)
    (f : Interval (mundiciAdjunctionBar E h)) (x : universalGroup E) :
    ((intervalUniversalHomIso E h f : POInterval (UnitalPOGHomInterval h).toPointedPOGroup) :
      UnitalPOGHomInterval h) x =
      geaHomEquivUniversalHom E B f.val x :=
  universalGroup.eq_of_eq_on_ofGr
    ((intervalUniversalHomIso E h f :
      POInterval (UnitalPOGHomInterval h).toPointedPOGroup) : UnitalPOGHomInterval h)
    (geaHomEquivUniversalHom E B f.val)
    (fun a ↦ by rw [intervalUniversalHomIso_apply_ofGr, geaHomEquivUniversalHom_ofGr]) x

end InternalGEA

end Order
