module

public import PaperLib.CategoryTheory.HigherDimensional.DoubleCategory
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid

/-!
# Strict Double Groupoids, Coarse and Commuting Models, and the Core Groupoid

This module develops strict double groupoids in the sense of Ehresmann, Brown–Mackenzie, and
Andruskiewitsch–Natale, their horizontal side groupoids, the filling and slimness conditions,
the coarse and commuting-subgroupoid models, and the Brown–Mackenzie core groupoid under
standard Lean axioms:

1. **Strict double groupoids and horizontal side groupoids**:
   `CategoryTheory.DoubleGroupoid` extends `StrictDoubleCategory` and `Groupoid` with horizontal
   proarrow inverses `hInv`, vertical square inverses `vInvSq`, and horizontal square inverses
   `hInvSq`. Proarrow inverses assemble into `Groupoid (HorGroupoid D)`, and every
   `StrictDoubleFunctor` between double groupoids automatically preserves `hInv`, `vInvSq`, and
   `hInvSq` (`StrictDoubleFunctor.mapPro_hInv`, `StrictDoubleFunctor.mapSq_vInvSq`,
   `StrictDoubleFunctor.mapSq_hInvSq`).
2. **Filling condition, slimness, coarse double groupoids, and commuting subgroupoids**:
   `DoubleGroupoid.HasFillingCondition` and `DoubleGroupoid.IsSlim` formalize corner filling and
   boundary-determined squares. `CategoryTheory.CoarseDouble` equips any object map `φ : V → H`
   between groupoids with a slim double groupoid of `PUnit` squares, yielding the universal
   comparison functor `DoubleGroupoid.toCoarse` together with
   `DoubleGroupoid.isSlim_iff_injective_toCoarse`.
   `CategoryTheory.SquareDouble` on a groupoid `G` is a slim double groupoid satisfying the
   filling condition, and `CategoryTheory.CommutingSubdouble` constructs the slim double groupoid
   of commuting squares between two wide subgroupoids `H, V : Subgroupoid G` together with its
   faithful inclusions into `SquareDouble G` and `CoarseDouble G G id`.
3. **Brown–Mackenzie core groupoid and wide subgroupoid intersection**:
   For any (not necessarily slim) double groupoid `D`, `CategoryTheory.CoreGroupoid D` forms a
   groupoid whose morphisms `x ⟶ y` are triples `(ver, hor, sq)` with
   `sq : Sq (hId x.as) (𝟙 x.as) ver hor`, equipped with projections `CoreGroupoid.verFunctor`
   and `CoreGroupoid.horFunctor` and functorial action `StrictDoubleFunctor.mapCore`. For
   `CommutingSubdouble H V hH hV`, every core morphism satisfies `α.ver.1 = α.hor.1`, inducing
   an explicit isomorphism `CommutingSubdouble.coreGrpdIsoInf` in `Grpd` with `(H ⊓ V).objs`.

## Main declarations

* `CategoryTheory.DoubleGroupoid`, `CategoryTheory.DoubleGroupoid.HasFillingCondition`,
  `CategoryTheory.DoubleGroupoid.IsSlim`: strict double groupoids, corner filling, and slimness.
* `CategoryTheory.HorGroupoid`, `CategoryTheory.StrictDoubleFunctor.toHorFunctor`,
  `CategoryTheory.StrictDoubleFunctor.mapPro_hInv`,
  `CategoryTheory.StrictDoubleFunctor.mapSq_vInvSq`,
  `CategoryTheory.StrictDoubleFunctor.mapSq_hInvSq`: horizontal side groupoid and automatic
  preservation of horizontal and vertical inverses by strict double functors.
* `CategoryTheory.CoarseDouble`, `CategoryTheory.DoubleGroupoid.toCoarse`,
  `CategoryTheory.DoubleGroupoid.isSlim_iff_injective_toCoarse`,
  `CategoryTheory.SquareDouble.instDoubleGroupoid`, `CategoryTheory.CommutingSubdouble`:
  coarse, commutative-square, and commuting-subgroupoid double groupoids.
* `CategoryTheory.CoreGroupoid`, `CategoryTheory.CoreGroupoid.Hom`,
  `CategoryTheory.CoreGroupoid.instGroupoid`, `CategoryTheory.CoreGroupoid.verFunctor`,
  `CategoryTheory.CoreGroupoid.horFunctor`, `CategoryTheory.StrictDoubleFunctor.mapCore`,
  `CategoryTheory.CommutingSubdouble.coreHomEquiv`,
  `CategoryTheory.CommutingSubdouble.coreGrpdIsoInf`: Brown–Mackenzie core groupoid and its
  identification with the intersection of wide subgroupoids.

## References

* Marcelo Epstein, Mohammadjavad Javadi, *Uniformity theory of weighted composites*,
  arXiv:2610.11157 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open StrictDoubleCategory

universe w w' v₁ v₁' v₂ v₂' u u'

/-- A strict double groupoid on `D` extends a `StrictDoubleCategory` structure and a vertical
`Groupoid` structure on `D` with horizontal proarrow inverses `hInv`, vertical square inverses
`vInvSq`, and horizontal square inverses `hInvSq` satisfying strict two-sided inverse
identities. -/
class DoubleGroupoid (D : Type u) extends
    StrictDoubleCategory.{w, v₁, v₂} D, Groupoid.{v₁} D where
  /-- Horizontal inverse of a proarrow `M : Pro a b`. -/
  hInv {a b : D} : Pro a b → Pro b a
  /-- Left horizontal inverse law `(hInv M) ⊙ M = U_b`. -/
  hInv_hComp {a b : D} (M : Pro a b) : hComp (hInv M) M = hId b
  /-- Right horizontal inverse law `M ⊙ (hInv M) = U_a`. -/
  hComp_hInv {a b : D} (M : Pro a b) : hComp M (hInv M) = hId a
  /-- Vertical inverse of a square `α : Sq M u v M'`. -/
  vInvSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'} :
    Sq M u v M' → Sq M' (inv u) (inv v) M
  /-- Left vertical inverse law `(vInvSq α) ⋆_v α ≍ id^v_{M'}`. -/
  vInvSq_vCompSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') : HEq (vCompSq (vInvSq α) α) (vIdSq M')
  /-- Right vertical inverse law `α ⋆_v (vInvSq α) ≍ id^v_M`. -/
  vCompSq_vInvSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') : HEq (vCompSq α (vInvSq α)) (vIdSq M)
  /-- Horizontal inverse of a square `α : Sq M u v M'`. -/
  hInvSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'} :
    Sq M u v M' → Sq (hInv M) v u (hInv M')
  /-- Left horizontal inverse law `(hInvSq α) ⋆_h α ≍ U_v`. -/
  hInvSq_hCompSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') : HEq (hCompSq (hInvSq α) α) (hIdSq v)
  /-- Right horizontal inverse law `α ⋆_h (hInvSq α) ≍ U_u`. -/
  hCompSq_hInvSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') : HEq (hCompSq α (hInvSq α)) (hIdSq u)

namespace DoubleGroupoid

attribute [simp] hInv_hComp hComp_hInv

section Algebra

variable {D : Type u} [DoubleGroupoid.{w, v₁, v₂} D]

/-- Uniqueness of left horizontal proarrow inverses in a strict double groupoid. -/
theorem eq_hInv_of_hComp_eq_hId {a b : D} {M : Pro a b} {N : Pro b a}
    (h : hComp N M = hId b) : N = hInv M := by
  calc
    N = hComp N (hId a) := (hComp_hId N).symm
    _ = hComp N (hComp M (hInv M)) := by rw [hComp_hInv]
    _ = hComp (hComp N M) (hInv M) := (hComp_assoc N M (hInv M)).symm
    _ = hComp (hId b) (hInv M) := by rw [h]
    _ = hInv M := hId_hComp (hInv M)

/-- Horizontal inverse of a horizontal unit proarrow `hId a` is `hId a`. -/
@[simp]
theorem hInv_hId (a : D) : hInv (hId a) = hId a :=
  (eq_hInv_of_hComp_eq_hId (hId_hComp (hId a))).symm

/-- Horizontal inversion of proarrows is involutive. -/
@[simp]
theorem hInv_hInv {a b : D} (M : Pro a b) : hInv (hInv M) = M :=
  (eq_hInv_of_hComp_eq_hId (hComp_hInv M)).symm

/-- Horizontal inverse of a composite proarrow reverses composition order. -/
@[simp]
theorem hInv_hComp_rev {a b c : D} (M : Pro a b) (N : Pro b c) :
    hInv (hComp M N) = hComp (hInv N) (hInv M) := by
  symm
  refine eq_hInv_of_hComp_eq_hId ?_
  calc
    hComp (hComp (hInv N) (hInv M)) (hComp M N)
      = hComp (hInv N) (hComp (hComp (hInv M) M) N) := by
          rw [hComp_assoc, ← hComp_assoc (hInv M) M N]
    _ = hId c := by simp

/-- Heterogeneous uniqueness of left vertical square inverses. -/
theorem heq_vInvSq_of_vCompSq_heq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'}
    {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a} {v' : b' ⟶ b}
    (α : Sq M u v M') (β : Sq M' u' v' M)
    (hu : u' = Groupoid.inv u) (hv : v' = Groupoid.inv v)
    (h : HEq (vCompSq β α) (vIdSq M')) :
    HEq β (vInvSq α) := by
  subst hu hv
  have s1 := (vCompSq_vIdSq β).symm
  have s2 := vCompSq_heq rfl rfl rfl rfl rfl
    (Groupoid.comp_inv u).symm (Groupoid.comp_inv v).symm
    (HEq.refl β) (vCompSq_vInvSq α).symm
  have s3 := (vCompSq_assoc β α (vInvSq α)).symm
  have s4 := vCompSq_heq rfl rfl rfl
    (Groupoid.inv_comp u) (Groupoid.inv_comp v) rfl rfl
    h (HEq.refl (vInvSq α))
  have s5 := vIdSq_vCompSq (vInvSq α)
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- Uniqueness of vertical square inverses with boundary `(M', inv u, inv v, M)`. -/
theorem eq_vInvSq_of_vCompSq_heq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'}
    {u : a ⟶ a'} {v : b ⟶ b'} (α : Sq M u v M')
    (β : Sq M' (Groupoid.inv u) (Groupoid.inv v) M)
    (h : HEq (vCompSq β α) (vIdSq M')) :
    β = vInvSq α :=
  eq_of_heq (heq_vInvSq_of_vCompSq_heq α β rfl rfl h)

/-- Heterogeneous uniqueness of left horizontal square inverses. -/
theorem heq_hInvSq_of_hCompSq_heq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'}
    {N : Pro b a} {N' : Pro b' a'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') (β : Sq N v u N')
    (hN : N = hInv M) (hN' : N' = hInv M')
    (h : HEq (hCompSq β α) (hIdSq v)) :
    HEq β (hInvSq α) := by
  subst hN hN'
  have s1 := (hCompSq_hIdSq β).symm
  have s2 := hCompSq_heq rfl (hComp_hInv M).symm rfl (hComp_hInv M').symm rfl rfl rfl
    (HEq.refl β) (hCompSq_hInvSq α).symm
  have s3 := (hCompSq_assoc β α (hInvSq α)).symm
  have s4 := hCompSq_heq (hInv_hComp M) rfl (hInv_hComp M') rfl rfl rfl rfl
    h (HEq.refl (hInvSq α))
  have s5 := hIdSq_hCompSq (hInvSq α)
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- Uniqueness of horizontal square inverses with boundary `(hInv M, v, u, hInv M')`. -/
theorem eq_hInvSq_of_hCompSq_heq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'}
    {u : a ⟶ a'} {v : b ⟶ b'} (α : Sq M u v M') (β : Sq (hInv M) v u (hInv M'))
    (h : HEq (hCompSq β α) (hIdSq v)) :
    β = hInvSq α :=
  eq_of_heq (heq_hInvSq_of_hCompSq_heq α β rfl rfl h)

end Algebra

section FillingAndSlim

/-- Brown–Mackenzie corner filling condition on a strict double groupoid `D`: every top-left
corner consisting of `M : Pro a b` and `u : a ⟶ a'` can be completed to an inhabited square
`Sq M u v M'`. -/
def HasFillingCondition (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] : Prop :=
  ∀ {a b a' : D} (M : Pro a b) (u : a ⟶ a'),
    ∃ (b' : D) (v : b ⟶ b') (M' : Pro a' b'), Nonempty (Sq M u v M')

theorem hasFillingCondition_def (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] :
    HasFillingCondition D =
      ∀ {a b a' : D} (M : Pro a b) (u : a ⟶ a'),
        ∃ (b' : D) (v : b ⟶ b') (M' : Pro a' b'), Nonempty (Sq M u v M') := by rfl

theorem hasFillingCondition_iff (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] :
    HasFillingCondition D ↔
      ∀ {a b a' : D} (M : Pro a b) (u : a ⟶ a'),
        ∃ (b' : D) (v : b ⟶ b') (M' : Pro a' b'), Nonempty (Sq M u v M') := by rfl

/-- A strict double groupoid `D` is slim (in the sense of Andruskiewitsch–Natale) if at most
one square exists for every quadruple of boundary 1-cells (distinct from Brown–Mackenzie
vacancy, which requires unique corner filling). -/
def IsSlim (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] : Prop :=
  ∀ {a b a' b' : D} (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b'),
    Subsingleton (Sq M u v M')

theorem isSlim_def (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] :
    IsSlim D =
      ∀ {a b a' b' : D} (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b'),
        Subsingleton (Sq M u v M') := by rfl

theorem isSlim_iff (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] :
    IsSlim D ↔
      ∀ {a b a' b' : D} (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b'),
        Subsingleton (Sq M u v M') := by rfl

/-- Any two squares sharing the same four boundary 1-cells in a slim double groupoid are equal. -/
theorem IsSlim.sq_eq {D : Type u} [DoubleGroupoid.{w, v₁, v₂} D] (h : IsSlim D)
    {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α β : Sq M u v M') : α = β :=
  (h M u v M').elim α β

end FillingAndSlim

end DoubleGroupoid

/-- Object wrapper for the horizontal side category/groupoid `HorGroupoid D` of a strict double
category or strict double groupoid `D`, whose morphisms `a ⟶ b` are horizontal proarrows
`Pro a.as b.as`. -/
@[ext]
structure HorGroupoid (D : Type u) : Type u where
  /-- Wrap an object of `D` as an object of `HorGroupoid D`. -/
  mk ::
  /-- Underlying object in `D`. -/
  as : D

namespace HorGroupoid

@[simp] lemma mk_as {D : Type u} (a : HorGroupoid D) : mk a.as = a := by rfl

/-- `HorGroupoid D` inherits nontriviality of objects from `D`. -/
instance instNontrivial {D : Type u} [Nontrivial D] : Nontrivial (HorGroupoid D) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  exact ⟨mk x, mk y, fun h ↦ hxy (congrArg HorGroupoid.as h)⟩

section Category

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- Horizontal side category structure on `HorGroupoid D` with proarrows as morphisms. -/
instance instCategory : Category.{v₂} (HorGroupoid D) where
  Hom a b := Pro a.as b.as
  id a := hId a.as
  comp M N := hComp M N
  id_comp M := hId_hComp M
  comp_id M := hComp_hId M
  assoc M N P := hComp_assoc M N P

/-- View a horizontal proarrow `M : Pro a b` as a morphism `mk a ⟶ mk b` in `HorGroupoid D`. -/
@[expose]
def ofPro {a b : D} (M : Pro a b) : mk a ⟶ mk b := M

/-- Underlying horizontal proarrow of a morphism in `HorGroupoid D`. -/
@[expose]
def toPro {a b : HorGroupoid D} (M : a ⟶ b) : Pro a.as b.as := M

@[simp] lemma toPro_id (a : HorGroupoid D) : toPro (𝟙 a) = hId a.as := by rfl

@[simp]
lemma toPro_comp {a b c : HorGroupoid D} (M : a ⟶ b) (N : b ⟶ c) :
    toPro (M ≫ N) = hComp (toPro M) (toPro N) := by rfl

@[simp] lemma toPro_ofPro {a b : D} (M : Pro a b) : toPro (ofPro M) = M := by rfl

@[simp] lemma ofPro_toPro {a b : HorGroupoid D} (M : a ⟶ b) : ofPro (toPro M) = M := by rfl

@[simp] lemma ofPro_hId (a : D) : ofPro (hId a) = 𝟙 (mk a) := by rfl

@[simp]
lemma ofPro_hComp {a b c : D} (M : Pro a b) (N : Pro b c) :
    ofPro (hComp M N) = ofPro M ≫ ofPro N := by rfl

end Category

section Groupoid

variable {D : Type u} [DoubleGroupoid.{w, v₁, v₂} D]

/-- Horizontal side groupoid structure on `HorGroupoid D` for any strict double groupoid `D`. -/
instance instGroupoid : Groupoid.{v₂} (HorGroupoid D) where
  inv M := DoubleGroupoid.hInv M
  inv_comp M := DoubleGroupoid.hInv_hComp M
  comp_inv M := DoubleGroupoid.hComp_hInv M

@[simp]
lemma toPro_inv {a b : HorGroupoid D} (M : a ⟶ b) :
    toPro (CategoryTheory.inv M) = DoubleGroupoid.hInv (toPro M) := by
  rw [← Groupoid.inv_eq_inv]; rfl

@[simp]
lemma ofPro_hInv {a b : D} (M : Pro a b) :
    ofPro (DoubleGroupoid.hInv M) = CategoryTheory.inv (ofPro M) := by
  rw [← Groupoid.inv_eq_inv]; rfl

end Groupoid

end HorGroupoid

namespace StrictDoubleFunctor

section HorFunctor

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
  {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]

/-- Horizontal functor `HorGroupoid D ⥤ HorGroupoid E` induced by a strict double functor
`F : StrictDoubleFunctor D E`. -/
@[expose]
def toHorFunctor (F : StrictDoubleFunctor D E) : HorGroupoid D ⥤ HorGroupoid E where
  obj a := HorGroupoid.mk (F.obj a.as)
  map M := HorGroupoid.ofPro (F.mapPro (HorGroupoid.toPro M))
  map_id _ := by simp
  map_comp _ _ := by simp

@[simp]
lemma toHorFunctor_obj (F : StrictDoubleFunctor D E) (a : HorGroupoid D) :
    F.toHorFunctor.obj a = HorGroupoid.mk (F.obj a.as) := by rfl

@[simp]
lemma toHorFunctor_map (F : StrictDoubleFunctor D E) {a b : HorGroupoid D} (M : a ⟶ b) :
    F.toHorFunctor.map M = HorGroupoid.ofPro (F.mapPro (HorGroupoid.toPro M)) := by rfl

@[simp]
lemma toHorFunctor_id : (StrictDoubleFunctor.id D).toHorFunctor = 𝟭 (HorGroupoid D) :=
  rfl

@[simp]
lemma toHorFunctor_comp {G : Type*} [StrictDoubleCategory G]
    (F₁ : StrictDoubleFunctor D E) (F₂ : StrictDoubleFunctor E G) :
    (F₁.comp F₂).toHorFunctor = F₁.toHorFunctor ⋙ F₂.toHorFunctor :=
  rfl

end HorFunctor

section PreservesInverses

variable {D : Type u} [DoubleGroupoid.{w, v₁, v₂} D]
  {E : Type u'} [DoubleGroupoid.{w', v₁', v₂'} E]

private lemma functor_map_groupoid_inv (F : D ⥤ E) {a b : D} (u : a ⟶ b) :
    F.map (Groupoid.inv u) = Groupoid.inv (F.map u) := by
  simp [Groupoid.inv_eq_inv]

/-- Every strict double functor between double groupoids preserves horizontal proarrow
inverses. -/
@[simp]
theorem mapPro_hInv (F : StrictDoubleFunctor D E) {a b : D} (M : Pro a b) :
    F.mapPro (DoubleGroupoid.hInv M) = DoubleGroupoid.hInv (F.mapPro M) := by
  refine DoubleGroupoid.eq_hInv_of_hComp_eq_hId ?_
  rw [← F.mapPro_hComp, DoubleGroupoid.hInv_hComp, F.mapPro_hId]

/-- Every strict double functor between double groupoids preserves vertical square inverses. -/
theorem mapSq_vInvSq (F : StrictDoubleFunctor D E)
    {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') :
    HEq (F.mapSq (DoubleGroupoid.vInvSq α)) (DoubleGroupoid.vInvSq (F.mapSq α)) := by
  refine DoubleGroupoid.heq_vInvSq_of_vCompSq_heq (F.mapSq α)
    (F.mapSq (DoubleGroupoid.vInvSq α))
    (functor_map_groupoid_inv F.toFunctor u) (functor_map_groupoid_inv F.toFunctor v) ?_
  have s1 := (F.mapSq_vCompSq (DoubleGroupoid.vInvSq α) α).symm
  have s2 := F.mapSq_heq rfl (Groupoid.inv_comp u) (Groupoid.inv_comp v) rfl
    (DoubleGroupoid.vInvSq_vCompSq α)
  exact s1.trans (s2.trans (F.mapSq_vIdSq M'))

/-- Every strict double functor between double groupoids preserves horizontal square inverses. -/
theorem mapSq_hInvSq (F : StrictDoubleFunctor D E)
    {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') :
    HEq (F.mapSq (DoubleGroupoid.hInvSq α)) (DoubleGroupoid.hInvSq (F.mapSq α)) := by
  refine DoubleGroupoid.heq_hInvSq_of_hCompSq_heq (F.mapSq α)
    (F.mapSq (DoubleGroupoid.hInvSq α)) (F.mapPro_hInv M) (F.mapPro_hInv M') ?_
  have s1 := (F.mapSq_hCompSq (DoubleGroupoid.hInvSq α) α).symm
  have s2 := F.mapSq_heq (DoubleGroupoid.hInv_hComp M) rfl rfl (DoubleGroupoid.hInv_hComp M')
    (DoubleGroupoid.hInvSq_hCompSq α)
  exact s1.trans (s2.trans (F.mapSq_hIdSq v))

end PreservesInverses

end StrictDoubleFunctor

/-- Object wrapper for the coarse double category/groupoid `CoarseDouble V H φ` associated to an
object map `φ : V → H` between categories/groupoids, with vertical morphisms in `V`, horizontal
proarrows `φ a.as ⟶ φ b.as` in `H`, and unique `PUnit` squares for every boundary quadruple. -/
@[ext]
structure CoarseDouble (V : Type u) (H : Type u') (φ : V → H) : Type u where
  /-- Wrap an object of `V` as an object of `CoarseDouble V H φ`. -/
  mk ::
  /-- Underlying object in `V`. -/
  as : V

namespace CoarseDouble

@[simp]
lemma mk_as {V : Type u} {H : Type u'} {φ : V → H} (a : CoarseDouble V H φ) :
    mk a.as = a := by rfl

/-- `CoarseDouble V H φ` inherits nontriviality of objects from `V`. -/
instance instNontrivial {V : Type u} {H : Type u'} {φ : V → H} [Nontrivial V] :
    Nontrivial (CoarseDouble V H φ) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  exact ⟨mk x, mk y, fun h ↦ hxy (congrArg CoarseDouble.as h)⟩

section Category

variable {V : Type u} {H : Type u'} {φ : V → H} [Category.{v₁} V] [Category.{v₂} H]

/-- Vertical category structure on `CoarseDouble V H φ` inherited from `V`. -/
instance instCategory : Category.{v₁} (CoarseDouble V H φ) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp u v := u ≫ v
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v x := Category.assoc u v x

/-- Strict double category structure on `CoarseDouble V H φ` with `PUnit` squares. -/
instance instStrictDoubleCategory : StrictDoubleCategory.{0, v₁, v₂} (CoarseDouble V H φ) where
  Pro a b := φ a.as ⟶ φ b.as
  hId a := 𝟙 (φ a.as)
  hComp M N := M ≫ N
  hId_hComp M := Category.id_comp M
  hComp_hId M := Category.comp_id M
  hComp_assoc M N P := Category.assoc M N P
  Sq _ _ _ _ := PUnit
  vIdSq _ := PUnit.unit
  vCompSq _ _ := PUnit.unit
  vIdSq_vCompSq _ := HEq.rfl
  vCompSq_vIdSq _ := HEq.rfl
  vCompSq_assoc _ _ _ := HEq.rfl
  hIdSq _ := PUnit.unit
  hIdSq_id _ := rfl
  hIdSq_comp _ _ := rfl
  hCompSq _ _ := PUnit.unit
  hIdSq_hCompSq _ := HEq.rfl
  hCompSq_hIdSq _ := HEq.rfl
  hCompSq_assoc _ _ _ := HEq.rfl
  hCompSq_vIdSq _ _ := rfl
  interchange _ _ _ _ := rfl

end Category

section Groupoid

variable {V : Type u} {H : Type u'} {φ : V → H} [Groupoid.{v₁} V] [Groupoid.{v₂} H]

/-- Vertical groupoid structure on `CoarseDouble V H φ` inherited from `V`. -/
instance instGroupoid : Groupoid.{v₁} (CoarseDouble V H φ) where
  inv u := Groupoid.inv u
  inv_comp u := Groupoid.inv_comp u
  comp_inv u := Groupoid.comp_inv u

/-- Coarse strict double groupoid structure on `CoarseDouble V H φ`. -/
instance instDoubleGroupoid : DoubleGroupoid.{0, v₁, v₂} (CoarseDouble V H φ) where
  hInv M := Groupoid.inv M
  hInv_hComp M := Groupoid.inv_comp M
  hComp_hInv M := Groupoid.comp_inv M
  vInvSq _ := PUnit.unit
  vInvSq_vCompSq _ := HEq.rfl
  vCompSq_vInvSq _ := HEq.rfl
  hInvSq _ := PUnit.unit
  hInvSq_hCompSq _ := HEq.rfl
  hCompSq_hInvSq _ := HEq.rfl

/-- Every coarse double groupoid `CoarseDouble V H φ` is slim. -/
theorem isSlim : DoubleGroupoid.IsSlim (CoarseDouble V H φ) :=
  fun _ _ _ _ ↦ inferInstanceAs (Subsingleton PUnit)

/-- Characterization of the filling condition on `CoarseDouble V H φ` via joint existence of
vertical and horizontal arrows closing any corner. -/
theorem hasFillingCondition_iff :
    DoubleGroupoid.HasFillingCondition (CoarseDouble V H φ) ↔
      ∀ {a b a' : V}, (φ a ⟶ φ b) → (a ⟶ a') →
        ∃ b' : V, Nonempty (b ⟶ b') ∧ Nonempty (φ a' ⟶ φ b') := by
  constructor
  · intro h a b a' M u
    obtain ⟨b', v, M', _⟩ := @h (mk a) (mk b) (mk a') M u
    exact ⟨b'.as, ⟨v⟩, ⟨M'⟩⟩
  · intro h a b a' M u
    obtain ⟨b', ⟨v⟩, ⟨M'⟩⟩ := h M u
    exact ⟨mk b', v, M', ⟨PUnit.unit⟩⟩

/-- When the object map is given by a functor `Φ : V ⥤ H`, `CoarseDouble V H Φ.obj` satisfies the
filling condition unconditionally. -/
theorem hasFillingCondition_of_functor (Φ : V ⥤ H) :
    DoubleGroupoid.HasFillingCondition (CoarseDouble V H Φ.obj) := by
  rw [hasFillingCondition_iff]
  intro a b a' M u
  exact ⟨b, ⟨𝟙 b⟩, ⟨Groupoid.inv (Φ.map u) ≫ M⟩⟩

/-- When every pair of objects of `V` is connected by a morphism, `CoarseDouble V H φ` satisfies
the filling condition. -/
theorem hasFillingCondition_of_ver_nonempty (hV : ∀ x y : V, Nonempty (x ⟶ y)) :
    DoubleGroupoid.HasFillingCondition (CoarseDouble V H φ) := by
  rw [hasFillingCondition_iff]
  intro _ b a' _ _
  exact ⟨a', hV b a', ⟨𝟙 (φ a')⟩⟩

/-- When every pair of objects of `H` is connected by a morphism, `CoarseDouble V H φ` satisfies
the filling condition. -/
theorem hasFillingCondition_of_hor_nonempty (hH : ∀ x y : H, Nonempty (x ⟶ y)) :
    DoubleGroupoid.HasFillingCondition (CoarseDouble V H φ) := by
  rw [hasFillingCondition_iff]
  intro _ b a' _ _
  exact ⟨b, ⟨𝟙 b⟩, hH (φ a') (φ b)⟩

end Groupoid

end CoarseDouble

namespace DoubleGroupoid

/-- Canonical strict double functor `D → CoarseDouble D (HorGroupoid D) HorGroupoid.mk` sending
every vertical morphism and horizontal proarrow to itself and collapsing every square to
`PUnit.unit`. -/
@[expose]
def toCoarse (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] :
    StrictDoubleFunctor D (CoarseDouble D (HorGroupoid D) HorGroupoid.mk) where
  obj a := CoarseDouble.mk a
  map u := u
  mapPro M := HorGroupoid.ofPro M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq _ := PUnit.unit
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

@[simp]
lemma toCoarse_obj (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] (a : D) :
    (toCoarse D).obj a = CoarseDouble.mk a := by rfl

/-- A strict double groupoid `D` is slim if and only if `(toCoarse D).mapSq` is injective on every
fixed boundary quadruple `(M, u, v, M')`. -/
theorem isSlim_iff_injective_toCoarse (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] :
    IsSlim D ↔
      ∀ {a b a' b' : D} (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b'),
        Function.Injective (fun α : Sq M u v M' ↦ (toCoarse D).mapSq α) := by
  constructor
  · intro h a b a' b' M u v M' α β _
    exact h.sq_eq α β
  · intro h a b a' b' M u v M'
    exact ⟨fun α β ↦ h M u v M' rfl⟩

end DoubleGroupoid

private lemma groupoid_inv_comp_eq_comp_inv {G : Type u} [Groupoid.{v₁} G] {a b a' b' : G}
    {m : a ⟶ b} {u : a ⟶ a'} {v : b ⟶ b'} {m' : a' ⟶ b'} (h : u ≫ m' = m ≫ v) :
    Groupoid.inv u ≫ m = m' ≫ Groupoid.inv v := by
  calc
    Groupoid.inv u ≫ m
      = Groupoid.inv u ≫ (m ≫ v) ≫ Groupoid.inv v := by simp
    _ = Groupoid.inv u ≫ (u ≫ m') ≫ Groupoid.inv v := by rw [← h]
    _ = (Groupoid.inv u ≫ u) ≫ m' ≫ Groupoid.inv v := by simp only [Category.assoc]
    _ = m' ≫ Groupoid.inv v := by simp

namespace SquareDouble

section Groupoid

variable {G : Type u} [Groupoid.{v₁} G]

/-- Vertical groupoid structure on `SquareDouble G` inherited from `G`. -/
instance instGroupoid : Groupoid.{v₁} (SquareDouble G) where
  inv u := Groupoid.inv (toHom u)
  inv_comp u := Groupoid.inv_comp (toHom u)
  comp_inv u := Groupoid.comp_inv (toHom u)

@[simp]
lemma toHom_inv {X Y : SquareDouble G} (u : X ⟶ Y) :
    toHom (CategoryTheory.inv u) = CategoryTheory.inv (toHom u) := by
  rw [← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv]; rfl

/-- Commutative-square strict double groupoid structure on `SquareDouble G` for a groupoid `G`. -/
instance instDoubleGroupoid : DoubleGroupoid.{0, v₁, v₁} (SquareDouble G) where
  hInv m := Groupoid.inv m
  hInv_hComp m := Groupoid.inv_comp m
  hComp_hInv m := Groupoid.comp_inv m
  vInvSq α := ⟨by exact groupoid_inv_comp_eq_comp_inv α.down⟩
  vInvSq_vCompSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  vCompSq_vInvSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hInvSq α := ⟨by exact (groupoid_inv_comp_eq_comp_inv α.down.symm).symm⟩
  hInvSq_hCompSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hCompSq_hInvSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)

/-- `SquareDouble G` is a slim double groupoid. -/
theorem isSlim : DoubleGroupoid.IsSlim (SquareDouble G) :=
  fun m u v m' ↦ instSubsingletonSq m u v m'

/-- `SquareDouble G` satisfies the Brown–Mackenzie corner filling condition unconditionally. -/
theorem hasFillingCondition : DoubleGroupoid.HasFillingCondition (SquareDouble G) := by
  intro a b a' m u
  refine ⟨b, 𝟙 b, Groupoid.inv (toHom u) ≫ m, ⟨⟨?_⟩⟩⟩
  simp

end Groupoid

end SquareDouble

/-- Object wrapper for the commuting-subgroupoid double groupoid
`CommutingSubdouble H V hH hV` inside an ambient groupoid `G`, whose vertical morphisms lie in a
wide subgroupoid `V`, horizontal proarrows lie in a wide subgroupoid `H`, and squares witness
commutativity `u.1 ≫ m'.1 = m.1 ≫ v.1` in `G`. -/
@[ext]
structure CommutingSubdouble {G : Type u} [Groupoid.{v₁} G]
    (H V : Subgroupoid G) (hH : H.IsWide) (hV : V.IsWide) : Type u where
  /-- Wrap an object of `G` as an object of `CommutingSubdouble H V hH hV`. -/
  mk ::
  /-- Underlying object in `G`. -/
  as : G

namespace CommutingSubdouble

section DoubleGroupoid

variable {G : Type u} [Groupoid.{v₁} G] {H V : Subgroupoid G}
  {hH : H.IsWide} {hV : V.IsWide}

@[simp]
lemma mk_as (a : CommutingSubdouble H V hH hV) : mk a.as = a := by rfl

/-- `CommutingSubdouble H V hH hV` inherits nontriviality of objects from `G`. -/
instance instNontrivial [Nontrivial G] : Nontrivial (CommutingSubdouble H V hH hV) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  exact ⟨mk x, mk y, fun h ↦ hxy (congrArg CommutingSubdouble.as h)⟩

/-- Vertical category on `CommutingSubdouble H V hH hV` given by arrows in `V`. -/
instance instCategory : Category.{v₁} (CommutingSubdouble H V hH hV) where
  Hom a b := {u : a.as ⟶ b.as // u ∈ V.arrows a.as b.as}
  id a := ⟨𝟙 a.as, hV.id_mem a.as⟩
  comp u v := ⟨u.val ≫ v.val, V.mul u.property v.property⟩
  id_comp u := Subtype.ext (Category.id_comp u.val)
  comp_id u := Subtype.ext (Category.comp_id u.val)
  assoc u v x := Subtype.ext (Category.assoc u.val v.val x.val)

@[simp]
lemma id_val (a : CommutingSubdouble H V hH hV) : (𝟙 a : a ⟶ a).val = 𝟙 a.as := by rfl

@[simp]
lemma comp_val {a b c : CommutingSubdouble H V hH hV} (u : a ⟶ b) (v : b ⟶ c) :
    (u ≫ v).val = u.val ≫ v.val := by rfl

/-- Vertical groupoid on `CommutingSubdouble H V hH hV`. -/
instance instGroupoid : Groupoid.{v₁} (CommutingSubdouble H V hH hV) where
  inv u := ⟨Groupoid.inv u.val, V.inv u.property⟩
  inv_comp u := Subtype.ext (Groupoid.inv_comp u.val)
  comp_inv u := Subtype.ext (Groupoid.comp_inv u.val)

@[simp]
lemma inv_val {a b : CommutingSubdouble H V hH hV} (u : a ⟶ b) :
    (CategoryTheory.inv u).val = CategoryTheory.inv u.val := by
  rw [← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv]; rfl

/-- Strict double category structure on `CommutingSubdouble H V hH hV` with proarrows in `H` and
commuting squares in `G`. -/
instance instStrictDoubleCategory :
    StrictDoubleCategory.{0, v₁, v₁} (CommutingSubdouble H V hH hV) where
  Pro a b := {m : a.as ⟶ b.as // m ∈ H.arrows a.as b.as}
  hId a := ⟨𝟙 a.as, hH.id_mem a.as⟩
  hComp m n := ⟨m.val ≫ n.val, H.mul m.property n.property⟩
  hId_hComp m := Subtype.ext (Category.id_comp m.val)
  hComp_hId m := Subtype.ext (Category.comp_id m.val)
  hComp_assoc m n p := Subtype.ext (Category.assoc m.val n.val p.val)
  Sq m u v m' := PLift (u.val ≫ m'.val = m.val ≫ v.val)
  vIdSq m := ⟨(Category.id_comp m.val).trans (Category.comp_id m.val).symm⟩
  vCompSq α β :=
    ⟨by rw [comp_val, comp_val, Category.assoc, β.down, ← Category.assoc, α.down, Category.assoc]⟩
  vIdSq_vCompSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  vCompSq_vIdSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  vCompSq_assoc _ _ _ := heq_of_cast_eq (by simp only [Category.assoc]) (Subsingleton.elim _ _)
  hIdSq u := ⟨(Category.comp_id u.val).trans (Category.id_comp u.val).symm⟩
  hIdSq_id _ := Subsingleton.elim _ _
  hIdSq_comp _ _ := Subsingleton.elim _ _
  hCompSq α γ := ⟨by rw [← Category.assoc, α.down, Category.assoc, γ.down, Category.assoc]⟩
  hIdSq_hCompSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hCompSq_hIdSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hCompSq_assoc _ _ _ := heq_of_cast_eq (by simp only [Category.assoc]) (Subsingleton.elim _ _)
  hCompSq_vIdSq _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ := Subsingleton.elim _ _

/-- Squares with fixed boundary in `CommutingSubdouble H V hH hV` form a subsingleton. -/
instance instSubsingletonSq {a b a' b' : CommutingSubdouble H V hH hV}
    (m : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (m' : Pro a' b') :
    Subsingleton (Sq m u v m') :=
  inferInstanceAs (Subsingleton (PLift _))

private lemma sq_heq {a b a' b' : CommutingSubdouble H V hH hV}
    {m₁ m₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {m₁' m₂' : Pro a' b'}
    (hm : m₁ = m₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hm' : m₁' = m₂')
    (α : Sq m₁ u₁ v₁ m₁') (β : Sq m₂ u₂ v₂ m₂') : HEq α β := by
  subst hm hu hv hm'
  exact heq_of_eq (Subsingleton.elim α β)

@[simp]
lemma hId_val (a : CommutingSubdouble H V hH hV) : (hId a).val = 𝟙 a.as := by rfl

@[simp]
lemma hComp_val {a b c : CommutingSubdouble H V hH hV} (m : Pro a b) (n : Pro b c) :
    (hComp m n).val = m.val ≫ n.val := by rfl

/-- Strict double groupoid structure on `CommutingSubdouble H V hH hV`. -/
instance instDoubleGroupoid :
    DoubleGroupoid.{0, v₁, v₁} (CommutingSubdouble H V hH hV) where
  hInv m := ⟨Groupoid.inv m.val, H.inv m.property⟩
  hInv_hComp m := Subtype.ext (Groupoid.inv_comp m.val)
  hComp_hInv m := Subtype.ext (Groupoid.comp_inv m.val)
  vInvSq α := ⟨by exact groupoid_inv_comp_eq_comp_inv α.down⟩
  vInvSq_vCompSq _ := by
    exact sq_heq rfl (Groupoid.inv_comp _) (Groupoid.inv_comp _) rfl _ _
  vCompSq_vInvSq _ := by
    exact sq_heq rfl (Groupoid.comp_inv _) (Groupoid.comp_inv _) rfl _ _
  hInvSq α := ⟨by exact (groupoid_inv_comp_eq_comp_inv α.down.symm).symm⟩
  hInvSq_hCompSq _ := by
    exact sq_heq (Subtype.ext (Groupoid.inv_comp _)) rfl rfl
      (Subtype.ext (Groupoid.inv_comp _)) _ _
  hCompSq_hInvSq _ := by
    exact sq_heq (Subtype.ext (Groupoid.comp_inv _)) rfl rfl
      (Subtype.ext (Groupoid.comp_inv _)) _ _

@[simp]
lemma hInv_val {a b : CommutingSubdouble H V hH hV} (m : Pro a b) :
    (DoubleGroupoid.hInv m).val = Groupoid.inv m.val := by rfl

/-- `CommutingSubdouble H V hH hV` is a slim double groupoid. -/
theorem isSlim : DoubleGroupoid.IsSlim (CommutingSubdouble H V hH hV) :=
  fun m u v m' ↦ instSubsingletonSq m u v m'

variable (H V hH hV) in
/-- Faithful strict double functor embedding `CommutingSubdouble H V hH hV` into
`SquareDouble G`. -/
@[expose]
def toSquareDouble : StrictDoubleFunctor (CommutingSubdouble H V hH hV) (SquareDouble G) where
  obj a := SquareDouble.mk a.as
  map u := SquareDouble.ofHom u.val
  mapPro m := m.val
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := ⟨α.down⟩
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

/-- `toSquareDouble` is injective on vertical morphisms. -/
theorem toSquareDouble_map_injective {a b : CommutingSubdouble H V hH hV} :
    Function.Injective (fun u : a ⟶ b ↦ (toSquareDouble H V hH hV).map u) :=
  fun _ _ h ↦ Subtype.ext (congrArg SquareDouble.toHom h)

/-- `toSquareDouble` is injective on horizontal proarrows. -/
theorem toSquareDouble_mapPro_injective {a b : CommutingSubdouble H V hH hV} :
    Function.Injective (fun m : Pro a b ↦ (toSquareDouble H V hH hV).mapPro m) :=
  fun _ _ h ↦ Subtype.ext h

/-- `toSquareDouble` is injective on squares. -/
theorem toSquareDouble_mapSq_injective {a b a' b' : CommutingSubdouble H V hH hV}
    {m : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {m' : Pro a' b'} :
    Function.Injective (fun α : Sq m u v m' ↦ (toSquareDouble H V hH hV).mapSq α) :=
  fun _ _ _ ↦ Subsingleton.elim _ _

variable (H V hH hV) in
/-- Faithful strict double functor embedding `CommutingSubdouble H V hH hV` into the ambient
coarse double groupoid `CoarseDouble G G id`. -/
@[expose]
def toAmbientCoarse :
    StrictDoubleFunctor (CommutingSubdouble H V hH hV) (CoarseDouble G G id) where
  obj a := CoarseDouble.mk a.as
  map u := u.val
  mapPro m := m.val
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq _ := PUnit.unit
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

/-- `toAmbientCoarse` is injective on vertical morphisms. -/
theorem toAmbientCoarse_map_injective {a b : CommutingSubdouble H V hH hV} :
    Function.Injective (fun u : a ⟶ b ↦ (toAmbientCoarse H V hH hV).map u) :=
  fun _ _ h ↦ Subtype.ext h

/-- `toAmbientCoarse` is injective on horizontal proarrows. -/
theorem toAmbientCoarse_mapPro_injective {a b : CommutingSubdouble H V hH hV} :
    Function.Injective (fun m : Pro a b ↦ (toAmbientCoarse H V hH hV).mapPro m) :=
  fun _ _ h ↦ Subtype.ext h

/-- `toAmbientCoarse` is injective on squares. -/
theorem toAmbientCoarse_mapSq_injective {a b a' b' : CommutingSubdouble H V hH hV}
    {m : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {m' : Pro a' b'} :
    Function.Injective (fun α : Sq m u v m' ↦ (toAmbientCoarse H V hH hV).mapSq α) :=
  fun _ _ _ ↦ Subsingleton.elim _ _

end DoubleGroupoid

end CommutingSubdouble

/-- Object wrapper for the Brown–Mackenzie core groupoid `CoreGroupoid D` of a strict double
groupoid `D`, whose morphisms `x ⟶ y` consist of a vertical morphism `ver : x.as ⟶ y.as`, a
horizontal proarrow `hor : Pro x.as y.as`, and a filler square
`sq : Sq (hId x.as) (𝟙 x.as) ver hor` with unit top and left boundaries. -/
@[ext]
structure CoreGroupoid (D : Type u) : Type u where
  /-- Wrap an object of `D` as an object of `CoreGroupoid D`. -/
  mk ::
  /-- Underlying object in `D`. -/
  as : D

namespace CoreGroupoid

@[simp] lemma mk_as {D : Type u} (x : CoreGroupoid D) : mk x.as = x := by rfl

/-- `CoreGroupoid D` inherits nontriviality of objects from `D`. -/
instance instNontrivial {D : Type u} [Nontrivial D] : Nontrivial (CoreGroupoid D) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  exact ⟨mk x, mk y, fun h ↦ hxy (congrArg CoreGroupoid.as h)⟩

section Groupoid

variable {D : Type u} [DoubleGroupoid.{w, v₁, v₂} D]

/-- A morphism `x ⟶ y` in the Brown–Mackenzie core groupoid `CoreGroupoid D` consists of a
vertical morphism `ver`, a horizontal proarrow `hor`, and a square
`sq : Sq (hId x.as) (𝟙 x.as) ver hor`. -/
@[ext]
structure Hom (x y : CoreGroupoid D) : Type (max w v₁ v₂) where
  /-- Underlying vertical morphism `x.as ⟶ y.as`. -/
  ver : x.as ⟶ y.as
  /-- Underlying horizontal proarrow `Pro x.as y.as`. -/
  hor : Pro x.as y.as
  /-- Core square with unit top and left boundaries. -/
  sq : Sq (hId x.as) (𝟙 x.as) ver hor

private lemma vIdSq_heq {a b : D} {M₁ M₂ : Pro a b} (h : M₁ = M₂) :
    HEq (vIdSq M₁) (vIdSq M₂) := by
  subst h; rfl

/-- Left horizontal whiskering of a core square `θ : Sq (hId b) (𝟙 b) v N` along `vIdSq M`. -/
def whiskerCore {a b c : D} (M : Pro a b) {v : b ⟶ c} {N : Pro b c}
    (θ : Sq (hId b) (𝟙 b) v N) : Sq M (𝟙 a) v (hComp M N) :=
  castSq (hComp_hId M) rfl rfl rfl (hCompSq (vIdSq M) θ)

private lemma whiskerCore_heq {a b c : D} (M : Pro a b) {v : b ⟶ c} {N : Pro b c}
    (θ : Sq (hId b) (𝟙 b) v N) : HEq (whiskerCore M θ) (hCompSq (vIdSq M) θ) :=
  castSq_heq _ _ _ _ _

/-- Identity core morphism on `x : CoreGroupoid D`. -/
@[expose]
def idHom (x : CoreGroupoid D) : Hom x x where
  ver := 𝟙 x.as
  hor := hId x.as
  sq := vIdSq (hId x.as)

/-- Composition of morphisms in `CoreGroupoid D` by vertically pasting `α.sq` with the left
horizontal whiskering of `β.sq` along `vIdSq α.hor`. -/
@[expose]
def compHom {x y z : CoreGroupoid D} (α : Hom x y) (β : Hom y z) : Hom x z where
  ver := α.ver ≫ β.ver
  hor := hComp α.hor β.hor
  sq := castSq rfl (Category.id_comp (𝟙 x.as)) rfl rfl (vCompSq α.sq (whiskerCore α.hor β.sq))

private lemma compHom_sq_heq {x y z : CoreGroupoid D} (α : Hom x y) (β : Hom y z) :
    HEq (compHom α β).sq (vCompSq α.sq (whiskerCore α.hor β.sq)) :=
  castSq_heq rfl (Category.id_comp (𝟙 x.as)) rfl rfl (vCompSq α.sq (whiskerCore α.hor β.sq))

private lemma groupoid_inv_id (a : D) : Groupoid.inv (𝟙 a) = 𝟙 a := by
  simp [Groupoid.inv_eq_inv]

/-- Inverse of a morphism `α : Hom x y` in `CoreGroupoid D`, formed by whiskering the vertical
square inverse `vInvSq α.sq` on the left by `vIdSq (hInv α.hor)`. -/
@[expose]
def invHom {x y : CoreGroupoid D} (α : Hom x y) : Hom y x where
  ver := Groupoid.inv α.ver
  hor := DoubleGroupoid.hInv α.hor
  sq :=
    castSq (DoubleGroupoid.hInv_hComp α.hor) rfl rfl (hComp_hId (DoubleGroupoid.hInv α.hor))
      (hCompSq (vIdSq (DoubleGroupoid.hInv α.hor))
        (castSq rfl (show Groupoid.inv (𝟙 x.as) = 𝟙 x.as by simp [Groupoid.inv_eq_inv]) rfl rfl
          (DoubleGroupoid.vInvSq α.sq)))

private lemma hom_eq_of_parts {x y : CoreGroupoid D} {α β : Hom x y}
    (hv : α.ver = β.ver) (hh : α.hor = β.hor) (hs : HEq α.sq β.sq) : α = β := by
  cases α; cases β
  dsimp at hv hh hs
  subst hv hh
  exact congrArg _ (eq_of_heq hs)

private lemma idHom_compHom {x y : CoreGroupoid D} (β : Hom x y) :
    compHom (idHom x) β = β := by
  refine hom_eq_of_parts (Category.id_comp β.ver) (hId_hComp β.hor) ?_
  have s1 := compHom_sq_heq (idHom x) β
  have s2 := vIdSq_vCompSq (whiskerCore (hId x.as) β.sq)
  have s3 := whiskerCore_heq (hId x.as) β.sq
  have s4 : HEq (hCompSq (vIdSq (hId x.as)) β.sq) β.sq := by
    rw [← hIdSq_id x.as]
    exact hIdSq_hCompSq β.sq
  exact s1.trans (s2.trans (s3.trans s4))

private lemma compHom_idHom {x y : CoreGroupoid D} (α : Hom x y) :
    compHom α (idHom y) = α := by
  refine hom_eq_of_parts (Category.comp_id α.ver) (hComp_hId α.hor) ?_
  have s1 := compHom_sq_heq α (idHom y)
  have hw : HEq (whiskerCore α.hor (vIdSq (hId y.as))) (vIdSq α.hor) := by
    refine (whiskerCore_heq α.hor (vIdSq (hId y.as))).trans ?_
    rw [hCompSq_vIdSq]
    exact vIdSq_heq (hComp_hId α.hor)
  have s2 := vCompSq_heq rfl rfl (hComp_hId α.hor) rfl rfl rfl rfl (HEq.refl α.sq) hw
  exact s1.trans (s2.trans (vCompSq_vIdSq α.sq))

private lemma whiskerCore_vComp {a b c d : D} (M : Pro a b)
    {v : b ⟶ c} {N : Pro b c} {x : c ⟶ d} {P : Pro c d}
    (β : Sq (hId b) (𝟙 b) v N) (γ : Sq (hId c) (𝟙 c) x P) :
    HEq (whiskerCore M (castSq rfl (Category.id_comp (𝟙 b)) rfl rfl
      (vCompSq β (whiskerCore N γ))))
      (vCompSq (whiskerCore M β) (whiskerCore (hComp M N) γ)) := by
  have hInner : HEq (castSq rfl (Category.id_comp (𝟙 b)) rfl rfl (vCompSq β (whiskerCore N γ)))
      (vCompSq β (whiskerCore N γ)) := castSq_heq _ _ _ _ _
  have t1 := whiskerCore_heq M
    (castSq rfl (Category.id_comp (𝟙 b)) rfl rfl (vCompSq β (whiskerCore N γ)))
  have t2 := hCompSq_heq rfl rfl rfl rfl (Category.id_comp (𝟙 a)).symm
    (Category.id_comp (𝟙 b)).symm rfl (vIdSq_vCompSq (vIdSq M)).symm hInner
  have t3 := heq_of_eq (interchange (vIdSq M) (vIdSq M) β (whiskerCore N γ))
  have hw2 : HEq (hCompSq (vIdSq M) (whiskerCore N γ)) (whiskerCore (hComp M N) γ) := by
    have u1 := hCompSq_heq rfl (hComp_hId N).symm rfl rfl rfl rfl rfl
      (HEq.refl (vIdSq M)) (whiskerCore_heq N γ)
    have u2 := (hCompSq_assoc (vIdSq M) (vIdSq N) γ).symm
    rw [hCompSq_vIdSq] at u2
    have u3 := (whiskerCore_heq (hComp M N) γ).symm
    exact u1.trans (u2.trans u3)
  have t4 := vCompSq_heq (hComp_hId M) rfl (hComp_assoc M N P).symm rfl rfl rfl rfl
    (whiskerCore_heq M β).symm hw2
  exact t1.trans (t2.trans (t3.trans t4))

private lemma compHom_assoc {w₀ x y z : CoreGroupoid D}
    (α : Hom w₀ x) (β : Hom x y) (γ : Hom y z) :
    compHom (compHom α β) γ = compHom α (compHom β γ) := by
  refine hom_eq_of_parts (Category.assoc α.ver β.ver γ.ver) (hComp_assoc α.hor β.hor γ.hor) ?_
  have l1 := compHom_sq_heq (compHom α β) γ
  have l2 := vCompSq_heq rfl rfl rfl (Category.id_comp (𝟙 w₀.as)).symm rfl rfl rfl
    (compHom_sq_heq α β) (HEq.refl (whiskerCore (hComp α.hor β.hor) γ.sq))
  have l3 := vCompSq_assoc α.sq (whiskerCore α.hor β.sq) (whiskerCore (hComp α.hor β.hor) γ.sq)
  have r1 := compHom_sq_heq α (compHom β γ)
  have r2 := vCompSq_heq rfl rfl (hComp_assoc α.hor β.hor γ.hor).symm rfl rfl
    (Category.id_comp (𝟙 w₀.as)).symm rfl (HEq.refl α.sq)
    (whiskerCore_vComp α.hor β.sq γ.sq)
  exact l1.trans (l2.trans (l3.trans (r1.trans r2).symm))

/-- Category structure on `CoreGroupoid D`. -/
instance instCategory : Category.{max w v₁ v₂} (CoreGroupoid D) where
  Hom := Hom
  id := idHom
  comp := compHom
  id_comp β := by exact idHom_compHom β
  comp_id α := by exact compHom_idHom α
  assoc α β γ := by exact compHom_assoc α β γ

private lemma invHom_compHom {x y : CoreGroupoid D} (α : Hom x y) :
    compHom (invHom α) α = idHom y := by
  refine hom_eq_of_parts (Groupoid.inv_comp α.ver) (DoubleGroupoid.hInv_hComp α.hor) ?_
  let θ : Sq α.hor (𝟙 x.as) (Groupoid.inv α.ver) (hId x.as) :=
    castSq rfl (groupoid_inv_id x.as) rfl rfl (DoubleGroupoid.vInvSq α.sq)
  have hθ : HEq θ (DoubleGroupoid.vInvSq α.sq) := castSq_heq _ _ _ _ _
  have hInvSq : HEq (invHom α).sq (hCompSq (vIdSq (DoubleGroupoid.hInv α.hor)) θ) :=
    castSq_heq (DoubleGroupoid.hInv_hComp α.hor) rfl rfl
      (hComp_hId (DoubleGroupoid.hInv α.hor)) (hCompSq (vIdSq (DoubleGroupoid.hInv α.hor)) θ)
  have s1 := compHom_sq_heq (invHom α) α
  have s2 := vCompSq_heq (DoubleGroupoid.hInv_hComp α.hor).symm
    (hComp_hId (DoubleGroupoid.hInv α.hor)).symm rfl rfl rfl rfl rfl
    hInvSq (whiskerCore_heq (DoubleGroupoid.hInv α.hor) α.sq)
  have s3 := heq_of_eq (interchange (vIdSq (DoubleGroupoid.hInv α.hor))
    (vIdSq (DoubleGroupoid.hInv α.hor)) θ α.sq).symm
  have hRight : HEq (vCompSq θ α.sq) (vIdSq α.hor) :=
    (vCompSq_heq rfl rfl rfl (groupoid_inv_id x.as).symm rfl rfl rfl
      hθ (HEq.refl α.sq)).trans (DoubleGroupoid.vInvSq_vCompSq α.sq)
  have s4 := hCompSq_heq rfl rfl rfl rfl
    (Category.id_comp (𝟙 y.as)) (Category.id_comp (𝟙 x.as)) (Groupoid.inv_comp α.ver)
    (vIdSq_vCompSq (vIdSq (DoubleGroupoid.hInv α.hor))) hRight
  rw [hCompSq_vIdSq] at s4
  have s5 := vIdSq_heq (DoubleGroupoid.hInv_hComp α.hor)
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

private lemma compHom_invHom {x y : CoreGroupoid D} (α : Hom x y) :
    compHom α (invHom α) = idHom x := by
  refine hom_eq_of_parts (Groupoid.comp_inv α.ver) (DoubleGroupoid.hComp_hInv α.hor) ?_
  let θ : Sq α.hor (𝟙 x.as) (Groupoid.inv α.ver) (hId x.as) :=
    castSq rfl (groupoid_inv_id x.as) rfl rfl (DoubleGroupoid.vInvSq α.sq)
  have hθ : HEq θ (DoubleGroupoid.vInvSq α.sq) := castSq_heq _ _ _ _ _
  have hInvSq : HEq (invHom α).sq (hCompSq (vIdSq (DoubleGroupoid.hInv α.hor)) θ) :=
    castSq_heq (DoubleGroupoid.hInv_hComp α.hor) rfl rfl
      (hComp_hId (DoubleGroupoid.hInv α.hor)) (hCompSq (vIdSq (DoubleGroupoid.hInv α.hor)) θ)
  have hw : HEq (whiskerCore α.hor (invHom α).sq) (DoubleGroupoid.vInvSq α.sq) := by
    have w1 := whiskerCore_heq α.hor (invHom α).sq
    have w2 := hCompSq_heq rfl (DoubleGroupoid.hInv_hComp α.hor).symm rfl
      (hComp_hId (DoubleGroupoid.hInv α.hor)).symm rfl rfl rfl (HEq.refl (vIdSq α.hor)) hInvSq
    have w3 := (hCompSq_assoc (vIdSq α.hor) (vIdSq (DoubleGroupoid.hInv α.hor)) θ).symm
    rw [hCompSq_vIdSq] at w3
    have w4 := hCompSq_heq (DoubleGroupoid.hComp_hInv α.hor) rfl
      (DoubleGroupoid.hComp_hInv α.hor) rfl rfl rfl rfl
      (vIdSq_heq (DoubleGroupoid.hComp_hInv α.hor)) (HEq.refl θ)
    have w5 : HEq (hCompSq (vIdSq (hId x.as)) θ) θ := by
      rw [← hIdSq_id x.as]
      exact hIdSq_hCompSq θ
    exact w1.trans (w2.trans (w3.trans (w4.trans (w5.trans hθ))))
  have s1 := compHom_sq_heq α (invHom α)
  have s2 := vCompSq_heq rfl rfl (DoubleGroupoid.hComp_hInv α.hor) rfl rfl
    (groupoid_inv_id x.as).symm rfl (HEq.refl α.sq) hw
  exact s1.trans (s2.trans (DoubleGroupoid.vCompSq_vInvSq α.sq))

/-- Brown–Mackenzie groupoid structure on `CoreGroupoid D` for any strict double groupoid `D`. -/
instance instGroupoid : Groupoid.{max w v₁ v₂} (CoreGroupoid D) where
  inv := invHom
  inv_comp α := by exact invHom_compHom α
  comp_inv α := by exact compHom_invHom α

@[simp] lemma id_ver (x : CoreGroupoid D) : (𝟙 x : x ⟶ x).ver = 𝟙 x.as := by rfl

@[simp] lemma id_hor (x : CoreGroupoid D) : (𝟙 x : x ⟶ x).hor = hId x.as := by rfl

@[simp] lemma id_sq (x : CoreGroupoid D) : (𝟙 x : x ⟶ x).sq = vIdSq (hId x.as) := by rfl

@[simp]
lemma comp_ver {x y z : CoreGroupoid D} (α : x ⟶ y) (β : y ⟶ z) :
    (α ≫ β).ver = α.ver ≫ β.ver := by rfl

@[simp]
lemma comp_hor {x y z : CoreGroupoid D} (α : x ⟶ y) (β : y ⟶ z) :
    (α ≫ β).hor = hComp α.hor β.hor := by rfl

@[simp]
lemma inv_ver {x y : CoreGroupoid D} (α : x ⟶ y) :
    (CategoryTheory.inv α).ver = CategoryTheory.inv α.ver := by
  rw [← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv]; rfl

@[simp]
lemma inv_hor {x y : CoreGroupoid D} (α : x ⟶ y) :
    (CategoryTheory.inv α).hor = DoubleGroupoid.hInv α.hor := by
  rw [← Groupoid.inv_eq_inv]; rfl

/-- Vertical projection functor `CoreGroupoid D ⥤ D`. -/
@[expose]
def verFunctor (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] : CoreGroupoid D ⥤ D where
  obj x := x.as
  map α := α.ver

@[simp]
lemma verFunctor_obj (x : CoreGroupoid D) : (verFunctor D).obj x = x.as := by rfl

@[simp]
lemma verFunctor_map {x y : CoreGroupoid D} (α : x ⟶ y) : (verFunctor D).map α = α.ver := by rfl

/-- Horizontal projection functor `CoreGroupoid D ⥤ HorGroupoid D`. -/
@[expose]
def horFunctor (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] :
    CoreGroupoid D ⥤ HorGroupoid D where
  obj x := HorGroupoid.mk x.as
  map α := HorGroupoid.ofPro α.hor
  map_id _ := by simp
  map_comp _ _ := by simp

@[simp]
lemma horFunctor_obj (x : CoreGroupoid D) :
    (horFunctor D).obj x = HorGroupoid.mk x.as := by rfl

@[simp]
lemma horFunctor_map {x y : CoreGroupoid D} (α : x ⟶ y) :
    (horFunctor D).map α = HorGroupoid.ofPro α.hor := by rfl

end Groupoid

end CoreGroupoid

namespace StrictDoubleFunctor

section MapCore

variable {D : Type u} [DoubleGroupoid.{w, v₁, v₂} D]
  {E : Type u'} [DoubleGroupoid.{w', v₁', v₂'} E]

/-- Functor `CoreGroupoid D ⥤ CoreGroupoid E` induced by a strict double functor
`F : StrictDoubleFunctor D E` between double groupoids. -/
@[expose]
def mapCore (F : StrictDoubleFunctor D E) : CoreGroupoid D ⥤ CoreGroupoid E where
  obj x := CoreGroupoid.mk (F.obj x.as)
  map {x} {_} α :=
    { ver := F.map α.ver
      hor := F.mapPro α.hor
      sq := castSq (F.mapPro_hId x.as) (F.map_id x.as) rfl rfl (F.mapSq α.sq) }
  map_id x := by
    refine CoreGroupoid.hom_eq_of_parts (F.map_id x.as) (F.mapPro_hId x.as) ?_
    exact (castSq_heq (F.mapPro_hId x.as) (F.map_id x.as) rfl rfl
        (F.mapSq (vIdSq (hId x.as)))).trans
      ((F.mapSq_vIdSq (hId x.as)).trans (CoreGroupoid.vIdSq_heq (F.mapPro_hId x.as)))
  map_comp {x y z} α β := by
    refine CoreGroupoid.hom_eq_of_parts (F.map_comp α.ver β.ver) (F.mapPro_hComp α.hor β.hor) ?_
    have s1 := castSq_heq (F.mapPro_hId x.as) (F.map_id x.as) rfl rfl (F.mapSq (α ≫ β).sq)
    have s2 := F.mapSq_heq rfl (Category.id_comp (𝟙 x.as)).symm rfl rfl
      (CoreGroupoid.compHom_sq_heq α β)
    have s3 := F.mapSq_vCompSq α.sq (CoreGroupoid.whiskerCore α.hor β.sq)
    have hw : HEq (F.mapSq (CoreGroupoid.whiskerCore α.hor β.sq))
        (CoreGroupoid.whiskerCore (F.mapPro α.hor)
          (castSq (F.mapPro_hId y.as) (F.map_id y.as) rfl rfl (F.mapSq β.sq))) := by
      have w1 := F.mapSq_heq (hComp_hId α.hor).symm rfl rfl rfl
        (CoreGroupoid.whiskerCore_heq α.hor β.sq)
      have w2 := F.mapSq_hCompSq (vIdSq α.hor) β.sq
      have w3 := hCompSq_heq rfl (F.mapPro_hId y.as) rfl rfl
        (F.map_id x.as) (F.map_id y.as) rfl
        (F.mapSq_vIdSq α.hor)
        (castSq_heq (F.mapPro_hId y.as) (F.map_id y.as) rfl rfl (F.mapSq β.sq)).symm
      have w4 := (CoreGroupoid.whiskerCore_heq (F.mapPro α.hor)
        (castSq (F.mapPro_hId y.as) (F.map_id y.as) rfl rfl (F.mapSq β.sq))).symm
      exact w1.trans (w2.trans (w3.trans w4))
    have s4 := vCompSq_heq (F.mapPro_hId x.as) rfl (F.mapPro_hComp α.hor β.hor)
      (F.map_id x.as) rfl (F.map_id x.as) rfl
      (castSq_heq (F.mapPro_hId x.as) (F.map_id x.as) rfl rfl (F.mapSq α.sq)).symm hw
    have s5 := (CoreGroupoid.compHom_sq_heq
      { ver := F.map α.ver, hor := F.mapPro α.hor,
        sq := castSq (F.mapPro_hId x.as) (F.map_id x.as) rfl rfl (F.mapSq α.sq) }
      { ver := F.map β.ver, hor := F.mapPro β.hor,
        sq := castSq (F.mapPro_hId y.as) (F.map_id y.as) rfl rfl (F.mapSq β.sq) }).symm
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

@[simp]
lemma mapCore_obj (F : StrictDoubleFunctor D E) (x : CoreGroupoid D) :
    F.mapCore.obj x = CoreGroupoid.mk (F.obj x.as) := by rfl

@[simp]
lemma mapCore_map_ver (F : StrictDoubleFunctor D E) {x y : CoreGroupoid D} (α : x ⟶ y) :
    (F.mapCore.map α).ver = F.map α.ver := by rfl

@[simp]
lemma mapCore_map_hor (F : StrictDoubleFunctor D E) {x y : CoreGroupoid D} (α : x ⟶ y) :
    (F.mapCore.map α).hor = F.mapPro α.hor := by rfl

end MapCore

end StrictDoubleFunctor

namespace CommutingSubdouble

section CoreIntersection

variable {G : Type u} [Groupoid.{v₁} G] (H V : Subgroupoid G)
  (hH : H.IsWide) (hV : V.IsWide)

/-- In `CommutingSubdouble H V hH hV`, every core morphism `α` has coinciding underlying vertical
and horizontal arrows in `G`. -/
theorem coreHom_ver_val_eq_hor_val {x y : CoreGroupoid (CommutingSubdouble H V hH hV)}
    (α : x ⟶ y) : α.ver.val = α.hor.val := by
  have hw := α.sq.down
  simp only [id_val, hId_val, Category.id_comp] at hw
  exact hw.symm

/-- Bijection between core morphisms `mk (mk x) ⟶ mk (mk y)` in `CommutingSubdouble H V hH hV`
and morphisms `f : x ⟶ y` in `G` lying in `H.arrows x y ∩ V.arrows x y`. -/
def coreHomEquiv (x y : G) :
    (CoreGroupoid.mk (mk x : CommutingSubdouble H V hH hV) ⟶
      CoreGroupoid.mk (mk y : CommutingSubdouble H V hH hV)) ≃
      {f : x ⟶ y // f ∈ H.arrows x y ∧ f ∈ V.arrows x y} where
  toFun α :=
    ⟨α.ver.val, (coreHom_ver_val_eq_hor_val H V hH hV α).symm ▸ α.hor.property, α.ver.property⟩
  invFun f :=
    { ver := ⟨f.val, f.property.2⟩
      hor := ⟨f.val, f.property.1⟩
      sq := ⟨rfl⟩ }
  left_inv α := by
    have hh : (⟨α.ver.val, (coreHom_ver_val_eq_hor_val H V hH hV α).symm ▸ α.hor.property⟩ :
        Pro (mk x : CommutingSubdouble H V hH hV) (mk y)) = α.hor :=
      Subtype.ext (coreHom_ver_val_eq_hor_val H V hH hV α)
    exact CoreGroupoid.hom_eq_of_parts rfl hh (sq_heq rfl rfl rfl hh _ _)
  right_inv _ := rfl

@[simp]
lemma coreHomEquiv_apply_val {x y : G}
    (α : CoreGroupoid.mk (mk x : CommutingSubdouble H V hH hV) ⟶
      CoreGroupoid.mk (mk y : CommutingSubdouble H V hH hV)) :
    (coreHomEquiv H V hH hV x y α).val = α.ver.val := by rfl

/-- Functor from `CoreGroupoid (CommutingSubdouble H V hH hV)` to the wide intersection
subgroupoid `(H ⊓ V).objs`. -/
@[expose]
def coreToInfFunctor : CoreGroupoid (CommutingSubdouble H V hH hV) ⥤ (H ⊓ V).objs where
  obj x := ⟨x.as.as, ⟨𝟙 x.as.as, hH.id_mem x.as.as, hV.id_mem x.as.as⟩⟩
  map α := ⟨α.ver.val, (coreHom_ver_val_eq_hor_val H V hH hV α).symm ▸ α.hor.property,
    α.ver.property⟩

/-- Inverse functor from `(H ⊓ V).objs` to `CoreGroupoid (CommutingSubdouble H V hH hV)`. -/
@[expose]
def infToCoreFunctor : (H ⊓ V).objs ⥤ CoreGroupoid (CommutingSubdouble H V hH hV) where
  obj a := CoreGroupoid.mk (mk a.val)
  map f :=
    { ver := ⟨f.val, f.property.2⟩
      hor := ⟨f.val, f.property.1⟩
      sq := ⟨rfl⟩ }

/-- Round-trip composite `coreToInfFunctor ⋙ infToCoreFunctor` is the identity functor. -/
theorem coreToInfFunctor_comp_infToCoreFunctor :
    coreToInfFunctor H V hH hV ⋙ infToCoreFunctor H V hH hV =
      𝟭 (CoreGroupoid (CommutingSubdouble H V hH hV)) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun x y α ↦ ?_)
  exact ((coreHomEquiv H V hH hV x.as.as y.as.as).left_inv α).trans
    ((Category.comp_id α).symm.trans (Category.id_comp (α ≫ 𝟙 y)).symm)

/-- Explicit isomorphism in `Grpd` identifying the Brown–Mackenzie core groupoid of
`CommutingSubdouble H V hH hV` with the wide intersection subgroupoid `(H ⊓ V).objs`. -/
def coreGrpdIsoInf :
    Grpd.of (CoreGroupoid (CommutingSubdouble H V hH hV)) ≅ Grpd.of (H ⊓ V).objs where
  hom := coreToInfFunctor H V hH hV
  inv := infToCoreFunctor H V hH hV
  hom_inv_id := coreToInfFunctor_comp_infToCoreFunctor H V hH hV
  inv_hom_id := rfl

/-- Equivalence of groupoids between `CoreGroupoid (CommutingSubdouble H V hH hV)` and
`(H ⊓ V).objs`. -/
def coreEquivInf : CoreGroupoid (CommutingSubdouble H V hH hV) ≌ (H ⊓ V).objs where
  functor := coreToInfFunctor H V hH hV
  inverse := infToCoreFunctor H V hH hV
  unitIso :=
    NatIso.ofComponents (fun X ↦ Iso.refl X) (fun {X Y} α ↦
      (Category.comp_id α).trans
        (((coreHomEquiv H V hH hV X.as.as Y.as.as).left_inv α).symm.trans
          (Category.id_comp ((infToCoreFunctor H V hH hV).map
            ((coreToInfFunctor H V hH hV).map α))).symm))
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.comp_id _

end CoreIntersection

/-- Concrete nontriviality witness on core endomorphisms of `CommutingSubdouble ⊤ ⊤` over the
single-object groupoid of `ℤˣ` (`1 ≠ -1`). -/
instance instNontrivialCoreHomSingleObjUnitsInt :
    Nontrivial
      (CoreGroupoid.mk (mk (SingleObj.star ℤˣ) :
          CommutingSubdouble (G := SingleObj ℤˣ) ⊤ ⊤ ⟨fun _ ↦ trivial⟩ ⟨fun _ ↦ trivial⟩) ⟶
        CoreGroupoid.mk (mk (SingleObj.star ℤˣ))) := by
  let e := coreHomEquiv (G := SingleObj ℤˣ) ⊤ ⊤ ⟨fun _ ↦ trivial⟩ ⟨fun _ ↦ trivial⟩
    (SingleObj.star ℤˣ) (SingleObj.star ℤˣ)
  refine ⟨e.symm ⟨(1 : ℤˣ), trivial, trivial⟩, e.symm ⟨(-1 : ℤˣ), trivial, trivial⟩, fun h ↦ ?_⟩
  have h1 : (1 : ℤˣ) = -1 := congrArg Subtype.val (e.symm.injective h)
  exact absurd h1 (by decide)

end CommutingSubdouble

end CategoryTheory
