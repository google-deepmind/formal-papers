module

public import PaperLib.CategoryTheory.HigherDimensional.DoubleGroupoid
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.CategoryTheory.InducedCategory

/-!
# Slim Frames, Pullback Double Groupoids, and Abelian Kernel Extensions

This module develops the slim frame of a strict double groupoid, pullback (induced) double
groupoids along object maps, and non-slim abelian kernel extensions following Brown–Mackenzie
(1992) and Andruskiewitsch–Natale (2009), under standard Lean axioms:

1. **Slim frame of a double groupoid (`DoubleFrame D`)**:
   `CategoryTheory.DoubleFrame` collapses parallel squares with fixed boundary `(M, u, v, M')` to
   propositional inhabitation `PLift (Nonempty (Sq M u v M'))`, producing a slim strict double
   groupoid equipped with a square-surjective strict double functor `DoubleFrame.proj`. A double
   groupoid `D` is slim if and only if `DoubleFrame.proj` is bijective on squares for every fixed
   boundary (`DoubleFrame.isSlim_iff_bijective_proj`), and every double groupoid admits a square
   section `DoubleFrame.Section` (`DoubleFrame.instNonemptySection`).
2. **Pullback double groupoids (`PullbackDouble π`)**:
   `CategoryTheory.PullbackDouble` pulls a strict double groupoid `D` back along an arbitrary map
   `π : E → D`, preserving slimness (`PullbackDouble.isSlim_of_isSlim`) and, when `π` is
   surjective, the corner filling condition (`PullbackDouble.hasFillingCondition_of_surjective`).
   Over a trivial bundle `Prod.fst : D × F → D`, lifts `PullbackDouble.CornerLift` of any fixed
   base square correspond bijectively to `F × F × F × F` (`PullbackDouble.prodCornerLiftEquiv`).
   Any section `σ : D → E` with `∀ x, π (σ x) = x` induces a strict double functor lift
   `PullbackDouble.sectionFunctor`, and pulling back `CommutingSubdouble H V hH hV` along
   `π : E → G` agrees strictly with `CommutingSubdouble` of the comapped subgroupoids on
   `InducedCategory G π` (`PullbackDouble.toComapCommutingSubdouble`,
   `PullbackDouble.fromComapCommutingSubdouble`).
3. **Abelian kernel extensions (`AbelianKernelDouble D K`)**:
   For any strict double groupoid `D` and additive commutative group `K`,
   `CategoryTheory.AbelianKernelDouble` multiplies each square set by `K` with additive vertical
   and horizontal composition (interchange holding via `add_add_add_comm`). We construct the
   projection `AbelianKernelDouble.proj`, zero section `AbelianKernelDouble.zeroSection`, fiber
   bijections `AbelianKernelDouble.sqFiberEquiv` and `AbelianKernelDouble.sqEquivOfIsSlim`, and
   establish non-slimness when `[Nonempty D] [Nontrivial K]` (`AbelianKernelDouble.not_isSlim`)
   alongside slimness when `D` is slim and `[Subsingleton K]`
   (`AbelianKernelDouble.isSlim_of_subsingleton`).

## Main declarations

* `CategoryTheory.DoubleFrame`, `CategoryTheory.DoubleFrame.proj`,
  `CategoryTheory.DoubleFrame.isSlim_iff_bijective_proj`,
  `CategoryTheory.DoubleFrame.not_isSlim_iff_exists_not_injective_proj`,
  `CategoryTheory.DoubleFrame.Section`, `CategoryTheory.DoubleFrame.instNonemptySection`:
  slim frame of a double groupoid, square-bijectivity criterion for slimness, and sections.
* `CategoryTheory.PullbackDouble`, `CategoryTheory.PullbackDouble.proj`,
  `CategoryTheory.PullbackDouble.isSlim_of_isSlim`,
  `CategoryTheory.PullbackDouble.hasFillingCondition_of_surjective`,
  `CategoryTheory.PullbackDouble.CornerLift`, `CategoryTheory.PullbackDouble.prodCornerLiftEquiv`,
  `CategoryTheory.PullbackDouble.sectionFunctor`,
  `CategoryTheory.PullbackDouble.toComapCommutingSubdouble`,
  `CategoryTheory.PullbackDouble.fromComapCommutingSubdouble`:
  pullback double groupoids, trivial-bundle corner fibers, section lifts, and compatibility with
  commuting wide subgroupoids.
* `CategoryTheory.AbelianKernelDouble`, `CategoryTheory.AbelianKernelDouble.proj`,
  `CategoryTheory.AbelianKernelDouble.zeroSection`,
  `CategoryTheory.AbelianKernelDouble.sqFiberEquiv`,
  `CategoryTheory.AbelianKernelDouble.sqEquivOfIsSlim`,
  `CategoryTheory.AbelianKernelDouble.not_isSlim`,
  `CategoryTheory.AbelianKernelDouble.isSlim_of_subsingleton`:
  trivial abelian kernel double groupoid extensions and sharpness of non-slimness.

## References

* Marcelo Epstein, Mohammadjavad Javadi, *Uniformity theory of weighted composites*,
  arXiv:2610.11157 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open StrictDoubleCategory

universe w v₁ v₂ u u'

/-- Object wrapper for the slim frame `DoubleFrame D` of a strict double category or double
groupoid `D`, retaining the same objects, vertical morphisms, and horizontal proarrows while
replacing `Sq M u v M'` by propositional inhabitation `PLift (Nonempty (Sq M u v M'))`. -/
@[ext]
structure DoubleFrame (D : Type u) : Type u where
  /-- Wrap an object of `D` as an object of `DoubleFrame D`. -/
  mk ::
  /-- Underlying object in `D`. -/
  as : D

namespace DoubleFrame

@[simp] lemma mk_as {D : Type u} (a : DoubleFrame D) : mk a.as = a := by rfl

/-- `DoubleFrame D` inherits nontriviality of objects from `D`. -/
instance instNontrivial {D : Type u} [Nontrivial D] : Nontrivial (DoubleFrame D) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  exact ⟨mk x, mk y, fun h ↦ hxy (congrArg DoubleFrame.as h)⟩

section DoubleCategory

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- Vertical category on `DoubleFrame D` coinciding with `D`. -/
instance instCategory : Category.{v₁} (DoubleFrame D) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp u v := u ≫ v
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v x := Category.assoc u v x

/-- Strict double category structure on `DoubleFrame D` with truncated inhabitation squares. -/
instance instStrictDoubleCategory : StrictDoubleCategory.{0, v₁, v₂} (DoubleFrame D) where
  Pro a b := Pro (D := D) a.as b.as
  hId a := hId (D := D) a.as
  hComp M N := hComp (D := D) M N
  hId_hComp M := hId_hComp (D := D) M
  hComp_hId M := hComp_hId (D := D) M
  hComp_assoc M N P := hComp_assoc (D := D) M N P
  Sq M u v M' := PLift (Nonempty (Sq (D := D) M u v M'))
  vIdSq M := ⟨⟨vIdSq (D := D) M⟩⟩
  vCompSq α β := ⟨α.down.elim fun α₀ ↦ β.down.elim fun β₀ ↦ ⟨vCompSq (D := D) α₀ β₀⟩⟩
  vIdSq_vCompSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  vCompSq_vIdSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  vCompSq_assoc _ _ _ := heq_of_cast_eq (by simp only [Category.assoc]) (Subsingleton.elim _ _)
  hIdSq u := ⟨⟨hIdSq (D := D) u⟩⟩
  hIdSq_id _ := Subsingleton.elim _ _
  hIdSq_comp _ _ := Subsingleton.elim _ _
  hCompSq α γ := ⟨α.down.elim fun α₀ ↦ γ.down.elim fun γ₀ ↦ ⟨hCompSq (D := D) α₀ γ₀⟩⟩
  hIdSq_hCompSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hCompSq_hIdSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hCompSq_assoc _ _ _ := heq_of_cast_eq (by simp only [hComp_assoc]) (Subsingleton.elim _ _)
  hCompSq_vIdSq _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ := Subsingleton.elim _ _

/-- Squares with fixed boundary in `DoubleFrame D` form a subsingleton. -/
instance instSubsingletonSq {a b a' b' : DoubleFrame D}
    (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b') :
    Subsingleton (Sq M u v M') :=
  inferInstanceAs (Subsingleton (PLift _))

private lemma sq_heq {a b a' b' : DoubleFrame D}
    {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {M₁' M₂' : Pro a' b'}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    (α : Sq M₁ u₁ v₁ M₁') (β : Sq M₂ u₂ v₂ M₂') : HEq α β := by
  subst hM hu hv hM'
  exact heq_of_eq (Subsingleton.elim α β)

end DoubleCategory

/-- Canonical strict double functor projecting `D` onto its slim frame `DoubleFrame D`. -/
@[expose]
def proj (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    StrictDoubleFunctor D (DoubleFrame D) where
  obj a := mk a
  map u := u
  mapPro M := M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := ⟨⟨α⟩⟩
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

/-- `DoubleFrame.proj` is surjective on squares for every boundary quadruple. -/
theorem proj_mapSq_surjective {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b a' b' : D} (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b') :
    Function.Surjective (fun α : Sq M u v M' ↦ (proj D).mapSq α) := by
  rintro ⟨⟨α⟩⟩
  exact ⟨α, rfl⟩

section DoubleGroupoid

variable {D : Type u} [DoubleGroupoid.{w, v₁, v₂} D]

/-- Vertical groupoid structure on `DoubleFrame D` inherited from `D`. -/
instance instGroupoid : Groupoid.{v₁} (DoubleFrame D) where
  inv u := Groupoid.inv u
  inv_comp u := Groupoid.inv_comp u
  comp_inv u := Groupoid.comp_inv u

/-- Slim strict double groupoid structure on `DoubleFrame D`. -/
instance instDoubleGroupoid : DoubleGroupoid.{0, v₁, v₂} (DoubleFrame D) where
  hInv M := DoubleGroupoid.hInv (D := D) M
  hInv_hComp M := DoubleGroupoid.hInv_hComp (D := D) M
  hComp_hInv M := DoubleGroupoid.hComp_hInv (D := D) M
  vInvSq α := ⟨α.down.elim fun α₀ ↦ ⟨DoubleGroupoid.vInvSq (D := D) α₀⟩⟩
  vInvSq_vCompSq _ := by
    exact sq_heq rfl (Groupoid.inv_comp _) (Groupoid.inv_comp _) rfl _ _
  vCompSq_vInvSq _ := by
    exact sq_heq rfl (Groupoid.comp_inv _) (Groupoid.comp_inv _) rfl _ _
  hInvSq α := ⟨α.down.elim fun α₀ ↦ ⟨DoubleGroupoid.hInvSq (D := D) α₀⟩⟩
  hInvSq_hCompSq _ := by
    exact sq_heq (DoubleGroupoid.hInv_hComp _) rfl rfl (DoubleGroupoid.hInv_hComp _) _ _
  hCompSq_hInvSq _ := by
    exact sq_heq (DoubleGroupoid.hComp_hInv _) rfl rfl (DoubleGroupoid.hComp_hInv _) _ _

/-- `DoubleFrame D` is always a slim double groupoid. -/
theorem isSlim : DoubleGroupoid.IsSlim (DoubleFrame D) :=
  (DoubleGroupoid.isSlim_iff (DoubleFrame D)).mpr fun M u v M' ↦ instSubsingletonSq M u v M'

/-- `DoubleFrame D` satisfies the corner filling condition if and only if `D` does. -/
theorem hasFillingCondition_iff :
    DoubleGroupoid.HasFillingCondition (DoubleFrame D) ↔
      DoubleGroupoid.HasFillingCondition D := by
  rw [DoubleGroupoid.hasFillingCondition_iff, DoubleGroupoid.hasFillingCondition_iff]
  constructor
  · intro h a b a' M u
    obtain ⟨b', v, M', ⟨⟨⟨α⟩⟩⟩⟩ := @h (mk a) (mk b) (mk a') M u
    exact ⟨b'.as, v, M', ⟨α⟩⟩
  · intro h a b a' M u
    obtain ⟨b', v, M', ⟨α⟩⟩ := h M u
    exact ⟨mk b', v, M', ⟨⟨⟨α⟩⟩⟩⟩

end DoubleGroupoid

/-- A strict double groupoid `D` is slim if and only if `DoubleFrame.proj D` is bijective on
squares for every fixed boundary quadruple. -/
theorem isSlim_iff_bijective_proj (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] :
    DoubleGroupoid.IsSlim D ↔
      ∀ {a b a' b' : D} (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b'),
        Function.Bijective (fun α : Sq M u v M' ↦ (proj D).mapSq α) := by
  constructor
  · intro h a b a' b' M u v M'
    exact ⟨fun α β _ ↦ h.sq_eq α β, proj_mapSq_surjective M u v M'⟩
  · intro h
    rw [DoubleGroupoid.isSlim_iff]
    intro a b a' b' M u v M'
    exact ⟨fun α β ↦ (h M u v M').1 (Subsingleton.elim _ _)⟩

/-- A strict double groupoid `D` fails to be slim if and only if `DoubleFrame.proj D` fails to be
injective on squares for some boundary quadruple. -/
theorem not_isSlim_iff_exists_not_injective_proj (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] :
    ¬ DoubleGroupoid.IsSlim D ↔
      ∃ (a b a' b' : D) (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b'),
        ¬ Function.Injective (fun α : Sq M u v M' ↦ (proj D).mapSq α) := by
  rw [isSlim_iff_bijective_proj]
  push Not
  constructor
  · rintro ⟨a, b, a', b', M, u, v, M', hnbij⟩
    exact ⟨a, b, a', b', M, u, v, M', fun hinj ↦ hnbij ⟨hinj, proj_mapSq_surjective M u v M'⟩⟩
  · rintro ⟨a, b, a', b', M, u, v, M', hninj⟩
    exact ⟨a, b, a', b', M, u, v, M', fun hbij ↦ hninj hbij.1⟩

/-- A set-theoretic square section of the slim frame projection `DoubleFrame.proj D`, choosing a
representative square in `D` for each inhabited boundary in `DoubleFrame D`. -/
structure Section (D : Type u) [DoubleGroupoid.{w, v₁, v₂} D] : Type (max w v₁ v₂ u) where
  /-- Chosen representative square in `D` over a frame square. -/
  toFun {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} :
    Sq (D := DoubleFrame D) M u v M' → Sq (D := D) M u v M'

@[simp]
theorem proj_mapSq_section {D : Type u} [DoubleGroupoid.{w, v₁, v₂} D] (μ : Section D)
    {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α : Sq (D := DoubleFrame D) M u v M') :
    (proj D).mapSq (μ.toFun α) = α :=
  Subsingleton.elim _ _

/-- Every strict double groupoid admits a square section over its slim frame by choice. -/
instance instNonemptySection {D : Type u} [DoubleGroupoid.{w, v₁, v₂} D] :
    Nonempty (Section D) :=
  ⟨⟨fun α ↦ Classical.choice α.down⟩⟩

end DoubleFrame

/-- Subgroupoid preimage `S.comap φ` preserves wideness along any groupoid functor `φ : C ⥤ D`. -/
theorem Subgroupoid.IsWide.comap {C : Type u'} {D : Type u} [Groupoid.{v₁} C] [Groupoid.{v₂} D]
    (φ : C ⥤ D) {S : Subgroupoid D} (hS : S.IsWide) : (S.comap φ).IsWide where
  wide c := by
    change φ.map (𝟙 c) ∈ S.arrows (φ.obj c) (φ.obj c)
    rw [φ.map_id]
    exact hS.id_mem (φ.obj c)

/-- Object wrapper for the pullback (induced) double category/groupoid `PullbackDouble π` along an
object map `π : E → D`, whose vertical morphisms, horizontal proarrows, and squares between lifted
objects are those of `D` between their images under `π`. -/
@[ext]
structure PullbackDouble {E : Type u'} {D : Type u} (π : E → D) : Type u' where
  /-- Wrap a point of `E` as an object of `PullbackDouble π`. -/
  mk ::
  /-- Underlying point in `E`. -/
  pt : E

namespace PullbackDouble

@[simp]
lemma mk_pt {E : Type u'} {D : Type u} {π : E → D} (a : PullbackDouble π) : mk a.pt = a := by rfl

/-- `PullbackDouble π` inherits nontriviality of objects from `E`. -/
instance instNontrivial {E : Type u'} {D : Type u} {π : E → D} [Nontrivial E] :
    Nontrivial (PullbackDouble π) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  exact ⟨mk x, mk y, fun h ↦ hxy (congrArg PullbackDouble.pt h)⟩

section DoubleCategory

variable {E : Type u'} {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- Vertical category on `PullbackDouble π` induced along `π`. -/
instance instCategory (π : E → D) : Category.{v₁} (PullbackDouble π) where
  Hom a b := π a.pt ⟶ π b.pt
  id a := 𝟙 (π a.pt)
  comp u v := u ≫ v
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v x := Category.assoc u v x

/-- Strict double category structure on `PullbackDouble π` pulled back from `D`. -/
instance instStrictDoubleCategory (π : E → D) :
    StrictDoubleCategory.{w, v₁, v₂} (PullbackDouble π) where
  Pro a b := Pro (D := D) (π a.pt) (π b.pt)
  hId a := hId (D := D) (π a.pt)
  hComp M N := hComp (D := D) M N
  hId_hComp M := hId_hComp (D := D) M
  hComp_hId M := hComp_hId (D := D) M
  hComp_assoc M N P := hComp_assoc (D := D) M N P
  Sq M u v M' := Sq (D := D) M u v M'
  vIdSq M := vIdSq (D := D) M
  vCompSq α β := vCompSq (D := D) α β
  vIdSq_vCompSq α := vIdSq_vCompSq (D := D) α
  vCompSq_vIdSq α := vCompSq_vIdSq (D := D) α
  vCompSq_assoc α β γ := vCompSq_assoc (D := D) α β γ
  hIdSq u := hIdSq (D := D) u
  hIdSq_id a := hIdSq_id (D := D) (π a.pt)
  hIdSq_comp u u' := hIdSq_comp (D := D) u u'
  hCompSq α γ := hCompSq (D := D) α γ
  hIdSq_hCompSq α := hIdSq_hCompSq (D := D) α
  hCompSq_hIdSq α := hCompSq_hIdSq (D := D) α
  hCompSq_assoc α β γ := hCompSq_assoc (D := D) α β γ
  hCompSq_vIdSq M N := hCompSq_vIdSq (D := D) M N
  interchange α₁ α₂ γ₁ γ₂ := interchange (D := D) α₁ α₂ γ₁ γ₂

/-- Canonical strict double functor projecting `PullbackDouble π` to the base `D`. -/
@[expose]
def proj (π : E → D) : StrictDoubleFunctor (PullbackDouble π) D where
  obj a := π a.pt
  map u := u
  mapPro M := M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := α
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

/-- A lifted square in `PullbackDouble π` together with explicit corner, boundary, and 2-cell
identifications with a fixed base square `α : Sq M u v M'` in `D`. -/
structure CornerLift (π : E → D) {a b a' b' : D}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} (α : Sq M u v M') :
    Type (max w v₁ v₂ u u') where
  /-- Top-left corner in `PullbackDouble π`. -/
  tl : PullbackDouble π
  /-- Top-right corner in `PullbackDouble π`. -/
  tr : PullbackDouble π
  /-- Bottom-left corner in `PullbackDouble π`. -/
  bl : PullbackDouble π
  /-- Bottom-right corner in `PullbackDouble π`. -/
  br : PullbackDouble π
  /-- Top-left corner projects to `a`. -/
  htl : (proj π).obj tl = a
  /-- Top-right corner projects to `b`. -/
  htr : (proj π).obj tr = b
  /-- Bottom-left corner projects to `a'`. -/
  hbl : (proj π).obj bl = a'
  /-- Bottom-right corner projects to `b'`. -/
  hbr : (proj π).obj br = b'
  /-- Lifted top proarrow. -/
  top : Pro tl tr
  /-- Lifted left vertical morphism. -/
  left : tl ⟶ bl
  /-- Lifted right vertical morphism. -/
  right : tr ⟶ br
  /-- Lifted bottom proarrow. -/
  bot : Pro bl br
  /-- Lifted top proarrow projects to `M`. -/
  htop : HEq ((proj π).mapPro top) M
  /-- Lifted left morphism projects to `u`. -/
  hleft : HEq ((proj π).map left) u
  /-- Lifted right morphism projects to `v`. -/
  hright : HEq ((proj π).map right) v
  /-- Lifted bottom proarrow projects to `M'`. -/
  hbot : HEq ((proj π).mapPro bot) M'
  /-- Lifted square in `PullbackDouble π`. -/
  sq : Sq top left right bot
  /-- Lifted square projects to `α`. -/
  hsq : HEq ((proj π).mapSq sq) α

/-- Over a trivial bundle `(fun p : D × F ↦ p.1)`, lifted squares projecting to any fixed base
square `α : Sq M u v M'` are in canonical bijection with quadruples `F × F × F × F` of fiber
points at the four corners `(a, b, a', b')`. -/
def prodCornerLiftEquiv (F : Type u') {a b a' b' : D}
    {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} (α : Sq M u v M') :
    CornerLift (fun p : D × F ↦ p.1) α ≃ F × F × F × F where
  toFun L := (L.tl.pt.2, L.tr.pt.2, L.bl.pt.2, L.br.pt.2)
  invFun f :=
    { tl := mk (a, f.1)
      tr := mk (b, f.2.1)
      bl := mk (a', f.2.2.1)
      br := mk (b', f.2.2.2)
      htl := rfl
      htr := rfl
      hbl := rfl
      hbr := rfl
      top := M
      left := u
      right := v
      bot := M'
      htop := HEq.rfl
      hleft := HEq.rfl
      hright := HEq.rfl
      hbot := HEq.rfl
      sq := α
      hsq := HEq.rfl }
  left_inv L := by
    rcases L with
      ⟨⟨⟨a₁, f₁⟩⟩, ⟨⟨b₁, f₂⟩⟩, ⟨⟨a₁', f₃⟩⟩, ⟨⟨b₁', f₄⟩⟩,
        htl, htr, hbl, hbr, top, left, right, bot, htop, hleft, hright, hbot, sq, hsq⟩
    subst htl htr hbl hbr
    cases htop; cases hleft; cases hright; cases hbot; cases hsq
    rfl
  right_inv _ := rfl

private def transportPro {a₁ a₂ b₁ b₂ : D} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (M : Pro a₂ b₂) : Pro a₁ b₁ :=
  ha ▸ hb ▸ M

private lemma transportPro_heq {a₁ a₂ b₁ b₂ : D} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (M : Pro a₂ b₂) : HEq (transportPro ha hb M) M := by
  subst ha hb; rfl

private lemma transportPro_hId {a₁ a₂ : D} (ha : a₁ = a₂) :
    transportPro ha ha (hId a₂) = hId a₁ := by
  subst ha; rfl

private lemma transportPro_hComp {a₁ a₂ b₁ b₂ c₁ c₂ : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (M : Pro a₂ b₂) (N : Pro b₂ c₂) :
    transportPro ha hc (hComp M N) =
      hComp (transportPro ha hb M) (transportPro hb hc N) := by
  subst ha hb hc; rfl

private def conjEqToHom {a₁ a₂ b₁ b₂ : D} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (u : a₂ ⟶ b₂) : a₁ ⟶ b₁ :=
  eqToHom ha ≫ u ≫ eqToHom hb.symm

private lemma conjEqToHom_id {a₁ a₂ : D} (ha : a₁ = a₂) :
    conjEqToHom ha ha (𝟙 a₂) = 𝟙 a₁ := by
  subst ha; simp [conjEqToHom]

private lemma conjEqToHom_comp {a₁ a₂ b₁ b₂ c₁ c₂ : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (u : a₂ ⟶ b₂) (v : b₂ ⟶ c₂) :
    conjEqToHom ha hc (u ≫ v) = conjEqToHom ha hb u ≫ conjEqToHom hb hc v := by
  subst ha hb hc; simp [conjEqToHom]

private lemma conjEqToHom_heq {a₁ a₂ b₁ b₂ : D} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (u : a₂ ⟶ b₂) : HEq (conjEqToHom ha hb u) u := by
  subst ha hb; simp [conjEqToHom]

private def transportSq {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (ha' : a₁' = a₂') (hb' : b₁' = b₂')
    {M : Pro a₂ b₂} {u : a₂ ⟶ a₂'} {v : b₂ ⟶ b₂'} {M' : Pro a₂' b₂'}
    (α : Sq M u v M') :
    Sq (transportPro ha hb M) (conjEqToHom ha ha' u)
      (conjEqToHom hb hb' v) (transportPro ha' hb' M') := by
  subst ha hb ha' hb'
  exact castSq rfl (conjEqToHom_heq rfl rfl u |> eq_of_heq).symm
    (conjEqToHom_heq rfl rfl v |> eq_of_heq).symm rfl α

private lemma transportSq_heq {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (ha' : a₁' = a₂') (hb' : b₁' = b₂')
    {M : Pro a₂ b₂} {u : a₂ ⟶ a₂'} {v : b₂ ⟶ b₂'} {M' : Pro a₂' b₂'}
    (α : Sq M u v M') :
    HEq (transportSq ha hb ha' hb' α) α := by
  subst ha hb ha' hb'
  dsimp [transportSq]
  exact castSq_heq _ _ _ _ α

private lemma transportSq_vIdSq {a₁ a₂ b₁ b₂ : D} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (M : Pro a₂ b₂) :
    HEq (transportSq ha hb ha hb (vIdSq M)) (vIdSq (transportPro ha hb M)) := by
  subst ha hb
  exact transportSq_heq rfl rfl rfl rfl (vIdSq M)

private lemma transportSq_vCompSq {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' a₁'' a₂'' b₁'' b₂'' : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (ha' : a₁' = a₂') (hb' : b₁' = b₂')
    (ha'' : a₁'' = a₂'') (hb'' : b₁'' = b₂'')
    {M : Pro a₂ b₂} {M' : Pro a₂' b₂'} {M'' : Pro a₂'' b₂''}
    {u : a₂ ⟶ a₂'} {v : b₂ ⟶ b₂'} {u' : a₂' ⟶ a₂''} {v' : b₂' ⟶ b₂''}
    (α : Sq M u v M') (β : Sq M' u' v' M'') :
    HEq (transportSq ha hb ha'' hb'' (vCompSq α β))
      (vCompSq (transportSq ha hb ha' hb' α) (transportSq ha' hb' ha'' hb'' β)) := by
  subst ha hb ha' hb' ha'' hb''
  refine (transportSq_heq rfl rfl rfl rfl (vCompSq α β)).trans ?_
  exact vCompSq_heq rfl rfl rfl
    (eq_of_heq (conjEqToHom_heq rfl rfl u)).symm
    (eq_of_heq (conjEqToHom_heq rfl rfl v)).symm
    (eq_of_heq (conjEqToHom_heq rfl rfl u')).symm
    (eq_of_heq (conjEqToHom_heq rfl rfl v')).symm
    (transportSq_heq rfl rfl rfl rfl α).symm
    (transportSq_heq rfl rfl rfl rfl β).symm

private lemma transportSq_hIdSq {a₁ a₂ a₁' a₂' : D} (ha : a₁ = a₂) (ha' : a₁' = a₂')
    (u : a₂ ⟶ a₂') :
    HEq (transportSq ha ha ha' ha' (hIdSq u)) (hIdSq (conjEqToHom ha ha' u)) := by
  subst ha ha'
  refine (transportSq_heq rfl rfl rfl rfl (hIdSq u)).trans ?_
  rw [eq_of_heq (conjEqToHom_heq rfl rfl u)]

private lemma transportSq_hCompSq {a₁ a₂ b₁ b₂ c₁ c₂ a₁' a₂' b₁' b₂' c₁' c₂' : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (ha' : a₁' = a₂') (hb' : b₁' = b₂') (hc' : c₁' = c₂')
    {M : Pro a₂ b₂} {N : Pro b₂ c₂} {M' : Pro a₂' b₂'} {N' : Pro b₂' c₂'}
    {u : a₂ ⟶ a₂'} {v : b₂ ⟶ b₂'} {w_hom : c₂ ⟶ c₂'}
    (α : Sq M u v M') (γ : Sq N v w_hom N') :
    HEq (transportSq ha hc ha' hc' (hCompSq α γ))
      (hCompSq (transportSq ha hb ha' hb' α) (transportSq hb hc hb' hc' γ)) := by
  subst ha hb hc ha' hb' hc'
  refine (transportSq_heq rfl rfl rfl rfl (hCompSq α γ)).trans ?_
  exact hCompSq_heq rfl rfl rfl rfl
    (eq_of_heq (conjEqToHom_heq rfl rfl u)).symm
    (eq_of_heq (conjEqToHom_heq rfl rfl v)).symm
    (eq_of_heq (conjEqToHom_heq rfl rfl w_hom)).symm
    (transportSq_heq rfl rfl rfl rfl α).symm
    (transportSq_heq rfl rfl rfl rfl γ).symm

/-- Canonical strict double functor lifting `D` into `PullbackDouble π` along a section
`σ : D → E` satisfying `∀ x, π (σ x) = x`. -/
def sectionFunctor {π : E → D} (σ : D → E) (hσ : ∀ x : D, π (σ x) = x) :
    StrictDoubleFunctor D (PullbackDouble π) where
  obj x := mk (σ x)
  map {a b} u := conjEqToHom (D := D) (hσ a) (hσ b) u
  map_id a := conjEqToHom_id (D := D) (hσ a)
  map_comp {a b c} u v := conjEqToHom_comp (D := D) (hσ a) (hσ b) (hσ c) u v
  mapPro {a b} M := transportPro (D := D) (hσ a) (hσ b) M
  mapPro_hId a := transportPro_hId (D := D) (hσ a)
  mapPro_hComp {a b c} M N := transportPro_hComp (D := D) (hσ a) (hσ b) (hσ c) M N
  mapSq {a b a' b'} {_ _ _ _} α := transportSq (D := D) (hσ a) (hσ b) (hσ a') (hσ b') α
  mapSq_vIdSq {a b} M := transportSq_vIdSq (D := D) (hσ a) (hσ b) M
  mapSq_vCompSq {a b a' b' a'' b''} {_ _ _ _ _ _ _} α β :=
    transportSq_vCompSq (D := D) (hσ a) (hσ b) (hσ a') (hσ b') (hσ a'') (hσ b'') α β
  mapSq_hIdSq {a a'} u := transportSq_hIdSq (D := D) (hσ a) (hσ a') u
  mapSq_hCompSq {a b c a' b' c'} {_ _ _ _ _ _ _} α γ :=
    transportSq_hCompSq (D := D) (hσ a) (hσ b) (hσ c) (hσ a') (hσ b') (hσ c') α γ

/-- Composing `sectionFunctor σ hσ` with `proj π` recovers the identity on objects. -/
theorem sectionFunctor_comp_proj_obj {π : E → D} (σ : D → E) (hσ : ∀ x : D, π (σ x) = x)
    (x : D) : ((sectionFunctor σ hσ).comp (proj π)).obj x = x := by
  rw [StrictDoubleFunctor.comp_obj]
  exact hσ x

/-- Composing `sectionFunctor σ hσ` with `proj π` recovers vertical morphisms heterogeneously. -/
theorem sectionFunctor_comp_proj_map_heq {π : E → D} (σ : D → E) (hσ : ∀ x : D, π (σ x) = x)
    {a b : D} (u : a ⟶ b) :
    HEq (((sectionFunctor σ hσ).comp (proj π)).map u) u := by
  rw [StrictDoubleFunctor.comp_map]
  exact conjEqToHom_heq (D := D) (hσ a) (hσ b) u

/-- Composing `sectionFunctor σ hσ` with `proj π` recovers proarrows heterogeneously. -/
theorem sectionFunctor_comp_proj_mapPro_heq {π : E → D} (σ : D → E) (hσ : ∀ x : D, π (σ x) = x)
    {a b : D} (M : Pro a b) :
    HEq (((sectionFunctor σ hσ).comp (proj π)).mapPro M) M := by
  rw [StrictDoubleFunctor.comp_mapPro]
  exact transportPro_heq (D := D) (hσ a) (hσ b) M

/-- Composing `sectionFunctor σ hσ` with `proj π` recovers squares heterogeneously. -/
theorem sectionFunctor_comp_proj_mapSq_heq {π : E → D} (σ : D → E) (hσ : ∀ x : D, π (σ x) = x)
    {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α : Sq M u v M') :
    HEq (((sectionFunctor σ hσ).comp (proj π)).mapSq α) α := by
  rw [StrictDoubleFunctor.comp_mapSq]
  exact transportSq_heq (D := D) (hσ a) (hσ b) (hσ a') (hσ b') α

end DoubleCategory

section DoubleGroupoid

variable {E : Type u'} {D : Type u} [DoubleGroupoid.{w, v₁, v₂} D]

/-- Vertical groupoid on `PullbackDouble π` induced from `D`. -/
instance instGroupoid (π : E → D) : Groupoid.{v₁} (PullbackDouble π) where
  inv u := Groupoid.inv (obj := D) u
  inv_comp u := Groupoid.inv_comp (obj := D) u
  comp_inv u := Groupoid.comp_inv (obj := D) u

/-- Pullback strict double groupoid structure on `PullbackDouble π`. -/
instance instDoubleGroupoid (π : E → D) : DoubleGroupoid.{w, v₁, v₂} (PullbackDouble π) where
  hInv M := DoubleGroupoid.hInv (D := D) M
  hInv_hComp M := DoubleGroupoid.hInv_hComp (D := D) M
  hComp_hInv M := DoubleGroupoid.hComp_hInv (D := D) M
  vInvSq α := DoubleGroupoid.vInvSq (D := D) α
  vInvSq_vCompSq α := DoubleGroupoid.vInvSq_vCompSq (D := D) α
  vCompSq_vInvSq α := DoubleGroupoid.vCompSq_vInvSq (D := D) α
  hInvSq α := DoubleGroupoid.hInvSq (D := D) α
  hInvSq_hCompSq α := DoubleGroupoid.hInvSq_hCompSq (D := D) α
  hCompSq_hInvSq α := DoubleGroupoid.hCompSq_hInvSq (D := D) α

/-- Pulling back a slim double groupoid along any map `π : E → D` preserves slimness. -/
theorem isSlim_of_isSlim (π : E → D) (h : DoubleGroupoid.IsSlim D) :
    DoubleGroupoid.IsSlim (PullbackDouble π) := by
  rw [DoubleGroupoid.isSlim_iff] at h ⊢
  intro a b a' b' M u v M'
  exact h M u v M'

/-- Pulling back along a surjective object map `π : E → D` preserves the Brown–Mackenzie corner
filling condition. -/
theorem hasFillingCondition_of_surjective {π : E → D} (hπ : Function.Surjective π)
    (hD : DoubleGroupoid.HasFillingCondition D) :
    DoubleGroupoid.HasFillingCondition (PullbackDouble π) := by
  rw [DoubleGroupoid.hasFillingCondition_iff] at hD ⊢
  intro a b a' M u
  obtain ⟨d, v, M', ⟨α⟩⟩ := hD M u
  obtain ⟨e, rfl⟩ := hπ d
  exact ⟨mk e, v, M', ⟨α⟩⟩

end DoubleGroupoid

section CommutingSubdouble

variable {E : Type u'} {G : Type u} [Groupoid.{v₁} G]
  (H V : Subgroupoid G) (hH : H.IsWide) (hV : V.IsWide) (π : E → G)

/-- Strict double functor identifying the pullback of `CommutingSubdouble H V hH hV` along `π`
with `CommutingSubdouble` of the comapped wide subgroupoids on `InducedCategory G π`. -/
@[expose]
def toComapCommutingSubdouble :
    StrictDoubleFunctor
      (PullbackDouble (fun e : E ↦ (CommutingSubdouble.mk (π e) : CommutingSubdouble H V hH hV)))
      (CommutingSubdouble (H.comap (inducedFunctor π)) (V.comap (inducedFunctor π))
        (hH.comap (inducedFunctor π)) (hV.comap (inducedFunctor π))) where
  obj a := CommutingSubdouble.mk a.pt
  map u := ⟨InducedCategory.homMk u.val, u.property⟩
  mapPro m := ⟨InducedCategory.homMk m.val, m.property⟩
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := ⟨InducedCategory.Hom.ext α.down⟩
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

/-- Inverse strict double functor from `CommutingSubdouble` of the comapped subgroupoids on
`InducedCategory G π` back to the pullback of `CommutingSubdouble H V hH hV`. -/
@[expose]
def fromComapCommutingSubdouble :
    StrictDoubleFunctor
      (CommutingSubdouble (H.comap (inducedFunctor π)) (V.comap (inducedFunctor π))
        (hH.comap (inducedFunctor π)) (hV.comap (inducedFunctor π)))
      (PullbackDouble
        (fun e : E ↦ (CommutingSubdouble.mk (π e) : CommutingSubdouble H V hH hV))) where
  obj a := mk a.as
  map u := ⟨u.val.hom, u.property⟩
  mapPro m := ⟨m.val.hom, m.property⟩
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := ⟨by simpa using congrArg InducedCategory.Hom.hom α.down⟩
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

@[simp]
theorem toComap_comp_fromComap :
    (toComapCommutingSubdouble H V hH hV π).comp (fromComapCommutingSubdouble H V hH hV π) =
      StrictDoubleFunctor.id _ :=
  rfl

@[simp]
theorem fromComap_comp_toComap :
    (fromComapCommutingSubdouble H V hH hV π).comp (toComapCommutingSubdouble H V hH hV π) =
      StrictDoubleFunctor.id _ :=
  rfl

end CommutingSubdouble

end PullbackDouble

/-- Object wrapper for the trivial abelian kernel double groupoid extension
`AbelianKernelDouble D K` (Andruskiewitsch–Natale), multiplying every square set `Sq M u v M'` of
`D` by an additive commutative group `K` composed additively in both vertical and horizontal
directions. -/
@[ext]
structure AbelianKernelDouble (D : Type u) (K : Type u') : Type u where
  /-- Wrap an object of `D` as an object of `AbelianKernelDouble D K`. -/
  mk ::
  /-- Underlying object in `D`. -/
  as : D

namespace AbelianKernelDouble

@[simp]
lemma mk_as {D : Type u} {K : Type u'} (a : AbelianKernelDouble D K) : mk a.as = a := by rfl

/-- `AbelianKernelDouble D K` inherits nontriviality of objects from `D`. -/
instance instNontrivial {D : Type u} {K : Type u'} [Nontrivial D] :
    Nontrivial (AbelianKernelDouble D K) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  exact ⟨mk x, mk y, fun h ↦ hxy (congrArg AbelianKernelDouble.as h)⟩

private lemma prod_sq_heq {D : Type u} {K : Type u'} [StrictDoubleCategory.{w, v₁, v₂} D]
    {a b a' b' : D}
    {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {M₁' M₂' : Pro a' b'}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    {α₁ : Sq M₁ u₁ v₁ M₁'} {α₂ : Sq M₂ u₂ v₂ M₂'} {k₁ k₂ : K}
    (hα : HEq α₁ α₂) (hk : k₁ = k₂) :
    HEq ((α₁, k₁) : Sq M₁ u₁ v₁ M₁' × K) ((α₂, k₂) : Sq M₂ u₂ v₂ M₂' × K) := by
  subst hM hu hv hM' hk
  cases hα
  rfl

section DoubleGroupoid

variable {D : Type u} {K : Type u'} [DoubleGroupoid.{w, v₁, v₂} D] [AddCommGroup K]

/-- Vertical category on `AbelianKernelDouble D K` coinciding with `D`. -/
instance instCategory : Category.{v₁} (AbelianKernelDouble D K) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp u v := u ≫ v
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v x := Category.assoc u v x

/-- Vertical groupoid on `AbelianKernelDouble D K` coinciding with `D`. -/
instance instGroupoid : Groupoid.{v₁} (AbelianKernelDouble D K) where
  inv u := Groupoid.inv (obj := D) u
  inv_comp u := Groupoid.inv_comp (obj := D) u
  comp_inv u := Groupoid.comp_inv (obj := D) u

/-- Strict double category structure on `AbelianKernelDouble D K` with squares `Sq M u v M' × K`
and additive vertical and horizontal square pasting. -/
instance instStrictDoubleCategory :
    StrictDoubleCategory.{max w u', v₁, v₂} (AbelianKernelDouble D K) where
  Pro a b := Pro (D := D) a.as b.as
  hId a := hId (D := D) a.as
  hComp M N := hComp (D := D) M N
  hId_hComp M := hId_hComp (D := D) M
  hComp_hId M := hComp_hId (D := D) M
  hComp_assoc M N P := hComp_assoc (D := D) M N P
  Sq M u v M' := Sq (D := D) M u v M' × K
  vIdSq M := (vIdSq (D := D) M, 0)
  vCompSq p q := (vCompSq (D := D) p.1 q.1, p.2 + q.2)
  vIdSq_vCompSq p := by
    exact prod_sq_heq rfl (Category.id_comp _) (Category.id_comp _) rfl
      (vIdSq_vCompSq p.1) (zero_add p.2)
  vCompSq_vIdSq p := by
    exact prod_sq_heq rfl (Category.comp_id _) (Category.comp_id _) rfl
      (vCompSq_vIdSq p.1) (add_zero p.2)
  vCompSq_assoc p q r := by
    exact prod_sq_heq rfl (Category.assoc _ _ _) (Category.assoc _ _ _) rfl
      (vCompSq_assoc p.1 q.1 r.1) (add_assoc p.2 q.2 r.2)
  hIdSq u := (hIdSq (D := D) u, 0)
  hIdSq_id a := Prod.ext (hIdSq_id (D := D) a.as) rfl
  hIdSq_comp u u' := Prod.ext (hIdSq_comp (D := D) u u') (zero_add 0).symm
  hCompSq p q := (hCompSq (D := D) p.1 q.1, p.2 + q.2)
  hIdSq_hCompSq p := by
    exact prod_sq_heq (hId_hComp _) rfl rfl (hId_hComp _) (hIdSq_hCompSq p.1) (zero_add p.2)
  hCompSq_hIdSq p := by
    exact prod_sq_heq (hComp_hId _) rfl rfl (hComp_hId _) (hCompSq_hIdSq p.1) (add_zero p.2)
  hCompSq_assoc p q r := by
    exact prod_sq_heq (hComp_assoc _ _ _) rfl rfl (hComp_assoc _ _ _)
      (hCompSq_assoc p.1 q.1 r.1) (add_assoc p.2 q.2 r.2)
  hCompSq_vIdSq M N := Prod.ext (hCompSq_vIdSq (D := D) M N) (zero_add 0)
  interchange p₁ p₂ q₁ q₂ :=
    Prod.ext (interchange p₁.1 p₂.1 q₁.1 q₂.1) (add_add_add_comm p₁.2 p₂.2 q₁.2 q₂.2)

/-- Strict double groupoid structure on `AbelianKernelDouble D K` with negated kernel components
for vertical and horizontal square inverses. -/
instance instDoubleGroupoid : DoubleGroupoid.{max w u', v₁, v₂} (AbelianKernelDouble D K) where
  hInv M := DoubleGroupoid.hInv (D := D) M
  hInv_hComp M := DoubleGroupoid.hInv_hComp (D := D) M
  hComp_hInv M := DoubleGroupoid.hComp_hInv (D := D) M
  vInvSq p := (DoubleGroupoid.vInvSq (D := D) p.1, -p.2)
  vInvSq_vCompSq p := by
    exact prod_sq_heq rfl (Groupoid.inv_comp _) (Groupoid.inv_comp _) rfl
      (DoubleGroupoid.vInvSq_vCompSq p.1) (neg_add_cancel p.2)
  vCompSq_vInvSq p := by
    exact prod_sq_heq rfl (Groupoid.comp_inv _) (Groupoid.comp_inv _) rfl
      (DoubleGroupoid.vCompSq_vInvSq p.1) (add_neg_cancel p.2)
  hInvSq p := (DoubleGroupoid.hInvSq (D := D) p.1, -p.2)
  hInvSq_hCompSq p := by
    exact prod_sq_heq (DoubleGroupoid.hInv_hComp _) rfl rfl (DoubleGroupoid.hInv_hComp _)
      (DoubleGroupoid.hInvSq_hCompSq p.1) (neg_add_cancel p.2)
  hCompSq_hInvSq p := by
    exact prod_sq_heq (DoubleGroupoid.hComp_hInv _) rfl rfl (DoubleGroupoid.hComp_hInv _)
      (DoubleGroupoid.hCompSq_hInvSq p.1) (add_neg_cancel p.2)

end DoubleGroupoid

/-- Canonical strict double functor projecting `AbelianKernelDouble D K` onto `D`. -/
@[expose]
def proj (D : Type u) (K : Type u') [DoubleGroupoid.{w, v₁, v₂} D] [AddCommGroup K] :
    StrictDoubleFunctor (AbelianKernelDouble D K) D where
  obj a := a.as
  map u := u
  mapPro M := M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq p := p.1
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

/-- Canonical zero-section strict double functor `D → AbelianKernelDouble D K` pairing each square
with `0 : K`. -/
@[expose]
def zeroSection (D : Type u) (K : Type u') [DoubleGroupoid.{w, v₁, v₂} D] [AddCommGroup K] :
    StrictDoubleFunctor D (AbelianKernelDouble D K) where
  obj a := mk a
  map u := u
  mapPro M := M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := (α, 0)
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := by
    exact prod_sq_heq rfl rfl rfl rfl HEq.rfl (zero_add 0).symm
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := by
    exact prod_sq_heq rfl rfl rfl rfl HEq.rfl (zero_add 0).symm

@[simp]
theorem zeroSection_comp_proj (D : Type u) (K : Type u') [DoubleGroupoid.{w, v₁, v₂} D]
    [AddCommGroup K] :
    (zeroSection D K).comp (proj D K) = StrictDoubleFunctor.id D :=
  rfl

section Fibers

variable {D : Type u} {K : Type u'} [DoubleGroupoid.{w, v₁, v₂} D] [AddCommGroup K]

/-- Bijection between the fiber of `AbelianKernelDouble.proj` over any base square
`α : Sq (D := D) M u v M'` and the abelian kernel group `K`. -/
def sqFiberEquiv {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α : Sq (D := D) M u v M') :
    {β : Sq (D := AbelianKernelDouble D K) M u v M' // β.1 = α} ≃ K where
  toFun β := β.val.2
  invFun k := ⟨(α, k), rfl⟩
  left_inv β := Subtype.ext (Prod.ext β.property.symm rfl)
  right_inv _ := rfl

/-- When `D` is slim, the entire square set `Sq M u v M'` in `AbelianKernelDouble D K` over any
inhabited base boundary `(M, u, v, M')` is in bijection with `K`. -/
def sqEquivOfIsSlim (hD : DoubleGroupoid.IsSlim D)
    {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α : Sq (D := D) M u v M') :
    Sq (D := AbelianKernelDouble D K) M u v M' ≃ K where
  toFun β := β.2
  invFun k := (α, k)
  left_inv β := Prod.ext (hD.sq_eq α β.1) rfl
  right_inv _ := rfl

/-- Whenever `D` is nonempty and `K` is nontrivial, `AbelianKernelDouble D K` is non-slim. -/
theorem not_isSlim [Nonempty D] [Nontrivial K] :
    ¬ DoubleGroupoid.IsSlim (AbelianKernelDouble D K) := by
  obtain ⟨x₀⟩ := ‹Nonempty D›
  obtain ⟨k₁, k₂, hk⟩ := exists_pair_ne K
  intro hSlim
  have hEq :
      ((vIdSq (D := D) (hId x₀), k₁) :
          Sq (D := AbelianKernelDouble D K) (hId (mk x₀)) (𝟙 (mk x₀)) (𝟙 (mk x₀)) (hId (mk x₀))) =
        (vIdSq (D := D) (hId x₀), k₂) :=
    hSlim.sq_eq _ _
  exact hk (congrArg (fun p ↦ p.2) hEq)

/-- Sharpness of `[Nontrivial K]`: when `D` is slim and `K` is a subsingleton,
`AbelianKernelDouble D K` remains slim. -/
theorem isSlim_of_subsingleton (hD : DoubleGroupoid.IsSlim D) [Subsingleton K] :
    DoubleGroupoid.IsSlim (AbelianKernelDouble D K) := by
  rw [DoubleGroupoid.isSlim_iff] at hD ⊢
  intro a b a' b' M u v M'
  exact @instSubsingletonProd _ _ (hD M u v M') ‹Subsingleton K›

end Fibers

/-- Concrete nontriviality and non-slimness witness on `AbelianKernelDouble` over the two-object
codiscrete groupoid `InducedCategory (SingleObj PUnit.{1}) (fun _ : Bool ↦ SingleObj.star _)`
with abelian kernel `ℤ`. -/
theorem not_isSlim_boolCodiscrete_int :
    ¬ DoubleGroupoid.IsSlim
      (AbelianKernelDouble
        (SquareDouble
          (InducedCategory (SingleObj PUnit.{1}) (fun _ : Bool ↦ SingleObj.star PUnit.{1})))
        ℤ) := by
  have : Nonempty
      (SquareDouble
        (InducedCategory (SingleObj PUnit.{1}) (fun _ : Bool ↦ SingleObj.star PUnit.{1}))) :=
    ⟨SquareDouble.mk false⟩
  exact not_isSlim

end AbelianKernelDouble

end CategoryTheory
