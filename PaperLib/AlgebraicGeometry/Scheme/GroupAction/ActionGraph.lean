module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Closure.Basic
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Closure.Bounds
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Stabilizer.Basic

import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.CategoryTheory.Monoidal.Cartesian.FixedPoint

/-!
# Internal Action Graphs, Universal Inertia, and Free and Proper Scheme Actions

In a cartesian monoidal category `C`, pairing `γ[G, X] : G ⊗ X ⟶ X` with `snd G X` defines
`CategoryTheory.ModObj.leftSMul G X`. Pulling back along
`PaperLib.CategoryTheory.CartesianMonoidalCategory.diag X` constructs the universal inertia object
`PaperLib.CategoryTheory.universalInertia G X` over `X`, whose fiber over `x : 𝟙_ C ⟶ X` is
canonically isomorphic to `TauCeti.stabilizer G x` when `G` is a group object. Monomorphicity of
`leftSMul G X` defines `PaperLib.CategoryTheory.IsFreeAction G X`, equivalent for group objects to
`T`-pointwise cancellation, trivial `T`-point isotropy, and isomorphicity of
`PaperLib.CategoryTheory.universalInertia.proj G X` or
`PaperLib.CategoryTheory.universalInertia.unitSection G X`.

In `Over S` for a base scheme `S`, separatedness and properness of `(leftSMul G X).left` define
`PaperLib.SchemeAction.IsSeparatedAction` and `PaperLib.SchemeAction.IsProperAction`. Cancellation
along the second projection transfers separatedness unconditionally from `G ⟶ S`, and transfers
affineness, properness, and finiteness when `X ⟶ S` is separated. Proper actions force properness
of universal inertia projections, orbit fibers, and stabilizers over any base `S`, and force
properness of orbit maps and closedness of geometric orbits for closed-immersion sections. Concrete
group schemes over `Spec ℚ` built from `ℚ[ℤ]` and `ℚ[ℤ/2ℤ]` separate free, proper, finite,
and separated actions.

## Main definitions

* `PaperLib.CategoryTheory.CartesianMonoidalCategory.diag`,
  `PaperLib.CategoryTheory.unitActionSection`, `PaperLib.CategoryTheory.universalInertia`,
  `PaperLib.CategoryTheory.universalInertia.incl`,
  `PaperLib.CategoryTheory.universalInertia.proj`,
  `PaperLib.CategoryTheory.universalInertia.grpCoord`,
  `PaperLib.CategoryTheory.universalInertia.lift`,
  `PaperLib.CategoryTheory.universalInertia.unitSection`,
  `PaperLib.CategoryTheory.universalInertia.fiberIsoStabilizer`,
  `PaperLib.CategoryTheory.IsFreeAction`, `PaperLib.CategoryTheory.selfLeftSMulIso`.
* `PaperLib.SchemeAction.IsSeparatedAction`, `PaperLib.SchemeAction.IsProperAction`,
  `PaperLib.SchemeAction.ratGm`, `PaperLib.SchemeAction.ratMu2`.

## Main results

* `PaperLib.CategoryTheory.unitActionSection_leftSMul`,
  `PaperLib.CategoryTheory.isPullback_orbitFiber_leftSMul`,
  `PaperLib.CategoryTheory.isPullback_orbitMap_leftSMul`,
  `PaperLib.CategoryTheory.isFreeAction_tfae`,
  `PaperLib.CategoryTheory.isFreeAction_with_inertia_tfae`,
  `PaperLib.CategoryTheory.IsFreeAction.of_isModHom`,
  `PaperLib.CategoryTheory.isFreeAction_trivialAction_iff`.
* `PaperLib.SchemeAction.isSeparatedAction_of_isSeparated`,
  `PaperLib.SchemeAction.isAffineHom_leftSMul_of_isAffineHom`,
  `PaperLib.SchemeAction.isProperAction_of_isProper`,
  `PaperLib.SchemeAction.isFinite_leftSMul_of_isFinite`,
  `PaperLib.SchemeAction.isClosedImmersion_leftSMul_iff`,
  `PaperLib.SchemeAction.isProperAction_of_isClosedImmersion`,
  `PaperLib.SchemeAction.isFreeAction_of_isClosedImmersion`,
  `PaperLib.SchemeAction.isSeparated_stabilizer_hom`,
  `PaperLib.SchemeAction.isProper_stabilizer_hom`,
  `PaperLib.SchemeAction.isProper_orbitMap_of_isProperAction`,
  `PaperLib.SchemeAction.isClosed_orbit_of_isProperAction`,
  `PaperLib.SchemeAction.instNontrivialRatGmLeft`,
  `PaperLib.SchemeAction.isFreeAction_self_ratGm`,
  `PaperLib.SchemeAction.not_isFreeAction_trivial_ratGm`,
  `PaperLib.SchemeAction.not_isProperAction_trivial_ratGm`,
  `PaperLib.SchemeAction.isFinite_leftSMul_trivial_ratMu2_ratGm`,
  `PaperLib.SchemeAction.isProperAction_trivial_ratMu2_ratGm`,
  `PaperLib.SchemeAction.not_isFreeAction_trivial_ratMu2_ratGm`.

## References

* D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer, 1994.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, 2017.
* U. Görtz and T. Wedhorn, *Algebraic Geometry I: Schemes*, Vieweg+Teubner, 2010.
* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, 1998.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj AlgebraicGeometry
open CategoryTheory.Limits

namespace PaperLib

namespace CategoryTheory.CartesianMonoidalCategory

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]

/-- The diagonal morphism `lift (𝟙 X) (𝟙 X) : X ⟶ X ⊗ X` in a cartesian monoidal category. -/
def diag (X : C) : X ⟶ X ⊗ X := lift (𝟙 X) (𝟙 X)

/-- Explicit `lift` formula for `PaperLib.CategoryTheory.CartesianMonoidalCategory.diag`. -/
theorem diag_def (X : C) : diag X = lift (𝟙 X) (𝟙 X) := by rfl

/-- First projection of `diag X` is `𝟙 X`. -/
@[reassoc (attr := simp), grind =] theorem diag_fst (X : C) : diag X ≫ fst X X = 𝟙 X := lift_fst _ _

/-- Second projection of `diag X` is `𝟙 X`. -/
@[reassoc (attr := simp), grind =] theorem diag_snd (X : C) : diag X ≫ snd X X = 𝟙 X := lift_snd _ _

/-- Composing `f : T ⟶ X` with `diag X` equals `lift f f`. -/
@[reassoc (attr := simp)] theorem comp_diag {T X : C} (f : T ⟶ X) : f ≫ diag X = lift f f := by
  ext <;> simp

/-- `diag X : X ⟶ X ⊗ X` is a split monomorphism with retraction `fst X X`. -/
instance instIsSplitMonoDiag (X : C) : IsSplitMono (diag X) :=
  IsSplitMono.mk' { retraction := fst X X }

end CategoryTheory.CartesianMonoidalCategory

namespace CategoryTheory

open TauCeti PaperLib.CategoryTheory.CartesianMonoidalCategory

/-! ### Action graph, universal inertia, and freeness in cartesian categories -/

section CartesianCategory

universe u v
variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The unit-action section `(toUnit X ≫ η[G], 𝟙 X) : X ⟶ G ⊗ X`. -/
def unitActionSection (G X : C) [MonObj G] : X ⟶ G ⊗ X := lift (toUnit X ≫ η[G]) (𝟙 X)

/-- Explicit `lift` formula for `PaperLib.CategoryTheory.unitActionSection`. -/
theorem unitActionSection_def (G X : C) [MonObj G] :
    unitActionSection G X = lift (toUnit X ≫ η[G]) (𝟙 X) := by rfl

/-- First projection of `unitActionSection G X` is the constant unit morphism `toUnit X ≫ η[G]`. -/
@[reassoc (attr := simp), grind =] theorem unitActionSection_fst (G X : C) [MonObj G] :
    unitActionSection G X ≫ fst G X = toUnit X ≫ η[G] := lift_fst _ _

/-- Second projection of `unitActionSection G X` is `𝟙 X`. -/
@[reassoc (attr := simp), grind =] theorem unitActionSection_snd (G X : C) [MonObj G] :
    unitActionSection G X ≫ snd G X = 𝟙 X := lift_snd _ _

/-- Composing `unitActionSection G X` with `leftSMul G X` recovers `diag X`. -/
@[reassoc (attr := simp)]
theorem unitActionSection_leftSMul (G X : C) [MonObj G] [ModObj G X] :
    unitActionSection G X ≫ leftSMul G X = CartesianMonoidalCategory.diag X := by
  rw [unitActionSection_def, lift_leftSMul _ (𝟙 X) (toUnit X ≫ η[G]),
    CartesianMonoidalCategory.diag_def,
    ← Hom.one_def, _root_.one_smul]

/-- `unitActionSection G X` is a split monomorphism with retraction `snd G X`. -/
instance instIsSplitMonoUnitActionSection (G X : C) [MonObj G] :
    IsSplitMono (unitActionSection G X) := IsSplitMono.mk' { retraction := snd G X }

/-- `G`-equivariant morphisms `f : X ⟶ Y` intertwine `leftSMul G X` and `leftSMul G Y`. -/
@[reassoc]
theorem whiskerLeft_leftSMul (G : C) {X Y : C} [MonObj G] [ModObj G X] [ModObj G Y]
    (f : X ⟶ Y) [IsModHom G f] :
    (G ◁ f) ≫ leftSMul G Y = leftSMul G X ≫ (f ⊗ₘ f) := by ext <;> simp [IsModHom.smul_hom]

/-- For global points `x, y : 𝟙_ C ⟶ X` admitting `orbitFiber G x y`, the orbit fiber fits into a
cartesian square with `leftSMul G X` along `lift y x : 𝟙_ C ⟶ X ⊗ X`. -/
theorem isPullback_orbitFiber_leftSMul (G : C) {X : C} [MonObj G] [ModObj G X]
    (x y : 𝟙_ C ⟶ X) [HasPullback (orbitMap G x) y] :
    IsPullback (lift (orbitFiber.incl G x y) (toUnit (orbitFiber G x y) ≫ x))
      (toUnit (orbitFiber G x y)) (leftSMul G X) (lift y x) := by
  refine IsPullback.of_isLimit' ⟨by
    rw [lift_leftSMul, comp_lift, orbitFiber.incl_smul]⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ orbitFiber.lift G x y (s.fst ≫ fst G X) ?_)
    (fun s ↦ ?_) (fun s ↦ toUnit_unique _ _)
    (fun s m hm₁ _ ↦ orbitFiber.hom_ext G x y (by simpa using congrArg (· ≫ fst G X) hm₁))
  · have h1 := congrArg (· ≫ fst X X) s.condition
    have h2 := congrArg (· ≫ snd X X) s.condition
    simp only [Category.assoc, leftSMul_fst, leftSMul_snd, lift_fst, lift_snd] at h1 h2
    rw [comp_orbitMap, toUnit_unique (toUnit s.pt) s.snd, ← h2, Hom.smul_def, lift_comp_fst_snd, h1]
  · have h2 := congrArg (· ≫ snd X X) s.condition
    simp only [Category.assoc, leftSMul_snd, lift_snd] at h2
    ext <;> simp [h2, toUnit_unique (toUnit s.pt) s.snd]

/-- For any global point `x : 𝟙_ C ⟶ X`, `orbitMap G x : G ⟶ X` is the pullback of
`leftSMul G X` along `(𝟙 X, toUnit X ≫ x) : X ⟶ X ⊗ X`. -/
theorem isPullback_orbitMap_leftSMul (G : C) {X : C} [MonObj G] [ModObj G X] (x : 𝟙_ C ⟶ X) :
    IsPullback (lift (𝟙 G) (toUnit G ≫ x)) (orbitMap G x)
      (leftSMul G X) (lift (𝟙 X) (toUnit X ≫ x)) := by
  refine IsPullback.of_isLimit' ⟨by
    ext
    · simp only [Category.assoc, lift_leftSMul_assoc, lift_fst, Category.comp_id]
      exact (comp_orbitMap G (𝟙 G) x).symm.trans (Category.id_comp _)
    · simp⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst G X) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m hm₁ _ ↦ by simpa using congrArg (· ≫ fst G X) hm₁)
  · have h2 := congrArg (· ≫ snd X X) s.condition
    simp only [Category.assoc, leftSMul_snd, lift_snd, comp_toUnit_assoc] at h2
    ext; · simp
    · simpa using h2.symm
  · have h1 := congrArg (· ≫ fst X X) s.condition
    have h2 := congrArg (· ≫ snd X X) s.condition
    simp only [Category.assoc, leftSMul_fst, leftSMul_snd, lift_fst, lift_snd,
      Category.comp_id, comp_toUnit_assoc] at h1 h2
    rw [comp_orbitMap, ← h2, Hom.smul_def, lift_comp_fst_snd, h1]

/-- The universal inertia (isotropy) object `(G ⊗ X) ×_{X ⊗ X} X`, defined as the pullback of
`leftSMul G X` along `PaperLib.CategoryTheory.CartesianMonoidalCategory.diag X`. -/
@[expose]
noncomputable def universalInertia (G X : C) [MonObj G] [ModObj G X]
    [HasPullback (leftSMul G X) (CartesianMonoidalCategory.diag X)] : C :=
  pullback (leftSMul G X) (CartesianMonoidalCategory.diag X)

/-- Explicit `pullback` formula for `PaperLib.CategoryTheory.universalInertia`. -/
theorem universalInertia_def (G X : C) [MonObj G] [ModObj G X]
    [HasPullback (leftSMul G X) (CartesianMonoidalCategory.diag X)] :
    universalInertia G X = pullback (leftSMul G X) (CartesianMonoidalCategory.diag X) := rfl

namespace universalInertia

section Monoid

variable (G X : C) [MonObj G] [ModObj G X]
  [HasPullback (leftSMul G X) (CartesianMonoidalCategory.diag X)]

/-- Canonical inclusion `universalInertia G X ⟶ G ⊗ X` (`pullback.fst`). -/
noncomputable def incl : universalInertia G X ⟶ G ⊗ X :=
  pullback.fst (leftSMul G X) (CartesianMonoidalCategory.diag X)

/-- Base projection `universalInertia G X ⟶ X` (`pullback.snd`). -/
noncomputable def proj : universalInertia G X ⟶ X :=
  pullback.snd (leftSMul G X) (CartesianMonoidalCategory.diag X)

/-- Group/monoid coordinate `incl G X ≫ fst G X : universalInertia G X ⟶ G`. -/
noncomputable def grpCoord : universalInertia G X ⟶ G := incl G X ≫ fst G X

/-- Explicit `pullback.fst` formula for `universalInertia.incl`. -/
theorem incl_def :
    incl G X = pullback.fst (leftSMul G X) (CartesianMonoidalCategory.diag X) := by rfl

/-- Explicit `pullback.snd` formula for `universalInertia.proj`. -/
theorem proj_def :
    proj G X = pullback.snd (leftSMul G X) (CartesianMonoidalCategory.diag X) := by rfl

/-- Explicit projection formula for `universalInertia.grpCoord`. -/
theorem grpCoord_def : grpCoord G X = incl G X ≫ fst G X := by rfl

/-- Defining pullback square for `universalInertia G X`. -/
theorem isPullback :
    IsPullback (incl G X) (proj G X) (leftSMul G X) (CartesianMonoidalCategory.diag X) :=
  IsPullback.of_hasPullback (leftSMul G X) (CartesianMonoidalCategory.diag X)

/-- Commutation relation `incl G X ≫ leftSMul G X = proj G X ≫ diag X` of inertia. -/
@[reassoc]
theorem condition :
    incl G X ≫ leftSMul G X = proj G X ≫ CartesianMonoidalCategory.diag X := pullback.condition

/-- First projection of `universalInertia.incl G X` is `grpCoord G X`. -/
@[reassoc (attr := simp), grind =] theorem incl_fst : incl G X ≫ fst G X = grpCoord G X := by rfl

/-- Second projection of `universalInertia.incl G X` is `proj G X`. -/
@[reassoc (attr := simp), grind =] theorem incl_snd : incl G X ≫ snd G X = proj G X := by
  simpa using congrArg (· ≫ snd X X) (condition G X)

/-- `universalInertia.incl G X` decomposes as `lift (grpCoord G X) (proj G X)`. -/
theorem incl_eq_lift :
    incl G X = _root_.CategoryTheory.CartesianMonoidalCategory.lift (grpCoord G X) (proj G X) := by
  ext <;> simp

/-- Tautological stabilizing identity `grpCoord G X • proj G X = proj G X`. -/
@[simp]
theorem grpCoord_smul_proj : grpCoord G X • proj G X = proj G X := by
  have h := congrArg (· ≫ fst X X) (condition G X)
  simp only [Category.assoc, leftSMul_fst, diag_fst, Category.comp_id] at h
  rw [Hom.smul_def, ← incl_eq_lift, h]

/-- Morphisms into `universalInertia G X` are determined by postcomposition with `incl G X`. -/
@[ext]
theorem hom_ext {T : C} {u v : T ⟶ universalInertia G X} (h : u ≫ incl G X = v ≫ incl G X) :
    u = v := by
  refine pullback.hom_ext h ?_
  change u ≫ proj G X = v ≫ proj G X; rw [← incl_snd, ← Category.assoc, h, Category.assoc, incl_snd]

/-- The canonical morphism `incl G X : universalInertia G X ⟶ G ⊗ X` is a monomorphism. -/
instance instMonoIncl : Mono (incl G X) := ⟨fun _ _ ↦ hom_ext G X⟩

/-- Universal lift `T ⟶ universalInertia G X` of `g : T ⟶ G`, `z : T ⟶ X` with `g • z = z`. -/
noncomputable def lift {T : C} (g : T ⟶ G) (z : T ⟶ X) (h : g • z = z) : T ⟶ universalInertia G X :=
  pullback.lift (_root_.CategoryTheory.CartesianMonoidalCategory.lift g z) z
    (by rw [lift_leftSMul, comp_diag, h])

/-- Composing `universalInertia.lift G X g z h` with `incl G X` recovers the pair `lift g z`. -/
@[reassoc (attr := simp)]
theorem lift_incl {T : C} (g : T ⟶ G) (z : T ⟶ X) (h : g • z = z) :
    lift G X g z h ≫ incl G X = _root_.CategoryTheory.CartesianMonoidalCategory.lift g z :=
  pullback.lift_fst _ _ _

/-- Composing `universalInertia.lift G X g z h` with `proj G X` recovers `z`. -/
@[reassoc (attr := simp)]
theorem lift_proj {T : C} (g : T ⟶ G) (z : T ⟶ X) (h : g • z = z) :
    lift G X g z h ≫ proj G X = z := pullback.lift_snd _ _ _

/-- Composing `universalInertia.lift G X g z h` with `grpCoord G X` recovers `g`. -/
@[reassoc (attr := simp)]
theorem lift_grpCoord {T : C} (g : T ⟶ G) (z : T ⟶ X) (h : g • z = z) :
    lift G X g z h ≫ grpCoord G X = g := by rw [← incl_fst, lift_incl_assoc, lift_fst]

/-- `lift g z : T ⟶ G ⊗ X` factors through `universalInertia.incl G X` iff `g • z = z`. -/
theorem exists_lift_iff {T : C} (g : T ⟶ G) (z : T ⟶ X) :
    (∃ u : T ⟶ universalInertia G X,
      u ≫ incl G X = _root_.CategoryTheory.CartesianMonoidalCategory.lift g z) ↔ g • z = z := by
  refine ⟨?_, fun h ↦ ⟨lift G X g z h, lift_incl G X g z h⟩⟩
  rintro ⟨u, hu⟩
  have h1 := congrArg (· ≫ fst G X) hu; have h2 := congrArg (· ≫ snd G X) hu
  simp only [Category.assoc, incl_fst, incl_snd, lift_fst, lift_snd] at h1 h2
  rw [← h1, ← h2, ← ModObj.comp_smul, grpCoord_smul_proj]

/-- `lift g z : T ⟶ G ⊗ X` factors uniquely through `universalInertia.incl G X` iff `g • z = z`. -/
theorem existsUnique_lift_iff {T : C} (g : T ⟶ G) (z : T ⟶ X) :
    (∃! u : T ⟶ universalInertia G X,
      u ≫ incl G X = _root_.CategoryTheory.CartesianMonoidalCategory.lift g z) ↔ g • z = z := by
  rw [← exists_lift_iff G X g z]
  exact ⟨fun h ↦ h.exists, fun ⟨u, hu⟩ ↦ ⟨u, hu, fun v hv ↦ hom_ext G X (hv.trans hu.symm)⟩⟩

/-- Lift `X ⟶ universalInertia G X` of `unitActionSection G X` splitting `proj G X`. -/
noncomputable def unitSection : X ⟶ universalInertia G X :=
  lift G X (toUnit X ≫ η[G]) (𝟙 X) (by simp [← Hom.one_def])

/-- Explicit `universalInertia.lift` formula for `universalInertia.unitSection`. -/
theorem unitSection_def :
    unitSection G X = lift G X (toUnit X ≫ η[G]) (𝟙 X) (by simp [← Hom.one_def]) := by rfl

/-- Composing `universalInertia.unitSection G X` with `incl G X` recovers `unitActionSection G X`.
-/
@[reassoc (attr := simp)]
theorem unitSection_incl : unitSection G X ≫ incl G X = unitActionSection G X :=
  lift_incl G X _ _ _

/-- `universalInertia.unitSection G X` is a section of `proj G X`. -/
@[reassoc (attr := simp)]
theorem unitSection_proj : unitSection G X ≫ proj G X = 𝟙 X := lift_proj G X _ _ _

/-- Group coordinate of `universalInertia.unitSection G X` is the constant unit morphism
`toUnit X ≫ η[G]`. -/
@[reassoc (attr := simp)]
theorem unitSection_grpCoord : unitSection G X ≫ grpCoord G X = toUnit X ≫ η[G] :=
  lift_grpCoord G X _ _ _

end Monoid

/-- Pasting the fiber of `universalInertia.proj G X` over `x : 𝟙_ C ⟶ X` with the defining inertia
square exhibits `pullback (proj G X) x` as a pullback of `leftSMul G X` along `lift x x`. -/
theorem isPullback_fiber_leftSMul (G : C) {X : C} [GrpObj G] [ModObj G X]
    [HasPullback (leftSMul G X) (CartesianMonoidalCategory.diag X)]
    (x : 𝟙_ C ⟶ X) [HasPullback (proj G X) x] :
    IsPullback (pullback.fst (proj G X) x ≫ incl G X) (toUnit (pullback (proj G X) x))
      (leftSMul G X) (_root_.CategoryTheory.CartesianMonoidalCategory.lift x x) := by
  have heq : pullback.snd (proj G X) x = toUnit (pullback (proj G X) x) := toUnit_unique _ _
  have hp := (IsPullback.of_hasPullback (proj G X) x).paste_horiz (isPullback G X)
  rwa [heq, comp_diag] at hp

section StabilizerComparison

variable (G : C) {X : C} [GrpObj G] [ModObj G X]
  [HasPullback (leftSMul G X) (CartesianMonoidalCategory.diag X)]
  (x : 𝟙_ C ⟶ X) [HasPullback (proj G X) x] [HasPullback (orbitMap G x) x]

/-- Canonical isomorphism `pullback (proj G X) x ≅ stabilizer G x` over `x : 𝟙_ C ⟶ X`. -/
noncomputable def fiberIsoStabilizer : pullback (proj G X) x ≅ stabilizer G x :=
  (isPullback_fiber_leftSMul G x).isoIsPullback _ _ (isPullback_orbitFiber_leftSMul G x x)

/-- Forward morphism of `fiberIsoStabilizer G x` commutes with `stabilizer.incl G x` and the group
coordinate on the fiber. -/
@[reassoc (attr := simp)]
theorem fiberIsoStabilizer_hom_incl :
    (fiberIsoStabilizer G x).hom ≫ stabilizer.incl G x =
      pullback.fst (proj G X) x ≫ grpCoord G X := by
  have h := (isPullback_fiber_leftSMul G x).isoIsPullback_hom_fst _ _
    (isPullback_orbitFiber_leftSMul G x x)
  simpa [fiberIsoStabilizer] using congrArg (· ≫ fst G X) h

/-- Composing `(fiberIsoStabilizer G x).inv` with `pullback.fst (proj G X) x` lifts the stabilizer
inclusion over `x`. -/
@[reassoc (attr := simp)]
theorem fiberIsoStabilizer_inv_fst :
    (fiberIsoStabilizer G x).inv ≫ pullback.fst (proj G X) x =
      lift G X (stabilizer.incl G x) (toUnit (stabilizer G x) ≫ x)
        (orbitFiber.incl_smul G x x) := by apply hom_ext; simp [fiberIsoStabilizer]

/-- Group coordinate of `(fiberIsoStabilizer G x).inv` recovers `stabilizer.incl G x`. -/
@[reassoc]
theorem fiberIsoStabilizer_inv_grpCoord :
    (fiberIsoStabilizer G x).inv ≫ pullback.fst (proj G X) x ≫ grpCoord G X =
      stabilizer.incl G x := by rw [← Category.assoc, fiberIsoStabilizer_inv_fst, lift_grpCoord]

end StabilizerComparison

end universalInertia

/-- An internal action of `G` on `X` is free if `leftSMul G X` is a monomorphism. -/
class IsFreeAction (G X : C) [MonObj G] [ModObj G X] : Prop where
  /-- The action graph morphism is a monomorphism. -/
  mono_leftSMul : Mono (leftSMul G X)

/-- `IsFreeAction G X` holds iff `leftSMul G X` is a monomorphism. -/
@[grind =] theorem isFreeAction_iff (G X : C) [MonObj G] [ModObj G X] :
    IsFreeAction G X ↔ Mono (leftSMul G X) :=
  ⟨fun h ↦ h.mono_leftSMul, fun h ↦ ⟨h⟩⟩

/-- Under `[IsFreeAction G X]`, `leftSMul G X` is a monomorphism. -/
scoped instance instMonoLeftSMul (G X : C) [MonObj G] [ModObj G X] [IsFreeAction G X] :
    Mono (leftSMul G X) := IsFreeAction.mono_leftSMul

section GroupFreeness

variable (G X : C) [GrpObj G] [ModObj G X]

/-- Internal freeness of a group-object action is equivalent to `T`-point left cancellation. -/
theorem isFreeAction_iff_smul_cancel :
    IsFreeAction G X ↔
      ∀ ⦃T : C⦄ (g₁ g₂ : T ⟶ G) (z : T ⟶ X), g₁ • z = g₂ • z → g₁ = g₂ := by
  rw [isFreeAction_iff]
  refine ⟨fun _ T g₁ g₂ z hsmul ↦ ?_, fun h ↦ ⟨fun {T} f₁ f₂ hf ↦ ?_⟩⟩
  · have heq : lift g₁ z ≫ leftSMul G X = lift g₂ z ≫ leftSMul G X := by
      rw [lift_leftSMul _ z g₁, lift_leftSMul _ z g₂, hsmul]
    simpa using congrArg (· ≫ fst G X) ((cancel_mono (leftSMul G X)).mp heq)
  · have h2 : f₁ ≫ snd G X = f₂ ≫ snd G X := by simpa using congrArg (· ≫ snd X X) hf
    have h1 : (f₁ ≫ fst G X) • (f₁ ≫ snd G X) = (f₂ ≫ fst G X) • (f₁ ≫ snd G X) := by
      have hf1 := congrArg (· ≫ fst X X) hf
      simp only [Category.assoc, leftSMul_fst] at hf1
      calc (f₁ ≫ fst G X) • (f₁ ≫ snd G X)
        _ = f₁ ≫ γ[G, X] := by rw [Hom.smul_def, lift_comp_fst_snd]
        _ = f₂ ≫ γ[G, X] := hf1
        _ = (f₂ ≫ fst G X) • (f₁ ≫ snd G X) := by rw [Hom.smul_def, h2, lift_comp_fst_snd]
    ext; · exact h _ _ _ h1
    · exact h2

/-- For a group object `G`, `T`-point cancellation is equivalent to `g • z = z → g = 1`. -/
theorem smul_cancel_iff_eq_one_of_smul_eq :
    (∀ ⦃T : C⦄ (g₁ g₂ : T ⟶ G) (z : T ⟶ X), g₁ • z = g₂ • z → g₁ = g₂) ↔
      (∀ ⦃T : C⦄ (g : T ⟶ G) (z : T ⟶ X), g • z = z → g = 1) := by
  refine ⟨fun h T g z hgz ↦ h g 1 z (by simpa using hgz), fun h T g₁ g₂ z h12 ↦ ?_⟩
  have hinv : (g₂⁻¹ * g₁) • z = z := by rw [SemigroupAction.mul_smul, h12, inv_smul_smul]
  exact (inv_mul_eq_one.mp (h (g₂⁻¹ * g₁) z hinv)).symm

/-- Internal freeness of a group-object action is equivalent to `g • z = z → g = 1`. -/
theorem isFreeAction_iff_eq_one_of_smul_eq :
    IsFreeAction G X ↔ ∀ ⦃T : C⦄ (g : T ⟶ G) (z : T ⟶ X), g • z = z → g = 1 :=
  (isFreeAction_iff_smul_cancel G X).trans (smul_cancel_iff_eq_one_of_smul_eq G X)

/-- `TFAE` of freeness, `T`-point cancellation, and trivial `T`-point isotropy for `GrpObj G`. -/
theorem isFreeAction_tfae :
    [IsFreeAction G X,
     ∀ ⦃T : C⦄ (g₁ g₂ : T ⟶ G) (z : T ⟶ X), g₁ • z = g₂ • z → g₁ = g₂,
     ∀ ⦃T : C⦄ (g : T ⟶ G) (z : T ⟶ X), g • z = z → g = 1].TFAE := by
  tfae_have 1 ↔ 2 := isFreeAction_iff_smul_cancel G X
  tfae_have 2 ↔ 3 := smul_cancel_iff_eq_one_of_smul_eq G X
  tfae_finish

section WithInertia

variable [HasPullback (leftSMul G X) (CartesianMonoidalCategory.diag X)]

/-- `universalInertia.proj G X` is an isomorphism iff `universalInertia.unitSection G X` is. -/
theorem isIso_universalInertia_proj_iff_isIso_unitSection :
    IsIso (universalInertia.proj G X) ↔ IsIso (universalInertia.unitSection G X) := by
  refine ⟨fun _ ↦ ⟨universalInertia.proj G X, universalInertia.unitSection_proj G X, ?_⟩,
    fun _ ↦ ⟨universalInertia.unitSection G X, ?_, universalInertia.unitSection_proj G X⟩⟩
  · rw [← cancel_mono (universalInertia.proj G X), Category.assoc,
      universalInertia.unitSection_proj, Category.comp_id, Category.id_comp]
  · rw [← cancel_epi (universalInertia.unitSection G X),
      universalInertia.unitSection_proj_assoc, Category.comp_id]

/-- When `universalInertia G X` exists, freeness is equivalent to `IsIso (proj G X)`. -/
theorem isFreeAction_iff_isIso_universalInertia_proj :
    IsFreeAction G X ↔ IsIso (universalInertia.proj G X) := by
  rw [isFreeAction_iff_eq_one_of_smul_eq]
  refine ⟨fun h ↦ ?_, fun h T g z hgz ↦ ?_⟩
  · refine ⟨universalInertia.unitSection G X, ?_, universalInertia.unitSection_proj G X⟩
    apply universalInertia.hom_ext
    have hq : universalInertia.grpCoord G X = 1 := h _ _ (universalInertia.grpCoord_smul_proj G X)
    ext <;> simp [hq, Hom.one_def]
  · let l := universalInertia.lift G X g z hgz
    have hl : l = z ≫ universalInertia.unitSection G X := by
      have : IsIso (universalInertia.unitSection G X) :=
        (isIso_universalInertia_proj_iff_isIso_unitSection G X).mp h
      have hsec : universalInertia.proj G X ≫ universalInertia.unitSection G X = 𝟙 _ := by
        rw [← cancel_epi (universalInertia.unitSection G X),
          universalInertia.unitSection_proj_assoc, Category.comp_id]
      calc l = l ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = l ≫ universalInertia.proj G X ≫ universalInertia.unitSection G X := by rw [hsec]
        _ = z ≫ universalInertia.unitSection G X := by
          rw [← Category.assoc, universalInertia.lift_proj]
    simpa [l, Hom.one_def] using congrArg (· ≫ universalInertia.grpCoord G X) hl

/-- When `universalInertia G X` exists, freeness is equivalent to `IsIso (unitSection G X)`. -/
theorem isFreeAction_iff_isIso_universalInertia_unitSection :
    IsFreeAction G X ↔ IsIso (universalInertia.unitSection G X) :=
  (isFreeAction_iff_isIso_universalInertia_proj G X).trans
    (isIso_universalInertia_proj_iff_isIso_unitSection G X)

/-- 5-way `TFAE` characterization of freeness for `GrpObj G` when `universalInertia G X` exists. -/
theorem isFreeAction_with_inertia_tfae :
    [IsFreeAction G X,
     ∀ ⦃T : C⦄ (g₁ g₂ : T ⟶ G) (z : T ⟶ X), g₁ • z = g₂ • z → g₁ = g₂,
     ∀ ⦃T : C⦄ (g : T ⟶ G) (z : T ⟶ X), g • z = z → g = 1,
     IsIso (universalInertia.proj G X),
     IsIso (universalInertia.unitSection G X)].TFAE := by
  tfae_have 1 ↔ 2 := isFreeAction_iff_smul_cancel G X
  tfae_have 2 ↔ 3 := smul_cancel_iff_eq_one_of_smul_eq G X
  tfae_have 1 ↔ 4 := isFreeAction_iff_isIso_universalInertia_proj G X
  tfae_have 4 ↔ 5 := isIso_universalInertia_proj_iff_isIso_unitSection G X
  tfae_finish

end WithInertia

/-- Under a free group-object action, every `orbitMap G x : G ⟶ X` is a monomorphism. -/
scoped instance mono_orbitMap_of_isFreeAction [IsFreeAction G X] (x : 𝟙_ C ⟶ X) :
    Mono (orbitMap G x) :=
  ⟨fun {T} g₁ g₂ h ↦ by
    rw [comp_orbitMap, comp_orbitMap] at h
    exact (isFreeAction_iff_smul_cancel G X).mp ‹_› g₁ g₂ (toUnit T ≫ x) h⟩

/-- Under `[IsFreeAction G X]`, `toUnit (stabilizer G x)` is an isomorphism when it exists. -/
scoped instance isIso_toUnit_stabilizer_of_isFreeAction [IsFreeAction G X] (x : 𝟙_ C ⟶ X)
    [HasPullback (orbitMap G x) x] : IsIso (toUnit (stabilizer G x)) := by
  have h1 : stabilizer.incl G x = 1 :=
    (isFreeAction_iff_eq_one_of_smul_eq G X).mp ‹_› _ _ (orbitFiber.incl_smul G x x)
  refine ⟨stabilizer.lift G x 1 (one_mem _), ?_, toUnit_unique _ _⟩
  apply orbitFiber.hom_ext; simp [h1, Hom.one_def]

end GroupFreeness

/-- Contravariant permanence: any `G`-equivariant `f : X ⟶ Y` pulls `IsFreeAction G Y` back. -/
theorem IsFreeAction.of_isModHom {G X Y : C} [GrpObj G] [ModObj G X] [ModObj G Y]
    (f : X ⟶ Y) [IsModHom G f] [IsFreeAction G Y] : IsFreeAction G X := by
  rw [isFreeAction_iff_eq_one_of_smul_eq]
  intro T g z hgz
  have hgy : g • (z ≫ f) = z ≫ f := by rw [← IsModHom.map_smul, hgz]
  exact (isFreeAction_iff_eq_one_of_smul_eq G Y).mp ‹_› g (z ≫ f) hgy

attribute [local instance] ModObj.regular in
/-- For a group object `G` acting on itself by left multiplication (`ModObj.regular G`),
`leftSMul G G : G ⊗ G ⟶ G ⊗ G` is an isomorphism with inverse `(a, b) ↦ (a * b⁻¹, b)`. -/
noncomputable def selfLeftSMulIso (G : C) [GrpObj G] : G ⊗ G ≅ G ⊗ G where
  hom := leftSMul G G
  inv := lift (fst G G * (snd G G)⁻¹) (snd G G)
  hom_inv_id := by ext <;> simp [leftSMul, MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_eq_mul]
  inv_hom_id := by ext <;> simp [leftSMul, MonObj.comp_mul, MonObj.mul_eq_mul]

attribute [local instance] ModObj.regular in
/-- Forward morphism of `selfLeftSMulIso G` is `leftSMul G G`. -/
@[simp]
theorem selfLeftSMulIso_hom (G : C) [GrpObj G] :
    (selfLeftSMulIso G).hom = leftSMul G G := by rfl

/-- Inverse morphism of `selfLeftSMulIso G` is `lift (fst G G * (snd G G)⁻¹) (snd G G)`. -/
@[simp]
theorem selfLeftSMulIso_inv (G : C) [GrpObj G] :
    (selfLeftSMulIso G).inv = lift (fst G G * (snd G G)⁻¹) (snd G G) := by rfl

attribute [local instance] ModObj.regular in
/-- `leftSMul G G` under left multiplication of a group object on itself is an isomorphism. -/
scoped instance instIsIsoSelfLeftSMul (G : C) [GrpObj G] : IsIso (leftSMul G G) :=
  (selfLeftSMulIso G).isIso_hom

attribute [local instance] ModObj.regular in
/-- Every group object `G` acts freely on itself by left multiplication. -/
instance instIsFreeActionSelf (G : C) [GrpObj G] : IsFreeAction G G := ⟨inferInstance⟩

attribute [local instance] ModObj.trivialAction in
/-- For `ModObj.trivialAction G X` with `x : 𝟙_ C ⟶ X`, `IsFreeAction G X ↔ Mono (toUnit G)`. -/
theorem isFreeAction_trivialAction_iff (G : C) {X : C} [GrpObj G] (x : 𝟙_ C ⟶ X) :
    IsFreeAction G X ↔ Mono (toUnit G) := by
  rw [isFreeAction_iff_smul_cancel]
  refine ⟨fun h ↦ ⟨fun {T} g₁ g₂ _ ↦ h g₁ g₂ (toUnit T ≫ x) ?_⟩,
    fun _ T g₁ g₂ _ _ ↦ (cancel_mono (toUnit G)).mp (toUnit_unique _ _)⟩
  change lift g₁ (toUnit T ≫ x) ≫ snd G X = lift g₂ (toUnit T ≫ x) ≫ snd G X; simp

end CartesianCategory

end CategoryTheory

/-! ### Separated and proper internal scheme actions in `Over S` -/

namespace SchemeAction

open TauCeti TauCeti.SchemeAction PaperLib.CategoryTheory

universe u

section OverBase

variable {S : Scheme.{u}}

/-- The internal action of an `S`-monoid scheme `G` on an `S`-scheme `X` is separated if the
underlying morphism `(leftSMul G X).left : (G ⊗ X).left ⟶ (X ⊗ X).left` is separated. -/
class IsSeparatedAction (G X : Over S) [MonObj G] [ModObj G X] : Prop where
  /-- Separatedness of the underlying scheme morphism of `leftSMul G X`. -/
  isSeparated_leftSMul : IsSeparated (leftSMul G X).left

/-- `IsSeparatedAction G X` holds iff `(leftSMul G X).left` is separated. -/
@[grind =] theorem isSeparatedAction_iff (G X : Over S) [MonObj G] [ModObj G X] :
    IsSeparatedAction G X ↔ IsSeparated (leftSMul G X).left :=
  ⟨fun h ↦ h.isSeparated_leftSMul, fun h ↦ ⟨h⟩⟩

/-- Under `[IsSeparatedAction G X]`, `(leftSMul G X).left` is separated. -/
scoped instance instIsSeparatedLeftSMul (G X : Over S) [MonObj G] [ModObj G X]
    [IsSeparatedAction G X] : IsSeparated (leftSMul G X).left :=
  IsSeparatedAction.isSeparated_leftSMul

/-- The internal action of an `S`-monoid scheme `G` on an `S`-scheme `X` is proper if the
underlying morphism `(leftSMul G X).left : (G ⊗ X).left ⟶ (X ⊗ X).left` is proper. -/
class IsProperAction (G X : Over S) [MonObj G] [ModObj G X] : Prop where
  /-- Properness of the underlying scheme morphism of `leftSMul G X`. -/
  isProper_leftSMul : IsProper (leftSMul G X).left

/-- `IsProperAction G X` holds iff `(leftSMul G X).left` is proper. -/
@[grind =] theorem isProperAction_iff (G X : Over S) [MonObj G] [ModObj G X] :
    IsProperAction G X ↔ IsProper (leftSMul G X).left :=
  ⟨fun h ↦ h.isProper_leftSMul, fun h ↦ ⟨h⟩⟩

/-- Under `[IsProperAction G X]`, `(leftSMul G X).left` is proper. -/
scoped instance instIsProperLeftSMul (G X : Over S) [MonObj G] [ModObj G X]
    [IsProperAction G X] : IsProper (leftSMul G X).left := IsProperAction.isProper_leftSMul

/-- Every proper internal scheme action is separated. -/
instance instIsSeparatedActionOfIsProperAction (G X : Over S) [MonObj G] [ModObj G X]
    [IsProperAction G X] : IsSeparatedAction G X := ⟨inferInstance⟩

section GraphProperties

variable (G X : Over S) [MonObj G] [ModObj G X]

private lemma leftSMul_left_comp_snd :
    (leftSMul G X).left ≫ pullback.snd X.hom X.hom = pullback.snd G.hom X.hom := by
  rw [← Over.snd_left, ← Over.snd_left, ← Over.comp_left, leftSMul_snd]

/-- If `G ⟶ S` is separated, then `IsSeparatedAction G X` holds with no hypothesis on `X ⟶ S`. -/
theorem isSeparatedAction_of_isSeparated [IsSeparated G.hom] : IsSeparatedAction G X := by
  rw [isSeparatedAction_iff]
  have : IsSeparated ((leftSMul G X).left ≫ pullback.snd X.hom X.hom) := by
    rw [leftSMul_left_comp_snd]; infer_instance
  exact IsSeparated.of_comp (leftSMul G X).left (pullback.snd X.hom X.hom)

/-- If `G ⟶ S` is affine and `X ⟶ S` is separated, then `(leftSMul G X).left` is affine. -/
theorem isAffineHom_leftSMul_of_isAffineHom [IsAffineHom G.hom] [IsSeparated X.hom] :
    IsAffineHom (leftSMul G X).left := by
  have : IsAffineHom (pullback.snd G.hom X.hom) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.hom X.hom)
      (inferInstance : IsAffineHom G.hom)
  have : IsAffineHom ((leftSMul G X).left ≫ pullback.snd X.hom X.hom) := by
    rwa [leftSMul_left_comp_snd]
  exact IsAffineHom.of_comp (leftSMul G X).left (pullback.snd X.hom X.hom)

/-- If `G ⟶ S` is proper and `X ⟶ S` is separated, then the action of `G` on `X` is proper. -/
theorem isProperAction_of_isProper [IsProper G.hom] [IsSeparated X.hom] : IsProperAction G X := by
  rw [isProperAction_iff]
  have : IsProper ((leftSMul G X).left ≫ pullback.snd X.hom X.hom) := by
    rw [leftSMul_left_comp_snd]; infer_instance
  exact IsProper.of_comp (leftSMul G X).left (pullback.snd X.hom X.hom)

/-- If `G ⟶ S` is finite and `X ⟶ S` is separated, then `(leftSMul G X).left` is finite. -/
theorem isFinite_leftSMul_of_isFinite [IsFinite G.hom] [IsSeparated X.hom] :
    IsFinite (leftSMul G X).left := by
  have : IsFinite ((leftSMul G X).left ≫ pullback.snd X.hom X.hom) := by
    rw [leftSMul_left_comp_snd]; infer_instance
  exact IsFinite.of_comp (leftSMul G X).left (pullback.snd X.hom X.hom)

/-- `(leftSMul G X).left` is a closed immersion iff the action is proper and a preimmersion. -/
theorem isClosedImmersion_leftSMul_iff :
    IsClosedImmersion (leftSMul G X).left ↔
      IsProperAction G X ∧ IsPreimmersion (leftSMul G X).left := by
  rw [IsClosedImmersion.iff_isPreimmersion, isProperAction_iff]
  refine ⟨fun ⟨hp, hr⟩ ↦ ?_, fun ⟨hprop, hp⟩ ↦ ?_⟩
  · have : IsClosedImmersion (leftSMul G X).left :=
      IsClosedImmersion.iff_isPreimmersion.mpr ⟨hp, hr⟩
    exact ⟨inferInstance, hp⟩
  · have := hprop; exact ⟨hp, (leftSMul G X).left.isClosedMap.isClosed_range⟩

/-- Every internal scheme action whose action graph is a closed immersion is proper. -/
theorem isProperAction_of_isClosedImmersion [IsClosedImmersion (leftSMul G X).left] :
    IsProperAction G X := ⟨inferInstance⟩

/-- Every internal scheme action whose action graph is a closed immersion is internally free. -/
theorem isFreeAction_of_isClosedImmersion [IsClosedImmersion (leftSMul G X).left] :
    IsFreeAction G X := ⟨Over.mono_of_mono_left (leftSMul G X)⟩

end GraphProperties

/-- Under `[IsSeparatedAction G X]`, `(universalInertia.proj G X).left` is separated. -/
instance instIsSeparatedUniversalInertiaProj (G X : Over S) [MonObj G] [ModObj G X]
    [IsSeparatedAction G X] : IsSeparated (universalInertia.proj G X).left :=
  MorphismProperty.of_isPullback ((universalInertia.isPullback G X).map (Over.forget S))
    (inferInstance : IsSeparated (leftSMul G X).left)

/-- Under `[IsProperAction G X]`, `(universalInertia.proj G X).left` is proper. -/
instance instIsProperUniversalInertiaProj (G X : Over S) [MonObj G] [ModObj G X]
    [IsProperAction G X] : IsProper (universalInertia.proj G X).left :=
  MorphismProperty.of_isPullback ((universalInertia.isPullback G X).map (Over.forget S))
    (inferInstance : IsProper (leftSMul G X).left)

/-- Under `[IsSeparatedAction G X]`, `(orbitFiber G x y).hom` is separated for any sections
`x, y : 𝟙_ (Over S) ⟶ X` (with no closed-immersion assumption). -/
scoped instance instIsSeparatedOrbitFiberHom (G : Over S) {X : Over S} [MonObj G] [ModObj G X]
    [IsSeparatedAction G X] (x y : 𝟙_ (Over S) ⟶ X) : IsSeparated (orbitFiber G x y).hom := by
  have hp := (isPullback_orbitFiber_leftSMul G x y).map (Over.forget S)
  simpa only [Over.forget_map, Over.toUnit_left] using
    MorphismProperty.of_isPullback hp (inferInstance : IsSeparated (leftSMul G X).left)

/-- Under `[IsProperAction G X]`, `(orbitFiber G x y).hom` is proper for any sections
`x, y : 𝟙_ (Over S) ⟶ X` (with no closed-immersion assumption). -/
scoped instance instIsProperOrbitFiberHom (G : Over S) {X : Over S} [MonObj G] [ModObj G X]
    [IsProperAction G X] (x y : 𝟙_ (Over S) ⟶ X) : IsProper (orbitFiber G x y).hom := by
  have hp := (isPullback_orbitFiber_leftSMul G x y).map (Over.forget S)
  simpa only [Over.forget_map, Over.toUnit_left] using
    MorphismProperty.of_isPullback hp (inferInstance : IsProper (leftSMul G X).left)

/-- Under `[IsSeparatedAction G X]` and `[GrpObj G]`, every `(stabilizer G x).hom` is separated. -/
theorem isSeparated_stabilizer_hom (G : Over S) {X : Over S} [GrpObj G] [ModObj G X]
    [IsSeparatedAction G X] (x : 𝟙_ (Over S) ⟶ X) : IsSeparated (stabilizer G x).hom :=
  instIsSeparatedOrbitFiberHom G x x

/-- Under `[IsProperAction G X]` and `[GrpObj G]`, every `(stabilizer G x).hom` is proper. -/
theorem isProper_stabilizer_hom (G : Over S) {X : Over S} [GrpObj G] [ModObj G X]
    [IsProperAction G X] (x : 𝟙_ (Over S) ⟶ X) : IsProper (stabilizer G x).hom :=
  instIsProperOrbitFiberHom G x x

/-- For `[IsClosedImmersion x.left]`, `(lift (𝟙 X) (toUnit X ≫ x)).left` is a closed immersion. -/
theorem isClosedImmersion_lift_id_section_left {X : Over S} (x : 𝟙_ (Over S) ⟶ X)
    [IsClosedImmersion x.left] : IsClosedImmersion (lift (𝟙 X) (toUnit X ≫ x)).left := by
  have hpb : IsPullback X.hom (lift (𝟙 X) (toUnit X ≫ x)).left
      x.left (pullback.snd X.hom X.hom) := by
    refine IsPullback.of_isLimit' ⟨by simp⟩ ?_
    refine PullbackCone.IsLimit.mk _ (fun s ↦ s.snd ≫ pullback.fst X.hom X.hom)
      (fun s ↦ ?_) (fun s ↦ ?_)
      (fun s m _ hm₂ ↦ by simpa using congrArg (· ≫ pullback.fst X.hom X.hom) hm₂)
    · rw [Category.assoc, pullback.condition, ← Category.assoc, ← s.condition,
        Category.assoc, Over.w x, Over.tensorUnit_hom, Category.comp_id]
    · apply pullback.hom_ext; · simp
      · have hs : s.snd ≫ pullback.fst X.hom X.hom ≫ X.hom = s.fst := by
          rw [pullback.condition, ← Category.assoc, ← s.condition, Category.assoc,
            Over.w x, Over.tensorUnit_hom, Category.comp_id]
        simp [reassoc_of% hs, s.condition]
  exact MorphismProperty.of_isPullback hpb (inferInstance : IsClosedImmersion x.left)

section OrbitClosedness

variable (G : Over S) {X : Over S} [MonObj G] [ModObj G X] [IsProperAction G X]
  (x : 𝟙_ (Over S) ⟶ X) [IsClosedImmersion x.left]

/-- For `[IsProperAction G X]` and `[IsClosedImmersion x.left]`, `(orbitMap G x).left` is proper. -/
theorem isProper_orbitMap_of_isProperAction : IsProper (orbitMap G x).left := by
  have _ := isClosedImmersion_lift_id_section_left x
  exact MorphismProperty.of_isPullback
    ((isPullback_orbitMap_leftSMul G x).map (Over.forget S))
    (inferInstance : IsProper (leftSMul G X).left)

/-- Under `[IsProperAction G X]`, `orbit G x` is closed for any closed-immersion section `x`. -/
theorem isClosed_orbit_of_isProperAction : IsClosed (orbit G x) := by
  have := isProper_orbitMap_of_isProperAction G x
  rw [orbit_def]; exact (orbitMap G x).left.isClosedMap.isClosed_range

/-- Under a proper action, `orbitBoundary G x = ∅` for any closed-immersion section `x`. -/
theorem orbitBoundary_eq_empty_of_isProperAction : orbitBoundary G x = ∅ :=
  (isClosed_orbit_iff_orbitBoundary_eq_empty G x).mp (isClosed_orbit_of_isProperAction G x)

/-- Under a proper action, `orbitClosure G x = orbit G x` for any closed-immersion section `x`. -/
theorem orbitClosure_eq_orbit_of_isProperAction : orbitClosure G x = orbit G x := by
  rw [orbitClosure_def, (isClosed_orbit_of_isProperAction G x).closure_eq]

/-- Under `[IsProperAction G X]` and `[IsClosedImmersion x.left]`, `toOrbitClosure G x` surjects. -/
theorem surjective_toOrbitClosure_of_isProperAction : Surjective (toOrbitClosure G x) := by
  have := isProper_orbitMap_of_isProperAction G x
  exact (surjective_toOrbitClosure_iff G x).mpr (isClosed_orbit_of_isProperAction G x)

/-- For `[IsProperAction G X]` and `[IsClosedImmersion x.left]`, `toOrbitClosure G x` is proper. -/
theorem isProper_toOrbitClosure_of_isProperAction : IsProper (toOrbitClosure G x) := by
  have := isProper_orbitMap_of_isProperAction G x
  have : IsProper (toOrbitClosure G x ≫ orbitClosureι G x) := by
    rw [toOrbitClosure_ι]; infer_instance
  exact IsProper.of_comp (toOrbitClosure G x) (orbitClosureι G x)

end OrbitClosedness

end OverBase

/-! ### Explicit separation witnesses over `Spec ℚ` -/

/-- The multiplicative group scheme `Spec ℚ[ℤ]` in `Over (Spec (.of ℚ))`. -/
noncomputable abbrev ratGm : Over (Spec (.of ℚ)) :=
  (Spec (.of (MonoidAlgebra ℚ (Multiplicative ℤ)))).asOver (Spec (.of ℚ))

/-- The finite group scheme `Spec ℚ[ℤ/2ℤ]` of order `2` in `Over (Spec (.of ℚ))`. -/
noncomputable abbrev ratMu2 : Over (Spec (.of ℚ)) :=
  (Spec (.of (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))).asOver (Spec (.of ℚ))

private noncomputable def evalGmPos : MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ] ℚ :=
  MonoidAlgebra.liftNCAlgHom (AlgHom.id ℚ ℚ) 1 (fun _ _ ↦ mul_comm _ _)

private noncomputable def evalGmNeg : MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ] ℚ :=
  MonoidAlgebra.liftNCAlgHom (AlgHom.id ℚ ℚ)
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (-1 : ℚˣ))) (fun _ _ ↦ mul_comm _ _)

private def signCharZMod2 : Multiplicative (ZMod 2) →* ℚˣ where
  toFun g := (-1 : ℚˣ) ^ g.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add]
    have hmod := Nat.div_add_mod (x.toAdd.val + y.toAdd.val) 2
    have hsq : (-1 : ℚˣ) ^ 2 = 1 := by ext; norm_num
    calc (-1 : ℚˣ) ^ ((x.toAdd.val + y.toAdd.val) % 2)
      _ = ((-1 : ℚˣ) ^ 2) ^ ((x.toAdd.val + y.toAdd.val) / 2) *
          (-1 : ℚˣ) ^ ((x.toAdd.val + y.toAdd.val) % 2) := by rw [hsq, one_pow, _root_.one_mul]
      _ = (-1 : ℚˣ) ^ x.toAdd.val * (-1 : ℚˣ) ^ y.toAdd.val := by
        rw [← pow_mul, ← pow_add, hmod, pow_add]

private noncomputable def evalMu2Pos :
    MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₐ[ℚ] ℚ :=
  MonoidAlgebra.liftNCAlgHom (AlgHom.id ℚ ℚ) 1 (fun _ _ ↦ mul_comm _ _)

private noncomputable def evalMu2Neg :
    MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₐ[ℚ] ℚ :=
  MonoidAlgebra.liftNCAlgHom (AlgHom.id ℚ ℚ) ((Units.coeHom ℚ).comp signCharZMod2)
    (fun _ _ ↦ mul_comm _ _)

private noncomputable def sectionOfAlgHom {A : Type} [CommRing A] [Algebra ℚ A] (φ : A →ₐ[ℚ] ℚ) :
    𝟙_ (Over (Spec (.of ℚ))) ⟶ (Spec (.of A)).asOver (Spec (.of ℚ)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _; rw [← Spec.map_comp, ← Spec.map_id]; congr 1; ext; simp)

/-- The underlying scheme of `ratGm = Spec ℚ[ℤ]` is nontrivial. -/
instance instNontrivialRatGmLeft : Nontrivial ratGm.left := by
  obtain ⟨pt0⟩ : Nonempty (Spec (.of ℚ)) := inferInstance
  let x1 : ratGm.left := Spec.map (CommRingCat.ofHom evalGmPos.toRingHom) pt0
  let x2 : ratGm.left := Spec.map (CommRingCat.ofHom evalGmNeg.toRingHom) pt0
  refine ⟨⟨x1, x2, fun h ↦ ?_⟩⟩
  let u : MonoidAlgebra ℚ (Multiplicative ℤ) :=
    MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℚ) - 1
  have hp1 : u ∈ x1.asIdeal := by
    change evalGmPos u ∈ pt0.asIdeal
    have hev : evalGmPos u = 0 := by simp [u, evalGmPos, MonoidAlgebra.liftNCAlgHom]
    rw [hev]; exact pt0.asIdeal.zero_mem
  have hp2 : u ∉ x2.asIdeal := by
    change evalGmNeg u ∉ pt0.asIdeal
    have hev : evalGmNeg u = -2 := by simp [u, evalGmNeg, MonoidAlgebra.liftNCAlgHom]; norm_num
    rw [hev]
    exact fun hm ↦ pt0.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hm (IsUnit.mk0 (-2 : ℚ) (by norm_num)))
  exact hp2 (congrArg PrimeSpectrum.asIdeal h ▸ hp1)

private lemma isAffineHom_ratGm_hom : IsAffineHom ratGm.hom := by
  have : IsAffine ratGm.left :=
    inferInstanceAs (IsAffine (Spec (.of (MonoidAlgebra ℚ (Multiplicative ℤ)))))
  exact isAffineHom_of_isAffine ratGm.hom

private lemma isSeparated_ratGm_hom : IsSeparated ratGm.hom := by
  have := isAffineHom_ratGm_hom; infer_instance

private lemma isFinite_ratMu2_hom : IsFinite ratMu2.hom := by
  change IsFinite
    (Spec.map (CommRingCat.ofHom (algebraMap ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))))
  rw [IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.mpr inferInstance

private lemma not_mono_toUnit {A : Type} [CommRing A] [Algebra ℚ A]
    (φ ψ : A →ₐ[ℚ] ℚ) (a : A) (hne : φ a ≠ ψ a) :
    ¬ Mono (toUnit ((Spec (.of A)).asOver (Spec (.of ℚ)))) := by
  intro _
  have heq : sectionOfAlgHom φ = sectionOfAlgHom ψ :=
    (cancel_mono (toUnit ((Spec (.of A)).asOver (Spec (.of ℚ))))).mp (toUnit_unique _ _)
  exact hne (congrArg (fun f : CommRingCat.of A ⟶ .of ℚ ↦ f.hom a)
    (Spec.map_injective (congrArg Over.Hom.left heq)))

private lemma not_mono_toUnit_ratGm : ¬ Mono (toUnit ratGm) :=
  not_mono_toUnit evalGmPos evalGmNeg (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) (by
    simp [evalGmPos, evalGmNeg, MonoidAlgebra.liftNCAlgHom]; norm_num)

private lemma not_mono_toUnit_ratMu2 : ¬ Mono (toUnit ratMu2) :=
  not_mono_toUnit evalMu2Pos evalMu2Neg
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1) (by
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      simp [evalMu2Pos, evalMu2Neg, MonoidAlgebra.liftNCAlgHom, signCharZMod2, hv1]; norm_num)

private lemma not_isProper_ratGm_hom : ¬ IsProper ratGm.hom := by
  intro hprop
  have hfin : IsFinite ratGm.hom :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hprop, isAffineHom_ratGm_hom⟩
  have hmfin : Module.Finite ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) := by
    change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℚ _))) at hfin
    rw [IsFinite.SpecMap_iff] at hfin; exact RingHom.finite_algebraMap.mp hfin
  have : Finite (Multiplicative ℤ) :=
    Module.Finite.finite_basis (MonoidAlgebra.basis (Multiplicative ℤ) ℚ)
  exact not_finite (Multiplicative ℤ)

section SelfWitnesses

attribute [local instance] ModObj.regular

/-- Under left multiplication on itself, `ratGm = Spec ℚ[ℤ]` acts freely. -/
theorem isFreeAction_self_ratGm : IsFreeAction ratGm ratGm := instIsFreeActionSelf ratGm

/-- Under left multiplication on itself, `(leftSMul ratGm ratGm).left` is an isomorphism. -/
theorem isIso_leftSMul_self_ratGm : IsIso (leftSMul ratGm ratGm).left := by
  have : IsIso (leftSMul ratGm ratGm) := instIsIsoSelfLeftSMul ratGm; infer_instance

/-- Under left multiplication on itself, `(leftSMul ratGm ratGm).left` is a closed immersion. -/
theorem isClosedImmersion_leftSMul_self_ratGm :
    IsClosedImmersion (leftSMul ratGm ratGm).left := by
  have := isIso_leftSMul_self_ratGm; infer_instance

/-- Under left multiplication on itself, the action of `ratGm = Spec ℚ[ℤ]` is proper. -/
theorem isProperAction_self_ratGm : IsProperAction ratGm ratGm := by
  have := isClosedImmersion_leftSMul_self_ratGm
  exact isProperAction_of_isClosedImmersion ratGm ratGm

/-- Under left multiplication on itself, the action of `ratGm = Spec ℚ[ℤ]` is separated. -/
theorem isSeparatedAction_self_ratGm :
    @IsSeparatedAction _ ratGm ratGm _ (ModObj.regular ratGm) := by
  have := isProperAction_self_ratGm; infer_instance

end SelfWitnesses

section TrivialWitnesses

attribute [local instance] ModObj.trivialAction

/-- Under the trivial action on itself, `ratGm = Spec ℚ[ℤ]` acts separatedly over `Spec ℚ`. -/
theorem isSeparatedAction_trivial_ratGm :
    @IsSeparatedAction _ ratGm ratGm _ (ModObj.trivialAction ratGm ratGm) := by
  have := isSeparated_ratGm_hom; exact isSeparatedAction_of_isSeparated ratGm ratGm

/-- Under the trivial action on itself, `ratGm = Spec ℚ[ℤ]` does not act freely. -/
theorem not_isFreeAction_trivial_ratGm : ¬ IsFreeAction ratGm ratGm := by
  rw [isFreeAction_trivialAction_iff ratGm (η[ratGm] : 𝟙_ (Over (Spec (.of ℚ))) ⟶ ratGm)]
  exact not_mono_toUnit_ratGm

/-- Under the trivial action on itself, `ratGm = Spec ℚ[ℤ]` does not act properly. -/
theorem not_isProperAction_trivial_ratGm : ¬ IsProperAction ratGm ratGm := by
  intro _
  let e : 𝟙_ (Over (Spec (.of ℚ))) ⟶ ratGm := η[ratGm]
  have _ : IsProper (stabilizer ratGm e).hom := isProper_stabilizer_hom ratGm e
  have _ : IsIso (stabilizer.incl ratGm e) :=
    (isFixedPoint_trivialAction ratGm e).isIso_stabilizer_incl
  have _ : IsIso (stabilizer.incl ratGm e).left := inferInstance
  have hproperG : IsProper ratGm.hom := by
    have hcomp : (stabilizer.incl ratGm e).left ≫ ratGm.hom = (stabilizer ratGm e).hom :=
      Over.w (stabilizer.incl ratGm e)
    have hinv : inv (stabilizer.incl ratGm e).left ≫ (stabilizer ratGm e).hom = ratGm.hom := by
      rw [← hcomp, IsIso.inv_hom_id_assoc]
    rw [← hinv]; infer_instance
  exact not_isProper_ratGm_hom hproperG

/-- Under the trivial action of `ratMu2` on `ratGm`, `(leftSMul ratMu2 ratGm).left` is finite. -/
theorem isFinite_leftSMul_trivial_ratMu2_ratGm :
    IsFinite (leftSMul ratMu2 ratGm).left := by
  have := isFinite_ratMu2_hom; have := isSeparated_ratGm_hom
  exact isFinite_leftSMul_of_isFinite ratMu2 ratGm

/-- Under the trivial action of `ratMu2` on `ratGm`, the action is proper. -/
theorem isProperAction_trivial_ratMu2_ratGm : IsProperAction ratMu2 ratGm := by
  have := isFinite_leftSMul_trivial_ratMu2_ratGm; exact ⟨inferInstance⟩

/-- Under the trivial action of `ratMu2` on `ratGm`, the action is not internally free. -/
theorem not_isFreeAction_trivial_ratMu2_ratGm : ¬ IsFreeAction ratMu2 ratGm := by
  rw [isFreeAction_trivialAction_iff ratMu2 (η[ratGm] : 𝟙_ (Over (Spec (.of ℚ))) ⟶ ratGm)]
  exact not_mono_toUnit_ratMu2

end TrivialWitnesses

end SchemeAction

end PaperLib
