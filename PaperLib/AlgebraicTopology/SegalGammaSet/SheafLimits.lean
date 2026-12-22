module

public import PaperLib.AlgebraicTopology.SegalGammaSet.DayConvolution
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Limits, Quotients, Filtered Colimits, and Sheaves of Commutative $\mathbb{S}$-Algebras

This module develops categorical infrastructure for the category `CommSAlgebraOver K` of
commutative $\mathbb{S}$-algebras over a fixed base $\mathbb{S}$-algebra $K$: the level-$k$
evaluation functors `CommSAlgebraOver.levelFunctor`, quotients by $\mathbb{S}$-algebra
congruences, fiber products (pullbacks), equalizers and fixed subalgebras under sets of
endomorphisms, levelwise sheaf detection on topological spaces, and explicit filtered colimits
together with levelwise filtered-colimit detection.

## Main declarations

- `SegalGammaSet.CommSAlgebraOver.levelFunctor`: level-$k$ evaluation functor
  $\mathrm{CommSAlgebraOver}\;K \to \mathsf{Type}\;u$.
- `SegalGammaSet.CommSAlgebraOver.quotient`, `SegalGammaSet.CommSAlgebraOver.quotientMkHom`,
  `SegalGammaSet.CommSAlgebraOver.quotientLift`, `SegalGammaSet.CommSAlgebraOver.quotientHomEquiv`:
  quotients of commutative $K$-algebras by $\mathbb{S}$-algebra congruences and their universal
  bijection.
- `SegalGammaSet.CommSAlgebraOver.pullback`, `SegalGammaSet.CommSAlgebraOver.pullbackFst`,
  `SegalGammaSet.CommSAlgebraOver.pullbackSnd`, `SegalGammaSet.CommSAlgebraOver.pullbackLift`,
  `SegalGammaSet.CommSAlgebraOver.isLimitPullbackCone`: levelwise fiber products in
  `SegalGammaSet.CommSAlgebraOver K` and their categorical limit cones.
- `SegalGammaSet.CommSAlgebraOver.equalizer`, `SegalGammaSet.CommSAlgebraOver.equalizerι`,
  `SegalGammaSet.CommSAlgebraOver.equalizerLift`,
  `SegalGammaSet.CommSAlgebraOver.isLimitEqualizerFork`,
  `SegalGammaSet.CommSAlgebraOver.fixedSubalgebra`,
  `SegalGammaSet.CommSAlgebraOver.fixedSubalgebraι`,
  `SegalGammaSet.CommSAlgebraOver.fixedSubalgebraLift`: equalizers and fixed subalgebras under
  arbitrary sets of endomorphisms.
- `SegalGammaSet.CommSAlgebraOver.isSheaf_of_forall_isSheaf_type`: sheaf detection criterion
  reducing `TopCat.Presheaf.IsSheaf F` to levelwise type-valued sheaf conditions.
- `SegalGammaSet.CommSAlgebraOver.filteredColimit`,
  `SegalGammaSet.CommSAlgebraOver.filteredColimitCocone`,
  `SegalGammaSet.CommSAlgebraOver.isColimitFilteredColimitCocone`,
  `SegalGammaSet.CommSAlgebraOver.isColimitOfIsFilteredForallType`: explicit filtered colimits and
  levelwise filtered-colimit detection in `SegalGammaSet.CommSAlgebraOver K`.

## References

* Alain Connes, Caterina Consani, *The Absolute Twistor Line and the Geometry of
  $\overline{\text{Spec}\, \mathbf Z}$*, arXiv:2609.00299 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open CategoryTheory

section CommSAlgebraOverInfrastructure

universe u v w

namespace SegalGammaSet

namespace CommSAlgebraOver

/-- Level-$k$ evaluation functor `CommSAlgebraOver K ⥤ Type u` sending $A \mapsto A(k_+)$. -/
def levelFunctor (K : SAlgebra.{u}) (k : ℕ) : CommSAlgebraOver K ⥤ Type u where
  obj A := A.toSAlgebra.obj k
  map φ := ↾(φ.toHom.toHom.app k)
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =] lemma levelFunctor_obj (K : SAlgebra.{u}) (k : ℕ) (A : CommSAlgebraOver K) :
    (levelFunctor K k).obj A = A.toSAlgebra.obj k := rfl

@[grind =] lemma levelFunctor_map_apply (K : SAlgebra.{u}) (k : ℕ)
    {A B : CommSAlgebraOver K} (φ : A ⟶ B) (x : A.toSAlgebra.obj k) :
    (levelFunctor K k).map φ x = φ.toHom.toHom.app k x := rfl

section Quotient

variable {K : SAlgebra.{u}}

/-- Quotient of a commutative $\mathbb{S}$-algebra over $K$ by a congruence on its underlying
$\mathbb{S}$-algebra. -/
def quotient (A : CommSAlgebraOver K) (c : SAlgebra.Congruence A.toSAlgebra) :
    CommSAlgebraOver K where
  toSAlgebra := SAlgebra.Quotient A.toSAlgebra c
  isComm := SAlgebra.isCommSAlgebra_quotient A.isComm c
  structureHom := A.structureHom ≫ SAlgebra.Quotient.mkHom A.toSAlgebra c

/-- Canonical quotient morphism $A \longrightarrow A / c$ in `CommSAlgebraOver K`. -/
def quotientMkHom (A : CommSAlgebraOver K) (c : SAlgebra.Congruence A.toSAlgebra) :
    A ⟶ A.quotient c :=
  homMk (SAlgebra.Quotient.mkHom A.toSAlgebra c) rfl

@[simp, grind =] lemma quotientMkHom_app (A : CommSAlgebraOver K)
    (c : SAlgebra.Congruence A.toSAlgebra) (k : ℕ) (x : A.toSAlgebra.obj k) :
    (quotientMkHom A c).toHom.toHom.app k x = _root_.Quotient.mk (c.r k) x := rfl

/-- Descend a morphism $A \longrightarrow B$ in `CommSAlgebraOver K` respecting congruence $c$ to
$A / c \longrightarrow B$. -/
def quotientLift {A B : CommSAlgebraOver K} (c : SAlgebra.Congruence A.toSAlgebra)
    (φ : A ⟶ B)
    (hφ : ∀ {k : ℕ} {x y : A.toSAlgebra.obj k},
      (c.r k).r x y → φ.toHom.toHom.app k x = φ.toHom.toHom.app k y) :
    A.quotient c ⟶ B :=
  homMk (SAlgebra.Quotient.liftHom c φ.toHom hφ) (by
    change (A.structureHom ≫ SAlgebra.Quotient.mkHom A.toSAlgebra c) ≫
        SAlgebra.Quotient.liftHom c φ.toHom hφ = B.structureHom
    rw [Category.assoc, SAlgebra.Quotient.mkHom_comp_liftHom, φ.map_structure])

@[simp, grind =] lemma quotientMkHom_comp_quotientLift {A B : CommSAlgebraOver K}
    (c : SAlgebra.Congruence A.toSAlgebra) (φ : A ⟶ B)
    (hφ : ∀ {k : ℕ} {x y : A.toSAlgebra.obj k},
      (c.r k).r x y → φ.toHom.toHom.app k x = φ.toHom.toHom.app k y) :
    quotientMkHom A c ≫ quotientLift c φ hφ = φ := hom_ext fun _ _ ↦ rfl

/-- Universal bijection for `CommSAlgebraOver.quotient`. -/
def quotientHomEquiv (A : CommSAlgebraOver K) (c : SAlgebra.Congruence A.toSAlgebra)
    (B : CommSAlgebraOver K) :
    (A.quotient c ⟶ B) ≃
      {φ : A ⟶ B // ∀ {k : ℕ} {x y : A.toSAlgebra.obj k},
        (c.r k).r x y → φ.toHom.toHom.app k x = φ.toHom.toHom.app k y} where
  toFun ψ := ⟨quotientMkHom A c ≫ ψ, fun h ↦ by
    change ψ.toHom.toHom.app _ (_root_.Quotient.mk (c.r _) _) =
      ψ.toHom.toHom.app _ (_root_.Quotient.mk (c.r _) _)
    rw [_root_.Quotient.sound h]⟩
  invFun φ := quotientLift c φ.val φ.property
  left_inv ψ := hom_ext fun _ z ↦ _root_.Quotient.inductionOn z fun _ ↦ rfl
  right_inv φ := Subtype.ext (quotientMkHom_comp_quotientLift c φ.val φ.property)

@[simp, grind =] lemma quotientHomEquiv_apply (A : CommSAlgebraOver K)
    (c : SAlgebra.Congruence A.toSAlgebra) (B : CommSAlgebraOver K) (ψ : A.quotient c ⟶ B) :
    (quotientHomEquiv A c B ψ).val = quotientMkHom A c ≫ ψ := rfl

end Quotient

section Pullback

variable {K : SAlgebra.{u}} {A B C : CommSAlgebraOver K}

/-- Fiber product $A \times_C B$ in `CommSAlgebraOver K`, computed levelwise as
$\{(a, b) \in A(k_+) \times B(k_+) \mid f_k(a) = g_k(b)\}$. -/
def pullback (f : A ⟶ C) (g : B ⟶ C) : CommSAlgebraOver K where
  toSAlgebra :=
    { obj := fun k ↦ {p : A.toSAlgebra.obj k × B.toSAlgebra.obj k //
        f.toHom.toHom.app k p.1 = g.toHom.toHom.app k p.2}
      zero := fun k ↦ ⟨(A.toSAlgebra.zero k, B.toSAlgebra.zero k), by
        rw [SModule.app_zero, SModule.app_zero]⟩
      subsingleton_zero := ⟨fun x y ↦ Subtype.ext (Prod.ext
        ((A.toSAlgebra.eq_zero_of_zero x.val.1).trans
          (A.toSAlgebra.eq_zero_of_zero y.val.1).symm)
        ((B.toSAlgebra.eq_zero_of_zero x.val.2).trans
          (B.toSAlgebra.eq_zero_of_zero y.val.2).symm))⟩
      map := fun h p ↦ ⟨(A.toSAlgebra.map h p.val.1, B.toSAlgebra.map h p.val.2), by
        rw [SModule.naturality, SModule.naturality, p.property]⟩
      map_zero := fun h ↦ Subtype.ext (Prod.ext (A.toSAlgebra.map_zero h) (B.toSAlgebra.map_zero h))
      map_id := fun k p ↦ Subtype.ext (Prod.ext (A.toSAlgebra.map_id k p.val.1)
        (B.toSAlgebra.map_id k p.val.2))
      map_comp := fun h₁ h₂ p ↦ Subtype.ext (Prod.ext (A.toSAlgebra.map_comp h₁ h₂ p.val.1)
        (B.toSAlgebra.map_comp h₁ h₂ p.val.2))
      one := ⟨(A.toSAlgebra.one, B.toSAlgebra.one), by rw [f.toHom.map_one, g.toHom.map_one]⟩
      mul := fun p q ↦ ⟨(A.toSAlgebra.mul p.val.1 q.val.1, B.toSAlgebra.mul p.val.2 q.val.2), by
        rw [f.toHom.map_mul, g.toHom.map_mul, p.property, q.property]⟩
      mul_zero_left := fun q ↦ Subtype.ext (Prod.ext (A.toSAlgebra.mul_zero_left q.val.1)
        (B.toSAlgebra.mul_zero_left q.val.2))
      mul_zero_right := fun p ↦ Subtype.ext (Prod.ext (A.toSAlgebra.mul_zero_right p.val.1)
        (B.toSAlgebra.mul_zero_right p.val.2))
      mul_naturality := fun h₁ h₂ p q ↦ Subtype.ext (Prod.ext
        (A.toSAlgebra.mul_naturality h₁ h₂ p.val.1 q.val.1)
        (B.toSAlgebra.mul_naturality h₁ h₂ p.val.2 q.val.2))
      one_mul := fun q ↦ Subtype.ext (Prod.ext (A.toSAlgebra.one_mul q.val.1)
        (B.toSAlgebra.one_mul q.val.2))
      mul_one := fun p ↦ Subtype.ext (Prod.ext (A.toSAlgebra.mul_one p.val.1)
        (B.toSAlgebra.mul_one p.val.2))
      mul_assoc := fun p q r ↦ Subtype.ext (Prod.ext
        (A.toSAlgebra.mul_assoc p.val.1 q.val.1 r.val.1)
        (B.toSAlgebra.mul_assoc p.val.2 q.val.2 r.val.2)) }
  isComm := fun p q ↦ Subtype.ext (Prod.ext (A.isComm p.val.1 q.val.1) (B.isComm p.val.2 q.val.2))
  structureHom :=
    { toHom := SModule.homMk
        (fun k c ↦ ⟨(A.structureHom.toHom.app k c, B.structureHom.toHom.app k c),
          (congrArg (fun ψ : K ⟶ C.toSAlgebra ↦ ψ.toHom.app k c) f.map_structure).trans
            (congrArg (fun ψ : K ⟶ C.toSAlgebra ↦ ψ.toHom.app k c) g.map_structure).symm⟩)
        (fun k ↦ Subtype.ext (Prod.ext (SModule.app_zero A.structureHom.toHom k)
          (SModule.app_zero B.structureHom.toHom k)))
        (fun h c ↦ Subtype.ext (Prod.ext (SModule.naturality A.structureHom.toHom h c)
          (SModule.naturality B.structureHom.toHom h c)))
      map_one := Subtype.ext (Prod.ext A.structureHom.map_one B.structureHom.map_one)
      map_mul := fun x y ↦ Subtype.ext (Prod.ext (A.structureHom.map_mul x y)
        (B.structureHom.map_mul x y)) }

/-- First projection $A \times_C B \longrightarrow A$ out of `CommSAlgebraOver.pullback`. -/
def pullbackFst (f : A ⟶ C) (g : B ⟶ C) : pullback f g ⟶ A :=
  homMk ⟨SModule.homMk (fun _ p ↦ p.val.1) (fun _ ↦ rfl) (fun _ _ ↦ rfl), rfl, fun _ _ ↦ rfl⟩
    (SAlgebra.hom_ext fun _ _ ↦ rfl)

/-- Second projection $A \times_C B \longrightarrow B$ out of `CommSAlgebraOver.pullback`. -/
def pullbackSnd (f : A ⟶ C) (g : B ⟶ C) : pullback f g ⟶ B :=
  homMk ⟨SModule.homMk (fun _ p ↦ p.val.2) (fun _ ↦ rfl) (fun _ _ ↦ rfl), rfl, fun _ _ ↦ rfl⟩
    (SAlgebra.hom_ext fun _ _ ↦ rfl)

@[simp, grind =] lemma pullbackFst_app (f : A ⟶ C) (g : B ⟶ C) (k : ℕ)
    (p : (pullback f g).toSAlgebra.obj k) :
    (pullbackFst f g).toHom.toHom.app k p = p.val.1 := rfl

@[simp, grind =] lemma pullbackSnd_app (f : A ⟶ C) (g : B ⟶ C) (k : ℕ)
    (p : (pullback f g).toSAlgebra.obj k) :
    (pullbackSnd f g).toHom.toHom.app k p = p.val.2 := rfl

/-- Commutativity of the pullback square for `CommSAlgebraOver.pullback`. -/
theorem pullbackFst_comp_eq_pullbackSnd_comp (f : A ⟶ C) (g : B ⟶ C) :
    pullbackFst f g ≫ f = pullbackSnd f g ≫ g := hom_ext fun _ p ↦ p.property

/-- Universal lift into `CommSAlgebraOver.pullback`. -/
def pullbackLift (f : A ⟶ C) (g : B ⟶ C) {D : CommSAlgebraOver K}
    (u : D ⟶ A) (v : D ⟶ B) (huv : u ≫ f = v ≫ g) : D ⟶ pullback f g :=
  homMk
    { toHom := SModule.homMk
        (fun k x ↦ ⟨(u.toHom.toHom.app k x, v.toHom.toHom.app k x),
          congrArg (fun ψ : D ⟶ C ↦ ψ.toHom.toHom.app k x) huv⟩)
        (fun k ↦ Subtype.ext (Prod.ext (SModule.app_zero u.toHom.toHom k)
          (SModule.app_zero v.toHom.toHom k)))
        (fun h x ↦ Subtype.ext (Prod.ext (SModule.naturality u.toHom.toHom h x)
          (SModule.naturality v.toHom.toHom h x)))
      map_one := Subtype.ext (Prod.ext u.toHom.map_one v.toHom.map_one)
      map_mul := fun x y ↦ Subtype.ext (Prod.ext (u.toHom.map_mul x y) (v.toHom.map_mul x y)) }
    (SAlgebra.hom_ext fun k c ↦ Subtype.ext (Prod.ext
      (congrArg (fun ψ : K ⟶ A.toSAlgebra ↦ ψ.toHom.app k c) u.map_structure)
      (congrArg (fun ψ : K ⟶ B.toSAlgebra ↦ ψ.toHom.app k c) v.map_structure)))

@[simp, grind =] lemma pullbackLift_comp_fst (f : A ⟶ C) (g : B ⟶ C) {D : CommSAlgebraOver K}
    (u : D ⟶ A) (v : D ⟶ B) (huv : u ≫ f = v ≫ g) :
    pullbackLift f g u v huv ≫ pullbackFst f g = u := hom_ext fun _ _ ↦ rfl

@[simp, grind =] lemma pullbackLift_comp_snd (f : A ⟶ C) (g : B ⟶ C) {D : CommSAlgebraOver K}
    (u : D ⟶ A) (v : D ⟶ B) (huv : u ≫ f = v ≫ g) :
    pullbackLift f g u v huv ≫ pullbackSnd f g = v := hom_ext fun _ _ ↦ rfl

/-- The pullback cone associated to `CommSAlgebraOver.pullback` is a categorical limit cone. -/
def isLimitPullbackCone (f : A ⟶ C) (g : B ⟶ C) :
    Limits.IsLimit (Limits.PullbackCone.mk (pullbackFst f g) (pullbackSnd f g)
      (pullbackFst_comp_eq_pullbackSnd_comp f g)) :=
  Limits.PullbackCone.IsLimit.mk (pullbackFst_comp_eq_pullbackSnd_comp f g)
    (fun s ↦ pullbackLift f g s.fst s.snd s.condition)
    (fun s ↦ pullbackLift_comp_fst f g s.fst s.snd s.condition)
    (fun s ↦ pullbackLift_comp_snd f g s.fst s.snd s.condition)
    (fun s _ hfst hsnd ↦ hom_ext fun k x ↦ Subtype.ext (Prod.ext
      (congrArg (fun ψ : s.pt ⟶ A ↦ ψ.toHom.toHom.app k x) hfst)
      (congrArg (fun ψ : s.pt ⟶ B ↦ ψ.toHom.toHom.app k x) hsnd)))

end Pullback

section EqualizerAndFixedSubalgebra

variable {K : SAlgebra.{u}} {A B : CommSAlgebraOver K}

/-- Equalizer of two morphisms $f, g : A \longrightarrow B$ in `CommSAlgebraOver K`, computed
levelwise as $\{a \in A(k_+) \mid f_k(a) = g_k(a)\}$. -/
def equalizer (f g : A ⟶ B) : CommSAlgebraOver K where
  toSAlgebra :=
    { obj := fun k ↦ {a : A.toSAlgebra.obj k // f.toHom.toHom.app k a = g.toHom.toHom.app k a}
      zero := fun k ↦ ⟨A.toSAlgebra.zero k, by rw [SModule.app_zero, SModule.app_zero]⟩
      subsingleton_zero := ⟨fun x y ↦ Subtype.ext
        ((A.toSAlgebra.eq_zero_of_zero x.val).trans (A.toSAlgebra.eq_zero_of_zero y.val).symm)⟩
      map := fun h a ↦ ⟨A.toSAlgebra.map h a.val, by
        rw [SModule.naturality, SModule.naturality, a.property]⟩
      map_zero := fun h ↦ Subtype.ext (A.toSAlgebra.map_zero h)
      map_id := fun k a ↦ Subtype.ext (A.toSAlgebra.map_id k a.val)
      map_comp := fun h₁ h₂ a ↦ Subtype.ext (A.toSAlgebra.map_comp h₁ h₂ a.val)
      one := ⟨A.toSAlgebra.one, by rw [f.toHom.map_one, g.toHom.map_one]⟩
      mul := fun a b ↦ ⟨A.toSAlgebra.mul a.val b.val, by
        rw [f.toHom.map_mul, g.toHom.map_mul, a.property, b.property]⟩
      mul_zero_left := fun b ↦ Subtype.ext (A.toSAlgebra.mul_zero_left b.val)
      mul_zero_right := fun a ↦ Subtype.ext (A.toSAlgebra.mul_zero_right a.val)
      mul_naturality := fun h₁ h₂ a b ↦ Subtype.ext (A.toSAlgebra.mul_naturality h₁ h₂ a.val b.val)
      one_mul := fun b ↦ Subtype.ext (A.toSAlgebra.one_mul b.val)
      mul_one := fun a ↦ Subtype.ext (A.toSAlgebra.mul_one a.val)
      mul_assoc := fun a b c ↦ Subtype.ext (A.toSAlgebra.mul_assoc a.val b.val c.val) }
  isComm := fun a b ↦ Subtype.ext (A.isComm a.val b.val)
  structureHom :=
    { toHom := SModule.homMk
        (fun k c ↦ ⟨A.structureHom.toHom.app k c,
          (congrArg (fun ψ : K ⟶ B.toSAlgebra ↦ ψ.toHom.app k c) f.map_structure).trans
            (congrArg (fun ψ : K ⟶ B.toSAlgebra ↦ ψ.toHom.app k c) g.map_structure).symm⟩)
        (fun k ↦ Subtype.ext (SModule.app_zero A.structureHom.toHom k))
        (fun h c ↦ Subtype.ext (SModule.naturality A.structureHom.toHom h c))
      map_one := Subtype.ext A.structureHom.map_one
      map_mul := fun x y ↦ Subtype.ext (A.structureHom.map_mul x y) }

/-- Canonical equalizer inclusion $\mathrm{eq}(f, g) \hookrightarrow A$ in
`CommSAlgebraOver K`. -/
def equalizerι (f g : A ⟶ B) : equalizer f g ⟶ A :=
  homMk ⟨SModule.homMk (fun _ a ↦ a.val) (fun _ ↦ rfl) (fun _ _ ↦ rfl), rfl, fun _ _ ↦ rfl⟩
    (SAlgebra.hom_ext fun _ _ ↦ rfl)

@[simp, grind =] lemma equalizerι_app (f g : A ⟶ B) (k : ℕ) (a : (equalizer f g).toSAlgebra.obj k) :
    (equalizerι f g).toHom.toHom.app k a = a.val := rfl

/-- Equalizer condition $\iota \circ f = \iota \circ g$ for `CommSAlgebraOver.equalizer`. -/
theorem equalizerι_comp_eq (f g : A ⟶ B) : equalizerι f g ≫ f = equalizerι f g ≫ g :=
  hom_ext fun _ a ↦ a.property

/-- Universal lift into `CommSAlgebraOver.equalizer`. -/
def equalizerLift (f g : A ⟶ B) {D : CommSAlgebraOver K} (h : D ⟶ A) (hh : h ≫ f = h ≫ g) :
    D ⟶ equalizer f g :=
  homMk
    { toHom := SModule.homMk
        (fun k x ↦ ⟨h.toHom.toHom.app k x, congrArg (fun ψ : D ⟶ B ↦ ψ.toHom.toHom.app k x) hh⟩)
        (fun k ↦ Subtype.ext (SModule.app_zero h.toHom.toHom k))
        (fun p x ↦ Subtype.ext (SModule.naturality h.toHom.toHom p x))
      map_one := Subtype.ext h.toHom.map_one
      map_mul := fun x y ↦ Subtype.ext (h.toHom.map_mul x y) }
    (SAlgebra.hom_ext fun k c ↦ Subtype.ext
      (congrArg (fun ψ : K ⟶ A.toSAlgebra ↦ ψ.toHom.app k c) h.map_structure))

@[simp, grind =] lemma equalizerLift_comp_ι (f g : A ⟶ B) {D : CommSAlgebraOver K}
    (h : D ⟶ A) (hh : h ≫ f = h ≫ g) :
    equalizerLift f g h hh ≫ equalizerι f g = h := hom_ext fun _ _ ↦ rfl

/-- The fork associated to `CommSAlgebraOver.equalizer` is a categorical limit cone. -/
def isLimitEqualizerFork (f g : A ⟶ B) :
    Limits.IsLimit (Limits.Fork.ofι (equalizerι f g) (equalizerι_comp_eq f g)) :=
  Limits.Fork.IsLimit.mk _
    (fun s ↦ equalizerLift f g s.ι s.condition)
    (fun s ↦ equalizerLift_comp_ι f g s.ι s.condition)
    (fun s _ hm ↦ hom_ext fun k x ↦ Subtype.ext
      (congrArg (fun ψ : s.pt ⟶ A ↦ ψ.toHom.toHom.app k x) hm))

/-- Fixed subalgebra $A^S \subseteq A$ of elements fixed levelwise by a set $S$ of endomorphisms
of $A$ in `CommSAlgebraOver K`. -/
def fixedSubalgebra (A : CommSAlgebraOver K) (S : Set (A ⟶ A)) : CommSAlgebraOver K where
  toSAlgebra :=
    { obj := fun k ↦ {a : A.toSAlgebra.obj k // ∀ φ ∈ S, φ.toHom.toHom.app k a = a}
      zero := fun k ↦ ⟨A.toSAlgebra.zero k, fun φ _ ↦ SModule.app_zero φ.toHom.toHom k⟩
      subsingleton_zero := ⟨fun x y ↦ Subtype.ext
        ((A.toSAlgebra.eq_zero_of_zero x.val).trans (A.toSAlgebra.eq_zero_of_zero y.val).symm)⟩
      map := fun h a ↦ ⟨A.toSAlgebra.map h a.val, fun φ hφ ↦ by
        rw [SModule.naturality, a.property φ hφ]⟩
      map_zero := fun h ↦ Subtype.ext (A.toSAlgebra.map_zero h)
      map_id := fun k a ↦ Subtype.ext (A.toSAlgebra.map_id k a.val)
      map_comp := fun h₁ h₂ a ↦ Subtype.ext (A.toSAlgebra.map_comp h₁ h₂ a.val)
      one := ⟨A.toSAlgebra.one, fun φ _ ↦ φ.toHom.map_one⟩
      mul := fun a b ↦ ⟨A.toSAlgebra.mul a.val b.val, fun φ hφ ↦ by
        rw [φ.toHom.map_mul, a.property φ hφ, b.property φ hφ]⟩
      mul_zero_left := fun b ↦ Subtype.ext (A.toSAlgebra.mul_zero_left b.val)
      mul_zero_right := fun a ↦ Subtype.ext (A.toSAlgebra.mul_zero_right a.val)
      mul_naturality := fun h₁ h₂ a b ↦ Subtype.ext (A.toSAlgebra.mul_naturality h₁ h₂ a.val b.val)
      one_mul := fun b ↦ Subtype.ext (A.toSAlgebra.one_mul b.val)
      mul_one := fun a ↦ Subtype.ext (A.toSAlgebra.mul_one a.val)
      mul_assoc := fun a b c ↦ Subtype.ext (A.toSAlgebra.mul_assoc a.val b.val c.val) }
  isComm := fun a b ↦ Subtype.ext (A.isComm a.val b.val)
  structureHom :=
    { toHom := SModule.homMk
        (fun k c ↦ ⟨A.structureHom.toHom.app k c, fun φ _ ↦
          congrArg (fun ψ : K ⟶ A.toSAlgebra ↦ ψ.toHom.app k c) φ.map_structure⟩)
        (fun k ↦ Subtype.ext (SModule.app_zero A.structureHom.toHom k))
        (fun h c ↦ Subtype.ext (SModule.naturality A.structureHom.toHom h c))
      map_one := Subtype.ext A.structureHom.map_one
      map_mul := fun x y ↦ Subtype.ext (A.structureHom.map_mul x y) }

/-- Canonical inclusion morphism $A^S \hookrightarrow A$ from `CommSAlgebraOver.fixedSubalgebra`. -/
def fixedSubalgebraι (A : CommSAlgebraOver K) (S : Set (A ⟶ A)) : fixedSubalgebra A S ⟶ A :=
  homMk ⟨SModule.homMk (fun _ a ↦ a.val) (fun _ ↦ rfl) (fun _ _ ↦ rfl), rfl, fun _ _ ↦ rfl⟩
    (SAlgebra.hom_ext fun _ _ ↦ rfl)

@[simp, grind =] lemma fixedSubalgebraι_comp_eq (A : CommSAlgebraOver K) (S : Set (A ⟶ A))
    {φ : A ⟶ A} (hφ : φ ∈ S) : fixedSubalgebraι A S ≫ φ = fixedSubalgebraι A S :=
  hom_ext fun _ a ↦ a.property φ hφ

/-- Universal lift into `CommSAlgebraOver.fixedSubalgebra`. -/
def fixedSubalgebraLift (A : CommSAlgebraOver K) (S : Set (A ⟶ A)) {D : CommSAlgebraOver K}
    (h : D ⟶ A) (hh : ∀ φ ∈ S, h ≫ φ = h) : D ⟶ fixedSubalgebra A S :=
  homMk
    { toHom := SModule.homMk
        (fun k x ↦ ⟨h.toHom.toHom.app k x, fun φ hφ ↦
          congrArg (fun ψ : D ⟶ A ↦ ψ.toHom.toHom.app k x) (hh φ hφ)⟩)
        (fun k ↦ Subtype.ext (SModule.app_zero h.toHom.toHom k))
        (fun p x ↦ Subtype.ext (SModule.naturality h.toHom.toHom p x))
      map_one := Subtype.ext h.toHom.map_one
      map_mul := fun x y ↦ Subtype.ext (h.toHom.map_mul x y) }
    (SAlgebra.hom_ext fun k c ↦ Subtype.ext
      (congrArg (fun ψ : K ⟶ A.toSAlgebra ↦ ψ.toHom.app k c) h.map_structure))

@[simp, grind =] lemma fixedSubalgebraLift_comp_ι (A : CommSAlgebraOver K) (S : Set (A ⟶ A))
    {D : CommSAlgebraOver K} (h : D ⟶ A) (hh : ∀ φ ∈ S, h ≫ φ = h) :
    fixedSubalgebraLift A S h hh ≫ fixedSubalgebraι A S = h := hom_ext fun _ _ ↦ rfl

end EqualizerAndFixedSubalgebra

section SheafDetection

/-- A presheaf $F$ on a topological space $X$ with values in `CommSAlgebraOver K` is a sheaf
whenever every levelwise type-valued presheaf $F \circ \mathrm{levelFunctor}_k$ is a sheaf of
types for `Opens.grothendieckTopology X`. -/
theorem isSheaf_of_forall_isSheaf_type {K : SAlgebra.{u}} {X : TopCat.{w}}
    (F : TopCat.Presheaf (CommSAlgebraOver K) X)
    (hF : ∀ k : ℕ, Presieve.IsSheaf (Opens.grothendieckTopology X) (F ⋙ levelFunctor K k)) :
    TopCat.Presheaf.IsSheaf F := by
  intro E U S hS x hx
  let fam (k : ℕ) (a : E.toSAlgebra.obj k) :
      Presieve.FamilyOfElements (F ⋙ levelFunctor K k) S.arrows :=
    fun _ f hf ↦ (x f hf).toHom.toHom.app k a
  have hcomp : ∀ (k : ℕ) (a : E.toSAlgebra.obj k), (fam k a).Compatible :=
    fun k a _ _ W g₁ g₂ _ _ hf₁ hf₂ heq ↦
      congrArg (fun ψ : E ⟶ F.obj (Opposite.op W) ↦ ψ.toHom.toHom.app k a) (hx g₁ g₂ hf₁ hf₂ heq)
  let app : ∀ (k : ℕ), E.toSAlgebra.obj k → (F.obj (Opposite.op U)).toSAlgebra.obj k :=
    fun k a ↦ (hF k S hS).amalgamate (fam k a) (hcomp k a)
  have happ_glue : ∀ (k : ℕ) (a : E.toSAlgebra.obj k) {V : TopologicalSpace.Opens X}
      (f : V ⟶ U) (hf : S f),
      (F.map f.op).toHom.toHom.app k (app k a) = (x f hf).toHom.toHom.app k a :=
    fun k a _ f hf ↦ (hF k S hS).valid_glue (hcomp k a) f hf
  have hsep : ∀ (k : ℕ) {t₁ t₂ : (F.obj (Opposite.op U)).toSAlgebra.obj k},
      (∀ {V : TopologicalSpace.Opens X} (f : V ⟶ U) (_ : S f),
        (F.map f.op).toHom.toHom.app k t₁ = (F.map f.op).toHom.toHom.app k t₂) →
      t₁ = t₂ := fun k _ _ ht ↦ (hF k S hS).isSeparatedFor.ext fun _ f hf ↦ ht f hf
  let glued : E ⟶ F.obj (Opposite.op U) :=
    homMk
      { toHom := SModule.homMk app
          (fun k ↦ hsep k fun f hf ↦ by
            rw [happ_glue k (E.toSAlgebra.zero k) f hf, SModule.app_zero, SModule.app_zero])
          (fun {k ℓ} g a ↦ hsep ℓ fun f hf ↦ by
            rw [happ_glue ℓ (E.toSAlgebra.map g a) f hf,
              SModule.naturality (F.map f.op).toHom.toHom g, happ_glue k a f hf,
              SModule.naturality])
        map_one := hsep 1 fun f hf ↦ by
          rw [SModule.homMk_app, happ_glue 1 E.toSAlgebra.one f hf, (x f hf).toHom.map_one,
            (F.map f.op).toHom.map_one]
        map_mul := fun {k ℓ} a b ↦ hsep (k * ℓ) fun f hf ↦ by
          rw [SModule.homMk_app, SModule.homMk_app, SModule.homMk_app,
            happ_glue (k * ℓ) (E.toSAlgebra.mul a b) f hf, (x f hf).toHom.map_mul,
            (F.map f.op).toHom.map_mul, happ_glue k a f hf, happ_glue ℓ b f hf] }
      (SAlgebra.hom_ext fun k c ↦ hsep k fun f hf ↦ by
        change (F.map f.op).toHom.toHom.app k (app k (E.structureHom.toHom.app k c)) =
          (F.map f.op).toHom.toHom.app k ((F.obj (Opposite.op U)).structureHom.toHom.app k c)
        rw [happ_glue k (E.structureHom.toHom.app k c) f hf]
        exact (congrArg (fun ψ : K ⟶ (F.obj (Opposite.op _)).toSAlgebra ↦ ψ.toHom.app k c)
          (x f hf).map_structure).trans
          (congrArg (fun ψ : K ⟶ (F.obj (Opposite.op _)).toSAlgebra ↦ ψ.toHom.app k c)
            (F.map f.op).map_structure).symm)
  refine ⟨glued, fun _ f hf ↦ hom_ext fun k a ↦ happ_glue k a f hf,
    fun t ht ↦ hom_ext fun k a ↦ hsep k fun f hf ↦
      (congrArg (fun ψ : E ⟶ F.obj (Opposite.op _) ↦ ψ.toHom.toHom.app k a) (ht f hf)).trans
        (happ_glue k a f hf).symm⟩

end SheafDetection

section FilteredColimit

variable {K : SAlgebra.{u}} {J : Type u} [Category.{v} J] [IsFiltered J]

/-- Filtered colimit equivalence relation at arity $k$ for a diagram
$D : J \longrightarrow \mathrm{CommSAlgebraOver}\;K$. -/
def filteredColimitRel (D : J ⥤ CommSAlgebraOver K) (k : ℕ)
    (x y : Σ j : J, (D.obj j).toSAlgebra.obj k) : Prop :=
  ∃ (r : J) (f : x.1 ⟶ r) (g : y.1 ⟶ r),
    (D.map f).toHom.toHom.app k x.2 = (D.map g).toHom.toHom.app k y.2

/-- Level-$k$ setoid underlying `CommSAlgebraOver.filteredColimit`. -/
def filteredColimitSetoid (D : J ⥤ CommSAlgebraOver K) (k : ℕ) :
    Setoid (Σ j : J, (D.obj j).toSAlgebra.obj k) where
  r := filteredColimitRel D k
  iseqv :=
    { refl := fun x ↦ ⟨x.1, 𝟙 x.1, 𝟙 x.1, rfl⟩
      symm := fun ⟨r, f, g, h⟩ ↦ ⟨r, g, f, h.symm⟩
      trans := fun {x y z} ⟨r₁, f₁, g₁, h₁⟩ ⟨r₂, f₂, g₂, h₂⟩ ↦ by
        let r₃ := IsFiltered.max r₁ r₂
        let u₁ : r₁ ⟶ r₃ := IsFiltered.leftToMax r₁ r₂
        let u₂ : r₂ ⟶ r₃ := IsFiltered.rightToMax r₁ r₂
        let r₄ := IsFiltered.coeq (g₁ ≫ u₁) (f₂ ≫ u₂)
        let w : r₃ ⟶ r₄ := IsFiltered.coeqHom (g₁ ≫ u₁) (f₂ ≫ u₂)
        refine ⟨r₄, f₁ ≫ u₁ ≫ w, g₂ ≫ u₂ ≫ w, ?_⟩
        have hc1 : (D.map (f₁ ≫ u₁ ≫ w)).toHom.toHom.app k x.2 =
            (D.map (g₁ ≫ u₁ ≫ w)).toHom.toHom.app k y.2 := by
          simp only [Functor.map_comp, comp_toHom, SAlgebra.comp_toHom, SModule.comp_app, h₁]
        have hc2 : (D.map (g₁ ≫ u₁ ≫ w)).toHom.toHom.app k y.2 =
            (D.map (f₂ ≫ u₂ ≫ w)).toHom.toHom.app k y.2 := by
          rw [← Category.assoc, ← Category.assoc, IsFiltered.coeq_condition (g₁ ≫ u₁) (f₂ ≫ u₂)]
        have hc3 : (D.map (f₂ ≫ u₂ ≫ w)).toHom.toHom.app k y.2 =
            (D.map (g₂ ≫ u₂ ≫ w)).toHom.toHom.app k z.2 := by
          simp only [Functor.map_comp, comp_toHom, SAlgebra.comp_toHom, SModule.comp_app, h₂]
        exact hc1.trans (hc2.trans hc3) }

/-- Quotient-level transition identity for `CommSAlgebraOver.filteredColimit`. -/
lemma filteredColimit_mk_eq_of_hom (D : J ⥤ CommSAlgebraOver K) {k : ℕ}
    {j₁ j₂ : J} (u : j₁ ⟶ j₂) (x : (D.obj j₁).toSAlgebra.obj k) :
    _root_.Quotient.mk (filteredColimitSetoid D k) ⟨j₂, (D.map u).toHom.toHom.app k x⟩ =
      _root_.Quotient.mk (filteredColimitSetoid D k) ⟨j₁, x⟩ :=
  _root_.Quotient.sound ⟨j₂, 𝟙 j₂, u, by simp⟩

omit [IsFiltered J] in
private lemma dmap_comp_eq {D : J ⥤ CommSAlgebraOver K} {j m₁ m₂ r : J} {k : ℕ}
    {u₁ : j ⟶ m₁} {v₁ : m₁ ⟶ r} {u₂ : j ⟶ m₂} {v₂ : m₂ ⟶ r}
    (h : u₁ ≫ v₁ = u₂ ≫ v₂) (a : (D.obj j).toSAlgebra.obj k) :
    (D.map v₁).toHom.toHom.app k ((D.map u₁).toHom.toHom.app k a) =
      (D.map v₂).toHom.toHom.app k ((D.map u₂).toHom.toHom.app k a) := by
  change (D.map u₁ ≫ D.map v₁).toHom.toHom.app k a = (D.map u₂ ≫ D.map v₂).toHom.toHom.app k a
  rw [← Functor.map_comp, ← Functor.map_comp, h]

omit [IsFiltered J] in
private lemma dmap_id_app (D : J ⥤ CommSAlgebraOver K) {j : J} {k : ℕ}
    (a : (D.obj j).toSAlgebra.obj k) :
    (D.map (𝟙 j)).toHom.toHom.app k a = a := by simp

/-- Well-definedness of levelwise smash multiplication on `CommSAlgebraOver.filteredColimit`. -/
lemma filteredColimit_mul_wellDefined (D : J ⥤ CommSAlgebraOver K) {k ℓ : ℕ}
    {p₁ p₂ : Σ j : J, (D.obj j).toSAlgebra.obj k}
    {q₁ q₂ : Σ j : J, (D.obj j).toSAlgebra.obj ℓ}
    (hp : (filteredColimitSetoid D k).r p₁ p₂)
    (hq : (filteredColimitSetoid D ℓ).r q₁ q₂) :
    _root_.Quotient.mk (filteredColimitSetoid D (k * ℓ))
        ⟨IsFiltered.max p₁.1 q₁.1, (D.obj _).toSAlgebra.mul
          ((D.map (IsFiltered.leftToMax p₁.1 q₁.1)).toHom.toHom.app k p₁.2)
          ((D.map (IsFiltered.rightToMax p₁.1 q₁.1)).toHom.toHom.app ℓ q₁.2)⟩ =
      _root_.Quotient.mk (filteredColimitSetoid D (k * ℓ))
        ⟨IsFiltered.max p₂.1 q₂.1, (D.obj _).toSAlgebra.mul
          ((D.map (IsFiltered.leftToMax p₂.1 q₂.1)).toHom.toHom.app k p₂.2)
          ((D.map (IsFiltered.rightToMax p₂.1 q₂.1)).toHom.toHom.app ℓ q₂.2)⟩ := by
  rcases p₁ with ⟨j₁, a₁⟩; rcases p₂ with ⟨j₁', a₂⟩
  rcases q₁ with ⟨j₂, b₁⟩; rcases q₂ with ⟨j₂', b₂⟩
  rcases hp with ⟨r₁, f₁, g₁, ha⟩; rcases hq with ⟨r₂, f₂, g₂, hb⟩
  let m₁ := IsFiltered.max j₁ j₂; let m₂ := IsFiltered.max j₁' j₂'
  let s₁ := IsFiltered.max m₁ m₂; let s₂ := IsFiltered.max r₁ r₂; let t₀ := IsFiltered.max s₁ s₂
  let to_m₁ : m₁ ⟶ t₀ := IsFiltered.leftToMax m₁ m₂ ≫ IsFiltered.leftToMax s₁ s₂
  let to_m₂ : m₂ ⟶ t₀ := IsFiltered.rightToMax m₁ m₂ ≫ IsFiltered.leftToMax s₁ s₂
  let to_r₁ : r₁ ⟶ t₀ := IsFiltered.leftToMax r₁ r₂ ≫ IsFiltered.rightToMax s₁ s₂
  let to_r₂ : r₂ ⟶ t₀ := IsFiltered.rightToMax r₁ r₂ ≫ IsFiltered.rightToMax s₁ s₂
  let w₁ := IsFiltered.coeqHom (IsFiltered.leftToMax j₁ j₂ ≫ to_m₁) (f₁ ≫ to_r₁)
  let w₂ := IsFiltered.coeqHom (IsFiltered.leftToMax j₁' j₂' ≫ to_m₂ ≫ w₁) (g₁ ≫ to_r₁ ≫ w₁)
  let w₃ := IsFiltered.coeqHom (IsFiltered.rightToMax j₁ j₂ ≫ to_m₁ ≫ w₁ ≫ w₂)
    (f₂ ≫ to_r₂ ≫ w₁ ≫ w₂)
  let w₄ := IsFiltered.coeqHom (IsFiltered.rightToMax j₁' j₂' ≫ to_m₂ ≫ w₁ ≫ w₂ ≫ w₃)
    (g₂ ≫ to_r₂ ≫ w₁ ≫ w₂ ≫ w₃)
  let w := w₁ ≫ w₂ ≫ w₃ ≫ w₄
  refine _root_.Quotient.sound ⟨_, to_m₁ ≫ w, to_m₂ ≫ w, ?_⟩
  have h1 : IsFiltered.leftToMax j₁ j₂ ≫ to_m₁ ≫ w = f₁ ≫ to_r₁ ≫ w := by
    have hc := IsFiltered.coeq_condition (IsFiltered.leftToMax j₁ j₂ ≫ to_m₁) (f₁ ≫ to_r₁)
    simpa only [w, Category.assoc] using congrArg (· ≫ w₂ ≫ w₃ ≫ w₄) hc
  have h2 : IsFiltered.leftToMax j₁' j₂' ≫ to_m₂ ≫ w = g₁ ≫ to_r₁ ≫ w := by
    have hc := IsFiltered.coeq_condition
      (IsFiltered.leftToMax j₁' j₂' ≫ to_m₂ ≫ w₁) (g₁ ≫ to_r₁ ≫ w₁)
    simpa only [w, Category.assoc] using congrArg (· ≫ w₃ ≫ w₄) hc
  have h3 : IsFiltered.rightToMax j₁ j₂ ≫ to_m₁ ≫ w = f₂ ≫ to_r₂ ≫ w := by
    have hc := IsFiltered.coeq_condition
      (IsFiltered.rightToMax j₁ j₂ ≫ to_m₁ ≫ w₁ ≫ w₂) (f₂ ≫ to_r₂ ≫ w₁ ≫ w₂)
    simpa only [w, Category.assoc] using congrArg (· ≫ w₄) hc
  have h4 : IsFiltered.rightToMax j₁' j₂' ≫ to_m₂ ≫ w = g₂ ≫ to_r₂ ≫ w := by
    simpa only [w, Category.assoc] using
      IsFiltered.coeq_condition (IsFiltered.rightToMax j₁' j₂' ≫ to_m₂ ≫ w₁ ≫ w₂ ≫ w₃)
        (g₂ ≫ to_r₂ ≫ w₁ ≫ w₂ ≫ w₃)
  rw [(D.map (to_m₁ ≫ w)).toHom.map_mul, (D.map (to_m₂ ≫ w)).toHom.map_mul]
  have hL : (D.map (to_m₁ ≫ w)).toHom.toHom.app k
        ((D.map (IsFiltered.leftToMax j₁ j₂)).toHom.toHom.app k a₁) =
      (D.map (to_m₂ ≫ w)).toHom.toHom.app k
        ((D.map (IsFiltered.leftToMax j₁' j₂')).toHom.toHom.app k a₂) :=
    (dmap_comp_eq h1 a₁).trans
      ((congrArg (fun x ↦ (D.map (to_r₁ ≫ w)).toHom.toHom.app k x) ha).trans
        (dmap_comp_eq h2 a₂).symm)
  have hR : (D.map (to_m₁ ≫ w)).toHom.toHom.app ℓ
        ((D.map (IsFiltered.rightToMax j₁ j₂)).toHom.toHom.app ℓ b₁) =
      (D.map (to_m₂ ≫ w)).toHom.toHom.app ℓ
        ((D.map (IsFiltered.rightToMax j₁' j₂')).toHom.toHom.app ℓ b₂) :=
    (dmap_comp_eq h3 b₁).trans
      ((congrArg (fun x ↦ (D.map (to_r₂ ≫ w)).toHom.toHom.app ℓ x) hb).trans
        (dmap_comp_eq h4 b₂).symm)
  rw [hL, hR]

/-- Explicit filtered colimit of a diagram $D : J \longrightarrow \mathrm{CommSAlgebraOver}\;K$
over a filtered category $J$. -/
noncomputable def filteredColimit (D : J ⥤ CommSAlgebraOver K) : CommSAlgebraOver K := by
  let j₀ : J := Classical.choice IsFiltered.nonempty
  refine
    { toSAlgebra :=
        { obj := fun k ↦ _root_.Quotient (filteredColimitSetoid D k)
          zero := fun k ↦ _root_.Quotient.mk (filteredColimitSetoid D k)
            ⟨j₀, (D.obj j₀).toSAlgebra.zero k⟩
          subsingleton_zero := ⟨fun x y ↦ _root_.Quotient.inductionOn₂ x y fun ⟨j₁, _⟩ ⟨j₂, _⟩ ↦
            _root_.Quotient.sound ⟨IsFiltered.max j₁ j₂, IsFiltered.leftToMax j₁ j₂,
              IsFiltered.rightToMax j₁ j₂,
              ((D.obj _).toSAlgebra.eq_zero_of_zero _).trans
                ((D.obj _).toSAlgebra.eq_zero_of_zero _).symm⟩⟩
          map := fun {k ℓ} h ↦ _root_.Quotient.lift
            (fun p ↦ _root_.Quotient.mk (filteredColimitSetoid D ℓ)
              ⟨p.1, (D.obj p.1).toSAlgebra.map h p.2⟩)
            (fun _ _ ⟨r, f, g, hfg⟩ ↦ _root_.Quotient.sound ⟨r, f, g, by
              rw [SModule.naturality, SModule.naturality, hfg]⟩)
          map_zero := fun h ↦ congrArg (_root_.Quotient.mk _)
            (Sigma.ext rfl (heq_of_eq ((D.obj j₀).toSAlgebra.map_zero h)))
          map_id := fun k z ↦ _root_.Quotient.inductionOn z fun ⟨j, a⟩ ↦
            congrArg (_root_.Quotient.mk _)
              (Sigma.ext rfl (heq_of_eq ((D.obj j).toSAlgebra.map_id k a)))
          map_comp := fun h₁ h₂ z ↦ _root_.Quotient.inductionOn z fun ⟨j, a⟩ ↦
            congrArg (_root_.Quotient.mk _)
              (Sigma.ext rfl (heq_of_eq ((D.obj j).toSAlgebra.map_comp h₁ h₂ a)))
          one := _root_.Quotient.mk (filteredColimitSetoid D 1) ⟨j₀, (D.obj j₀).toSAlgebra.one⟩
          mul := fun {k ℓ} ↦ _root_.Quotient.lift₂
            (fun p q ↦ _root_.Quotient.mk (filteredColimitSetoid D (k * ℓ))
              ⟨IsFiltered.max p.1 q.1, (D.obj _).toSAlgebra.mul
                ((D.map (IsFiltered.leftToMax p.1 q.1)).toHom.toHom.app k p.2)
                ((D.map (IsFiltered.rightToMax p.1 q.1)).toHom.toHom.app ℓ q.2)⟩)
            (fun _ _ _ _ hp hq ↦ filteredColimit_mul_wellDefined D hp hq)
          mul_zero_left := fun z ↦ _root_.Quotient.inductionOn z fun ⟨j, _⟩ ↦
            _root_.Quotient.sound ⟨IsFiltered.max j₀ j, 𝟙 _, IsFiltered.leftToMax j₀ j, by
              simp [SModule.app_zero]⟩
          mul_zero_right := fun z ↦ _root_.Quotient.inductionOn z fun ⟨j, _⟩ ↦
            _root_.Quotient.sound ⟨IsFiltered.max j j₀, 𝟙 _, IsFiltered.rightToMax j j₀, by
              simp [SModule.app_zero]⟩
          mul_naturality := fun h₁ h₂ x y ↦ _root_.Quotient.inductionOn₂ x y fun ⟨j₁, a⟩ ⟨j₂, b⟩ ↦
            _root_.Quotient.sound ⟨IsFiltered.max j₁ j₂, 𝟙 _, 𝟙 _, by
              rw [dmap_id_app, dmap_id_app, (D.obj _).toSAlgebra.mul_naturality,
                SModule.naturality, SModule.naturality]⟩
          one_mul := fun z ↦ _root_.Quotient.inductionOn z fun ⟨j, b⟩ ↦
            _root_.Quotient.sound ⟨IsFiltered.max j₀ j, 𝟙 _, IsFiltered.rightToMax j₀ j, by
              rw [dmap_id_app, (D.map (IsFiltered.leftToMax j₀ j)).toHom.map_one,
                (D.obj _).toSAlgebra.one_mul]⟩
          mul_one := fun z ↦ _root_.Quotient.inductionOn z fun ⟨j, a⟩ ↦
            _root_.Quotient.sound ⟨IsFiltered.max j j₀, 𝟙 _, IsFiltered.leftToMax j j₀, by
              rw [dmap_id_app, (D.map (IsFiltered.rightToMax j j₀)).toHom.map_one,
                (D.obj _).toSAlgebra.mul_one]⟩
          mul_assoc := fun {k ℓ r} x y z ↦ _root_.Quotient.inductionOn₃ x y z
            fun ⟨j₁, a⟩ ⟨j₂, b⟩ ⟨j₃, c⟩ ↦ by
              let m₁₂ := IsFiltered.max j₁ j₂; let mL := IsFiltered.max m₁₂ j₃
              let m₂₃ := IsFiltered.max j₂ j₃; let mR := IsFiltered.max j₁ m₂₃
              let s₀ := IsFiltered.max mL mR
              let uL : mL ⟶ s₀ := IsFiltered.leftToMax mL mR
              let uR : mR ⟶ s₀ := IsFiltered.rightToMax mL mR
              let w₁ := IsFiltered.coeqHom
                (IsFiltered.leftToMax j₁ j₂ ≫ IsFiltered.leftToMax m₁₂ j₃ ≫ uL)
                (IsFiltered.leftToMax j₁ m₂₃ ≫ uR)
              let w₂ := IsFiltered.coeqHom
                (IsFiltered.rightToMax j₁ j₂ ≫ IsFiltered.leftToMax m₁₂ j₃ ≫ uL ≫ w₁)
                (IsFiltered.leftToMax j₂ j₃ ≫ IsFiltered.rightToMax j₁ m₂₃ ≫ uR ≫ w₁)
              let w₃ := IsFiltered.coeqHom
                (IsFiltered.rightToMax m₁₂ j₃ ≫ uL ≫ w₁ ≫ w₂)
                (IsFiltered.rightToMax j₂ j₃ ≫ IsFiltered.rightToMax j₁ m₂₃ ≫ uR ≫ w₁ ≫ w₂)
              let w := w₁ ≫ w₂ ≫ w₃
              refine _root_.Quotient.sound ⟨_, uL ≫ w, uR ≫ w, ?_⟩
              have h1 : IsFiltered.leftToMax j₁ j₂ ≫ IsFiltered.leftToMax m₁₂ j₃ ≫ uL ≫ w =
                  IsFiltered.leftToMax j₁ m₂₃ ≫ uR ≫ w := by
                simpa only [w, Category.assoc] using congrArg (· ≫ w₂ ≫ w₃)
                  (IsFiltered.coeq_condition
                    (IsFiltered.leftToMax j₁ j₂ ≫ IsFiltered.leftToMax m₁₂ j₃ ≫ uL)
                    (IsFiltered.leftToMax j₁ m₂₃ ≫ uR))
              have h2 : IsFiltered.rightToMax j₁ j₂ ≫ IsFiltered.leftToMax m₁₂ j₃ ≫ uL ≫ w =
                  IsFiltered.leftToMax j₂ j₃ ≫ IsFiltered.rightToMax j₁ m₂₃ ≫ uR ≫ w := by
                simpa only [w, Category.assoc] using congrArg (· ≫ w₃)
                  (IsFiltered.coeq_condition
                    (IsFiltered.rightToMax j₁ j₂ ≫ IsFiltered.leftToMax m₁₂ j₃ ≫ uL ≫ w₁)
                    (IsFiltered.leftToMax j₂ j₃ ≫ IsFiltered.rightToMax j₁ m₂₃ ≫ uR ≫ w₁))
              have h3 : IsFiltered.rightToMax m₁₂ j₃ ≫ uL ≫ w =
                  IsFiltered.rightToMax j₂ j₃ ≫ IsFiltered.rightToMax j₁ m₂₃ ≫ uR ≫ w := by
                simpa only [w, Category.assoc] using
                  IsFiltered.coeq_condition (IsFiltered.rightToMax m₁₂ j₃ ≫ uL ≫ w₁ ≫ w₂)
                    (IsFiltered.rightToMax j₂ j₃ ≫ IsFiltered.rightToMax j₁ m₂₃ ≫ uR ≫ w₁ ≫ w₂)
              rw [SModule.naturality, (D.map (uL ≫ w)).toHom.map_mul,
                (D.map (IsFiltered.leftToMax m₁₂ j₃)).toHom.map_mul, (D.map (uL ≫ w)).toHom.map_mul,
                (D.map (uR ≫ w)).toHom.map_mul,
                (D.map (IsFiltered.rightToMax j₁ m₂₃)).toHom.map_mul,
                (D.map (uR ≫ w)).toHom.map_mul, (D.obj _).toSAlgebra.mul_assoc]
              have ha : (D.map (uL ≫ w)).toHom.toHom.app k
                    ((D.map (IsFiltered.leftToMax m₁₂ j₃)).toHom.toHom.app k
                      ((D.map (IsFiltered.leftToMax j₁ j₂)).toHom.toHom.app k a)) =
                  (D.map (uR ≫ w)).toHom.toHom.app k
                    ((D.map (IsFiltered.leftToMax j₁ m₂₃)).toHom.toHom.app k a) := by
                change (D.map (IsFiltered.leftToMax j₁ j₂) ≫ D.map (IsFiltered.leftToMax m₁₂ j₃) ≫
                    D.map (uL ≫ w)).toHom.toHom.app k a =
                  (D.map (IsFiltered.leftToMax j₁ m₂₃) ≫ D.map (uR ≫ w)).toHom.toHom.app k a
                rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h1]
              have hb : (D.map (uL ≫ w)).toHom.toHom.app ℓ
                    ((D.map (IsFiltered.leftToMax m₁₂ j₃)).toHom.toHom.app ℓ
                      ((D.map (IsFiltered.rightToMax j₁ j₂)).toHom.toHom.app ℓ b)) =
                  (D.map (uR ≫ w)).toHom.toHom.app ℓ
                    ((D.map (IsFiltered.rightToMax j₁ m₂₃)).toHom.toHom.app ℓ
                      ((D.map (IsFiltered.leftToMax j₂ j₃)).toHom.toHom.app ℓ b)) := by
                change (D.map (IsFiltered.rightToMax j₁ j₂) ≫ D.map (IsFiltered.leftToMax m₁₂ j₃) ≫
                    D.map (uL ≫ w)).toHom.toHom.app ℓ b =
                  (D.map (IsFiltered.leftToMax j₂ j₃) ≫ D.map (IsFiltered.rightToMax j₁ m₂₃) ≫
                    D.map (uR ≫ w)).toHom.toHom.app ℓ b
                rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
                  h2]
              have hc : (D.map (uL ≫ w)).toHom.toHom.app r
                    ((D.map (IsFiltered.rightToMax m₁₂ j₃)).toHom.toHom.app r c) =
                  (D.map (uR ≫ w)).toHom.toHom.app r
                    ((D.map (IsFiltered.rightToMax j₁ m₂₃)).toHom.toHom.app r
                      ((D.map (IsFiltered.rightToMax j₂ j₃)).toHom.toHom.app r c)) := by
                change (D.map (IsFiltered.rightToMax m₁₂ j₃) ≫ D.map (uL ≫ w)).toHom.toHom.app r c =
                  (D.map (IsFiltered.rightToMax j₂ j₃) ≫ D.map (IsFiltered.rightToMax j₁ m₂₃) ≫
                    D.map (uR ≫ w)).toHom.toHom.app r c
                rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h3]
              rw [ha, hb, hc] }
      isComm := fun {k ℓ} x y ↦ _root_.Quotient.inductionOn₂ x y fun ⟨j₁, a⟩ ⟨j₂, b⟩ ↦ by
        let m₁ := IsFiltered.max j₁ j₂; let m₂ := IsFiltered.max j₂ j₁
        let s₀ := IsFiltered.max m₁ m₂
        let u₁ : m₁ ⟶ s₀ := IsFiltered.leftToMax m₁ m₂
        let u₂ : m₂ ⟶ s₀ := IsFiltered.rightToMax m₁ m₂
        let w₁ := IsFiltered.coeqHom (IsFiltered.leftToMax j₁ j₂ ≫ u₁)
          (IsFiltered.rightToMax j₂ j₁ ≫ u₂)
        let w₂ := IsFiltered.coeqHom (IsFiltered.rightToMax j₁ j₂ ≫ u₁ ≫ w₁)
          (IsFiltered.leftToMax j₂ j₁ ≫ u₂ ≫ w₁)
        let w := w₁ ≫ w₂
        refine _root_.Quotient.sound ⟨_, u₁ ≫ w, u₂ ≫ w, ?_⟩
        have h1 : IsFiltered.leftToMax j₁ j₂ ≫ u₁ ≫ w = IsFiltered.rightToMax j₂ j₁ ≫ u₂ ≫ w := by
          simpa only [w, Category.assoc] using congrArg (· ≫ w₂)
            (IsFiltered.coeq_condition (IsFiltered.leftToMax j₁ j₂ ≫ u₁)
              (IsFiltered.rightToMax j₂ j₁ ≫ u₂))
        have h2 : IsFiltered.rightToMax j₁ j₂ ≫ u₁ ≫ w = IsFiltered.leftToMax j₂ j₁ ≫ u₂ ≫ w := by
          simpa only [w, Category.assoc] using
            IsFiltered.coeq_condition (IsFiltered.rightToMax j₁ j₂ ≫ u₁ ≫ w₁)
              (IsFiltered.leftToMax j₂ j₁ ≫ u₂ ≫ w₁)
        rw [SModule.naturality, (D.map (u₁ ≫ w)).toHom.map_mul, (D.map (u₂ ≫ w)).toHom.map_mul,
          (D.obj _).isComm, dmap_comp_eq h1 a, dmap_comp_eq h2 b]
      structureHom :=
        { toHom := SModule.homMk
            (fun k c ↦ _root_.Quotient.mk (filteredColimitSetoid D k)
              ⟨j₀, (D.obj j₀).structureHom.toHom.app k c⟩)
            (fun k ↦ congrArg (_root_.Quotient.mk _)
              (Sigma.ext rfl (heq_of_eq (SModule.app_zero (D.obj j₀).structureHom.toHom k))))
            (fun h c ↦ congrArg (_root_.Quotient.mk _)
              (Sigma.ext rfl (heq_of_eq (SModule.naturality (D.obj j₀).structureHom.toHom h c))))
          map_one := congrArg (_root_.Quotient.mk _)
            (Sigma.ext rfl (heq_of_eq (D.obj j₀).structureHom.map_one))
          map_mul := fun {k ℓ} c₁ c₂ ↦ _root_.Quotient.sound
            ⟨IsFiltered.max j₀ j₀, IsFiltered.leftToMax j₀ j₀, 𝟙 _, by
              have h1 : (D.map (IsFiltered.leftToMax j₀ j₀)).toHom.toHom.app (k * ℓ)
                    ((D.obj j₀).structureHom.toHom.app (k * ℓ) (K.mul c₁ c₂)) =
                  (D.obj (IsFiltered.max j₀ j₀)).structureHom.toHom.app (k * ℓ) (K.mul c₁ c₂) :=
                congrArg (fun ψ : K ⟶ (D.obj _).toSAlgebra ↦ ψ.toHom.app (k * ℓ) (K.mul c₁ c₂))
                  (D.map (IsFiltered.leftToMax j₀ j₀)).map_structure
              have h2 : (D.map (IsFiltered.leftToMax j₀ j₀)).toHom.toHom.app k
                    ((D.obj j₀).structureHom.toHom.app k c₁) =
                  (D.obj (IsFiltered.max j₀ j₀)).structureHom.toHom.app k c₁ :=
                congrArg (fun ψ : K ⟶ (D.obj _).toSAlgebra ↦ ψ.toHom.app k c₁)
                  (D.map (IsFiltered.leftToMax j₀ j₀)).map_structure
              have h3 : (D.map (IsFiltered.rightToMax j₀ j₀)).toHom.toHom.app ℓ
                    ((D.obj j₀).structureHom.toHom.app ℓ c₂) =
                  (D.obj (IsFiltered.max j₀ j₀)).structureHom.toHom.app ℓ c₂ :=
                congrArg (fun ψ : K ⟶ (D.obj _).toSAlgebra ↦ ψ.toHom.app ℓ c₂)
                  (D.map (IsFiltered.rightToMax j₀ j₀)).map_structure
              change (D.map (IsFiltered.leftToMax j₀ j₀)).toHom.toHom.app (k * ℓ)
                  ((D.obj j₀).structureHom.toHom.app (k * ℓ) (K.mul c₁ c₂)) =
                (D.map (𝟙 (IsFiltered.max j₀ j₀))).toHom.toHom.app (k * ℓ)
                  ((D.obj (IsFiltered.max j₀ j₀)).toSAlgebra.mul
                    ((D.map (IsFiltered.leftToMax j₀ j₀)).toHom.toHom.app k
                      ((D.obj j₀).structureHom.toHom.app k c₁))
                    ((D.map (IsFiltered.rightToMax j₀ j₀)).toHom.toHom.app ℓ
                      ((D.obj j₀).structureHom.toHom.app ℓ c₂)))
              rw [dmap_id_app, h1, h2, h3, (D.obj _).structureHom.map_mul]⟩ } }

/-- Canonical cocone for `CommSAlgebraOver.filteredColimit`. -/
noncomputable def filteredColimitCocone (D : J ⥤ CommSAlgebraOver K) : Limits.Cocone D where
  pt := filteredColimit D
  ι :=
    { app := fun j ↦ homMk
        { toHom := SModule.homMk
            (fun k a ↦ _root_.Quotient.mk (filteredColimitSetoid D k) ⟨j, a⟩)
            (fun k ↦ _root_.Quotient.sound ⟨IsFiltered.max j (Classical.choice IsFiltered.nonempty),
              IsFiltered.leftToMax j _, IsFiltered.rightToMax j _, by
                rw [SModule.app_zero, SModule.app_zero]⟩)
            (fun _ _ ↦ rfl)
          map_one := _root_.Quotient.sound ⟨IsFiltered.max j (Classical.choice IsFiltered.nonempty),
            IsFiltered.leftToMax j _, IsFiltered.rightToMax j _, by
              rw [(D.map _).toHom.map_one, (D.map _).toHom.map_one]⟩
          map_mul := fun {k ℓ} a b ↦ _root_.Quotient.sound
            ⟨IsFiltered.coeq (IsFiltered.leftToMax j j) (IsFiltered.rightToMax j j),
              IsFiltered.leftToMax j j ≫
                IsFiltered.coeqHom (IsFiltered.leftToMax j j) (IsFiltered.rightToMax j j),
              IsFiltered.coeqHom (IsFiltered.leftToMax j j) (IsFiltered.rightToMax j j), by
                let w := IsFiltered.coeqHom (IsFiltered.leftToMax j j) (IsFiltered.rightToMax j j)
                rw [(D.map (IsFiltered.leftToMax j j ≫ w)).toHom.map_mul, (D.map w).toHom.map_mul]
                have hL : (D.map (IsFiltered.leftToMax j j ≫ w)).toHom.toHom.app k a =
                    (D.map w).toHom.toHom.app k
                      ((D.map (IsFiltered.leftToMax j j)).toHom.toHom.app k a) := by
                  rw [Functor.map_comp]; rfl
                have hR : (D.map (IsFiltered.leftToMax j j ≫ w)).toHom.toHom.app ℓ b =
                    (D.map w).toHom.toHom.app ℓ
                      ((D.map (IsFiltered.rightToMax j j)).toHom.toHom.app ℓ b) := by
                  rw [IsFiltered.coeq_condition (IsFiltered.leftToMax j j)
                    (IsFiltered.rightToMax j j), Functor.map_comp]
                  rfl
                rw [hL, hR]⟩ }
        (SAlgebra.hom_ext fun k c ↦ _root_.Quotient.sound
          ⟨IsFiltered.max j (Classical.choice IsFiltered.nonempty),
            IsFiltered.leftToMax j _, IsFiltered.rightToMax j _,
            (congrArg (fun ψ : K ⟶ (D.obj _).toSAlgebra ↦ ψ.toHom.app k c)
              (D.map (IsFiltered.leftToMax j _)).map_structure).trans
              (congrArg (fun ψ : K ⟶ (D.obj _).toSAlgebra ↦ ψ.toHom.app k c)
                (D.map (IsFiltered.rightToMax j _)).map_structure).symm⟩)
      naturality := fun _ _ u ↦ hom_ext fun _ a ↦ filteredColimit_mk_eq_of_hom D u a }

/-- `CommSAlgebraOver.filteredColimitCocone` is a categorical colimit cocone. -/
noncomputable def isColimitFilteredColimitCocone (D : J ⥤ CommSAlgebraOver K) :
    Limits.IsColimit (filteredColimitCocone D) where
  desc s := homMk
    { toHom := SModule.homMk
        (fun k ↦ _root_.Quotient.lift (fun p ↦ (s.ι.app p.1).toHom.toHom.app k p.2)
          (fun ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ ⟨r, f, g, hfg⟩ ↦
            ((congrArg (fun ψ : D.obj j₁ ⟶ s.pt ↦ ψ.toHom.toHom.app k a₁) (s.w f)).symm.trans
              (congrArg ((s.ι.app r).toHom.toHom.app k) hfg)).trans
              (congrArg (fun ψ : D.obj j₂ ⟶ s.pt ↦ ψ.toHom.toHom.app k a₂) (s.w g))))
        (fun k ↦ SModule.app_zero (s.ι.app _).toHom.toHom k)
        (fun h z ↦ _root_.Quotient.inductionOn z fun ⟨j, a⟩ ↦
          SModule.naturality (s.ι.app j).toHom.toHom h a)
      map_one := (s.ι.app _).toHom.map_one
      map_mul := fun {k ℓ} x y ↦ _root_.Quotient.inductionOn₂ x y fun ⟨j₁, a⟩ ⟨j₂, b⟩ ↦ by
        let m := IsFiltered.max j₁ j₂
        change (s.ι.app m).toHom.toHom.app (k * ℓ)
            ((D.obj m).toSAlgebra.mul
              ((D.map (IsFiltered.leftToMax j₁ j₂)).toHom.toHom.app k a)
              ((D.map (IsFiltered.rightToMax j₁ j₂)).toHom.toHom.app ℓ b)) =
          s.pt.toSAlgebra.mul ((s.ι.app j₁).toHom.toHom.app k a) ((s.ι.app j₂).toHom.toHom.app ℓ b)
        rw [(s.ι.app m).toHom.map_mul,
          ← congrArg (fun ψ : D.obj j₁ ⟶ s.pt ↦ ψ.toHom.toHom.app k a)
            (s.w (IsFiltered.leftToMax j₁ j₂)),
          ← congrArg (fun ψ : D.obj j₂ ⟶ s.pt ↦ ψ.toHom.toHom.app ℓ b)
            (s.w (IsFiltered.rightToMax j₁ j₂))]
        rfl }
    (SAlgebra.hom_ext fun k c ↦
      congrArg (fun ψ : K ⟶ s.pt.toSAlgebra ↦ ψ.toHom.app k c) (s.ι.app _).map_structure)
  fac _ _ := hom_ext fun _ _ ↦ rfl
  uniq s _ hm := hom_ext fun k z ↦ _root_.Quotient.inductionOn z fun ⟨j, a⟩ ↦
    congrArg (fun ψ : D.obj j ⟶ s.pt ↦ ψ.toHom.toHom.app k a) (hm j)

/-- Filtered colimit detection: a cocone over a filtered diagram
$D : J \longrightarrow \mathrm{CommSAlgebraOver}\;K$ is a colimit cocone whenever its image under
every `CommSAlgebraOver.levelFunctor K k` is a colimit cocone in `Type u`. -/
noncomputable def isColimitOfIsFilteredForallType (D : J ⥤ CommSAlgebraOver K)
    (c : Limits.Cocone D)
    (hc : ∀ k : ℕ, Limits.IsColimit ((levelFunctor K k).mapCocone c)) :
    Limits.IsColimit c := by
  let descFun : ∀ (s : Limits.Cocone D) (k : ℕ),
      c.pt.toSAlgebra.obj k → s.pt.toSAlgebra.obj k :=
    fun s k x ↦ (hc k).desc ((levelFunctor K k).mapCocone s) x
  have hfac : ∀ (s : Limits.Cocone D) (k : ℕ) (j : J) (a : (D.obj j).toSAlgebra.obj k),
      descFun s k ((c.ι.app j).toHom.toHom.app k a) = (s.ι.app j).toHom.toHom.app k a :=
    fun s k j a ↦ ConcreteCategory.congr_hom ((hc k).fac ((levelFunctor K k).mapCocone s) j) a
  exact
    { desc := fun s ↦ homMk
        { toHom := SModule.homMk (descFun s)
            (fun k ↦ by
              let j₀ : J := Classical.choice IsFiltered.nonempty
              have hz : (c.ι.app j₀).toHom.toHom.app k ((D.obj j₀).toSAlgebra.zero k) =
                  c.pt.toSAlgebra.zero k := SModule.app_zero (c.ι.app j₀).toHom.toHom k
              rw [← hz, hfac, SModule.app_zero]; rfl)
            (fun {k ℓ} h x ↦ by
              obtain ⟨j, (a : (D.obj j).toSAlgebra.obj k), rfl⟩ :=
                Limits.Types.jointly_surjective_of_isColimit (hc k) x
              have hnat : (c.ι.app j).toHom.toHom.app ℓ ((D.obj j).toSAlgebra.map h a) =
                  c.pt.toSAlgebra.map h ((c.ι.app j).toHom.toHom.app k a) :=
                SModule.naturality (c.ι.app j).toHom.toHom h a
              change descFun s ℓ (c.pt.toSAlgebra.map h ((c.ι.app j).toHom.toHom.app k a)) =
                s.pt.toSAlgebra.map h (descFun s k ((c.ι.app j).toHom.toHom.app k a))
              rw [← hnat, hfac, hfac, SModule.naturality]; rfl)
          map_one := by
            let j₀ : J := Classical.choice IsFiltered.nonempty
            have h1 : (c.ι.app j₀).toHom.toHom.app 1 (D.obj j₀).toSAlgebra.one =
                c.pt.toSAlgebra.one := (c.ι.app j₀).toHom.map_one
            change descFun s 1 c.pt.toSAlgebra.one = s.pt.toSAlgebra.one
            rw [← h1, hfac, (s.ι.app j₀).toHom.map_one]; rfl
          map_mul := fun {k ℓ} x y ↦ by
            obtain ⟨j₁, (a : (D.obj j₁).toSAlgebra.obj k), rfl⟩ :=
              Limits.Types.jointly_surjective_of_isColimit (hc k) x
            obtain ⟨j₂, (b : (D.obj j₂).toSAlgebra.obj ℓ), rfl⟩ :=
              Limits.Types.jointly_surjective_of_isColimit (hc ℓ) y
            let m := IsFiltered.max j₁ j₂
            let u₁ : j₁ ⟶ m := IsFiltered.leftToMax j₁ j₂
            let u₂ : j₂ ⟶ m := IsFiltered.rightToMax j₁ j₂
            have hx : (c.ι.app j₁).toHom.toHom.app k a =
                (c.ι.app m).toHom.toHom.app k ((D.map u₁).toHom.toHom.app k a) :=
              congrArg (fun ψ : D.obj j₁ ⟶ c.pt ↦ ψ.toHom.toHom.app k a) (c.w u₁).symm
            have hy : (c.ι.app j₂).toHom.toHom.app ℓ b =
                (c.ι.app m).toHom.toHom.app ℓ ((D.map u₂).toHom.toHom.app ℓ b) :=
              congrArg (fun ψ : D.obj j₂ ⟶ c.pt ↦ ψ.toHom.toHom.app ℓ b) (c.w u₂).symm
            change descFun s (k * ℓ) (c.pt.toSAlgebra.mul ((c.ι.app j₁).toHom.toHom.app k a)
                ((c.ι.app j₂).toHom.toHom.app ℓ b)) =
              s.pt.toSAlgebra.mul (descFun s k ((c.ι.app j₁).toHom.toHom.app k a))
                (descFun s ℓ ((c.ι.app j₂).toHom.toHom.app ℓ b))
            have hmul : (c.ι.app m).toHom.toHom.app (k * ℓ) ((D.obj m).toSAlgebra.mul
                  ((D.map u₁).toHom.toHom.app k a) ((D.map u₂).toHom.toHom.app ℓ b)) =
                c.pt.toSAlgebra.mul ((c.ι.app m).toHom.toHom.app k ((D.map u₁).toHom.toHom.app k a))
                  ((c.ι.app m).toHom.toHom.app ℓ ((D.map u₂).toHom.toHom.app ℓ b)) :=
              (c.ι.app m).toHom.map_mul _ _
            rw [hx, hy, ← hmul, hfac, hfac, hfac, (s.ι.app m).toHom.map_mul]; rfl }
        (SAlgebra.hom_ext fun k a ↦ by
          let j₀ : J := Classical.choice IsFiltered.nonempty
          have h1 : (c.ι.app j₀).toHom.toHom.app k ((D.obj j₀).structureHom.toHom.app k a) =
              c.pt.structureHom.toHom.app k a :=
            congrArg (fun ψ : K ⟶ c.pt.toSAlgebra ↦ ψ.toHom.app k a) (c.ι.app j₀).map_structure
          have h2 : (s.ι.app j₀).toHom.toHom.app k ((D.obj j₀).structureHom.toHom.app k a) =
              s.pt.structureHom.toHom.app k a :=
            congrArg (fun ψ : K ⟶ s.pt.toSAlgebra ↦ ψ.toHom.app k a) (s.ι.app j₀).map_structure
          change descFun s k (c.pt.structureHom.toHom.app k a) = s.pt.structureHom.toHom.app k a
          rw [← h1]
          exact (hfac s k j₀ ((D.obj j₀).structureHom.toHom.app k a)).trans h2)
      fac := fun s j ↦ hom_ext fun k a ↦ hfac s k j a
      uniq := fun s m hm ↦ hom_ext fun k x ↦ by
        obtain ⟨j, (a : (D.obj j).toSAlgebra.obj k), rfl⟩ :=
          Limits.Types.jointly_surjective_of_isColimit (hc k) x
        have hmj := congrArg (fun ψ : D.obj j ⟶ s.pt ↦ ψ.toHom.toHom.app k a) (hm j)
        exact hmj.trans (hfac s k j a).symm }

end FilteredColimit

end CommSAlgebraOver

end SegalGammaSet

end CommSAlgebraOverInfrastructure
