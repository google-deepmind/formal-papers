module

public import PaperLib.CategoryTheory.Functor.PolynomialFunctor.FreeMonad

/-!
# Dirichlet Tensor Product and Closed Structure on Polynomial Functors

This module develops the closed symmetric monoidal structure on polynomial functors given by the
identity polynomial `PaperLib.PFunctor.id`, the Dirichlet tensor product
`PaperLib.PFunctor.dirichlet`, and the internal hom `PaperLib.PFunctor.internalHom`, together with
the evaluation lens `PaperLib.PFunctor.internalHom.evalLens` and the tensor-hom currying
equivalence `PaperLib.PFunctor.Lens.curryEquiv`.

## Main declarations

- `PaperLib.PFunctor.id`, `PaperLib.PFunctor.idObjEquiv`: the identity polynomial functor `y`
  (`X ↦ X`).
- `PaperLib.PFunctor.dirichlet`, `PaperLib.PFunctor.Lens.dirichlet`,
  `PaperLib.PFunctor.Lens.dirichlet_id`, `PaperLib.PFunctor.Lens.dirichlet_comp`,
  `PaperLib.PFunctor.Lens.dirichletAssoc`, `PaperLib.PFunctor.Lens.dirichletLeftUnitor`,
  `PaperLib.PFunctor.Lens.dirichletRightUnitor`, `PaperLib.PFunctor.Lens.dirichletBraiding`: the
  Dirichlet tensor product on polynomials and lenses and its symmetric monoidal structural lenses.
- `PaperLib.PFunctor.internalHom`, `PaperLib.PFunctor.internalHom.evalLens`,
  `PaperLib.PFunctor.Lens.curryEquiv`: the internal hom `[Q, R]`, evaluation lens, and tensor-hom
  adjunction equivalence.

## References

* C. B. Aberlé, *Compositional Program Verification with Polynomial Functors in Dependent Type
  Theory*, arXiv:2604.01303 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.PFunctor

open _root_.PFunctor

universe u uA uB uC uD uE uF uG uH uI uJ uK uL v

section IdSection

/-- The identity polynomial functor `y` (`X ↦ X`), with a single position `PUnit.{u + 1}` and a
single direction `PUnit.{u + 1}`. -/
@[expose, implicit_reducible]
def id : _root_.PFunctor.{u, u} where
  A := PUnit.{u + 1}
  B _ := PUnit.{u + 1}

@[simp, grind =] lemma id_A : (PFunctor.id.{u}).A = PUnit.{u + 1} := rfl

@[simp, grind =] lemma id_B (a : PUnit.{u + 1}) : (PFunctor.id.{u}).B a = PUnit.{u + 1} := rfl

/-- Canonical equivalence `(PaperLib.PFunctor.id.{u}).Obj X ≃ X` identifying `PUnit`-indexed
families in `X` with elements of `X`. -/
@[expose]
def idObjEquiv (X : Type v) : (PFunctor.id.{u}).Obj X ≃ X where
  toFun x := Obj.snd x PUnit.unit
  invFun x := Obj.mk PUnit.unit (fun _ ↦ x)
  left_inv x := by
    rcases x with ⟨⟨⟩, f⟩
    rfl
  right_inv _ := rfl

@[simp, grind =] lemma idObjEquiv_apply {X : Type v} (x : (PFunctor.id.{u}).Obj X) :
    idObjEquiv.{u} X x = Obj.snd x PUnit.unit := rfl

@[simp, grind =] lemma idObjEquiv_symm_apply {X : Type v} (x : X) :
    (idObjEquiv.{u} X).symm x = Obj.mk PUnit.unit (fun _ ↦ x) := rfl

end IdSection

section DirichletSection

/-- Dirichlet tensor product `dirichlet P Q` of polynomials `P` and `Q`, with positions
`P.A × Q.A` and directions `P.B a × Q.B c`. -/
@[expose, implicit_reducible]
def dirichlet (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uD}) :
    _root_.PFunctor.{max uA uC, max uB uD} where
  A := P.A × Q.A
  B ac := P.B ac.1 × Q.B ac.2

@[simp, grind =] lemma dirichlet_A (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uD}) :
    (dirichlet P Q).A = (P.A × Q.A) := rfl

@[simp, grind =] lemma dirichlet_B (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uD})
    (a : P.A) (c : Q.A) : (dirichlet P Q).B (a, c) = (P.B a × Q.B c) := rfl

namespace Lens

/-- Dirichlet tensor product `f.dirichlet g` of lenses `f : Lens P₁ Q₁` and `g : Lens P₂ Q₂`. -/
@[expose]
def dirichlet {P₁ : _root_.PFunctor.{uA, uB}} {P₂ : _root_.PFunctor.{uC, uD}}
    {Q₁ : _root_.PFunctor.{uE, uF}} {Q₂ : _root_.PFunctor.{uG, uH}}
    (f : Lens P₁ Q₁) (g : Lens P₂ Q₂) :
    Lens (PFunctor.dirichlet P₁ P₂) (PFunctor.dirichlet Q₁ Q₂) where
  fwd ac := (f.fwd ac.1, g.fwd ac.2)
  bwd ac bd := (f.bwd ac.1 bd.1, g.bwd ac.2 bd.2)

@[simp, grind =] lemma dirichlet_fwd {P₁ : _root_.PFunctor.{uA, uB}}
    {P₂ : _root_.PFunctor.{uC, uD}} {Q₁ : _root_.PFunctor.{uE, uF}} {Q₂ : _root_.PFunctor.{uG, uH}}
    (f : Lens P₁ Q₁) (g : Lens P₂ Q₂) (a : P₁.A) (c : P₂.A) :
    (f.dirichlet g).fwd (a, c) = (f.fwd a, g.fwd c) := rfl

@[simp, grind =] lemma dirichlet_bwd {P₁ : _root_.PFunctor.{uA, uB}}
    {P₂ : _root_.PFunctor.{uC, uD}} {Q₁ : _root_.PFunctor.{uE, uF}} {Q₂ : _root_.PFunctor.{uG, uH}}
    (f : Lens P₁ Q₁) (g : Lens P₂ Q₂) (a : P₁.A) (c : P₂.A)
    (b : Q₁.B (f.fwd a)) (d : Q₂.B (g.fwd c)) :
    (f.dirichlet g).bwd (a, c) (b, d) = (f.bwd a b, g.bwd c d) := rfl

/-- Functoriality of `Lens.dirichlet` on identities. -/
@[simp, grind =] theorem dirichlet_id (P : _root_.PFunctor.{uA, uB})
    (Q : _root_.PFunctor.{uC, uD}) :
    (Lens.id P).dirichlet (Lens.id Q) = Lens.id (PFunctor.dirichlet P Q) := rfl

/-- Functoriality of `Lens.dirichlet` on compositions. -/
theorem dirichlet_comp {P₁ : _root_.PFunctor.{uA, uB}} {P₂ : _root_.PFunctor.{uC, uD}}
    {Q₁ : _root_.PFunctor.{uE, uF}} {Q₂ : _root_.PFunctor.{uG, uH}}
    {R₁ : _root_.PFunctor.{uI, uJ}} {R₂ : _root_.PFunctor.{uK, uL}}
    (g₁ : Lens Q₁ R₁) (g₂ : Lens Q₂ R₂) (f₁ : Lens P₁ Q₁) (f₂ : Lens P₂ Q₂) :
    (g₁.dirichlet g₂).comp (f₁.dirichlet f₂) = (g₁.comp f₁).dirichlet (g₂.comp f₂) := rfl

/-- Associator lens `(P ⊗ Q) ⊗ R ⇒ P ⊗ (Q ⊗ R)` for the Dirichlet tensor product. -/
@[expose]
def dirichletAssoc (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uD})
    (R : _root_.PFunctor.{uE, uF}) :
    Lens (PFunctor.dirichlet (PFunctor.dirichlet P Q) R)
      (PFunctor.dirichlet P (PFunctor.dirichlet Q R)) where
  fwd ace := (ace.1.1, (ace.1.2, ace.2))
  bwd _ bdf := ((bdf.1, bdf.2.1), bdf.2.2)

@[simp, grind =] lemma dirichletAssoc_fwd (P : _root_.PFunctor.{uA, uB})
    (Q : _root_.PFunctor.{uC, uD}) (R : _root_.PFunctor.{uE, uF}) (a : P.A) (c : Q.A) (e : R.A) :
    (dirichletAssoc P Q R).fwd ((a, c), e) = (a, (c, e)) := rfl

@[simp, grind =] lemma dirichletAssoc_bwd (P : _root_.PFunctor.{uA, uB})
    (Q : _root_.PFunctor.{uC, uD}) (R : _root_.PFunctor.{uE, uF}) (a : P.A) (c : Q.A) (e : R.A)
    (b : P.B a) (d : Q.B c) (f : R.B e) :
    (dirichletAssoc P Q R).bwd ((a, c), e) (b, (d, f)) = ((b, d), f) := rfl

/-- Left unitor lens `y ⊗ P ⇒ P` for the Dirichlet tensor product. -/
@[expose]
def dirichletLeftUnitor (P : _root_.PFunctor.{uA, uB}) :
    Lens (PFunctor.dirichlet PFunctor.id.{uC} P) P where
  fwd ua := ua.2
  bwd _ b := (PUnit.unit, b)

@[simp, grind =] lemma dirichletLeftUnitor_fwd (P : _root_.PFunctor.{uA, uB})
    (u : PUnit.{uC + 1}) (a : P.A) :
    (dirichletLeftUnitor.{uA, uB, uC} P).fwd (u, a) = a := rfl

@[simp, grind =] lemma dirichletLeftUnitor_bwd (P : _root_.PFunctor.{uA, uB})
    (u : PUnit.{uC + 1}) (a : P.A) (b : P.B a) :
    (dirichletLeftUnitor.{uA, uB, uC} P).bwd (u, a) b = (PUnit.unit, b) := rfl

/-- Right unitor lens `P ⊗ y ⇒ P` for the Dirichlet tensor product. -/
@[expose]
def dirichletRightUnitor (P : _root_.PFunctor.{uA, uB}) :
    Lens (PFunctor.dirichlet P PFunctor.id.{uC}) P where
  fwd au := au.1
  bwd _ b := (b, PUnit.unit)

@[simp, grind =] lemma dirichletRightUnitor_fwd (P : _root_.PFunctor.{uA, uB}) (a : P.A)
    (u : PUnit.{uC + 1}) : (dirichletRightUnitor.{uA, uB, uC} P).fwd (a, u) = a := rfl

@[simp, grind =] lemma dirichletRightUnitor_bwd (P : _root_.PFunctor.{uA, uB}) (a : P.A)
    (u : PUnit.{uC + 1}) (b : P.B a) :
    (dirichletRightUnitor.{uA, uB, uC} P).bwd (a, u) b = (b, PUnit.unit) := rfl

/-- Symmetry braiding lens `P ⊗ Q ⇒ Q ⊗ P` for the Dirichlet tensor product. -/
@[expose]
def dirichletBraiding (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uD}) :
    Lens (PFunctor.dirichlet P Q) (PFunctor.dirichlet Q P) where
  fwd ac := (ac.2, ac.1)
  bwd _ db := (db.2, db.1)

@[simp, grind =] lemma dirichletBraiding_fwd (P : _root_.PFunctor.{uA, uB})
    (Q : _root_.PFunctor.{uC, uD}) (a : P.A) (c : Q.A) :
    (dirichletBraiding P Q).fwd (a, c) = (c, a) := rfl

@[simp, grind =] lemma dirichletBraiding_bwd (P : _root_.PFunctor.{uA, uB})
    (Q : _root_.PFunctor.{uC, uD}) (a : P.A) (c : Q.A) (d : Q.B c) (b : P.B a) :
    (dirichletBraiding P Q).bwd (a, c) (d, b) = (b, d) := rfl

end Lens

end DirichletSection

section InternalHomSection

/-- Internal hom `internalHom Q R` (`[Q, R]`) with respect to the Dirichlet tensor product, having
positions `Lens Q R` and directions `Σ c : Q.A, R.B (φ.fwd c)`. -/
@[expose, implicit_reducible]
def internalHom (Q : _root_.PFunctor.{uC, uD}) (R : _root_.PFunctor.{uE, uF}) :
    _root_.PFunctor.{max uC uD uE uF, max uC uF} where
  A := Lens Q R
  B φ := Σ c : Q.A, R.B (φ.fwd c)

@[simp, grind =] lemma internalHom_A (Q : _root_.PFunctor.{uC, uD})
    (R : _root_.PFunctor.{uE, uF}) :
    (internalHom Q R).A = Lens Q R := rfl

@[simp, grind =] lemma internalHom_B (Q : _root_.PFunctor.{uC, uD}) (R : _root_.PFunctor.{uE, uF})
    (φ : Lens Q R) : (internalHom Q R).B φ = (Σ c : Q.A, R.B (φ.fwd c)) := rfl

namespace internalHom

/-- Evaluation lens `Q ⊗ [Q, R] ⇒ R` for the internal hom. -/
@[expose]
def evalLens (Q : _root_.PFunctor.{uC, uD}) (R : _root_.PFunctor.{uE, uF}) :
    Lens (dirichlet Q (internalHom Q R)) R where
  fwd cφ := cφ.2.fwd cφ.1
  bwd cφ r := (cφ.2.bwd cφ.1 r, ⟨cφ.1, r⟩)

@[simp, grind =] lemma evalLens_fwd (Q : _root_.PFunctor.{uC, uD}) (R : _root_.PFunctor.{uE, uF})
    (c : Q.A) (φ : Lens Q R) : (evalLens Q R).fwd (c, φ) = φ.fwd c := rfl

@[simp, grind =] lemma evalLens_bwd (Q : _root_.PFunctor.{uC, uD}) (R : _root_.PFunctor.{uE, uF})
    (c : Q.A) (φ : Lens Q R) (r : R.B (φ.fwd c)) :
    (evalLens Q R).bwd (c, φ) r = (φ.bwd c r, ⟨c, r⟩) := rfl

end internalHom

namespace Lens

/-- Tensor-hom adjunction equivalence
`Lens (PFunctor.dirichlet P Q) R ≃ Lens P (internalHom Q R)`. -/
@[expose]
def curryEquiv (P : _root_.PFunctor.{uA, uB}) (Q : _root_.PFunctor.{uC, uD})
    (R : _root_.PFunctor.{uE, uF}) :
    Lens (PFunctor.dirichlet P Q) R ≃ Lens P (internalHom Q R) where
  toFun f :=
    { fwd a :=
        { fwd c := f.fwd (a, c)
          bwd c r := (f.bwd (a, c) r).2 }
      bwd a cr := (f.bwd (a, cr.1) cr.2).1 }
  invFun g :=
    { fwd ac := (g.fwd ac.1).fwd ac.2
      bwd ac r := (g.bwd ac.1 ⟨ac.2, r⟩, (g.fwd ac.1).bwd ac.2 r) }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma curryEquiv_apply_fwd (P : _root_.PFunctor.{uA, uB})
    (Q : _root_.PFunctor.{uC, uD}) (R : _root_.PFunctor.{uE, uF})
    (f : Lens (PFunctor.dirichlet P Q) R) (a : P.A) :
    (curryEquiv P Q R f).fwd a =
      { fwd := fun c ↦ f.fwd (a, c), bwd := fun c r ↦ (f.bwd (a, c) r).2 } := rfl

@[simp, grind =] lemma curryEquiv_apply_bwd (P : _root_.PFunctor.{uA, uB})
    (Q : _root_.PFunctor.{uC, uD}) (R : _root_.PFunctor.{uE, uF})
    (f : Lens (PFunctor.dirichlet P Q) R) (a : P.A)
    (cr : Σ c : Q.A, R.B (f.fwd (a, c))) :
    (curryEquiv P Q R f).bwd a cr = (f.bwd (a, cr.1) cr.2).1 := rfl

@[simp, grind =] lemma curryEquiv_symm_fwd (P : _root_.PFunctor.{uA, uB})
    (Q : _root_.PFunctor.{uC, uD}) (R : _root_.PFunctor.{uE, uF})
    (g : Lens P (internalHom Q R)) (a : P.A) (c : Q.A) :
    ((curryEquiv P Q R).symm g).fwd (a, c) = (g.fwd a).fwd c := rfl

@[simp, grind =] lemma curryEquiv_symm_bwd (P : _root_.PFunctor.{uA, uB})
    (Q : _root_.PFunctor.{uC, uD}) (R : _root_.PFunctor.{uE, uF})
    (g : Lens P (internalHom Q R)) (a : P.A) (c : Q.A)
    (r : R.B ((g.fwd a).fwd c)) :
    ((curryEquiv P Q R).symm g).bwd (a, c) r =
      (g.bwd a ⟨c, r⟩, (g.fwd a).bwd c r) := rfl

end Lens

end InternalHomSection

end PaperLib.PFunctor
