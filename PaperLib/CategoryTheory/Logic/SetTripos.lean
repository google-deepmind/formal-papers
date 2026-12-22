module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Order.Category.BoolAlg

/-!
# Set-Based Triposes, Classicality, Mate Duality, and the Quantifier Adjoint Calculus

Formalizes the categorical and order-theoretic foundations of `Set`-based triposes
(Hyland–Johnstone–Pitts), natural isomorphisms of triposes, classicality and Peirce's law,
Frobenius reciprocity and Beck–Chevalley mate duality, and the covariant quantifier adjoint
calculus over `Type u` under standard Lean axioms.

## Main declarations

- **Reindexing, generic predicates, and `Set`-based triposes**:
  `SetTripos.reindex`, `SetTripos.reindex_def`, `SetTripos.reindex_apply`, `SetTripos.reindex_id`,
  `SetTripos.reindex_comp`, `SetTripos.IsGenericPredicate`, `SetTripos.isGenericPredicate_iff`,
  `CategoryTheory.IsSetTripos`, `SetTripos.existsMap`, `SetTripos.forallMap`,
  `SetTripos.galoisConnection_existsMap`, `SetTripos.galoisConnection_forallMap`,
  `SetTripos.existsMap_le_iff`, `SetTripos.le_forallMap_iff`,
  `SetTripos.existsMap_eq_of_galoisConnection`, `SetTripos.forallMap_eq_of_galoisConnection`,
  `SetTripos.existsMap_reindex_of_isPullback`, `SetTripos.forallMap_reindex_of_isPullback`,
  `SetTripos.genericObj`, `SetTripos.genericPred`, `SetTripos.isGenericPredicate_genericPred`.
- **Isomorphisms, classical triposes, and Beck–Chevalley mate duality**:
  `SetTripos.natIsoOfOrderIso`, `SetTripos.orderIsoOfNatIso`,
  `SetTripos.orderIsoOfNatIso_reindex`, `SetTripos.orderIsoOfNatIso_symm_reindex`,
  `CategoryTheory.IsSetTripos.of_iso`, `CategoryTheory.IsClassicalSetTripos`,
  `CategoryTheory.IsClassicalSetTripos.peirce`, `CategoryTheory.isClassicalSetTripos_iff_peirce`,
  `CategoryTheory.instIsClassicalSetTriposCompForget`, `SetTripos.boolNatIsoOfHeytIso`,
  `SetTripos.frobenius_iff_map_himp`, `SetTripos.exists_beckChevalley_iff_forall_beckChevalley`,
  `SetTripos.forall_pullback_exists_beckChevalley_iff_forall_beckChevalley`,
  `CategoryTheory.IsSetTripos.ofExistsBeckChevalley`.
- **Quantifier adjoint calculus**:
  `SetTripos.existsMap_id`, `SetTripos.existsMap_comp`, `SetTripos.forallMap_id`,
  `SetTripos.forallMap_comp`, `SetTripos.existsFunctor`, `SetTripos.forallFunctor`,
  `SetTripos.existsMap_sup`, `SetTripos.existsMap_bot`, `SetTripos.forallMap_inf`,
  `SetTripos.forallMap_top`, `SetTripos.existsMap_inf_reindex`,
  `SetTripos.forallMap_reindex_himp`, `SetTripos.existsMap_of_leftInverse_of_rightInverse`,
  `SetTripos.forallMap_of_leftInverse_of_rightInverse`,
  `SetTripos.existsMap_eq_forallMap_of_bijective`,
  `SetTripos.existsMap_reindex_of_hasRightInverse`,
  `SetTripos.forallMap_reindex_of_hasRightInverse`,
  `SetTripos.reindex_existsMap_of_hasLeftInverse`,
  `SetTripos.reindex_forallMap_of_hasLeftInverse`,
  `SetTripos.iso_hom_existsMap`, `SetTripos.iso_hom_forallMap`.

## References

* Alexandre Miquel, *Implicative algebras II: completeness w.r.t. Set-based triposes*,
  arXiv:2011.09085 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u

open CategoryTheory Opposite

/-! ### Reindexing, Generic Predicates, and `Set`-Based Triposes -/

namespace SetTripos

/-- Reindexing Heyting algebra homomorphism `f* : P(Y) → P(X)` induced by `f : X → Y` and
`P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}`. -/
@[expose]
def reindex (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {X Y : Type u} (f : X → Y) :
    HeytingHom (P.obj (op Y)) (P.obj (op X)) :=
  (P.map (TypeCat.ofHom f).op).hom

/-- Definitional unfolding of `SetTripos.reindex`. -/
theorem reindex_def (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {X Y : Type u} (f : X → Y) :
    reindex P f = (P.map (TypeCat.ofHom f).op).hom := rfl

/-- Pointwise evaluation of `SetTripos.reindex` on `q : P.obj (op Y)`. -/
theorem reindex_apply (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {X Y : Type u}
    (f : X → Y) (q : P.obj (op Y)) : reindex P f q = (P.map (TypeCat.ofHom f).op) q := rfl

/-- Reindexing along the identity map is the identity on every fiber. -/
@[simp, grind =]
theorem reindex_id (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) (X : Type u) (p : P.obj (op X)) :
    reindex P id p = p := by
  have hid : (TypeCat.ofHom (id : X → X)).op = 𝟙 (op X) := rfl
  change (P.map (TypeCat.ofHom id).op) p = p
  rw [hid, P.map_id]; rfl

/-- Contravariant functoriality of reindexing along composable functions `f` and `g`. -/
@[simp, grind =]
theorem reindex_comp (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {X Y Z : Type u}
    (f : X → Y) (g : Y → Z) (r : P.obj (op Z)) :
    reindex P (g ∘ f) r = reindex P f (reindex P g r) := by
  have hcomp : (TypeCat.ofHom (g ∘ f)).op = (TypeCat.ofHom g).op ≫ (TypeCat.ofHom f).op := rfl
  change (P.map (TypeCat.ofHom (g ∘ f)).op) r =
    (P.map (TypeCat.ofHom f).op) ((P.map (TypeCat.ofHom g).op) r)
  rw [hcomp, P.map_comp]; rfl

/-- Predicate stating that `tr ∈ P(Sigma)` is a generic predicate for `P`: every element of `P(X)`
is obtained by reindexing `tr` along some classifying function `σ : X → Sigma`. -/
@[expose]
def IsGenericPredicate (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {Sigma : Type u}
    (tr : P.obj (op Sigma)) : Prop :=
  ∀ X : Type u, Function.Surjective (fun σ : X → Sigma ↦ reindex P σ tr)

@[simp, grind =]
theorem isGenericPredicate_iff (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) {Sigma : Type u}
    (tr : P.obj (op Sigma)) :
    IsGenericPredicate P tr ↔
      ∀ (X : Type u) (p : P.obj (op X)), ∃ σ : X → Sigma, reindex P σ tr = p := Iff.rfl

end SetTripos

namespace CategoryTheory

/-- A `Set`-based tripos (Hyland–Johnstone–Pitts): a contravariant functor
`P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}` whose reindexing homomorphisms admit left (`∃_f`) and right (`∀_f`)
monotone adjoints satisfying Beck–Chevalley commutation along every pullback square in `Type u`,
together with a generic predicate. -/
class IsSetTripos (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) : Prop where
  /-- Existence of left (`∃_f`) and right (`∀_f`) monotone adjoints to reindexing `P(f)`. -/
  hasAdjoints : ∀ {X Y : Type u} (f : X → Y),
    (∃ ex : P.obj (op X) →o P.obj (op Y), GaloisConnection ex (SetTripos.reindex P f)) ∧
    (∃ fa : P.obj (op X) →o P.obj (op Y), GaloisConnection (SetTripos.reindex P f) fa)
  /-- Beck–Chevalley commutation along every pullback square in `Type u`. -/
  beckChevalley : ∀ {W X₁ X₂ Y : Type u} (f₁ : W → X₁) (f₂ : W → X₂) (g₁ : X₁ → Y) (g₂ : X₂ → Y),
    IsPullback (TypeCat.ofHom f₁) (TypeCat.ofHom f₂) (TypeCat.ofHom g₁) (TypeCat.ofHom g₂) →
    (∀ (ex₁ : P.obj (op W) →o P.obj (op X₁)) (ex₂ : P.obj (op X₂) →o P.obj (op Y)),
      GaloisConnection ex₁ (SetTripos.reindex P f₁) →
      GaloisConnection ex₂ (SetTripos.reindex P g₂) →
      ∀ p, ex₁ (SetTripos.reindex P f₂ p) = SetTripos.reindex P g₁ (ex₂ p)) ∧
    (∀ (fa₁ : P.obj (op W) →o P.obj (op X₁)) (fa₂ : P.obj (op X₂) →o P.obj (op Y)),
      GaloisConnection (SetTripos.reindex P f₁) fa₁ →
      GaloisConnection (SetTripos.reindex P g₂) fa₂ →
      ∀ p, fa₁ (SetTripos.reindex P f₂ p) = SetTripos.reindex P g₁ (fa₂ p))
  /-- Existence of a generic predicate `tr ∈ P(Sigma)`. -/
  hasGenericPredicate : ∃ (Sigma : Type u) (tr : P.obj (op Sigma)),
    SetTripos.IsGenericPredicate P tr

end CategoryTheory

namespace SetTripos

section TriposAccessors

variable (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) [IsSetTripos P]

/-- Existential quantification `∃_f : P(X) →o P(Y)`, left monotone adjoint to `reindex P f`. -/
noncomputable def existsMap {X Y : Type u} (f : X → Y) : P.obj (op X) →o P.obj (op Y) :=
  (IsSetTripos.hasAdjoints (P := P) f).1.choose

/-- Universal quantification `∀_f : P(X) →o P(Y)`, right monotone adjoint to `reindex P f`. -/
noncomputable def forallMap {X Y : Type u} (f : X → Y) : P.obj (op X) →o P.obj (op Y) :=
  (IsSetTripos.hasAdjoints (P := P) f).2.choose

/-- Left-adjointness of `existsMap P f` to `reindex P f`. -/
theorem galoisConnection_existsMap {X Y : Type u} (f : X → Y) :
    GaloisConnection (existsMap P f) (reindex P f) :=
  (IsSetTripos.hasAdjoints (P := P) f).1.choose_spec

/-- Right-adjointness of `forallMap P f` to `reindex P f`. -/
theorem galoisConnection_forallMap {X Y : Type u} (f : X → Y) :
    GaloisConnection (reindex P f) (forallMap P f) :=
  (IsSetTripos.hasAdjoints (P := P) f).2.choose_spec

@[simp, grind =]
theorem existsMap_le_iff {X Y : Type u} (f : X → Y) {p : P.obj (op X)} {q : P.obj (op Y)} :
    existsMap P f p ≤ q ↔ p ≤ reindex P f q :=
  galoisConnection_existsMap P f p q

@[simp, grind =]
theorem le_forallMap_iff {X Y : Type u} (f : X → Y) {q : P.obj (op Y)} {p : P.obj (op X)} :
    q ≤ forallMap P f p ↔ reindex P f q ≤ p :=
  (galoisConnection_forallMap P f q p).symm

/-- Any left monotone adjoint to `reindex P f` equals `existsMap P f`. -/
theorem existsMap_eq_of_galoisConnection {X Y : Type u} (f : X → Y)
    (ex : P.obj (op X) →o P.obj (op Y)) (hex : GaloisConnection ex (reindex P f)) :
    existsMap P f = ex := by
  ext p
  exact le_antisymm ((existsMap_le_iff P f).mpr (hex.le_u_l p))
    ((hex p (existsMap P f p)).mpr ((galoisConnection_existsMap P f).le_u_l p))

/-- Any right monotone adjoint to `reindex P f` equals `forallMap P f`. -/
theorem forallMap_eq_of_galoisConnection {X Y : Type u} (f : X → Y)
    (fa : P.obj (op X) →o P.obj (op Y)) (hfa : GaloisConnection (reindex P f) fa) :
    forallMap P f = fa := by
  ext p
  exact le_antisymm ((hfa (forallMap P f p) p).mp ((galoisConnection_forallMap P f).l_u_le p))
    ((le_forallMap_iff P f).mpr (hfa.l_u_le p))

/-- Existential Beck–Chevalley identity along a pullback square in `Type u`. -/
theorem existsMap_reindex_of_isPullback {W X₁ X₂ Y : Type u}
    (f₁ : W → X₁) (f₂ : W → X₂) (g₁ : X₁ → Y) (g₂ : X₂ → Y)
    (hpb : IsPullback (TypeCat.ofHom f₁) (TypeCat.ofHom f₂) (TypeCat.ofHom g₁) (TypeCat.ofHom g₂))
    (p : P.obj (op X₂)) :
    existsMap P f₁ (reindex P f₂ p) = reindex P g₁ (existsMap P g₂ p) :=
  (IsSetTripos.beckChevalley (P := P) f₁ f₂ g₁ g₂ hpb).1 (existsMap P f₁) (existsMap P g₂)
    (galoisConnection_existsMap P f₁) (galoisConnection_existsMap P g₂) p

/-- Universal Beck–Chevalley identity along a pullback square in `Type u`. -/
theorem forallMap_reindex_of_isPullback {W X₁ X₂ Y : Type u}
    (f₁ : W → X₁) (f₂ : W → X₂) (g₁ : X₁ → Y) (g₂ : X₂ → Y)
    (hpb : IsPullback (TypeCat.ofHom f₁) (TypeCat.ofHom f₂) (TypeCat.ofHom g₁) (TypeCat.ofHom g₂))
    (p : P.obj (op X₂)) :
    forallMap P f₁ (reindex P f₂ p) = reindex P g₁ (forallMap P g₂ p) :=
  (IsSetTripos.beckChevalley (P := P) f₁ f₂ g₁ g₂ hpb).2 (forallMap P f₁) (forallMap P g₂)
    (galoisConnection_forallMap P f₁) (galoisConnection_forallMap P g₂) p

/-- A chosen classifying type `Sigma : Type u` supporting a generic predicate of `P`. -/
@[expose]
noncomputable def genericObj : Type u := (IsSetTripos.hasGenericPredicate (P := P)).choose

/-- Definitional unfolding of `SetTripos.genericObj`. -/
theorem genericObj_def :
    genericObj P = (IsSetTripos.hasGenericPredicate (P := P)).choose := rfl

/-- A chosen generic predicate `tr ∈ P(genericObj P)` of `P`. -/
@[expose]
noncomputable def genericPred : P.obj (op (genericObj P)) :=
  (IsSetTripos.hasGenericPredicate (P := P)).choose_spec.choose

/-- Definitional unfolding of `SetTripos.genericPred`. -/
theorem genericPred_def :
    genericPred P = (IsSetTripos.hasGenericPredicate (P := P)).choose_spec.choose := rfl

/-- The chosen predicate `genericPred P` is a generic predicate for `P`. -/
theorem isGenericPredicate_genericPred : IsGenericPredicate P (genericPred P) :=
  (IsSetTripos.hasGenericPredicate (P := P)).choose_spec.choose_spec

end TriposAccessors

/-! ### Isomorphisms, Classical Triposes, and Beck–Chevalley Mate Duality -/

/-- Construct a natural isomorphism `P ≅ P'` of `HeytAlg`-valued contravariant functors from a
family of fiberwise order isomorphisms commuting with reindexing. -/
@[expose]
def natIsoOfOrderIso {P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}}
    (e : ∀ X : Type u, P.obj (op X) ≃o P'.obj (op X))
    (he : ∀ {X Y : Type u} (f : X → Y) (q : P.obj (op Y)),
      e X (reindex P f q) = reindex P' f (e Y q)) : P ≅ P' :=
  NatIso.ofComponents (fun X ↦ HeytAlg.Iso.mk (e (unop X))) fun f ↦ by
    ext q; exact he f.unop.hom q

@[simp]
theorem natIsoOfOrderIso_hom_app_apply {P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}}
    (e : ∀ X : Type u, P.obj (op X) ≃o P'.obj (op X))
    (he : ∀ {X Y : Type u} (f : X → Y) (q : P.obj (op Y)),
      e X (reindex P f q) = reindex P' f (e Y q)) (X : Type u) (p : P.obj (op X)) :
    (natIsoOfOrderIso e he).hom.app (op X) p = e X p := by rfl

@[simp]
theorem natIsoOfOrderIso_inv_app_apply {P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}}
    (e : ∀ X : Type u, P.obj (op X) ≃o P'.obj (op X))
    (he : ∀ {X Y : Type u} (f : X → Y) (q : P.obj (op Y)),
      e X (reindex P f q) = reindex P' f (e Y q)) (X : Type u) (p : P'.obj (op X)) :
    (natIsoOfOrderIso e he).inv.app (op X) p = (e X).symm p := by rfl

/-- Fiberwise order isomorphism induced by a natural isomorphism `φ : P ≅ P'`. -/
def orderIsoOfNatIso {P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} (φ : P ≅ P') (X : Type u) :
    P.obj (op X) ≃o P'.obj (op X) where
  toFun := φ.hom.app (op X)
  invFun := φ.inv.app (op X)
  left_inv p := HeytAlg.inv_hom_apply (φ.app (op X)) p
  right_inv p := HeytAlg.hom_inv_apply (φ.app (op X)) p
  map_rel_iff' {a b} :=
    ⟨fun h ↦ by
      have h' : (φ.app (op X)).inv ((φ.app (op X)).hom a) ≤
          (φ.app (op X)).inv ((φ.app (op X)).hom b) :=
        OrderHomClass.monotone (φ.inv.app (op X)).hom h
      rwa [HeytAlg.inv_hom_apply (φ.app (op X)), HeytAlg.inv_hom_apply (φ.app (op X))] at h',
     fun h ↦ OrderHomClass.monotone (φ.hom.app (op X)).hom h⟩

@[simp]
theorem orderIsoOfNatIso_apply {P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} (φ : P ≅ P')
    (X : Type u) (p : P.obj (op X)) : orderIsoOfNatIso φ X p = φ.hom.app (op X) p := by rfl

@[simp]
theorem orderIsoOfNatIso_symm_apply {P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} (φ : P ≅ P')
    (X : Type u) (p : P'.obj (op X)) :
    (orderIsoOfNatIso φ X).symm p = φ.inv.app (op X) p := by rfl

/-- Naturality of `SetTripos.orderIsoOfNatIso` with respect to reindexing along `f : X → Y`. -/
theorem orderIsoOfNatIso_reindex {P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} (φ : P ≅ P')
    {X Y : Type u} (f : X → Y) (q : P.obj (op Y)) :
    orderIsoOfNatIso φ X (reindex P f q) = reindex P' f (orderIsoOfNatIso φ Y q) :=
  ConcreteCategory.congr_hom (φ.hom.naturality (TypeCat.ofHom f).op) q

/-- Naturality of `(SetTripos.orderIsoOfNatIso φ _).symm` with respect to reindexing. -/
theorem orderIsoOfNatIso_symm_reindex {P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} (φ : P ≅ P')
    {X Y : Type u} (f : X → Y) (q : P'.obj (op Y)) :
    (orderIsoOfNatIso φ X).symm (reindex P' f q) = reindex P f ((orderIsoOfNatIso φ Y).symm q) :=
  orderIsoOfNatIso_reindex φ.symm f q

end SetTripos

/-! ### Frobenius Reciprocity and Beck–Chevalley Mate Duality -/

namespace SetTripos

/-- For a monotone map `f_star : H₂ →o H₁` between Heyting algebras with a left adjoint
`ex ⊣ f_star`, Frobenius reciprocity `ex (p ⊓ f_star q) = ex p ⊓ q` holds for all `p, q` if and
only if `f_star` preserves Heyting implication. -/
theorem frobenius_iff_map_himp {H₁ H₂ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    {ex : H₁ →o H₂} {f_star : H₂ →o H₁} (hex : GaloisConnection ex f_star) :
    (∀ (p : H₁) (q : H₂), ex (p ⊓ f_star q) = ex p ⊓ q) ↔
      (∀ q r : H₂, f_star (q ⇨ r) = f_star q ⇨ f_star r) := by
  refine ⟨fun hfrob q r ↦ le_antisymm ?_ ?_, fun hhimp p q ↦ eq_of_forall_ge_iff fun r ↦ ?_⟩
  · rw [le_himp_iff, ← hex.u_inf]; exact f_star.monotone himp_inf_le
  · rw [← hex (f_star q ⇨ f_star r) (q ⇨ r), le_himp_iff, ← hfrob]
    exact (hex _ r).mpr himp_inf_le
  · rw [hex, ← le_himp_iff, ← hhimp, ← hex, le_himp_iff]

/-- Mate duality for a commutative square of monotone reindexing maps with adjoints: existential
Beck–Chevalley on `(f₁, f₂, g₁, g₂)` holds if and only if universal Beck–Chevalley holds on the
transposed square `(f₂, f₁, g₂, g₁)`. -/
theorem exists_beckChevalley_iff_forall_beckChevalley
    {A B C D : Type*} [PartialOrder A] [PartialOrder B] [PartialOrder C] [PartialOrder D]
    {f₁s : B →o A} {f₂s : C →o A} {g₁s : D →o B} {g₂s : D →o C}
    {ex_f₁ : A →o B} {ex_g₂ : C →o D} {fa_f₂ : A →o C} {fa_g₁ : B →o D}
    (hex₁ : GaloisConnection ex_f₁ f₁s) (hex₂ : GaloisConnection ex_g₂ g₂s)
    (hfa₂ : GaloisConnection f₂s fa_f₂) (hfa₁ : GaloisConnection g₁s fa_g₁) :
    (∀ p : C, ex_f₁ (f₂s p) = g₁s (ex_g₂ p)) ↔
      (∀ q : B, fa_f₂ (f₁s q) = g₂s (fa_g₁ q)) := by
  refine ⟨fun hexBC q ↦ eq_of_forall_le_iff fun p ↦ ?_,
    fun hfaBC p ↦ eq_of_forall_ge_iff fun q ↦ ?_⟩
  · rw [← hfa₂, ← hex₁, hexBC p, hfa₁, hex₂]
  · rw [hex₁, hfa₂, hfaBC q, ← hex₂, ← hfa₁]

/-- Over all pullback squares in `Type u`, existential Beck–Chevalley holds for a functor
`P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}` with quantifier adjoints if and only if universal Beck–Chevalley
holds for all pullback squares. -/
theorem forall_pullback_exists_beckChevalley_iff_forall_beckChevalley
    (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u})
    (hadj : ∀ {X Y : Type u} (f : X → Y),
      (∃ ex : P.obj (op X) →o P.obj (op Y), GaloisConnection ex (reindex P f)) ∧
      (∃ fa : P.obj (op X) →o P.obj (op Y), GaloisConnection (reindex P f) fa)) :
    (∀ {W X₁ X₂ Y : Type u} (f₁ : W → X₁) (f₂ : W → X₂) (g₁ : X₁ → Y) (g₂ : X₂ → Y),
      IsPullback (TypeCat.ofHom f₁) (TypeCat.ofHom f₂) (TypeCat.ofHom g₁) (TypeCat.ofHom g₂) →
      ∀ (ex₁ : P.obj (op W) →o P.obj (op X₁)) (ex₂ : P.obj (op X₂) →o P.obj (op Y)),
        GaloisConnection ex₁ (reindex P f₁) → GaloisConnection ex₂ (reindex P g₂) →
        ∀ p, ex₁ (reindex P f₂ p) = reindex P g₁ (ex₂ p)) ↔
    (∀ {W X₁ X₂ Y : Type u} (f₁ : W → X₁) (f₂ : W → X₂) (g₁ : X₁ → Y) (g₂ : X₂ → Y),
      IsPullback (TypeCat.ofHom f₁) (TypeCat.ofHom f₂) (TypeCat.ofHom g₁) (TypeCat.ofHom g₂) →
      ∀ (fa₁ : P.obj (op W) →o P.obj (op X₁)) (fa₂ : P.obj (op X₂) →o P.obj (op Y)),
        GaloisConnection (reindex P f₁) fa₁ → GaloisConnection (reindex P g₂) fa₂ →
        ∀ p, fa₁ (reindex P f₂ p) = reindex P g₁ (fa₂ p)) := by
  constructor
  · intro hexAll W X₁ X₂ Y f₁ f₂ g₁ g₂ hpb fa₁ fa₂ hfa₁ hfa₂ q
    obtain ⟨ex₂, hex₂⟩ := (hadj f₂).1
    obtain ⟨ex₁, hex₁⟩ := (hadj g₁).1
    exact (exists_beckChevalley_iff_forall_beckChevalley
      (f₁s := OrderHom.ofClass (reindex P f₂)) (f₂s := OrderHom.ofClass (reindex P f₁))
      (g₁s := OrderHom.ofClass (reindex P g₂)) (g₂s := OrderHom.ofClass (reindex P g₁))
      hex₂ hex₁ hfa₁ hfa₂).mp (hexAll f₂ f₁ g₂ g₁ hpb.flip ex₂ ex₁ hex₂ hex₁) q
  · intro hfaAll W X₁ X₂ Y f₁ f₂ g₁ g₂ hpb ex₁ ex₂ hex₁ hex₂ p
    obtain ⟨fa₂, hfa₂⟩ := (hadj f₂).2
    obtain ⟨fa₁, hfa₁⟩ := (hadj g₁).2
    exact (exists_beckChevalley_iff_forall_beckChevalley
      (f₁s := OrderHom.ofClass (reindex P f₁)) (f₂s := OrderHom.ofClass (reindex P f₂))
      (g₁s := OrderHom.ofClass (reindex P g₁)) (g₂s := OrderHom.ofClass (reindex P g₂))
      hex₁ hex₂ hfa₂ hfa₁).mpr (hfaAll f₂ f₁ g₂ g₁ hpb.flip fa₂ fa₁ hfa₂ hfa₁) p

end SetTripos

namespace CategoryTheory

/-- Construct `IsSetTripos P` from quantifier adjoints, existential Beck–Chevalley alone (deducing
universal Beck–Chevalley by mate duality), and existence of a generic predicate. -/
theorem IsSetTripos.ofExistsBeckChevalley (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u})
    (hasAdjoints : ∀ {X Y : Type u} (f : X → Y),
      (∃ ex : P.obj (op X) →o P.obj (op Y), GaloisConnection ex (SetTripos.reindex P f)) ∧
      (∃ fa : P.obj (op X) →o P.obj (op Y), GaloisConnection (SetTripos.reindex P f) fa))
    (existsBeckChevalley : ∀ {W X₁ X₂ Y : Type u} (f₁ : W → X₁) (f₂ : W → X₂)
        (g₁ : X₁ → Y) (g₂ : X₂ → Y),
      IsPullback (TypeCat.ofHom f₁) (TypeCat.ofHom f₂) (TypeCat.ofHom g₁) (TypeCat.ofHom g₂) →
      ∀ (ex₁ : P.obj (op W) →o P.obj (op X₁)) (ex₂ : P.obj (op X₂) →o P.obj (op Y)),
        GaloisConnection ex₁ (SetTripos.reindex P f₁) →
        GaloisConnection ex₂ (SetTripos.reindex P g₂) →
        ∀ p, ex₁ (SetTripos.reindex P f₂ p) = SetTripos.reindex P g₁ (ex₂ p))
    (hasGenericPredicate : ∃ (Sigma : Type u) (tr : P.obj (op Sigma)),
      SetTripos.IsGenericPredicate P tr) :
    IsSetTripos P where
  hasAdjoints := hasAdjoints
  beckChevalley f₁ f₂ g₁ g₂ hpb :=
    ⟨existsBeckChevalley f₁ f₂ g₁ g₂ hpb,
      (SetTripos.forall_pullback_exists_beckChevalley_iff_forall_beckChevalley P hasAdjoints).mp
        existsBeckChevalley f₁ f₂ g₁ g₂ hpb⟩
  hasGenericPredicate := hasGenericPredicate

/-- Transfer the `IsSetTripos` property across a natural isomorphism `φ : P ≅ P'`. -/
theorem IsSetTripos.of_iso {P P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P] (φ : P ≅ P') :
    IsSetTripos P' := by
  refine IsSetTripos.ofExistsBeckChevalley P' ?_ ?_ ?_
  · intro X Y f
    let eX := SetTripos.orderIsoOfNatIso φ X
    let eY := SetTripos.orderIsoOfNatIso φ Y
    refine ⟨⟨(OrderHom.ofClass eY).comp
        ((SetTripos.existsMap P f).comp (OrderHom.ofClass eX.symm)), fun p' q' ↦ ?_⟩,
      ⟨(OrderHom.ofClass eY).comp
        ((SetTripos.forallMap P f).comp (OrderHom.ofClass eX.symm)), fun q' p' ↦ ?_⟩⟩
    · change eY (SetTripos.existsMap P f (eX.symm p')) ≤ q' ↔ p' ≤ SetTripos.reindex P' f q'
      rw [← eY.symm.le_iff_le, eY.symm_apply_apply, SetTripos.existsMap_le_iff P f,
        ← SetTripos.orderIsoOfNatIso_symm_reindex φ f q', eX.symm.le_iff_le]
    · change SetTripos.reindex P' f q' ≤ p' ↔ q' ≤ eY (SetTripos.forallMap P f (eX.symm p'))
      rw [← eX.symm.le_iff_le, SetTripos.orderIsoOfNatIso_symm_reindex φ f q',
        ← SetTripos.le_forallMap_iff P f, ← eY.symm.le_iff_le, eY.symm_apply_apply]
  · intro W X₁ X₂ Y f₁ f₂ g₁ g₂ hpb ex₁ ex₂ hex₁ hex₂ p'
    let eW := SetTripos.orderIsoOfNatIso φ W
    let eX₁ := SetTripos.orderIsoOfNatIso φ X₁
    let eX₂ := SetTripos.orderIsoOfNatIso φ X₂
    let eY := SetTripos.orderIsoOfNatIso φ Y
    let ex₁' := (OrderHom.ofClass eX₁.symm).comp (ex₁.comp (OrderHom.ofClass eW))
    let ex₂' := (OrderHom.ofClass eY.symm).comp (ex₂.comp (OrderHom.ofClass eX₂))
    have hex₁' : GaloisConnection ex₁' (SetTripos.reindex P f₁) := fun p q ↦ by
      change eX₁.symm (ex₁ (eW p)) ≤ q ↔ p ≤ SetTripos.reindex P f₁ q
      rw [← eX₁.le_iff_le, eX₁.apply_symm_apply, hex₁ (eW p) (eX₁ q),
        ← SetTripos.orderIsoOfNatIso_reindex φ f₁ q, eW.le_iff_le]
    have hex₂' : GaloisConnection ex₂' (SetTripos.reindex P g₂) := fun p q ↦ by
      change eY.symm (ex₂ (eX₂ p)) ≤ q ↔ p ≤ SetTripos.reindex P g₂ q
      rw [← eY.le_iff_le, eY.apply_symm_apply, hex₂ (eX₂ p) (eY q),
        ← SetTripos.orderIsoOfNatIso_reindex φ g₂ q, eX₂.le_iff_le]
    have hbc := congrArg eX₁ ((IsSetTripos.beckChevalley (P := P) f₁ f₂ g₁ g₂ hpb).1
      ex₁' ex₂' hex₁' hex₂' (eX₂.symm p'))
    change eX₁ (eX₁.symm (ex₁ (eW (SetTripos.reindex P f₂ (eX₂.symm p'))))) =
      eX₁ (SetTripos.reindex P g₁ (eY.symm (ex₂ (eX₂ (eX₂.symm p'))))) at hbc
    rwa [eX₁.apply_symm_apply, SetTripos.orderIsoOfNatIso_reindex φ f₂, eX₂.apply_symm_apply,
      SetTripos.orderIsoOfNatIso_reindex φ g₁, eY.apply_symm_apply] at hbc
  · refine ⟨SetTripos.genericObj P,
      SetTripos.orderIsoOfNatIso φ (SetTripos.genericObj P) (SetTripos.genericPred P),
      fun X p' ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := SetTripos.isGenericPredicate_genericPred P X
      ((SetTripos.orderIsoOfNatIso φ X).symm p')
    refine ⟨σ, ?_⟩
    change SetTripos.reindex P' σ
      (SetTripos.orderIsoOfNatIso φ (SetTripos.genericObj P) (SetTripos.genericPred P)) = p'
    have hσ' : SetTripos.reindex P σ (SetTripos.genericPred P) =
        (SetTripos.orderIsoOfNatIso φ X).symm p' := hσ
    rw [← SetTripos.orderIsoOfNatIso_reindex φ σ, hσ',
      (SetTripos.orderIsoOfNatIso φ X).apply_symm_apply]

/-- A `Set`-based tripos `P` is classical when every fiber `P(X)` satisfies excluded middle
`p ⊔ pᶜ = ⊤` (equivalently, every fiber is a Boolean algebra). -/
class IsClassicalSetTripos (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) [IsSetTripos P] : Prop where
  /-- Excluded middle in every fiber `P(X)`. -/
  sup_compl_eq_top : ∀ (X : Type u) (p : P.obj (op X)), p ⊔ pᶜ = ⊤

/-- Peirce's law `((p ⇨ q) ⇨ p) ⇨ p = ⊤` holds in all fibers of a classical `Set`-based tripos. -/
theorem IsClassicalSetTripos.peirce (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) [IsSetTripos P]
    [IsClassicalSetTripos P] (X : Type u) (p q : P.obj (op X)) :
    ((p ⇨ q) ⇨ p) ⇨ p = ⊤ := by
  rw [eq_top_iff, le_himp_iff, top_inf_eq]
  have h1 : ((p ⇨ q) ⇨ p) ⊓ (p ⊔ pᶜ) = ((p ⇨ q) ⇨ p) := by
    rw [IsClassicalSetTripos.sup_compl_eq_top (P := P) X p, inf_top_eq]
  rw [← h1, inf_sup_left]
  refine sup_le inf_le_right (le_trans (inf_le_inf_left _ ?_) himp_inf_le)
  rw [le_himp_iff, inf_comm, inf_compl_eq_bot]; exact bot_le

/-- A `Set`-based tripos is classical if and only if Peirce's law holds in every fiber. -/
theorem isClassicalSetTripos_iff_peirce (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) [IsSetTripos P] :
    IsClassicalSetTripos P ↔
      ∀ (X : Type u) (p q : P.obj (op X)), ((p ⇨ q) ⇨ p) ⇨ p = ⊤ :=
  ⟨fun _ ↦ IsClassicalSetTripos.peirce P, fun hpeirce ↦ ⟨fun X p ↦ by
    have hp := hpeirce X (p ⊔ pᶜ) ⊥
    have hcomp : (p ⊔ pᶜ) ⇨ (⊥ : P.obj (op X)) = ⊥ := by
      rw [himp_bot, compl_sup]; exact inf_compl_eq_bot
    rw [eq_top_iff, le_himp_iff, top_inf_eq, hcomp, bot_himp] at hp
    exact eq_top_iff.mpr hp⟩⟩

/-- Any `Set`-based tripos factoring through `BoolAlg` via `forget₂ BoolAlg HeytAlg` is
classical. -/
instance instIsClassicalSetTriposCompForget (P_B : (Type u)ᵒᵖ ⥤ BoolAlg.{u})
    [IsSetTripos (P_B ⋙ forget₂ BoolAlg HeytAlg)] :
    IsClassicalSetTripos (P_B ⋙ forget₂ BoolAlg HeytAlg) where
  sup_compl_eq_top X p := sup_compl_eq_top (α := P_B.obj (op X)) (x := p)

end CategoryTheory

namespace SetTripos

/-- Lift a natural isomorphism between `BoolAlg`-valued functors post-composed with
`forget₂ BoolAlg HeytAlg` back to a natural isomorphism in `(Type u)ᵒᵖ ⥤ BoolAlg.{u}`. -/
@[expose]
def boolNatIsoOfHeytIso {P_B P_B' : (Type u)ᵒᵖ ⥤ BoolAlg.{u}}
    (φ : P_B ⋙ forget₂ BoolAlg HeytAlg ≅ P_B' ⋙ forget₂ BoolAlg HeytAlg) : P_B ≅ P_B' :=
  NatIso.ofComponents
    (fun X ↦
      let fHom : HeytingHom (HeytAlg.of (P_B.obj X)) (HeytAlg.of (P_B'.obj X)) :=
        (φ.hom.app X).hom
      let fInv : HeytingHom (HeytAlg.of (P_B'.obj X)) (HeytAlg.of (P_B.obj X)) :=
        (φ.inv.app X).hom
      { hom := BoolAlg.ofHom
          { toFun := fHom, map_sup' := map_sup fHom, map_inf' := map_inf fHom,
            map_top' := map_top fHom, map_bot' := map_bot fHom }
        inv := BoolAlg.ofHom
          { toFun := fInv, map_sup' := map_sup fInv, map_inf' := map_inf fInv,
            map_top' := map_top fInv, map_bot' := map_bot fInv }
        hom_inv_id := by ext a; exact HeytAlg.inv_hom_apply (φ.app X) a
        inv_hom_id := by ext a; exact HeytAlg.hom_inv_apply (φ.app X) a })
    (fun f ↦ by ext a; exact ConcreteCategory.congr_hom (φ.hom.naturality f) a)

@[simp]
theorem boolNatIsoOfHeytIso_hom_app_apply {P_B P_B' : (Type u)ᵒᵖ ⥤ BoolAlg.{u}}
    (φ : P_B ⋙ forget₂ BoolAlg HeytAlg ≅ P_B' ⋙ forget₂ BoolAlg HeytAlg)
    (X : (Type u)ᵒᵖ) (a : P_B.obj X) :
    (boolNatIsoOfHeytIso φ).hom.app X a = φ.hom.app X a := by rfl

@[simp]
theorem boolNatIsoOfHeytIso_inv_app_apply {P_B P_B' : (Type u)ᵒᵖ ⥤ BoolAlg.{u}}
    (φ : P_B ⋙ forget₂ BoolAlg HeytAlg ≅ P_B' ⋙ forget₂ BoolAlg HeytAlg)
    (X : (Type u)ᵒᵖ) (a : P_B'.obj X) :
    (boolNatIsoOfHeytIso φ).inv.app X a = φ.inv.app X a := by rfl

end SetTripos

/-! ### Quantifier Adjoint Calculus in a `Set`-Based Tripos -/

namespace SetTripos

section AdjointCalculus

variable (P : (Type u)ᵒᵖ ⥤ HeytAlg.{u}) [IsSetTripos P]

/-- Existential quantification along `id : X → X` is the identity on `P(X)`. -/
@[simp, grind =]
theorem existsMap_id (X : Type u) (p : P.obj (op X)) : existsMap P id p = p :=
  eq_of_forall_ge_iff fun _ ↦ by simp

/-- Covariant functoriality of existential quantification along `g ∘ f`. -/
@[simp, grind =]
theorem existsMap_comp {X Y Z : Type u} (f : X → Y) (g : Y → Z) (p : P.obj (op X)) :
    existsMap P (g ∘ f) p = existsMap P g (existsMap P f p) :=
  eq_of_forall_ge_iff fun _ ↦ by simp

/-- Universal quantification along `id : X → X` is the identity on `P(X)`. -/
@[simp, grind =]
theorem forallMap_id (X : Type u) (p : P.obj (op X)) : forallMap P id p = p :=
  eq_of_forall_le_iff fun _ ↦ by simp

/-- Covariant functoriality of universal quantification along `g ∘ f`. -/
@[simp, grind =]
theorem forallMap_comp {X Y Z : Type u} (f : X → Y) (g : Y → Z) (p : P.obj (op X)) :
    forallMap P (g ∘ f) p = forallMap P g (forallMap P f p) :=
  eq_of_forall_le_iff fun _ ↦ by simp

/-- Covariant existential quantification functor `∃ : Type u ⥤ PartOrd.{u}` associated to a
`Set`-based tripos `P`. -/
@[expose]
noncomputable def existsFunctor : Type u ⥤ PartOrd.{u} where
  obj X := PartOrd.of (P.obj (op X))
  map f := PartOrd.ofHom (existsMap P f.hom)
  map_id X := by ext p; exact existsMap_id P X p
  map_comp f g := by ext p; exact existsMap_comp P f.hom g.hom p

/-- Object action of `SetTripos.existsFunctor`. -/
theorem existsFunctor_obj (X : Type u) :
    (existsFunctor P).obj X = PartOrd.of (P.obj (op X)) := rfl

@[simp]
theorem existsFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (p : P.obj (op X)) :
    (existsFunctor P).map f p = existsMap P f.hom p := rfl

/-- Covariant universal quantification functor `∀ : Type u ⥤ PartOrd.{u}` associated to a
`Set`-based tripos `P`. -/
@[expose]
noncomputable def forallFunctor : Type u ⥤ PartOrd.{u} where
  obj X := PartOrd.of (P.obj (op X))
  map f := PartOrd.ofHom (forallMap P f.hom)
  map_id X := by ext p; exact forallMap_id P X p
  map_comp f g := by ext p; exact forallMap_comp P f.hom g.hom p

/-- Object action of `SetTripos.forallFunctor`. -/
theorem forallFunctor_obj (X : Type u) :
    (forallFunctor P).obj X = PartOrd.of (P.obj (op X)) := rfl

@[simp]
theorem forallFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (p : P.obj (op X)) :
    (forallFunctor P).map f p = forallMap P f.hom p := rfl

/-- Existential quantification preserves binary joins `⊔`. -/
theorem existsMap_sup {X Y : Type u} (f : X → Y) (p p' : P.obj (op X)) :
    existsMap P f (p ⊔ p') = existsMap P f p ⊔ existsMap P f p' :=
  (galoisConnection_existsMap P f).l_sup

/-- Existential quantification preserves `⊥`. -/
@[simp, grind =]
theorem existsMap_bot {X Y : Type u} (f : X → Y) : existsMap P f ⊥ = ⊥ :=
  (galoisConnection_existsMap P f).l_bot

/-- Universal quantification preserves binary meets `⊓`. -/
theorem forallMap_inf {X Y : Type u} (f : X → Y) (p p' : P.obj (op X)) :
    forallMap P f (p ⊓ p') = forallMap P f p ⊓ forallMap P f p' :=
  (galoisConnection_forallMap P f).u_inf

/-- Universal quantification preserves `⊤`. -/
@[simp, grind =]
theorem forallMap_top {X Y : Type u} (f : X → Y) : forallMap P f ⊤ = ⊤ :=
  (galoisConnection_forallMap P f).u_top

/-- Frobenius reciprocity `∃_f (p ⊓ f* q) = ∃_f p ⊓ q` in a `Set`-based tripos. -/
theorem existsMap_inf_reindex {X Y : Type u} (f : X → Y) (p : P.obj (op X)) (q : P.obj (op Y)) :
    existsMap P f (p ⊓ reindex P f q) = existsMap P f p ⊓ q :=
  (frobenius_iff_map_himp (f_star := OrderHom.ofClass (reindex P f))
    (galoisConnection_existsMap P f)).mpr (fun a b ↦ map_himp (reindex P f) a b) p q

/-- Universal implication identity `∀_f (f* q ⇨ p) = q ⇨ ∀_f p` in a `Set`-based tripos. -/
theorem forallMap_reindex_himp {X Y : Type u} (f : X → Y) (p : P.obj (op X)) (q : P.obj (op Y)) :
    forallMap P f (reindex P f q ⇨ p) = q ⇨ forallMap P f p :=
  eq_of_forall_le_iff fun _ ↦ by
    rw [le_forallMap_iff, le_himp_iff, le_himp_iff, le_forallMap_iff, map_inf]

/-- For mutually inverse functions `f : X → Y` and `g : Y → X`, `∃_f = g*`. -/
theorem existsMap_of_leftInverse_of_rightInverse {X Y : Type u} {f : X → Y} {g : Y → X}
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f) (p : P.obj (op X)) :
    existsMap P f p = reindex P g p := by
  have hgf : g ∘ f = id := funext hleft
  have hfg : f ∘ g = id := funext hright
  refine eq_of_forall_ge_iff fun q ↦ ?_
  rw [existsMap_le_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := OrderHomClass.monotone (reindex P g) h
    rwa [← reindex_comp, hfg, reindex_id] at h'
  · have h' := OrderHomClass.monotone (reindex P f) h
    rwa [← reindex_comp, hgf, reindex_id] at h'

/-- For mutually inverse functions `f : X → Y` and `g : Y → X`, `∀_f = g*`. -/
theorem forallMap_of_leftInverse_of_rightInverse {X Y : Type u} {f : X → Y} {g : Y → X}
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f) (p : P.obj (op X)) :
    forallMap P f p = reindex P g p := by
  have hgf : g ∘ f = id := funext hleft
  have hfg : f ∘ g = id := funext hright
  refine eq_of_forall_le_iff fun q ↦ ?_
  rw [le_forallMap_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := OrderHomClass.monotone (reindex P g) h
    rwa [← reindex_comp, hfg, reindex_id] at h'
  · have h' := OrderHomClass.monotone (reindex P f) h
    rwa [← reindex_comp, hgf, reindex_id] at h'

/-- For a bijective map `f : X → Y`, existential and universal quantification coincide. -/
theorem existsMap_eq_forallMap_of_bijective {X Y : Type u} {f : X → Y}
    (hf : Function.Bijective f) (p : P.obj (op X)) :
    existsMap P f p = forallMap P f p := by
  obtain ⟨g, hleft, hright⟩ := Function.bijective_iff_has_inverse.mp hf
  rw [existsMap_of_leftInverse_of_rightInverse P hleft hright p,
    forallMap_of_leftInverse_of_rightInverse P hleft hright p]

/-- If `f : X → Y` has a right inverse, then `∃_f (f* q) = q`. -/
theorem existsMap_reindex_of_hasRightInverse {X Y : Type u} {f : X → Y}
    (hf : Function.HasRightInverse f) (q : P.obj (op Y)) :
    existsMap P f (reindex P f q) = q := by
  obtain ⟨g, hfg⟩ := hf
  have hcomp : f ∘ g = id := funext hfg
  refine eq_of_forall_ge_iff fun q' ↦ ?_
  rw [existsMap_le_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.monotone (reindex P f) h⟩
  have h' := OrderHomClass.monotone (reindex P g) h
  rwa [← reindex_comp, ← reindex_comp, hcomp, reindex_id, reindex_id] at h'

/-- If `f : X → Y` has a right inverse, then `∀_f (f* q) = q`. -/
theorem forallMap_reindex_of_hasRightInverse {X Y : Type u} {f : X → Y}
    (hf : Function.HasRightInverse f) (q : P.obj (op Y)) :
    forallMap P f (reindex P f q) = q := by
  obtain ⟨g, hfg⟩ := hf
  have hcomp : f ∘ g = id := funext hfg
  refine eq_of_forall_le_iff fun q' ↦ ?_
  rw [le_forallMap_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.monotone (reindex P f) h⟩
  have h' := OrderHomClass.monotone (reindex P g) h
  rwa [← reindex_comp, ← reindex_comp, hcomp, reindex_id, reindex_id] at h'

/-- If `f : X → Y` has a left inverse, then `f* (∃_f p) = p`. -/
theorem reindex_existsMap_of_hasLeftInverse {X Y : Type u} {f : X → Y}
    (hf : Function.HasLeftInverse f) (p : P.obj (op X)) :
    reindex P f (existsMap P f p) = p := by
  obtain ⟨g, hgf⟩ := hf
  have hcomp : g ∘ f = id := funext hgf
  refine eq_of_forall_le_iff fun p' ↦ ?_
  rw [← existsMap_le_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (existsMap P f).monotone h⟩
  have h' := (existsMap P g).monotone h
  rwa [← existsMap_comp, ← existsMap_comp, hcomp, existsMap_id, existsMap_id] at h'

/-- If `f : X → Y` has a left inverse, then `f* (∀_f p) = p`. -/
theorem reindex_forallMap_of_hasLeftInverse {X Y : Type u} {f : X → Y}
    (hf : Function.HasLeftInverse f) (p : P.obj (op X)) :
    reindex P f (forallMap P f p) = p := by
  obtain ⟨g, hgf⟩ := hf
  have hcomp : g ∘ f = id := funext hgf
  refine eq_of_forall_ge_iff fun p' ↦ ?_
  rw [← le_forallMap_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ (forallMap P f).monotone h⟩
  have h' := (forallMap P g).monotone h
  rwa [← forallMap_comp, ← forallMap_comp, hcomp, forallMap_id, forallMap_id] at h'

/-- Naturality of existential quantification across a natural isomorphism `φ : P ≅ P'` of
`Set`-based triposes. -/
theorem iso_hom_existsMap {P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P']
    (φ : P ≅ P') {X Y : Type u} (f : X → Y) (p : P.obj (op X)) :
    φ.hom.app (op Y) (existsMap P f p) = existsMap P' f (φ.hom.app (op X) p) := by
  let eX := orderIsoOfNatIso φ X
  let eY := orderIsoOfNatIso φ Y
  refine eq_of_forall_ge_iff fun q' ↦ ?_
  change eY (existsMap P f p) ≤ q' ↔ existsMap P' f (eX p) ≤ q'
  rw [← eY.symm.le_iff_le, eY.symm_apply_apply, existsMap_le_iff P f, ← eX.le_iff_le,
    orderIsoOfNatIso_reindex φ f, eY.apply_symm_apply, existsMap_le_iff P' f]

/-- Naturality of universal quantification across a natural isomorphism `φ : P ≅ P'` of
`Set`-based triposes. -/
theorem iso_hom_forallMap {P' : (Type u)ᵒᵖ ⥤ HeytAlg.{u}} [IsSetTripos P']
    (φ : P ≅ P') {X Y : Type u} (f : X → Y) (p : P.obj (op X)) :
    φ.hom.app (op Y) (forallMap P f p) = forallMap P' f (φ.hom.app (op X) p) := by
  let eX := orderIsoOfNatIso φ X
  let eY := orderIsoOfNatIso φ Y
  refine eq_of_forall_le_iff fun q' ↦ ?_
  change q' ≤ eY (forallMap P f p) ↔ q' ≤ forallMap P' f (eX p)
  rw [← eY.symm.le_iff_le, eY.symm_apply_apply, le_forallMap_iff P f, ← eX.le_iff_le,
    orderIsoOfNatIso_reindex φ f, eY.apply_symm_apply, le_forallMap_iff P' f]

end AdjointCalculus

end SetTripos
