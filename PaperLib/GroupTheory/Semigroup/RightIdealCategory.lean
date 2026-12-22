module

public import PaperLib.GroupTheory.Semigroup.BoundedNormalCategory
public import PaperLib.GroupTheory.Semigroup.LeftIdealCategory

/-!
# Nambooripad's Dual Right Ideal Category, Inverse Semigroup Symmetry, and Regular Monoid Cones

Dual principal right ideal normal category $\mathbb{R}(S)$ of a regular semigroup $S$, duality
with $\mathbb{L}(S^{\mathrm{op}})$, covariant functoriality, the dual cone characterization
$\mathbb{R}(\widehat{C}^{\mathrm{op}}) \cong C$, right reductive representations via dual principal
cones, inverse-semigroup symmetry $\mathbb{L}(S) \cong \mathbb{R}(S)$, and the bounded-above
regular-monoid isomorphism $M \simeq^* \widehat{\mathbb{L}(M)}$:

1. **Right ideal category $\mathbb{R}(S)$** (`Semigroup.RightIdealCat`, `RightIdealCat.mkObj`,
   `RightIdealCat.lMor`, `RightIdealCat.homVal`, `RightIdealCat.lMor_eq_iff`,
   `RightIdealCat.isIso_lMor_iff`, `RightIdealCat.lMor_eq_iff_of_isRUnipotent`,
   `RightIdealCat.existsUnique_retraction_of_isRUnipotent`).
2. **Duality, normal structure, and dual principal cones**
   (`Semigroup.rightIdealCatNormalCatIsoLeftOp`, `Semigroup.leftIdealCatOpNormalCatIsoRight`,
   `Semigroup.instNormalCategoryRightIdealCat`, `RightIdealCat.idealObj`,
   `Semigroup.principalRightCone`, `Semigroup.principalRightConeHom`,
   `Semigroup.principalRightConeHom_injective_iff_isRightReductive`,
   `Semigroup.bijective_principalRightConeHom_srangeRestrict_iff_isRightReductive`,
   `Semigroup.principalRightConeSrangeMulEquiv`,
   `Semigroup.exists_principalRightCone_eq_of_greenLLE`,
   `Semigroup.principalRightCone_greenLLE_iff`, `Semigroup.principalRightCone_greenL_iff`,
   `Semigroup.principalRightConeGreenLClassEquiv`,
   `Semigroup.principalRightConeGreenLOrderEmbedding`,
   `Semigroup.isLowerSet_range_principalRightConeGreenLOrderEmbedding`).
3. **Functoriality and dual cone characterization** (`RightIdealCat.mapFunctor`,
   `RightIdealCat.instIsInclusionPreservingMapFunctor`, `RightIdealCat.mapNormalCatIso`,
   `Semigroup.coneOpRightIdealCatNormalCatIso`,
   `Semigroup.coneOpRightIdealCatNormalCatIso_mapCone_principalRightCone`,
   `Semigroup.bijective_principalRightConeHom_cone`).
4. **Inverse semigroup symmetry** (`Semigroup.inverseLeftRightNormalCatIso`,
   `Semigroup.inverseLeftRightSubobjectOrderIso`,
   `Semigroup.inverseLeftIdealSubobjectOrderIsoIdempotentPoset`,
   `Semigroup.inverseRightIdealSubobjectOrderIsoIdempotentPoset`).
5. **Regular monoids and bounded-above ideal categories**
   (`Semigroup.instIsBoundedAboveNormalCategoryLeftIdealCat`, `Semigroup.topObj_leftIdealCat`,
   `Semigroup.principalCone_one`, `Semigroup.principalConeMulEquiv`).
6. **Concrete `[Nontrivial]` witnesses**
   (`Semigroup.leftZeroSemigroup_bool_rightIdealCat_witnesses`,
   `Semigroup.not_injective_principalRightConeHom_rightZeroSemigroup_bool`,
   `Semigroup.multiplicative_int_regularMonoid_witnesses`).

## Main declarations

- `Semigroup.RightIdealCat`, `Semigroup.RightIdealCat.gen`, `Semigroup.RightIdealCat.genMem`,
  `Semigroup.RightIdealCat.isIdempotentElem_gen`, `Semigroup.RightIdealCat.isRegular_gen`,
  `Semigroup.RightIdealCat.Hom`, `Semigroup.RightIdealCat.instSmallCategory`,
  `Semigroup.RightIdealCat.instSubobjectCategory`, `Semigroup.RightIdealCat.mkObj`,
  `Semigroup.RightIdealCat.lMor`, `Semigroup.RightIdealCat.homVal`,
  `Semigroup.RightIdealCat.lMor_eq_iff`, `Semigroup.RightIdealCat.isIso_lMor_iff`,
  `Semigroup.RightIdealCat.lMor_eq_iff_of_isRUnipotent`,
  `Semigroup.RightIdealCat.existsUnique_retraction_of_isRUnipotent`.
- `Semigroup.rightIdealCatNormalCatIsoLeftOp`, `Semigroup.leftIdealCatOpNormalCatIsoRight`,
  `Semigroup.instNormalCategoryRightIdealCat`, `Semigroup.RightIdealCat.idealObj`,
  `Semigroup.principalRightCone`, `Semigroup.principalRightCone_mul`,
  `Semigroup.principalRightConeHom`,
  `Semigroup.principalRightConeHom_injective_iff_isRightReductive`,
  `Semigroup.bijective_principalRightConeHom_srangeRestrict_iff_isRightReductive`,
  `Semigroup.principalRightConeSrangeMulEquiv`,
  `Semigroup.exists_principalRightCone_eq_of_greenLLE`,
  `Semigroup.principalRightCone_greenLLE_iff`, `Semigroup.principalRightCone_greenL_iff`,
  `Semigroup.principalRightConeGreenLClassEquiv`,
  `Semigroup.principalRightConeGreenLOrderEmbedding`,
  `Semigroup.isLowerSet_range_principalRightConeGreenLOrderEmbedding`.
- `Semigroup.RightIdealCat.mapFunctor`,
  `Semigroup.RightIdealCat.instIsInclusionPreservingMapFunctor`,
  `Semigroup.RightIdealCat.mapNormalCatIso`, `Semigroup.coneOpRightIdealCatNormalCatIso`,
  `Semigroup.coneOpRightIdealCatNormalCatIso_mapCone_principalRightCone`,
  `Semigroup.bijective_principalRightConeHom_cone`.
- `Semigroup.inverseLeftRightNormalCatIso`, `Semigroup.inverseLeftRightSubobjectOrderIso`,
  `Semigroup.inverseLeftIdealSubobjectOrderIsoIdempotentPoset`,
  `Semigroup.inverseRightIdealSubobjectOrderIsoIdempotentPoset`.
- `Semigroup.instIsBoundedAboveNormalCategoryLeftIdealCat`, `Semigroup.topObj_leftIdealCat`,
  `Semigroup.principalCone_one`, `Semigroup.principalConeMulEquiv`,
  `Semigroup.instIsBoundedAboveNormalCategoryRightIdealCat`, `Semigroup.topObj_rightIdealCat`,
  `Semigroup.principalRightCone_one`, `Semigroup.principalRightConeMulEquiv`.
- `Semigroup.leftZeroSemigroup_bool_rightIdealCat_witnesses`,
  `Semigroup.not_injective_principalRightConeHom_rightZeroSemigroup_bool`,
  `Semigroup.multiplicative_int_regularMonoid_witnesses`.

## References

* P. A. Azeef Muhammed, Gracinda M. S. Gomes, *Left reductive regular semigroups*,
  arXiv:2501.06676 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

open CategoryTheory

universe u v u₁ v₁ u₂ v₂ u₃

/-! ### 1. Nambooripad's Right Ideal Category $\mathbb{R}(S)$ -/

section RightIdealCatSection

private lemma mul_left_of_idem_mul_idem' {S : Type u} [Semigroup S] {e f u : S}
    (he : IsIdempotentElem e) (hu : e * u * f = u) : e * u = u := by
  calc e * u = e * (e * u * f) := by rw [hu]
    _ = (e * e) * u * f := by simp only [mul_assoc]
    _ = u := by rw [he.eq, hu]

private lemma mul_right_of_idem_mul_idem' {S : Type u} [Semigroup S] {e f u : S}
    (hf : IsIdempotentElem f) (hu : e * u * f = u) : u * f = u := by
  calc u * f = (e * u * f) * f := by rw [hu]
    _ = e * u * (f * f) := by simp only [mul_assoc]
    _ = u := by rw [hf.eq, hu]

private lemma greenLLE_cases' {S : Type u} [Semigroup S] {x a : S} (h : GreenLLE x a) :
    x = a ∨ ∃ s : S, s * a = x := by
  rcases greenLLE_iff.mp h with ⟨_ | s, hw⟩
  · exact Or.inl (WithOne.coe_inj.mp ((one_mul _).symm.trans hw)).symm
  · exact Or.inr ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul s a).trans hw)⟩

private lemma greenRLE_cases' {S : Type u} [Semigroup S] {x a : S} (h : GreenRLE x a) :
    x = a ∨ ∃ s : S, a * s = x := by
  rcases greenRLE_iff.mp h with ⟨_ | s, hw⟩
  · exact Or.inl (WithOne.coe_inj.mp ((mul_one _).symm.trans hw)).symm
  · exact Or.inr ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul a s).trans hw)⟩

private lemma functor_map_eqToHom' {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) {a b : C} (h : a = b) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by subst h; simp

private lemma cone_app_congr_left' {C : Type u₁} [Category.{v₁} C] [SubobjectCategory C]
    (γ : Cone C) {a b : C} (h : a = b) : γ.app a = eqToHom h ≫ γ.app b := by subst h; simp

/-- Nambooripad's category $\mathbb{R}(S)$ of principal right ideals generated by idempotents of a
semigroup $S$: objects are subsets $I \subseteq S$ of the form $I = e S^1 = e S$ for $e \in E(S)$.
-/
@[ext]
structure RightIdealCat (S : Type u) [Semigroup S] where
  /-- Underlying subset $I \subseteq S$. -/
  carrier : Set S
  /-- Existence of an idempotent generator $e \in E(S)$ with
  $I = \mathrm{rightPrincipalIdeal}\ e$. -/
  exists_idempotent' : ∃ e : S, IsIdempotentElem e ∧ carrier = rightPrincipalIdeal e

namespace RightIdealCat

section GeneratorsAndHom

variable {S : Type u} [Semigroup S]

/-- Every object of `RightIdealCat S` admits an idempotent generator. -/
theorem exists_idempotent (I : RightIdealCat S) :
    ∃ e : S, IsIdempotentElem e ∧ I.carrier = rightPrincipalIdeal e := I.exists_idempotent'

/-- Chosen idempotent generator $e \in E(S)$ of an object $I \in \mathbb{R}(S)$. -/
noncomputable def gen (I : RightIdealCat S) : S := Classical.choose I.exists_idempotent

/-- The chosen generator `I.gen` is idempotent. -/
theorem isIdempotentElem_gen (I : RightIdealCat S) : IsIdempotentElem I.gen :=
  (Classical.choose_spec I.exists_idempotent).1

/-- The chosen generator `I.gen` is von Neumann regular. -/
theorem isRegular_gen (I : RightIdealCat S) : IsVonNeumannRegularElem I.gen :=
  ⟨I.gen, isInnerInverse_iff.mpr (by rw [I.isIdempotentElem_gen.eq, I.isIdempotentElem_gen.eq])⟩

/-- The carrier of `I` equals `rightPrincipalIdeal I.gen`. -/
theorem carrier_eq_gen (I : RightIdealCat S) : I.carrier = rightPrincipalIdeal I.gen :=
  (Classical.choose_spec I.exists_idempotent).2

/-- Chosen generator `I.gen` viewed as an element of `I.carrier`. -/
noncomputable def genMem (I : RightIdealCat S) : I.carrier :=
  ⟨I.gen, I.carrier_eq_gen ▸ mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl I.gen)⟩

@[simp, grind =] theorem coe_genMem (I : RightIdealCat S) : (I.genMem : S) = I.gen := rfl

/-- Left multiplication by `I.gen` acts as the identity on every element of `I.carrier`. -/
theorem gen_mul_eq (I : RightIdealCat S) (x : I.carrier) : I.gen * x.val = x.val :=
  I.isIdempotentElem_gen.mul_eq_right_of_greenRLE
    (mem_rightPrincipalIdeal_iff.mp (I.carrier_eq_gen ▸ x.property))

/-- A morphism $I \to J$ in $\mathbb{R}(S)$ is a map $I \to J$ given by left multiplication
$x \mapsto u x$ for some $u \in S$. -/
@[ext]
structure Hom (I J : RightIdealCat S) where
  /-- Underlying map between the carriers of $I$ and $J$. -/
  toFun : I.carrier → J.carrier
  /-- Existence of $u \in S$ representing `toFun` by left multiplication $x \mapsto u x$. -/
  exists_mul_left' : ∃ u : S, ∀ x : I.carrier, (toFun x).val = u * x.val

/-- Every morphism in `RightIdealCat S` is induced by left multiplication by some element of $S$.
-/
theorem Hom.exists_mul_left {I J : RightIdealCat S} (f : Hom I J) :
    ∃ u : S, ∀ x : I.carrier, (f.toFun x).val = u * x.val := f.exists_mul_left'

/-- Extensionality for morphisms in `RightIdealCat S` by underlying values in $S$. -/
theorem Hom.ext_val {I J : RightIdealCat S} {f g : Hom I J}
    (h : ∀ x : I.carrier, (f.toFun x).val = (g.toFun x).val) : f = g :=
  Hom.ext (funext fun x ↦ Subtype.ext (h x))

end GeneratorsAndHom

section CategoryInstances

/-- Small category structure on `RightIdealCat S` with morphisms given by left translations. -/
instance instSmallCategory (S : Type u) [Semigroup S] : SmallCategory (RightIdealCat S) where
  Hom := Hom
  id I := ⟨id, let ⟨e, he, hI⟩ := I.exists_idempotent
    ⟨e, fun x ↦ (he.mul_eq_right_of_greenRLE (mem_rightPrincipalIdeal_iff.mp
        (hI ▸ x.property))).symm⟩⟩
  comp f g := ⟨g.toFun ∘ f.toFun,
    let ⟨u, hu⟩ := f.exists_mul_left; let ⟨v, hv⟩ := g.exists_mul_left
    ⟨v * u, fun x ↦ by rw [Function.comp_apply, hv, hu, mul_assoc]⟩⟩

/-- Subobject category structure on `RightIdealCat S` ordered by subset inclusion of ideals. -/
instance instSubobjectCategory (S : Type u) [Semigroup S] :
    SubobjectCategory (RightIdealCat S) where
  subLE I J := I.carrier ⊆ J.carrier
  subLE_refl _ := Set.Subset.rfl
  subLE_trans h1 h2 := Set.Subset.trans h1 h2
  subLE_antisymm h1 h2 := RightIdealCat.ext (Set.Subset.antisymm h1 h2)
  incl {I _} h := ⟨fun x ↦ ⟨x.val, h x.property⟩, let ⟨e, he, hI⟩ := I.exists_idempotent
    ⟨e, fun x ↦ (he.mul_eq_right_of_greenRLE (mem_rightPrincipalIdeal_iff.mp
        (hI ▸ x.property))).symm⟩⟩
  incl_refl _ := rfl
  incl_comp _ _ := rfl
  mono_incl _ := ⟨fun _ _ hEq ↦ Hom.ext_val fun x ↦ by
    have h0 := congrArg Subtype.val (congrFun (congrArg Hom.toFun hEq) x); exact h0⟩
  incl_of_comp {I _ _} _ _ k hk := by
    have hval : ∀ x : I.carrier, (k.toFun x).val = x.val := fun x ↦ by
      have h0 := congrArg Subtype.val (congrFun (congrArg Hom.toFun hk) x); exact h0
    refine ⟨fun s hs ↦ ?_, Hom.ext_val hval⟩
    have hs_eq : (k.toFun ⟨s, hs⟩).val = s := hval ⟨s, hs⟩
    exact hs_eq ▸ (k.toFun ⟨s, hs⟩).property

end CategoryInstances

section MorphismCalculus

variable {S : Type u} [Semigroup S]

@[simp, grind =] theorem id_toFun (I : RightIdealCat S) (x : I.carrier) :
    (𝟙 I : I ⟶ I).toFun x = x := rfl

@[simp, grind =] theorem comp_toFun {I J K : RightIdealCat S} (f : I ⟶ J) (g : J ⟶ K)
    (x : I.carrier) : (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- Underlying value of `eqToHom h` on an element of `I.carrier`. -/
theorem eqToHom_toFun_coe {I J : RightIdealCat S} (h : I = J) (x : I.carrier) :
    ((eqToHom h).toFun x).val = x.val := by cases h; rfl

/-- Any morphism `f : I ⟶ J` in `RightIdealCat S` acts by left multiplication by `f(I.gen)`. -/
theorem toFun_coe_eq_genMem_mul {I J : RightIdealCat S} (f : I ⟶ J) (x : I.carrier) :
    (f.toFun x).val = (f.toFun I.genMem).val * x.val := by
  obtain ⟨u, hu⟩ := f.exists_mul_left
  rw [hu x, hu I.genMem, coe_genMem, mul_assoc, I.gen_mul_eq x]

@[simp, grind =] theorem subLE_iff {I J : RightIdealCat S} :
    subLE I J ↔ I.carrier ⊆ J.carrier := Iff.rfl

@[simp, grind =] theorem incl_toFun_coe {I J : RightIdealCat S} (h : subLE I J) (x : I.carrier) :
    ((incl h).toFun x).val = x.val := rfl

/-- Object $e S \in \mathbb{R}(S)$ associated to an idempotent $e \in E(S)$. -/
def mkObj {e : S} (he : IsIdempotentElem e) : RightIdealCat S :=
  ⟨rightPrincipalIdeal e, ⟨e, he, rfl⟩⟩

@[simp, grind =] theorem mkObj_carrier {e : S} (he : IsIdempotentElem e) :
    (mkObj he).carrier = rightPrincipalIdeal e := rfl

/-- Reconstructing an object `I : RightIdealCat S` from its chosen idempotent generator `I.gen`. -/
theorem mkObj_gen (I : RightIdealCat S) : mkObj I.isIdempotentElem_gen = I :=
  RightIdealCat.ext I.carrier_eq_gen.symm

/-- Every object `I : RightIdealCat S` is of the form `mkObj he` for an idempotent $e \in E(S)$. -/
theorem exists_mkObj (I : RightIdealCat S) : ∃ (e : S) (he : IsIdempotentElem e), I = mkObj he :=
  ⟨I.gen, I.isIdempotentElem_gen, I.mkObj_gen.symm⟩

@[simp, grind =] theorem mkObj_eq_mkObj_iff {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) : mkObj he = mkObj hf ↔ GreenR e f :=
  RightIdealCat.ext_iff.trans greenR_iff_rightPrincipalIdeal_eq.symm

/-- Subobject inclusion between `mkObj he` and `mkObj hf` coincides with Green's
$\mathcal{R}$-preorder on idempotents. -/
theorem subLE_mkObj_iff {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) : subLE (mkObj he) (mkObj hf) ↔ GreenRLE e f :=
  greenRLE_iff_rightPrincipalIdeal_subset.symm

/-- Nambooripad's morphism $l(e, u, f) : e S \to f S$ in $\mathbb{R}(S)$ for $e, f \in E(S)$ and
$f u e = u$, acting by $x \mapsto u x$. -/
def lMor {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (u : S)
    (hu : f * u * e = u) : mkObj he ⟶ mkObj hf where
  toFun x := ⟨u * x.val, mem_rightPrincipalIdeal_iff.mpr <| by
    have hmul : f * (u * x.val) = u * x.val := by rw [← mul_assoc, mul_left_of_idem_mul_idem' hf hu]
    exact hmul ▸ greenRLE_mul_right f (u * x.val)⟩
  exists_mul_left' := ⟨u, fun _ ↦ rfl⟩

@[simp, grind =] theorem lMor_toFun_coe {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (u : S) (hu : f * u * e = u) (x : (mkObj he).carrier) :
    ((lMor he hf u hu).toFun x).val = u * x.val := rfl

/-- The identity morphism on `mkObj he` is $l(e, e, e)$. -/
theorem lMor_self {e : S} (he : IsIdempotentElem e) :
    lMor he he e (by rw [he.eq, he.eq]) = 𝟙 (mkObj he) :=
  Hom.ext_val fun x ↦ he.mul_eq_right_of_greenRLE (mem_rightPrincipalIdeal_iff.mp x.property)

/-- Composition formula $l(e, u, f) \gg l(f, v, h) = l(e, v u, h)$ in `RightIdealCat S`. -/
theorem lMor_comp_lMor {e f h : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hh : IsIdempotentElem h) {u v : S} (hu : f * u * e = u) (hv : h * v * f = v) :
    lMor he hf u hu ≫ lMor hf hh v hv = lMor he hh (v * u) (by
      calc h * (v * u) * e = (h * v) * (u * e) := by simp only [mul_assoc]
        _ = v * u := by rw [mul_left_of_idem_mul_idem' hh hv, mul_right_of_idem_mul_idem' he hu]) :=
  Hom.ext_val fun x ↦ by simp only [comp_toFun, lMor_toFun_coe, mul_assoc]

/-- Canonical inclusion `incl h : mkObj he ⟶ mkObj hf` expressed as $l(e, e, f)$. -/
theorem incl_mkObj_eq_lMor {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : subLE (mkObj he) (mkObj hf)) : incl h = lMor he hf e
      (by rw [hf.mul_eq_right_of_greenRLE ((subLE_mkObj_iff he hf).mp h), he.eq]) :=
  Hom.ext_val fun x ↦ (he.mul_eq_right_of_greenRLE (mem_rightPrincipalIdeal_iff.mp x.property)).symm

/-- Canonical multiplier $u = \varphi(e) \in f S e$ representing $\varphi : e S \to f S$. -/
def homVal {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (φ : mkObj he ⟶ mkObj hf) : S :=
  (φ.toFun ⟨e, mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl e)⟩).val

/-- The canonical multiplier `homVal he hf φ` lies in $f S e$. -/
theorem homVal_spec {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (φ : mkObj he ⟶ mkObj hf) : f * homVal he hf φ * e = homVal he hf φ := by
  let xe : (mkObj he).carrier := ⟨e, mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl e)⟩
  obtain ⟨u₀, hu₀⟩ := φ.exists_mul_left
  have hf_l : f * homVal he hf φ = homVal he hf φ :=
    hf.mul_eq_right_of_greenRLE (mem_rightPrincipalIdeal_iff.mp (φ.toFun xe).property)
  have he_r : homVal he hf φ * e = homVal he hf φ := by
    change (φ.toFun xe).val * e = (φ.toFun xe).val; rw [hu₀ xe, mul_assoc, he.eq]
  rw [hf_l, he_r]

/-- Every morphism `φ : mkObj he ⟶ mkObj hf` is represented by `lMor` via `homVal`. -/
theorem lMor_homVal {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (φ : mkObj he ⟶ mkObj hf) : lMor he hf (homVal he hf φ) (homVal_spec he hf φ) = φ := by
  let xe : (mkObj he).carrier := ⟨e, mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl e)⟩
  obtain ⟨u₀, hu₀⟩ := φ.exists_mul_left
  exact Hom.ext_val fun x ↦ by
    rw [lMor_toFun_coe, homVal, hu₀ xe, mul_assoc,
      he.mul_eq_right_of_greenRLE (mem_rightPrincipalIdeal_iff.mp x.property), hu₀ x]

@[simp, grind =] theorem homVal_lMor {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (u : S) (hu : f * u * e = u) : homVal he hf (lMor he hf u hu) = u :=
  mul_right_of_idem_mul_idem' he hu

/-- Equality criterion for Nambooripad morphisms $l(e, u, f)$ and $l(g, v, h)$: they coincide
(along object equalities $e S = g S$ and $f S = h S$) iff
$e \mathrel{\mathcal{R}} g \land f \mathrel{\mathcal{R}} h \land v = u g$. -/
theorem lMor_eq_iff {e f g h : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hg : IsIdempotentElem g) (hh : IsIdempotentElem h)
    {u v : S} (hu : f * u * e = u) (hv : h * v * g = v) :
    (∃ (hdom : mkObj he = mkObj hg) (hcod : mkObj hf = mkObj hh),
      eqToHom hdom.symm ≫ lMor he hf u hu ≫ eqToHom hcod = lMor hg hh v hv) ↔
      GreenR e g ∧ GreenR f h ∧ v = u * g := by
  refine ⟨fun ⟨hdom, hcod, hEq⟩ ↦ ?_, fun ⟨hReg, hRfh, hv_eq⟩ ↦ ?_⟩
  · refine ⟨(mkObj_eq_mkObj_iff he hg).mp hdom, (mkObj_eq_mkObj_iff hf hh).mp hcod, ?_⟩
    let xg : (mkObj hg).carrier := ⟨g, mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl g)⟩
    have hval := congrArg Subtype.val (congrFun (congrArg Hom.toFun hEq) xg)
    simp only [comp_toFun, eqToHom_toFun_coe, lMor_toFun_coe, xg] at hval
    exact (mul_right_of_idem_mul_idem' hg hv).symm.trans hval.symm
  · refine ⟨(mkObj_eq_mkObj_iff he hg).mpr hReg, (mkObj_eq_mkObj_iff hf hh).mpr hRfh,
      Hom.ext_val fun x ↦ ?_⟩
    simp only [comp_toFun, eqToHom_toFun_coe, lMor_toFun_coe]
    rw [hv_eq, mul_assoc, hg.mul_eq_right_of_greenRLE (mem_rightPrincipalIdeal_iff.mp x.property)]

@[simp, grind =] theorem lMor_eq_lMor_same_iff {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) {u v : S} (hu : f * u * e = u) (hv : f * v * e = v) :
    lMor he hf u hu = lMor he hf v hv ↔ u = v :=
  ⟨fun h ↦ by simpa using congrArg (homVal he hf) h, fun h ↦ by subst h; rfl⟩

/-- Nambooripad's isomorphism criterion in $\mathbb{R}(S)$: $l(e, u, f)$ is an isomorphism iff
$u \mathrel{\mathcal{L}} e \land u \mathrel{\mathcal{R}} f$. -/
theorem isIso_lMor_iff {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    {u : S} (hu : f * u * e = u) : IsIso (lMor he hf u hu) ↔ GreenL u e ∧ GreenR u f := by
  have hfu := mul_left_of_idem_mul_idem' hf hu
  have hue := mul_right_of_idem_mul_idem' he hu
  refine ⟨fun ⟨⟨ψ, h₁, h₂⟩⟩ ↦ ?_, fun ⟨hLe, hRf⟩ ↦ ?_⟩
  · let v := homVal hf he ψ
    have hψ := lMor_homVal hf he ψ
    rw [← hψ, lMor_comp_lMor, ← lMor_self he, lMor_eq_lMor_same_iff] at h₁
    rw [← hψ, lMor_comp_lMor, ← lMor_self hf, lMor_eq_lMor_same_iff] at h₂
    exact ⟨⟨hue ▸ greenLLE_mul_left u e, h₁ ▸ greenLLE_mul_left v u⟩,
      ⟨hfu ▸ greenRLE_mul_right f u, h₂ ▸ greenRLE_mul_right u v⟩⟩
  · obtain ⟨s, hsu⟩ : ∃ s : S, s * u = e :=
      (greenLLE_cases' hLe.2).elim (fun h ↦ ⟨e, h ▸ he.eq⟩) id
    obtain ⟨t, hut⟩ : ∃ t : S, u * t = f :=
      (greenRLE_cases' hRf.2).elim (fun h ↦ ⟨f, h ▸ hf.eq⟩) id
    let v : S := e * s * f
    have hv : e * v * f = v := by
      calc e * (e * s * f) * f = (e * e) * s * (f * f) := by simp only [mul_assoc]
        _ = v := by rw [he.eq, hf.eq]
    have hvu : v * u = e := by
      calc (e * s * f) * u = e * s * (f * u) := by simp only [mul_assoc]
        _ = e := by rw [hfu, mul_assoc, hsu, he.eq]
    have huv : u * v = f := by
      have hvf := mul_right_of_idem_mul_idem' hf hv
      calc u * v = u * (v * f) := by rw [hvf]
        _ = u * (v * (u * t)) := by rw [hut]
        _ = u * (v * u) * t := by simp only [mul_assoc]
        _ = f := by rw [hvu, hue, hut]
    exact ⟨⟨lMor hf he v hv,
      by rw [lMor_comp_lMor, ← lMor_self he, lMor_eq_lMor_same_iff]; exact hvu,
      by rw [lMor_comp_lMor, ← lMor_self hf, lMor_eq_lMor_same_iff]; exact huv⟩⟩

/-- In an $\mathcal{R}$-unipotent semigroup $S$, Nambooripad morphisms $l(e, u, f)$ and
$l(g, v, h)$ coincide iff $e = g \land f = h \land v = u$. -/
theorem lMor_eq_iff_of_isRUnipotent (hS : IsRUnipotent S)
    {e f g h : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hg : IsIdempotentElem g) (hh : IsIdempotentElem h)
    {u v : S} (hu : f * u * e = u) (hv : h * v * g = v) :
    (∃ (hdom : mkObj he = mkObj hg) (hcod : mkObj hf = mkObj hh),
      eqToHom hdom.symm ≫ lMor he hf u hu ≫ eqToHom hcod = lMor hg hh v hv) ↔
      e = g ∧ f = h ∧ v = u := by
  rw [lMor_eq_iff he hf hg hh hu hv]
  have hue := mul_right_of_idem_mul_idem' he hu
  refine ⟨fun ⟨hReg, hRfh, hv_eq⟩ ↦ ?_,
    fun ⟨rfl, rfl, rfl⟩ ↦ ⟨GreenR.refl e, GreenR.refl f, hue.symm⟩⟩
  have heg := hS.2 he hg hReg
  exact ⟨heg, hS.2 hf hh hRfh, hv_eq.trans (heg ▸ hue)⟩

/-- In an $\mathcal{R}$-unipotent semigroup $S$, $l(f, e, e)$ is the unique retraction of any
inclusion $j : e S \to f S$. -/
theorem retraction_mkObj_eq_lMor_of_isRUnipotent (hS : IsRUnipotent S)
    {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : subLE (mkObj he) (mkObj hf)) :
    ∃! q : mkObj hf ⟶ mkObj he, incl h ≫ q = 𝟙 (mkObj he) := by
  obtain ⟨hef, _⟩ := (regularLE_idempotents_iff he hf).mp
    ((hS.idempotent_greenRLE_iff_regularLE he hf).mp ((subLE_mkObj_iff he hf).mp h))
  have heef : e * e * f = e := by rw [he.eq, hef]
  refine ⟨lMor hf he e heef, ?_, fun q hq ↦ ?_⟩
  · change incl h ≫ lMor hf he e heef = 𝟙 (mkObj he)
    rw [incl_mkObj_eq_lMor he hf h, lMor_comp_lMor, ← lMor_self he, lMor_eq_lMor_same_iff]
    exact he.eq
  · set u := homVal hf he q with hu_def
    have hu := homVal_spec hf he q
    have hq_eq := lMor_homVal hf he q
    rw [← hq_eq, incl_mkObj_eq_lMor he hf h, lMor_comp_lMor, ← lMor_self he,
      lMor_eq_lMor_same_iff, ← hu_def] at hq
    have heu : e * u = u := mul_left_of_idem_mul_idem' he hu
    have hu_idem : IsIdempotentElem u := by
      calc u * u = u * (e * u) := by rw [heu]
        _ = (u * e) * u := by rw [← mul_assoc]
        _ = e * u := by rw [hq]
        _ = u := heu
    rw [← hq_eq, lMor_eq_lMor_same_iff, ← hu_def]
    exact hS.2 hu_idem he ⟨heu ▸ greenRLE_mul_right e u, hq ▸ greenRLE_mul_right u e⟩

/-- In an $\mathcal{R}$-unipotent semigroup $S$, every inclusion in `RightIdealCat S` admits a
unique retraction. -/
theorem existsUnique_retraction_of_isRUnipotent (hS : IsRUnipotent S)
    {I J : RightIdealCat S} (h : subLE I J) : ∃! q : J ⟶ I, incl h ≫ q = 𝟙 I := by
  obtain ⟨e, he, rfl⟩ := I.exists_mkObj; obtain ⟨f, hf, rfl⟩ := J.exists_mkObj
  exact retraction_mkObj_eq_lMor_of_isRUnipotent hS he hf h

end MorphismCalculus

end RightIdealCat

end RightIdealCatSection

/-! ### 2. Duality $\mathbb{R}(S) \cong \mathbb{L}(S^{\mathrm{op}})$, Normal Structure, and Dual
Principal Cones -/

section DualityAndPrincipalCones

/-- Canonical normal-category isomorphism $\mathbb{R}(S) \cong \mathbb{L}(S^{\mathrm{op}})$. -/
def rightIdealCatNormalCatIsoLeftOp (S : Type u) [Semigroup S] :
    NormalCatIso (RightIdealCat S) (LeftIdealCat Sᵐᵒᵖ) where
  functor :=
    { obj := fun I ↦ ⟨{y : Sᵐᵒᵖ | y.unop ∈ I.carrier}, by
        obtain ⟨e, he, hI⟩ := I.exists_idempotent
        refine ⟨MulOpposite.op e, congrArg MulOpposite.op he.eq, Set.ext fun y ↦ ?_⟩
        rw [Set.mem_ofPred_eq, hI, mem_rightPrincipalIdeal_iff, mem_leftPrincipalIdeal_iff,
          ← greenLLE_op_iff_greenRLE, MulOpposite.op_unop]⟩
      map := fun f ↦ ⟨fun y ↦ ⟨MulOpposite.op (f.toFun ⟨y.val.unop, y.property⟩).val,
          (f.toFun _).property⟩,
        let ⟨u, hu⟩ := f.exists_mul_left
        ⟨MulOpposite.op u, fun y ↦ by
          change MulOpposite.op (f.toFun ⟨y.val.unop, y.property⟩).val = y.val * MulOpposite.op u
          rw [hu ⟨y.val.unop, y.property⟩, MulOpposite.op_mul, MulOpposite.op_unop]⟩⟩
      map_id := fun _ ↦ LeftIdealCat.Hom.ext_val fun _ ↦ MulOpposite.op_unop _
      map_comp := fun _ _ ↦ LeftIdealCat.Hom.ext_val fun _ ↦ rfl }
  inverse :=
    { obj := fun J ↦ ⟨{x : S | MulOpposite.op x ∈ J.carrier}, by
        obtain ⟨e, he, hJ⟩ := J.exists_idempotent
        have he' : IsIdempotentElem e.unop := by
          simpa only [IsIdempotentElem, MulOpposite.unop_mul] using congrArg MulOpposite.unop he.eq
        refine ⟨e.unop, he', Set.ext fun x ↦ ?_⟩
        rw [Set.mem_ofPred_eq, hJ, mem_leftPrincipalIdeal_iff, mem_rightPrincipalIdeal_iff,
          ← greenLLE_op_iff_greenRLE, MulOpposite.op_unop]⟩
      map := fun g ↦ ⟨fun x ↦ ⟨(g.toFun ⟨MulOpposite.op x.val, x.property⟩).val.unop, by
          simpa only [Set.mem_ofPred_eq, MulOpposite.op_unop] using
            (g.toFun ⟨MulOpposite.op x.val, x.property⟩).property⟩,
        let ⟨v, hv⟩ := g.exists_mul_right
        ⟨v.unop, fun x ↦ by
          change (g.toFun ⟨MulOpposite.op x.val, x.property⟩).val.unop = v.unop * x.val
          rw [hv ⟨MulOpposite.op x.val, x.property⟩, MulOpposite.unop_mul, MulOpposite.unop_op]⟩⟩
      map_id := fun _ ↦ RightIdealCat.Hom.ext_val fun _ ↦ rfl
      map_comp := fun _ _ ↦ RightIdealCat.Hom.ext_val fun _ ↦ rfl }
  inv_obj_functor _ := rfl
  functor_obj_inv _ := LeftIdealCat.ext (Set.ext fun _ ↦ by simp)
  inv_map_functor _ := RightIdealCat.Hom.ext_val fun _ ↦ rfl
  functor_map_inv {I _} g := LeftIdealCat.Hom.ext_val fun y ↦ by
    simp only [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe]
    have hy : (⟨MulOpposite.op y.val.unop, y.property⟩ : I.carrier) = y :=
      Subtype.ext (MulOpposite.op_unop y.val)
    change MulOpposite.op (g.toFun ⟨MulOpposite.op y.val.unop, y.property⟩).val.unop =
        (g.toFun y).val
    rw [hy, MulOpposite.op_unop]
  isInclusionPreserving_functor := ⟨fun hIJ ↦
    ⟨fun _ hy ↦ hIJ hy, LeftIdealCat.Hom.ext_val fun y ↦ MulOpposite.op_unop y.val⟩⟩
  isInclusionPreserving_inverse := ⟨fun hIJ ↦
    ⟨fun _ hx ↦ hIJ hx, RightIdealCat.Hom.ext_val fun _ ↦ rfl⟩⟩

/-- Canonical normal-category isomorphism $\mathbb{L}(S^{\mathrm{op}}) \cong \mathbb{R}(S)$. -/
def leftIdealCatOpNormalCatIsoRight (S : Type u) [Semigroup S] :
    NormalCatIso (LeftIdealCat Sᵐᵒᵖ) (RightIdealCat S) :=
  (rightIdealCatNormalCatIsoLeftOp S).symm

/-- For any regular semigroup $S$, `RightIdealCat S` carries a canonical `NormalCategory`
structure transferred along $\mathbb{R}(S) \cong \mathbb{L}(S^{\mathrm{op}})$. -/
noncomputable instance instNormalCategoryRightIdealCat {S : Type u} [Semigroup S]
    [IsRegularSemigroup S] : NormalCategory (RightIdealCat S) :=
  (rightIdealCatNormalCatIsoLeftOp S).normalCategoryOfRight

section DualPrincipalCone

variable {S : Type u} [Semigroup S] [IsRegularSemigroup S]

/-- Object $a S \in \mathbb{R}(S)$ generated by $a \in S$ in a regular semigroup $S$. -/
def RightIdealCat.idealObj (a : S) : RightIdealCat S where
  carrier := rightPrincipalIdeal a
  exists_idempotent' :=
    let ⟨f, hf, hRf⟩ := IsRegularSemigroup.isRegular.exists_isIdempotentElem_greenR a
    ⟨f, hf, (greenR_iff_rightPrincipalIdeal_eq.mp hRf).symm⟩

@[simp, grind =] theorem RightIdealCat.idealObj_carrier (a : S) :
    (RightIdealCat.idealObj a).carrier = rightPrincipalIdeal a := rfl

/-- When $a \mathrel{\mathcal{R}} f$ with $f \in E(S)$, `RightIdealCat.idealObj a` equals
`RightIdealCat.mkObj hf`. -/
theorem RightIdealCat.idealObj_eq_mkObj_of_greenR {a f : S} (hf : IsIdempotentElem f)
    (hR : GreenR a f) : RightIdealCat.idealObj a = RightIdealCat.mkObj hf :=
  RightIdealCat.ext (greenR_iff_rightPrincipalIdeal_eq.mp hR)

/-- Nambooripad's dual *principal cone* $\lambda^a \in \widehat{\mathbb{R}(S)}$ with vertex $a S$
and components $x \mapsto a x$. -/
def principalRightCone (a : S) : Cone (RightIdealCat S) :=
  (leftIdealCatOpNormalCatIsoRight S).mapCone (principalCone (MulOpposite.op a))

@[simp, grind =] theorem principalRightCone_vertex (a : S) :
    (principalRightCone a).vertex = RightIdealCat.idealObj a := by
  rw [principalRightCone, NormalCatIso.mapCone_vertex]
  ext x
  have h0 : x ∈ ((leftIdealCatOpNormalCatIsoRight S).functor.obj
      (principalCone (MulOpposite.op a)).vertex).carrier ↔
      MulOpposite.op x ∈ leftPrincipalIdeal (MulOpposite.op a) := Iff.rfl
  rw [h0, RightIdealCat.idealObj_carrier, mem_leftPrincipalIdeal_iff, mem_rightPrincipalIdeal_iff,
    greenLLE_op_iff_greenRLE]

@[simp, grind =] theorem principalRightCone_app_toFun_coe (a : S) (I : RightIdealCat S)
    (x : I.carrier) : (((principalRightCone a).app I).toFun x).val = a * x.val := by
  rw [principalRightCone, NormalCatIso.mapCone_app, RightIdealCat.comp_toFun]
  let k : I ⟶ (leftIdealCatOpNormalCatIsoRight S).functor.obj
      ((leftIdealCatOpNormalCatIsoRight S).inverse.obj I) :=
    eqToHom ((leftIdealCatOpNormalCatIsoRight S).functor_obj_inv I).symm
  have hcoe : (k.toFun x).val = x.val := RightIdealCat.eqToHom_toFun_coe _ x
  change (((principalCone (MulOpposite.op a)).app
    ((leftIdealCatOpNormalCatIsoRight S).inverse.obj I)).toFun
    ⟨MulOpposite.op (k.toFun x).val, _⟩).val.unop = a * x.val
  rw [principalCone_app_toFun_coe]
  change (MulOpposite.op (k.toFun x).val * MulOpposite.op a).unop = a * x.val
  rw [hcoe, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op]

/-- Anti-multiplicativity of dual principal cones: $\lambda^{a b} = \lambda^b \cdot \lambda^a$. -/
theorem principalRightCone_mul (a b : S) :
    principalRightCone (a * b) = principalRightCone b * principalRightCone a := by
  rw [principalRightCone, principalRightCone, principalRightCone,
    ← NormalCatIso.coneMulEquiv_apply, ← NormalCatIso.coneMulEquiv_apply,
    ← NormalCatIso.coneMulEquiv_apply, MulOpposite.op_mul, ← principalCone_mul, map_mul]

/-- Dual principal cone homomorphism $\bar{\lambda} : S \to_{\mathrm{n}*}
\widehat{\mathbb{R}(S)}^{\mathrm{op}}$ sending $a \mapsto \mathrm{op}(\lambda^a)$. -/
noncomputable def principalRightConeHom : S →ₙ* (Cone (RightIdealCat S))ᵐᵒᵖ where
  toFun a := MulOpposite.op (principalRightCone a)
  map_mul' a b := by rw [principalRightCone_mul, MulOpposite.op_mul]

/-- Definitional unfolding of `principalRightConeHom` as a function. -/
lemma principalRightConeHom_def :
    (principalRightConeHom (S := S) : S → (Cone (RightIdealCat S))ᵐᵒᵖ) =
      fun a ↦ MulOpposite.op (principalRightCone a) := rfl

@[simp, grind =] theorem principalRightConeHom_apply (a : S) :
    principalRightConeHom a = MulOpposite.op (principalRightCone a) := rfl

/-- **Dual Theorem `thmdualrs`**: for a regular semigroup $S$, `principalRightConeHom` is injective
iff $S$ is right reductive. -/
theorem principalRightConeHom_injective_iff_isRightReductive :
    Function.Injective (principalRightConeHom (S := S)) ↔ IsRightReductive S := by
  rw [← isLeftReductive_op_iff_isRightReductive,
    ← principalConeHom_injective_iff_isLeftReductive (S := Sᵐᵒᵖ)]
  let e := (leftIdealCatOpNormalCatIsoRight S).coneMulEquiv
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · rw [principalConeHom_apply, principalConeHom_apply] at hab
    have hEq : principalRightConeHom a.unop = principalRightConeHom b.unop := by
      apply MulOpposite.unop_injective
      change e (principalCone (MulOpposite.op a.unop)) = e (principalCone (MulOpposite.op b.unop))
      simpa only [MulOpposite.op_unop] using congrArg e hab
    exact MulOpposite.unop_injective (h hEq)
  · exact MulOpposite.op_injective (h (e.injective (MulOpposite.op_injective hab)))

/-- The range-restricted dual principal cone homomorphism is bijective iff $S$ is right reductive.
-/
theorem bijective_principalRightConeHom_srangeRestrict_iff_isRightReductive :
    Function.Bijective (principalRightConeHom (S := S)).srangeRestrict ↔ IsRightReductive S :=
  ⟨fun hbij ↦ principalRightConeHom_injective_iff_isRightReductive.mp fun _ _ hab ↦
      hbij.1 (Subtype.ext hab),
   fun hRR ↦ ⟨fun _ _ hab ↦ principalRightConeHom_injective_iff_isRightReductive.mpr hRR
      (congrArg Subtype.val hab), (principalRightConeHom (S := S)).srangeRestrict_surjective⟩⟩

/-- When a regular semigroup $S$ is right reductive, $S$ is isomorphic via `principalRightConeHom`
to its subsemigroup inside `(Cone (RightIdealCat S))ᵐᵒᵖ`. -/
noncomputable def principalRightConeSrangeMulEquiv (hRR : IsRightReductive S) :
    S ≃* (principalRightConeHom (S := S)).srange :=
  MulEquiv.ofBijective (principalRightConeHom (S := S)).srangeRestrict
    (bijective_principalRightConeHom_srangeRestrict_iff_isRightReductive.mpr hRR)

@[simp] theorem coe_principalRightConeSrangeMulEquiv_apply (hRR : IsRightReductive S) (a : S) :
    (principalRightConeSrangeMulEquiv hRR a : (Cone (RightIdealCat S))ᵐᵒᵖ) =
      principalRightConeHom a := rfl

/-- Every element $\gamma \in \widehat{\mathbb{R}(S)}^{\mathrm{op}}$ satisfying
$\gamma \le_{\mathcal{L}} \bar{\lambda}(b)$ is a dual principal cone $\bar{\lambda}(u)$ for
some $u \in S$. -/
theorem exists_principalRightCone_eq_of_greenLLE {γ : (Cone (RightIdealCat S))ᵐᵒᵖ} {b : S}
    (hL : GreenLLE γ (principalRightConeHom b)) :
    ∃ u : S, principalRightConeHom u = γ := by
  let e := (rightIdealCatNormalCatIsoLeftOp S).coneMulEquiv
  obtain ⟨γ₀, rfl⟩ := MulOpposite.op_surjective γ
  rw [principalRightConeHom_apply, greenLLE_op_iff_greenRLE] at hL
  have hR' : GreenRLE (e γ₀) (principalCone (MulOpposite.op b)) := by
    have hb : e (principalRightCone b) = principalCone (MulOpposite.op b) := by
      rw [principalRightCone, leftIdealCatOpNormalCatIsoRight, ← NormalCatIso.coneMulEquiv_apply]
      exact NormalCatIso.mapCone_symm_mapCone (rightIdealCatNormalCatIsoLeftOp S) _
    exact hb ▸ hL.map e.toMulHom
  obtain ⟨u, hu⟩ := exists_principalCone_eq_of_greenRLE hR'
  refine ⟨u.unop, MulOpposite.unop_injective <| e.injective ?_⟩
  rw [principalRightConeHom_apply, MulOpposite.unop_op, principalRightCone,
    leftIdealCatOpNormalCatIsoRight, NormalCatIso.coneMulEquiv_apply,
    NormalCatIso.mapCone_symm_mapCone, MulOpposite.op_unop, hu]
  simp only [MulOpposite.unop_op]

/-- For a right reductive regular semigroup $S$, `principalRightConeHom` preserves and reflects
Green's $\mathcal{L}$-preorder. -/
theorem principalRightCone_greenLLE_iff (hRR : IsRightReductive S) {a b : S} :
    GreenLLE (principalRightConeHom a) (principalRightConeHom b) ↔ GreenLLE a b := by
  let e := (rightIdealCatNormalCatIsoLeftOp S).coneMulEquiv
  have ha : e (principalRightCone a) = principalCone (MulOpposite.op a) := by
    rw [principalRightCone, leftIdealCatOpNormalCatIsoRight, NormalCatIso.coneMulEquiv_apply]
    exact NormalCatIso.mapCone_symm_mapCone (rightIdealCatNormalCatIsoLeftOp S) _
  have hb : e (principalRightCone b) = principalCone (MulOpposite.op b) := by
    rw [principalRightCone, leftIdealCatOpNormalCatIsoRight, NormalCatIso.coneMulEquiv_apply]
    exact NormalCatIso.mapCone_symm_mapCone (rightIdealCatNormalCatIsoLeftOp S) _
  rw [principalRightConeHom_apply, principalRightConeHom_apply, greenLLE_op_iff_greenRLE,
    ← e.greenRLE_iff, ha, hb,
    principalCone_greenRLE_iff (isLeftReductive_op_iff_isRightReductive.mpr hRR),
    greenRLE_op_iff_greenLLE]

/-- For a right reductive regular semigroup $S$, `principalRightConeHom` preserves and reflects
Green's $\mathcal{L}$-equivalence. -/
theorem principalRightCone_greenL_iff (hRR : IsRightReductive S) {a b : S} :
    GreenL (principalRightConeHom a) (principalRightConeHom b) ↔ GreenL a b :=
  and_congr (principalRightCone_greenLLE_iff hRR) (principalRightCone_greenLLE_iff hRR)

/-- Bijection from `greenLClass a` onto `greenLClass (MulOpposite.op (principalRightCone a))` in
`(Cone (RightIdealCat S))ᵐᵒᵖ` for a right reductive regular semigroup $S$. -/
noncomputable def principalRightConeGreenLClassEquiv (hRR : IsRightReductive S) (a : S) :
    greenLClass a ≃ greenLClass (MulOpposite.op (principalRightCone a)) :=
  Equiv.ofBijective (fun x ↦ ⟨MulOpposite.op (principalRightCone x.val),
      mem_greenLClass_iff.mpr ((mem_greenLClass_iff.mp x.property).map principalRightConeHom)⟩)
    ⟨fun _ _ hxy ↦ Subtype.ext
        (principalRightConeHom_injective_iff_isRightReductive.mpr hRR
          (congrArg Subtype.val hxy)),
     fun ⟨γ, hγ⟩ ↦ by
       obtain ⟨u, rfl⟩ := exists_principalRightCone_eq_of_greenLLE hγ.1
       exact ⟨⟨u, (principalRightCone_greenL_iff hRR).mp hγ⟩, rfl⟩⟩

@[simp] theorem coe_principalRightConeGreenLClassEquiv_apply (hRR : IsRightReductive S) (a : S)
    (x : greenLClass a) :
    (principalRightConeGreenLClassEquiv hRR a x : (Cone (RightIdealCat S))ᵐᵒᵖ) =
      MulOpposite.op (principalRightCone x.val) := rfl

/-- Order embedding $S / \mathcal{L} \hookrightarrow_o
\widehat{\mathbb{R}(S)}^{\mathrm{op}} / \mathcal{L}$ induced by `principalRightConeHom` for a
right reductive regular semigroup $S$. -/
noncomputable def principalRightConeGreenLOrderEmbedding (hRR : IsRightReductive S) :
    GreenLPoset S ↪o GreenLPoset (Cone (RightIdealCat S))ᵐᵒᵖ where
  toFun := GreenLPoset.lift (fun a ↦ GreenLPoset.mk (principalRightConeHom a)) fun _ _ hab ↦
    GreenLPoset.mk_eq_mk_iff.mpr (hab.map principalRightConeHom)
  inj' x y := x.inductionOn fun a ↦ y.inductionOn fun b hEq ↦
    GreenLPoset.mk_eq_mk_iff.mpr
      ((principalRightCone_greenL_iff hRR (a := a) (b := b)).mp (GreenLPoset.mk_eq_mk_iff.mp hEq))
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦
    principalRightCone_greenLLE_iff hRR (a := a) (b := b)

@[simp, grind =] theorem principalRightConeGreenLOrderEmbedding_apply (hRR : IsRightReductive S)
    (a : S) : principalRightConeGreenLOrderEmbedding hRR (GreenLPoset.mk a) =
      GreenLPoset.mk (principalRightConeHom a) := rfl

/-- The image of `principalRightConeGreenLOrderEmbedding` is a lower set in
`GreenLPoset (Cone (RightIdealCat S))ᵐᵒᵖ`. -/
theorem isLowerSet_range_principalRightConeGreenLOrderEmbedding (hRR : IsRightReductive S) :
    IsLowerSet (Set.range (principalRightConeGreenLOrderEmbedding hRR)) := by
  rintro p q hqp ⟨x, rfl⟩
  induction x using GreenLPoset.inductionOn with | _ b =>
  induction q using GreenLPoset.inductionOn with | _ γ =>
  rw [principalRightConeGreenLOrderEmbedding_apply, GreenLPoset.le_iff] at hqp
  obtain ⟨u, rfl⟩ := exists_principalRightCone_eq_of_greenLLE hqp
  exact ⟨GreenLPoset.mk u, rfl⟩

end DualPrincipalCone

end DualityAndPrincipalCones

/-! ### 3. Functoriality of $\mathbb{R}(-)$ and Dual Cone Characterization
$\mathbb{R}(\widehat{C}^{\mathrm{op}}) \cong C$ -/

section FunctorialityAndDualConeIso

namespace RightIdealCat

/-- Covariant inclusion-preserving functor $\mathbb{R}(\varphi) : \mathbb{R}(S) \to \mathbb{R}(S')$
induced by a semigroup homomorphism $\varphi : S \to_{\mathrm{n}*} S'$. -/
noncomputable def mapFunctor {S : Type u₁} {S' : Type u₂} [Semigroup S] [Semigroup S']
    (φ : S →ₙ* S') : RightIdealCat S ⥤ RightIdealCat S' where
  obj I := mkObj (I.isIdempotentElem_gen.map φ)
  map {I J} f :=
    lMor (I.isIdempotentElem_gen.map φ) (J.isIdempotentElem_gen.map φ)
      (φ (homVal I.isIdempotentElem_gen J.isIdempotentElem_gen
        (eqToHom I.mkObj_gen ≫ f ≫ eqToHom J.mkObj_gen.symm)))
      (by rw [← map_mul, ← map_mul, homVal_spec])
  map_id I := by
    let he := I.isIdempotentElem_gen
    let c := eqToHom I.mkObj_gen ≫ 𝟙 I ≫ eqToHom I.mkObj_gen.symm
    have hval : homVal he he c = I.gen := by
      simp only [c, homVal, comp_toFun, id_toFun, eqToHom_toFun_coe]
    change lMor (he.map φ) (he.map φ) (φ (homVal he he c)) _ = _
    rw [← lMor_self (he.map φ), lMor_eq_lMor_same_iff, hval]
  map_comp {I J K} f g := by
    let heI := I.isIdempotentElem_gen; let heJ := J.isIdempotentElem_gen
    let heK := K.isIdempotentElem_gen
    let cf := eqToHom I.mkObj_gen ≫ f ≫ eqToHom J.mkObj_gen.symm
    let cg := eqToHom J.mkObj_gen ≫ g ≫ eqToHom K.mkObj_gen.symm
    let cfg := eqToHom I.mkObj_gen ≫ (f ≫ g) ≫ eqToHom K.mkObj_gen.symm
    have hfg' : cfg = cf ≫ cg := by simp [cf, cg, cfg, Category.assoc]
    have hval : homVal heI heK cfg = homVal heJ heK cg * homVal heI heJ cf := by
      rw [hfg']
      conv_lhs => rw [← lMor_homVal heI heJ cf, ← lMor_homVal heJ heK cg,
        lMor_comp_lMor, homVal_lMor]
    change lMor (heI.map φ) (heK.map φ) (φ (homVal heI heK cfg)) _ =
      lMor (heI.map φ) (heJ.map φ) (φ (homVal heI heJ cf)) _ ≫
        lMor (heJ.map φ) (heK.map φ) (φ (homVal heJ heK cg)) _
    rw [lMor_comp_lMor, lMor_eq_lMor_same_iff, hval, map_mul]

/-- The functor `RightIdealCat.mapFunctor φ` preserves inclusions. -/
instance instIsInclusionPreservingMapFunctor {S : Type u₁} {S' : Type u₂}
    [Semigroup S] [Semigroup S'] (φ : S →ₙ* S') :
    IsInclusionPreserving (mapFunctor φ) where
  map_incl {I J} hIJ := by
    let heI := I.isIdempotentElem_gen; let heJ := J.isIdempotentElem_gen
    have hReIJ : GreenRLE I.gen J.gen :=
      greenRLE_iff_rightPrincipalIdeal_subset.mpr (I.carrier_eq_gen ▸ J.carrier_eq_gen ▸ hIJ)
    have hsub' := (subLE_mkObj_iff (heI.map φ) (heJ.map φ)).mpr (hReIJ.map φ)
    let c := eqToHom I.mkObj_gen ≫ incl hIJ ≫ eqToHom J.mkObj_gen.symm
    have hval : homVal heI heJ c = I.gen := by
      simp only [c, homVal, comp_toFun, incl_toFun_coe, eqToHom_toFun_coe]
    have hu' : φ J.gen * φ (homVal heI heJ c) * φ I.gen = φ (homVal heI heJ c) := by
      rw [← map_mul, ← map_mul, homVal_spec heI heJ c]
    refine ⟨hsub', ?_⟩
    change lMor (heI.map φ) (heJ.map φ) (φ (homVal heI heJ c)) hu' = incl hsub'
    rw [incl_mkObj_eq_lMor (heI.map φ) (heJ.map φ) hsub', lMor_eq_lMor_same_iff, hval]

@[simp] theorem mapFunctor_obj_mkObj {S : Type u₁} {S' : Type u₂} [Semigroup S] [Semigroup S']
    (φ : S →ₙ* S') {e : S} (he : IsIdempotentElem e) :
    (mapFunctor φ).obj (mkObj he) = mkObj (he.map φ) :=
  (mkObj_eq_mkObj_iff ((mkObj he).isIdempotentElem_gen.map φ) (he.map φ)).mpr
    ((greenR_iff_rightPrincipalIdeal_eq.mpr (mkObj he).carrier_eq_gen.symm).map φ)

@[simp] theorem mapFunctor_obj_idealObj {S : Type u₁} {S' : Type u₂}
    [Semigroup S] [Semigroup S'] [IsRegularSemigroup S] [IsRegularSemigroup S']
    (φ : S →ₙ* S') (a : S) :
    (mapFunctor φ).obj (idealObj a) = idealObj (φ a) := by
  obtain ⟨f, hf, hRf⟩ := IsRegularSemigroup.isRegular.exists_isIdempotentElem_greenR a
  rw [idealObj_eq_mkObj_of_greenR hf hRf.symm, mapFunctor_obj_mkObj,
    idealObj_eq_mkObj_of_greenR (hf.map φ) (hRf.symm.map φ)]

/-- Action of `RightIdealCat.mapFunctor φ` on a Nambooripad morphism $l(e, u, f)$. -/
theorem mapFunctor_map_lMor {S : Type u₁} {S' : Type u₂} [Semigroup S] [Semigroup S']
    (φ : S →ₙ* S') {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (u : S) (hu : f * u * e = u) :
    (mapFunctor φ).map (lMor he hf u hu) =
      eqToHom (mapFunctor_obj_mkObj φ he) ≫
        lMor (he.map φ) (hf.map φ) (φ u) (by rw [← map_mul, ← map_mul, hu]) ≫
        eqToHom (mapFunctor_obj_mkObj φ hf).symm := by
  let I := mkObj he; let J := mkObj hf
  let c := eqToHom I.mkObj_gen ≫ lMor he hf u hu ≫ eqToHom J.mkObj_gen.symm
  have hval : homVal I.isIdempotentElem_gen J.isIdempotentElem_gen c = u * I.gen := by
    simp only [c, homVal, comp_toFun, eqToHom_toFun_coe, lMor_toFun_coe]
  refine Hom.ext_val fun x ↦ ?_
  change φ (homVal I.isIdempotentElem_gen J.isIdempotentElem_gen c) * x.val = _
  simp only [comp_toFun, eqToHom_toFun_coe, lMor_toFun_coe, hval, map_mul, mul_assoc]
  have hx : φ I.gen * x.val = x.val :=
    (I.isIdempotentElem_gen.map φ).mul_eq_right_of_greenRLE
        (mem_rightPrincipalIdeal_iff.mp x.property)
  rw [hx]

/-- Functoriality of `RightIdealCat.mapFunctor` on the identity semigroup homomorphism. -/
@[simp] theorem mapFunctor_id (S : Type u) [Semigroup S] :
    mapFunctor (MulHom.id S) = 𝟭 (RightIdealCat S) := by
  refine CategoryTheory.Functor.ext (fun I ↦ I.mkObj_gen) fun I J f ↦ ?_
  exact lMor_homVal I.isIdempotentElem_gen J.isIdempotentElem_gen
    (eqToHom I.mkObj_gen ≫ f ≫ eqToHom J.mkObj_gen.symm)

/-- Functoriality of `RightIdealCat.mapFunctor` on compositions of semigroup homomorphisms. -/
@[simp] theorem mapFunctor_comp {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    [Semigroup S] [Semigroup S'] [Semigroup S''] (φ : S →ₙ* S') (ψ : S' →ₙ* S'') :
    mapFunctor (ψ.comp φ) = mapFunctor φ ⋙ mapFunctor ψ := by
  have hobj : ∀ I : RightIdealCat S,
      (mapFunctor (ψ.comp φ)).obj I = (mapFunctor φ ⋙ mapFunctor ψ).obj I := fun I ↦ by
    change mkObj (I.isIdempotentElem_gen.map (ψ.comp φ)) =
      (mapFunctor ψ).obj (mkObj (I.isIdempotentElem_gen.map φ))
    rw [mapFunctor_obj_mkObj]
  refine CategoryTheory.Functor.ext hobj fun I J f ↦ ?_
  let heI := I.isIdempotentElem_gen; let heJ := J.isIdempotentElem_gen
  let c := eqToHom I.mkObj_gen ≫ f ≫ eqToHom J.mkObj_gen.symm
  let u := homVal heI heJ c
  have hu' : φ J.gen * φ u * φ I.gen = φ u := by
    rw [← map_mul, ← map_mul, homVal_spec heI heJ c]
  have hmap : (mapFunctor φ ⋙ mapFunctor ψ).map f =
      eqToHom (hobj I).symm ≫ (mapFunctor (ψ.comp φ)).map f ≫ eqToHom (hobj J) :=
    mapFunctor_map_lMor ψ (heI.map φ) (heJ.map φ) (φ u) hu'
  rw [hmap]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]

/-- Normal-category isomorphism $\mathbb{R}(S) \cong \mathbb{R}(S')$ induced by a semigroup
isomorphism $e : S \simeq_* S'$. -/
noncomputable def mapNormalCatIso {S : Type u₁} {S' : Type u₂} [Semigroup S] [Semigroup S']
    (e : S ≃* S') : NormalCatIso (RightIdealCat S) (RightIdealCat S') where
  functor := mapFunctor e.toMulHom
  inverse := mapFunctor e.symm.toMulHom
  inv_obj_functor I := by
    have hcomp : e.symm.toMulHom.comp e.toMulHom = MulHom.id S := by
      ext x; exact e.symm_apply_apply x
    have hF : mapFunctor e.toMulHom ⋙ mapFunctor e.symm.toMulHom = 𝟭 (RightIdealCat S) := by
      rw [← mapFunctor_comp, hcomp, mapFunctor_id]
    exact congrArg (fun F : RightIdealCat S ⥤ RightIdealCat S ↦ F.obj I) hF
  functor_obj_inv J := by
    have hcomp : e.toMulHom.comp e.symm.toMulHom = MulHom.id S' := by
      ext x; exact e.apply_symm_apply x
    have hF : mapFunctor e.symm.toMulHom ⋙ mapFunctor e.toMulHom = 𝟭 (RightIdealCat S') := by
      rw [← mapFunctor_comp, hcomp, mapFunctor_id]
    exact congrArg (fun F : RightIdealCat S' ⥤ RightIdealCat S' ↦ F.obj J) hF
  inv_map_functor {I J} f := by
    have hcomp : e.symm.toMulHom.comp e.toMulHom = MulHom.id S := by
      ext x; exact e.symm_apply_apply x
    have hF : mapFunctor e.toMulHom ⋙ mapFunctor e.symm.toMulHom = 𝟭 (RightIdealCat S) := by
      rw [← mapFunctor_comp, hcomp, mapFunctor_id]
    have hhom := CategoryTheory.Functor.congr_hom hF f
    simp only [Functor.comp_map, Functor.id_map] at hhom
    rw [hhom]; simp [Category.assoc]
  functor_map_inv {I J} g := by
    have hcomp : e.toMulHom.comp e.symm.toMulHom = MulHom.id S' := by
      ext x; exact e.apply_symm_apply x
    have hF : mapFunctor e.symm.toMulHom ⋙ mapFunctor e.toMulHom = 𝟭 (RightIdealCat S') := by
      rw [← mapFunctor_comp, hcomp, mapFunctor_id]
    have hhom := CategoryTheory.Functor.congr_hom hF g
    simp only [Functor.comp_map, Functor.id_map] at hhom
    rw [hhom]; simp [Category.assoc]
  isInclusionPreserving_functor := inferInstance
  isInclusionPreserving_inverse := inferInstance

@[simp] theorem mapNormalCatIso_functor {S : Type u₁} {S' : Type u₂}
    [Semigroup S] [Semigroup S'] (e : S ≃* S') :
    (mapNormalCatIso e).functor = mapFunctor e.toMulHom := rfl

@[simp] theorem mapNormalCatIso_inverse {S : Type u₁} {S' : Type u₂}
    [Semigroup S] [Semigroup S'] (e : S ≃* S') :
    (mapNormalCatIso e).inverse = mapFunctor e.symm.toMulHom := rfl

@[simp] theorem mapNormalCatIso_symm {S : Type u₁} {S' : Type u₂}
    [Semigroup S] [Semigroup S'] (e : S ≃* S') :
    (mapNormalCatIso e).symm = mapNormalCatIso e.symm := rfl

end RightIdealCat

private lemma leftIdealCat_mapNormalCatIso_mapCone_principalCone {S : Type u₁} {S' : Type u₂}
    [Semigroup S] [Semigroup S'] [IsRegularSemigroup S] [IsRegularSemigroup S']
    (φ : S ≃* S') (a : S) :
    (LeftIdealCat.mapNormalCatIso φ).mapCone (principalCone a) = principalCone (φ a) := by
  have hv : ((LeftIdealCat.mapNormalCatIso φ).mapCone (principalCone a)).vertex =
      (principalCone (φ a)).vertex := by
    rw [NormalCatIso.mapCone_vertex, LeftIdealCat.mapNormalCatIso_functor, principalCone_vertex,
      principalCone_vertex, LeftIdealCat.mapFunctor_obj_idealObj]; rfl
  refine Cone.ext_of_vertex_eq hv fun J ↦ LeftIdealCat.Hom.ext_val fun x ↦ ?_
  obtain ⟨f, hf, rfl⟩ := J.exists_mkObj
  obtain ⟨g, hg, hLga⟩ := IsRegularSemigroup.isRegular.exists_isIdempotentElem_greenL a
  have ha_v : (principalCone a).vertex = LeftIdealCat.mkObj hg :=
    LeftIdealCat.idealObj_eq_mkObj_of_greenL hg hLga.symm
  have hobj : (LeftIdealCat.mapNormalCatIso φ).inverse.obj (LeftIdealCat.mkObj hf) =
      LeftIdealCat.mkObj (hf.map φ.symm.toMulHom) := by
    rw [LeftIdealCat.mapNormalCatIso_inverse, LeftIdealCat.mapFunctor_obj_mkObj]
  let ψ : LeftIdealCat.mkObj (hf.map φ.symm.toMulHom) ⟶ LeftIdealCat.mkObj hg :=
    eqToHom hobj.symm ≫
      (principalCone a).app ((LeftIdealCat.mapNormalCatIso φ).inverse.obj (LeftIdealCat.mkObj hf)) ≫
      eqToHom ha_v
  let u := LeftIdealCat.homVal (hf.map φ.symm.toMulHom) hg ψ
  have hu : u = φ.symm f * a := by
    have hu_left : φ.symm f * u = u :=
      mul_left_of_idem_mul_idem' (hf.map φ.symm.toMulHom) (LeftIdealCat.homVal_spec _ hg ψ)
    have h1 : (ψ.toFun ⟨φ.symm f, by
        rw [LeftIdealCat.mkObj_carrier, mem_leftPrincipalIdeal_iff]; exact GreenLLE.refl _⟩).val =
        u := by
      conv_lhs => rw [← LeftIdealCat.rMor_homVal (hf.map φ.symm.toMulHom) hg ψ]
      rw [LeftIdealCat.rMor_toFun_coe]
      exact hu_left
    rw [← h1]
    simp only [ψ, LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe,
      principalCone_app_toFun_coe, MulEquiv.toMulHom_eq_coe, MulHom.coe_coe]
  have hψ_app : (principalCone a).app
      ((LeftIdealCat.mapNormalCatIso φ).inverse.obj (LeftIdealCat.mkObj hf)) =
      eqToHom hobj ≫ LeftIdealCat.rMor (hf.map φ.symm.toMulHom) hg u
          (LeftIdealCat.homVal_spec _ hg ψ) ≫ eqToHom ha_v.symm := by
    rw [LeftIdealCat.rMor_homVal]
    simp only [ψ, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp]
  have hmap_val : ∀ w : ((LeftIdealCat.mapFunctor φ.toMulHom).obj
      (LeftIdealCat.mkObj (hf.map φ.symm.toMulHom))).carrier,
      (((LeftIdealCat.mapFunctor φ.toMulHom).map
        (LeftIdealCat.rMor (hf.map φ.symm.toMulHom) hg u
          (LeftIdealCat.homVal_spec _ hg ψ))).toFun w).val = w.val * φ.toMulHom u := fun w ↦ by
    rw [LeftIdealCat.mapFunctor_map_rMor, LeftIdealCat.comp_toFun, LeftIdealCat.comp_toFun,
      LeftIdealCat.eqToHom_toFun_coe, LeftIdealCat.rMor_toFun_coe, LeftIdealCat.eqToHom_toFun_coe]
  have hmap_val' : ∀ w₀ : ((LeftIdealCat.mapNormalCatIso φ).functor.obj
      (LeftIdealCat.mkObj (hf.map φ.symm.toMulHom))).carrier,
      (((LeftIdealCat.mapNormalCatIso φ).functor.map
        (LeftIdealCat.rMor (hf.map φ.symm.toMulHom) hg u
          (LeftIdealCat.homVal_spec _ hg ψ))).toFun w₀).val = w₀.val * φ.toMulHom u :=
    fun w₀ ↦ hmap_val w₀
  rw [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe, principalCone_app_toFun_coe,
    NormalCatIso.mapCone_app, LeftIdealCat.comp_toFun, hψ_app, Functor.map_comp,
    Functor.map_comp, functor_map_eqToHom', functor_map_eqToHom',
    LeftIdealCat.comp_toFun, LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe,
    hmap_val', LeftIdealCat.eqToHom_toFun_coe, LeftIdealCat.eqToHom_toFun_coe, hu]
  simp only [MulEquiv.toMulHom_eq_coe, MulHom.coe_coe, map_mul, φ.apply_symm_apply, ← mul_assoc,
    hf.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp x.property)]

/-- Dual cone characterization: for any normal category $C$, `RightIdealCat (Cone C)ᵐᵒᵖ` is
isomorphic as a normal category to $C$. -/
noncomputable def coneOpRightIdealCatNormalCatIso (C : Type u) [Category.{v} C]
    [NormalCategory C] : NormalCatIso (RightIdealCat (Cone C)ᵐᵒᵖ) C :=
  let φ : (Cone C)ᵐᵒᵖᵐᵒᵖ ≃* Cone C :=
    { toFun := fun x ↦ x.unop.unop
      invFun := fun γ ↦ MulOpposite.op (MulOpposite.op γ)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let e₁ := rightIdealCatNormalCatIsoLeftOp (Cone C)ᵐᵒᵖ
  let e₂ := LeftIdealCat.mapNormalCatIso φ
  let e₃ := coneLeftIdealCatNormalCatIso C
  { functor := e₁.functor ⋙ e₂.functor ⋙ e₃.functor
    inverse := e₃.inverse ⋙ e₂.inverse ⋙ e₁.inverse
    inv_obj_functor a := by
      simp only [Functor.comp_obj, e₃.inv_obj_functor, e₂.inv_obj_functor, e₁.inv_obj_functor]
    functor_obj_inv c := by
      simp only [Functor.comp_obj, e₁.functor_obj_inv, e₂.functor_obj_inv, e₃.functor_obj_inv]
    inv_map_functor {a b} f := by
      simp only [Functor.comp_map]
      have h3 := congrArg (fun m ↦
          eqToHom (congrArg (e₁.inverse.obj ∘ e₂.inverse.obj)
            (e₃.inv_obj_functor (e₂.functor.obj (e₁.functor.obj a)))) ≫
          (e₁.inverse.map ∘ e₂.inverse.map) m ≫
          eqToHom (congrArg (e₁.inverse.obj ∘ e₂.inverse.obj)
            (e₃.inv_obj_functor (e₂.functor.obj (e₁.functor.obj b))).symm))
        (e₃.inv_map_functor (e₂.functor.map (e₁.functor.map f)))
      have h2 := congrArg (fun m ↦
          eqToHom (congrArg e₁.inverse.obj (e₂.inv_obj_functor (e₁.functor.obj a))) ≫
          e₁.inverse.map m ≫
          eqToHom (congrArg e₁.inverse.obj (e₂.inv_obj_functor (e₁.functor.obj b)).symm))
        (e₂.inv_map_functor (e₁.functor.map f))
      simp only [Function.comp_apply, Functor.map_comp, functor_map_eqToHom', Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc,
        Category.id_comp] at h3 h2
      rw [h3, h2]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      exact e₁.inv_map_functor f
    functor_map_inv {c₁ c₂} f := by
      simp only [Functor.comp_map]
      have h1 := congrArg (fun m ↦
          eqToHom (congrArg (e₃.functor.obj ∘ e₂.functor.obj)
            (e₁.functor_obj_inv (e₂.inverse.obj (e₃.inverse.obj c₁)))) ≫
          (e₃.functor.map ∘ e₂.functor.map) m ≫
          eqToHom (congrArg (e₃.functor.obj ∘ e₂.functor.obj)
            (e₁.functor_obj_inv (e₂.inverse.obj (e₃.inverse.obj c₂))).symm))
        (e₁.functor_map_inv (e₂.inverse.map (e₃.inverse.map f)))
      have h2 := congrArg (fun m ↦
          eqToHom (congrArg e₃.functor.obj (e₂.functor_obj_inv (e₃.inverse.obj c₁))) ≫
          e₃.functor.map m ≫
          eqToHom (congrArg e₃.functor.obj (e₂.functor_obj_inv (e₃.inverse.obj c₂)).symm))
        (e₂.functor_map_inv (e₃.inverse.map f))
      simp only [Function.comp_apply, Functor.map_comp, functor_map_eqToHom', Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc,
        Category.id_comp] at h1 h2
      rw [h1, h2]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      exact e₃.functor_map_inv f
    isInclusionPreserving_functor := inferInstance
    isInclusionPreserving_inverse := inferInstance }

/-- Transporting a dual principal cone along `coneOpRightIdealCatNormalCatIso C` recovers `a.unop`.
-/
@[simp] theorem coneOpRightIdealCatNormalCatIso_mapCone_principalRightCone
    {C : Type u} [Category.{v} C] [NormalCategory C] (a : (Cone C)ᵐᵒᵖ) :
    (coneOpRightIdealCatNormalCatIso C).mapCone (principalRightCone a) = a.unop := by
  let φ : (Cone C)ᵐᵒᵖᵐᵒᵖ ≃* Cone C :=
    { toFun := fun x ↦ x.unop.unop
      invFun := fun γ ↦ MulOpposite.op (MulOpposite.op γ)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let e₁ := rightIdealCatNormalCatIsoLeftOp (Cone C)ᵐᵒᵖ
  let e₂ := LeftIdealCat.mapNormalCatIso φ
  let e₃ := coneLeftIdealCatNormalCatIso C
  have hcomp : (coneOpRightIdealCatNormalCatIso C).mapCone (principalRightCone a) =
      e₃.mapCone (e₂.mapCone (e₁.mapCone (principalRightCone a))) := by
    have hv : ((coneOpRightIdealCatNormalCatIso C).mapCone (principalRightCone a)).vertex =
        (e₃.mapCone (e₂.mapCone (e₁.mapCone (principalRightCone a)))).vertex := rfl
    refine Cone.ext_of_vertex_eq hv fun c ↦ ?_
    have hL : ((coneOpRightIdealCatNormalCatIso C).mapCone (principalRightCone a)).app c ≫
        eqToHom hv =
        eqToHom ((coneOpRightIdealCatNormalCatIso C).functor_obj_inv c).symm ≫
          ((coneOpRightIdealCatNormalCatIso C).functor.map ((principalRightCone a).app
            ((coneOpRightIdealCatNormalCatIso C).inverse.obj c)) ≫ eqToHom hv) :=
      (congrArg (· ≫ eqToHom hv) (NormalCatIso.mapCone_app _ _ c)).trans (Category.assoc _ _ _)
    let d₀ := (principalRightCone a).app (e₁.inverse.obj (e₂.inverse.obj (e₃.inverse.obj c)))
    have h12 : e₂.functor.map ((e₁.mapCone (principalRightCone a)).app
          (e₂.inverse.obj (e₃.inverse.obj c))) =
        e₂.functor.map (eqToHom (e₁.functor_obj_inv (e₂.inverse.obj (e₃.inverse.obj c))).symm) ≫
          e₂.functor.map (e₁.functor.map d₀) :=
      (congrArg e₂.functor.map (NormalCatIso.mapCone_app e₁ (principalRightCone a) _)).trans
        (e₂.functor.map_comp _ _)
    have h23 : e₃.functor.map ((e₂.mapCone (e₁.mapCone (principalRightCone a))).app
          (e₃.inverse.obj c)) =
        e₃.functor.map (eqToHom (e₂.functor_obj_inv (e₃.inverse.obj c)).symm) ≫
          e₃.functor.map (e₂.functor.map (eqToHom
            (e₁.functor_obj_inv (e₂.inverse.obj (e₃.inverse.obj c))).symm)) ≫
          e₃.functor.map (e₂.functor.map (e₁.functor.map d₀)) := by
      have s1 : (e₂.mapCone (e₁.mapCone (principalRightCone a))).app (e₃.inverse.obj c) =
          eqToHom (e₂.functor_obj_inv (e₃.inverse.obj c)).symm ≫
            (e₂.functor.map (eqToHom
              (e₁.functor_obj_inv (e₂.inverse.obj (e₃.inverse.obj c))).symm) ≫
            e₂.functor.map (e₁.functor.map d₀)) :=
        (NormalCatIso.mapCone_app e₂ _ _).trans (congrArg (_ ≫ ·) h12)
      exact (congrArg e₃.functor.map s1).trans
        ((e₃.functor.map_comp _ _).trans (congrArg (_ ≫ ·) (e₃.functor.map_comp _ _)))
    have hR : (e₃.mapCone (e₂.mapCone (e₁.mapCone (principalRightCone a)))).app c =
        eqToHom ((e₃.functor_obj_inv c).symm.trans
          ((congrArg e₃.functor.obj (e₂.functor_obj_inv (e₃.inverse.obj c)).symm).trans
            (congrArg (e₃.functor.obj ∘ e₂.functor.obj)
              (e₁.functor_obj_inv (e₂.inverse.obj (e₃.inverse.obj c))).symm))) ≫
          e₃.functor.map (e₂.functor.map (e₁.functor.map d₀)) := by
      refine (NormalCatIso.mapCone_app e₃ _ c).trans ?_
      refine (congrArg (_ ≫ ·) h23).trans ?_
      rw [functor_map_eqToHom', functor_map_eqToHom', functor_map_eqToHom']
      have eq2 : ∀ {x y z u w : C} (p : x = y) (q : y = z) (r : z = u) (s : x = u) (m : u ⟶ w),
          eqToHom p ≫ eqToHom q ≫ eqToHom r ≫ m = eqToHom s ≫ m := by
        intro _ _ _ _ _ p q r _ _; cases p; cases q; cases r; simp
      exact eq2 _ _ _ _ _
    have eq_helper : ∀ {x y z : C} (p r : x = y) (q : z = z) (m : y ⟶ z),
        eqToHom p ≫ (m ≫ eqToHom q) = eqToHom r ≫ m := by
      intro x y z p r q m; cases p; cases q; simp
    rw [hL, hR]
    exact eq_helper _ _ hv _
  rw [hcomp]
  have h1 : e₁.mapCone (principalRightCone a) = principalCone (MulOpposite.op a) := by
    rw [principalRightCone, leftIdealCatOpNormalCatIsoRight]
    exact NormalCatIso.mapCone_symm_mapCone e₁ (principalCone (MulOpposite.op a))
  rw [h1, leftIdealCat_mapNormalCatIso_mapCone_principalCone φ (MulOpposite.op a)]
  exact coneLeftIdealCatNormalCatIso_mapCone_principalCone a.unop

/-- For any normal category $C$, the dual principal cone homomorphism
$\bar{\lambda} : \widehat{C}^{\mathrm{op}} \to
\widehat{\mathbb{R}(\widehat{C}^{\mathrm{op}})}^{\mathrm{op}}$ is bijective. -/
theorem bijective_principalRightConeHom_cone {C : Type u} [Category.{v} C] [NormalCategory C] :
    Function.Bijective (principalRightConeHom (S := (Cone C)ᵐᵒᵖ)) := by
  let e := (coneOpRightIdealCatNormalCatIso C).coneMulEquiv
  have hleft : ∀ a : (Cone C)ᵐᵒᵖ, e (principalRightConeHom a).unop = a.unop := fun a ↦ by
    rw [principalRightConeHom_apply, MulOpposite.unop_op, NormalCatIso.coneMulEquiv_apply,
      coneOpRightIdealCatNormalCatIso_mapCone_principalRightCone]
  refine ⟨fun a b hab ↦ MulOpposite.unop_injective (by rw [← hleft a, ← hleft b, hab]),
    fun δ ↦ ⟨MulOpposite.op (e δ.unop), MulOpposite.unop_injective (e.injective ?_)⟩⟩
  rw [hleft, MulOpposite.unop_op]

end FunctorialityAndDualConeIso

/-! ### 4. Inverse Semigroup Symmetry $\mathbb{L}(S) \cong \mathbb{R}(S)$ -/

section InverseSemigroupSymmetry

private lemma greenLLE_star_iff_greenRLE {S : Type u} [InverseSemigroup S] {x a : S} :
    GreenLLE (star x) (star a) ↔ GreenRLE x a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases greenLLE_cases' h with heq | ⟨s, hsa⟩
    · exact (star_injective heq) ▸ GreenRLE.refl a
    · exact (show a * star s = x by simpa only [star_mul, star_star] using congrArg star hsa) ▸
        greenRLE_mul_right a (star s)
  · rcases greenRLE_cases' h with hxa | ⟨s, has⟩
    · exact hxa ▸ GreenLLE.refl (star a)
    · exact (show star s * star a = star x by simpa only [star_mul] using congrArg star has) ▸
        greenLLE_mul_left (star s) (star a)

/-- For an inverse semigroup $S$, the left ideal category $\mathbb{L}(S)$ and right ideal category
$\mathbb{R}(S)$ are canonically isomorphic as normal categories via $S e \mapsto e S$ and
$r(e, u, f) \mapsto l(e, u^*, f)$. -/
def inverseLeftRightNormalCatIso (S : Type u) [InverseSemigroup S] :
    NormalCatIso (LeftIdealCat S) (RightIdealCat S) where
  functor :=
    { obj := fun I ↦ ⟨{x : S | star x ∈ I.carrier}, by
        obtain ⟨e, he, hI⟩ := I.exists_idempotent
        have he_s := InverseSemigroup.star_eq_self_of_mem_idempotents he
        refine ⟨e, he, Set.ext fun x ↦ ?_⟩
        rw [Set.mem_ofPred_eq, hI, mem_leftPrincipalIdeal_iff, mem_rightPrincipalIdeal_iff,
          ← he_s, greenLLE_star_iff_greenRLE, he_s]⟩
      map := fun φ ↦ ⟨fun y ↦ ⟨star (φ.toFun ⟨star y.val, y.property⟩).val, by
          simpa only [Set.mem_ofPred_eq, star_star] using
              (φ.toFun ⟨star y.val, y.property⟩).property⟩,
        let ⟨u, hu⟩ := φ.exists_mul_right
        ⟨star u, fun y ↦ by
          change star (φ.toFun ⟨star y.val, y.property⟩).val = star u * y.val
          rw [hu ⟨star y.val, y.property⟩, star_mul, star_star]⟩⟩
      map_id := fun _ ↦ RightIdealCat.Hom.ext_val fun y ↦ star_star y.val
      map_comp := fun _ φ₂ ↦ RightIdealCat.Hom.ext_val fun _ ↦
        congrArg (fun z ↦ star (φ₂.toFun z).val) (Subtype.ext (star_star _).symm) }
  inverse :=
    { obj := fun J ↦ ⟨{x : S | star x ∈ J.carrier}, by
        obtain ⟨e, he, hJ⟩ := J.exists_idempotent
        have he_s := InverseSemigroup.star_eq_self_of_mem_idempotents he
        refine ⟨e, he, Set.ext fun x ↦ ?_⟩
        rw [Set.mem_ofPred_eq, hJ, mem_rightPrincipalIdeal_iff, mem_leftPrincipalIdeal_iff]
        have hiff := greenLLE_star_iff_greenRLE (x := star x) (a := e)
        rw [star_star, he_s] at hiff; exact hiff.symm⟩
      map := fun ψ ↦ ⟨fun x ↦ ⟨star (ψ.toFun ⟨star x.val, x.property⟩).val, by
          simpa only [Set.mem_ofPred_eq, star_star] using
              (ψ.toFun ⟨star x.val, x.property⟩).property⟩,
        let ⟨v, hv⟩ := ψ.exists_mul_left
        ⟨star v, fun x ↦ by
          change star (ψ.toFun ⟨star x.val, x.property⟩).val = x.val * star v
          rw [hv ⟨star x.val, x.property⟩, star_mul, star_star]⟩⟩
      map_id := fun _ ↦ LeftIdealCat.Hom.ext_val fun x ↦ star_star x.val
      map_comp := fun _ ψ₂ ↦ LeftIdealCat.Hom.ext_val fun _ ↦
        congrArg (fun z ↦ star (ψ₂.toFun z).val) (Subtype.ext (star_star _).symm) }
  inv_obj_functor _ := LeftIdealCat.ext (Set.ext fun _ ↦ by simp)
  functor_obj_inv _ := RightIdealCat.ext (Set.ext fun _ ↦ by simp)
  inv_map_functor {I _} φ := LeftIdealCat.Hom.ext_val fun x ↦ by
    simp only [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe]
    have hx : (⟨star (star x.val), by simp⟩ : I.carrier) = x := Subtype.ext (star_star x.val)
    change star (star (φ.toFun ⟨star (star x.val), _⟩).val) = (φ.toFun x).val; rw [star_star, hx]
  functor_map_inv {I _} ψ := RightIdealCat.Hom.ext_val fun y ↦ by
    simp only [RightIdealCat.comp_toFun, RightIdealCat.eqToHom_toFun_coe]
    have hy : (⟨star (star y.val), by simp⟩ : I.carrier) = y := Subtype.ext (star_star y.val)
    change star (star (ψ.toFun ⟨star (star y.val), _⟩).val) = (ψ.toFun y).val; rw [star_star, hy]
  isInclusionPreserving_functor := ⟨fun hIJ ↦
    ⟨fun _ hy ↦ hIJ hy, RightIdealCat.Hom.ext_val fun y ↦ star_star y.val⟩⟩
  isInclusionPreserving_inverse := ⟨fun hIJ ↦
    ⟨fun _ hx ↦ hIJ hx, LeftIdealCat.Hom.ext_val fun x ↦ star_star x.val⟩⟩

@[simp] theorem inverseLeftRightNormalCatIso_functor_obj_mkObj {S : Type u} [InverseSemigroup S]
    {e : S} (he : IsIdempotentElem e) :
    (inverseLeftRightNormalCatIso S).functor.obj (LeftIdealCat.mkObj he) =
      RightIdealCat.mkObj he := by
  ext x
  have he_s := InverseSemigroup.star_eq_self_of_mem_idempotents he
  have h0 : x ∈ ((inverseLeftRightNormalCatIso S).functor.obj (LeftIdealCat.mkObj he)).carrier ↔
      star x ∈ leftPrincipalIdeal e := Iff.rfl
  rw [h0, RightIdealCat.mkObj_carrier, mem_leftPrincipalIdeal_iff, mem_rightPrincipalIdeal_iff,
    ← he_s, greenLLE_star_iff_greenRLE, he_s]

@[simp] theorem inverseLeftRightNormalCatIso_inverse_obj_mkObj {S : Type u} [InverseSemigroup S]
    {e : S} (he : IsIdempotentElem e) :
    (inverseLeftRightNormalCatIso S).inverse.obj (RightIdealCat.mkObj he) =
      LeftIdealCat.mkObj he := by
  rw [← inverseLeftRightNormalCatIso_functor_obj_mkObj he,
    (inverseLeftRightNormalCatIso S).inv_obj_functor]

/-- Order isomorphism $(v\mathbb{L}(S), \preceq) \simeq_o (v\mathbb{R}(S), \sqsubseteq)$ for an
inverse semigroup $S$. -/
def inverseLeftRightSubobjectOrderIso (S : Type u) [InverseSemigroup S] :
    SubobjectOrder (LeftIdealCat S) ≃o SubobjectOrder (RightIdealCat S) :=
  (inverseLeftRightNormalCatIso S).subobjectOrderIso

/-- Order isomorphism $(v\mathbb{L}(S), \preceq) \simeq_o E(S)$ (`IdempotentPoset S`) for an
inverse semigroup $S$. -/
noncomputable def inverseLeftIdealSubobjectOrderIsoIdempotentPoset (S : Type u)
    [InverseSemigroup S] : SubobjectOrder (LeftIdealCat S) ≃o IdempotentPoset S :=
  let hLU := (InverseSemigroup.hasUniqueInverses S).isLUnipotent
  { toFun := fun I ↦ ⟨(ofSubobjectOrder I).gen, (ofSubobjectOrder I).isIdempotentElem_gen⟩
    invFun := fun e ↦ toSubobjectOrder (LeftIdealCat.mkObj e.isIdempotent)
    left_inv := fun I ↦ ofSubobjectOrder.injective (ofSubobjectOrder I).mkObj_gen
    right_inv := fun e ↦ IdempotentPoset.ext
      (hLU.2 e.isIdempotent (LeftIdealCat.mkObj e.isIdempotent).isIdempotentElem_gen
        (greenL_iff_leftPrincipalIdeal_eq.mpr
          (LeftIdealCat.mkObj e.isIdempotent).carrier_eq_gen)).symm
    map_rel_iff' := fun {I J} ↦ by
      let I₀ := ofSubobjectOrder I; let J₀ := ofSubobjectOrder J
      change IdempotentPoset.mk I₀.gen I₀.isIdempotentElem_gen ≤
          IdempotentPoset.mk J₀.gen J₀.isIdempotentElem_gen ↔ I₀.carrier ⊆ J₀.carrier
      rw [IdempotentPoset.le_iff, ← regularLE_idempotents_iff I₀.isIdempotentElem_gen
          J₀.isIdempotentElem_gen,
        ← hLU.idempotent_greenLLE_iff_regularLE I₀.isIdempotentElem_gen J₀.isIdempotentElem_gen,
        I₀.carrier_eq_gen, J₀.carrier_eq_gen, greenLLE_iff_leftPrincipalIdeal_subset] }

/-- Order isomorphism $(v\mathbb{R}(S), \sqsubseteq) \simeq_o E(S)$ (`IdempotentPoset S`) for an
inverse semigroup $S$. -/
noncomputable def inverseRightIdealSubobjectOrderIsoIdempotentPoset (S : Type u)
    [InverseSemigroup S] : SubobjectOrder (RightIdealCat S) ≃o IdempotentPoset S :=
  (inverseLeftRightSubobjectOrderIso S).symm.trans
    (inverseLeftIdealSubobjectOrderIsoIdempotentPoset S)

end InverseSemigroupSymmetry

/-! ### 5. Regular Monoids and Bounded-Above Ideal Categories -/

section RegularMonoid

variable (M : Type u) [Monoid M] [IsRegularSemigroup M]

/-- For any regular monoid $M$, `LeftIdealCat M` is bounded above with largest object $M \cdot 1$.
-/
instance instIsBoundedAboveNormalCategoryLeftIdealCat :
    IsBoundedAboveNormalCategory (LeftIdealCat M) where
  exists_top := ⟨LeftIdealCat.mkObj IsIdempotentElem.one, fun _ x _ ↦
    mem_leftPrincipalIdeal_iff.mpr (greenLLE_monoid_iff.mpr ⟨x, mul_one x⟩)⟩

/-- The largest object of `LeftIdealCat M` for a regular monoid $M$ is `LeftIdealCat.mkObj 1`. -/
@[simp] theorem topObj_leftIdealCat :
    topObj (LeftIdealCat M) = LeftIdealCat.mkObj (IsIdempotentElem.one (M := M)) :=
  topObj_eq_of_forall_subLE fun _ x _ ↦
    mem_leftPrincipalIdeal_iff.mpr (greenLLE_monoid_iff.mpr ⟨x, mul_one x⟩)

/-- For a regular monoid $M$, the principal cone `principalCone (1 : M)` is the identity cone. -/
@[simp] theorem principalCone_one :
    principalCone (1 : M) = (1 : Cone (LeftIdealCat M)) := by
  have htop : (principalCone (1 : M)).vertex = (1 : Cone (LeftIdealCat M)).vertex := by
    rw [principalCone_vertex, one_cone_vertex, topObj_leftIdealCat]
    ext x
    simp [mem_leftPrincipalIdeal_iff]
  refine Cone.ext_of_vertex_eq htop fun I ↦ LeftIdealCat.Hom.ext_val fun x ↦ ?_
  rw [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe,
    principalCone_app_toFun_coe, mul_one, one_cone_app, LeftIdealCat.incl_toFun_coe]

/-- **Nambooripad's Corollary III.17 (`prorm`)**: for any regular monoid $M$, the principal cone
homomorphism $\bar{\rho} : M \to \widehat{\mathbb{L}(M)}$ is a monoid isomorphism. -/
noncomputable def principalConeMulEquiv : M ≃* Cone (LeftIdealCat M) :=
  MulEquiv.ofBijective (principalConeHom (S := M))
    ⟨principalConeHom_injective_iff_isLeftReductive.mpr (Monoid.isLeftReductive M),
     fun γ ↦ by
       have hR : GreenRLE γ (principalCone (1 : M)) := by
         rw [principalCone_one]
         exact (one_mul γ) ▸ greenRLE_mul_right (1 : Cone (LeftIdealCat M)) γ
       exact exists_principalCone_eq_of_greenRLE hR⟩

@[simp] theorem principalConeMulEquiv_apply (a : M) :
    principalConeMulEquiv M a = principalCone a := rfl

/-- For any regular monoid $M$, `RightIdealCat M` is bounded above with largest object $1 \cdot M$.
-/
instance instIsBoundedAboveNormalCategoryRightIdealCat :
    IsBoundedAboveNormalCategory (RightIdealCat M) where
  exists_top := ⟨RightIdealCat.mkObj IsIdempotentElem.one, fun _ x _ ↦
    mem_rightPrincipalIdeal_iff.mpr (greenRLE_monoid_iff.mpr ⟨x, one_mul x⟩)⟩

/-- The largest object of `RightIdealCat M` for a regular monoid $M$ is `RightIdealCat.mkObj 1`. -/
@[simp] theorem topObj_rightIdealCat :
    topObj (RightIdealCat M) = RightIdealCat.mkObj (IsIdempotentElem.one (M := M)) :=
  topObj_eq_of_forall_subLE fun _ x _ ↦
    mem_rightPrincipalIdeal_iff.mpr (greenRLE_monoid_iff.mpr ⟨x, one_mul x⟩)

/-- For a regular monoid $M$, the dual principal cone `principalRightCone (1 : M)` is the identity
cone. -/
@[simp] theorem principalRightCone_one :
    principalRightCone (1 : M) = (1 : Cone (RightIdealCat M)) := by
  have htop : (principalRightCone (1 : M)).vertex = (1 : Cone (RightIdealCat M)).vertex := by
    rw [principalRightCone_vertex, one_cone_vertex, topObj_rightIdealCat]
    ext x
    simp [mem_rightPrincipalIdeal_iff]
  refine Cone.ext_of_vertex_eq htop fun I ↦ RightIdealCat.Hom.ext_val fun x ↦ ?_
  rw [RightIdealCat.comp_toFun, RightIdealCat.eqToHom_toFun_coe,
    principalRightCone_app_toFun_coe, one_mul, one_cone_app, RightIdealCat.incl_toFun_coe]

/-- Dual monoid isomorphism $M \simeq^* \widehat{\mathbb{R}(M)}^{\mathrm{op}}$ for any regular
monoid $M$. -/
noncomputable def principalRightConeMulEquiv : M ≃* (Cone (RightIdealCat M))ᵐᵒᵖ :=
  MulEquiv.ofBijective (principalRightConeHom (S := M))
    ⟨principalRightConeHom_injective_iff_isRightReductive.mpr (Monoid.isRightReductive M),
     fun γ ↦ by
       have hL : GreenLLE γ (principalRightConeHom (1 : M)) := by
         rw [principalRightConeHom_apply, principalRightCone_one, MulOpposite.op_one]
         exact (mul_one γ) ▸ greenLLE_mul_left γ (1 : (Cone (RightIdealCat M))ᵐᵒᵖ)
       exact exists_principalRightCone_eq_of_greenLLE hL⟩

@[simp] theorem principalRightConeMulEquiv_apply (a : M) :
    principalRightConeMulEquiv M a = principalRightConeHom a := rfl

end RegularMonoid

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- `LeftZeroSemigroup Bool` is a nontrivial right reductive regular semigroup with injective
`principalRightConeHom`, nontrivial `RightIdealCat`, and non-bounded-above `RightIdealCat`. -/
theorem leftZeroSemigroup_bool_rightIdealCat_witnesses :
    Nontrivial (RightIdealCat (LeftZeroSemigroup Bool)) ∧
      Function.Injective (principalRightConeHom (S := LeftZeroSemigroup Bool)) ∧
      ¬ IsBoundedAboveNormalCategory (RightIdealCat (LeftZeroSemigroup Bool)) := by
  let t : LeftZeroSemigroup Bool := ⟨true⟩; let f : LeftZeroSemigroup Bool := ⟨false⟩
  have ht : IsIdempotentElem t := rfl; have hf : IsIdempotentElem f := rfl
  have hnot : ∀ {x y : LeftZeroSemigroup Bool} (hx : IsIdempotentElem x)
      (hy : IsIdempotentElem y), x.val ≠ y.val →
      ¬ subLE (RightIdealCat.mkObj hx) (RightIdealCat.mkObj hy) := by
    intro x y hx hy hne hsub
    rcases greenRLE_cases' ((RightIdealCat.subLE_mkObj_iff hx hy).mp hsub) with h | ⟨_, h⟩
    · exact hne (congrArg LeftZeroSemigroup.val h)
    · exact hne (congrArg LeftZeroSemigroup.val h.symm)
  refine ⟨⟨⟨RightIdealCat.mkObj ht, RightIdealCat.mkObj hf,
      fun hEq ↦ hnot ht hf Bool.noConfusion (hEq ▸ subLE_refl _)⟩⟩,
    principalRightConeHom_injective_iff_isRightReductive.mpr
      leftZeroSemigroup_bool_witnesses.2.2.1,
    fun ⟨⟨I, hI⟩⟩ ↦ ?_⟩
  obtain ⟨⟨b⟩, he, rfl⟩ := I.exists_mkObj
  cases b
  · exact hnot ht he Bool.noConfusion (hI (RightIdealCat.mkObj ht))
  · exact hnot hf he Bool.noConfusion (hI (RightIdealCat.mkObj hf))

/-- Negative witness: on `RightZeroSemigroup Bool`, the dual principal cone homomorphism is not
injective (reflecting failure of right reductivity). -/
theorem not_injective_principalRightConeHom_rightZeroSemigroup_bool :
    ¬ Function.Injective (principalRightConeHom (S := RightZeroSemigroup Bool)) := by
  rw [principalRightConeHom_injective_iff_isRightReductive]
  exact rightZeroSemigroup_bool_witnesses.2.2.2.2.2

/-- Positive `[Nontrivial]` witness for regular monoids: `Multiplicative ℤ` has bounded-above
`LeftIdealCat` and `RightIdealCat` with nontrivial cone monoid
`Cone (LeftIdealCat (Multiplicative ℤ))`. -/
theorem multiplicative_int_regularMonoid_witnesses :
    IsBoundedAboveNormalCategory (LeftIdealCat (Multiplicative ℤ)) ∧
      IsBoundedAboveNormalCategory (RightIdealCat (Multiplicative ℤ)) ∧
      Nontrivial (Cone (LeftIdealCat (Multiplicative ℤ))) :=
  ⟨inferInstance, inferInstance,
    (principalConeMulEquiv (Multiplicative ℤ)).injective.nontrivial⟩

end Witnesses

end Semigroup
