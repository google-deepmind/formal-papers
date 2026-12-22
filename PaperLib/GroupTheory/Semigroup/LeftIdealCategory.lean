module

public import PaperLib.GroupTheory.Semigroup.NormalCategory
public import PaperLib.GroupTheory.Semigroup.Regular
public import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Nambooripad's Left Ideal Normal Category and Principal Cone Representations

This module develops K. S. S. Nambooripad's left principal ideal normal category $\mathbb{L}(S)$
of a regular semigroup $S$, principal cones and left reductive cone representations, the
characterization of small normal categories via $\mathbb{L}(\widehat{C}) \cong C$, and covariant
functoriality of $\mathbb{L}(-)$:

1. **Regular semigroup class, subobject order, and normal category transfer**
   (`Semigroup.IsRegularSemigroup`, `Semigroup.SubobjectOrder`,
   `Semigroup.NormalCatIso.subobjectOrderIso`, `Semigroup.NormalCatIso.normalCategoryOfRight`).
2. **Left ideal category $\mathbb{L}(S)$** (`Semigroup.LeftIdealCat`, `LeftIdealCat.mkObj`,
   `LeftIdealCat.rMor`, `LeftIdealCat.homVal`, `LeftIdealCat.rMor_eq_iff`,
   `LeftIdealCat.isIso_rMor_iff`, `LeftIdealCat.rMor_eq_iff_of_isLUnipotent`,
   `LeftIdealCat.retraction_mkObj_eq_rMor_of_isLUnipotent`,
   `LeftIdealCat.existsUnique_retraction_of_isLUnipotent`).
3. **Normal structure on $\mathbb{L}(S)$, principal cones, and left reductive semigroups**
   (`instNormalCategoryLeftIdealCat`, `LeftIdealCat.idealObj`, `principalCone`,
   `principalConeHom`, `principalConeHom_injective_iff_isLeftReductive`,
   `bijective_principalConeHom_srangeRestrict_iff_isLeftReductive`,
   `exists_principalCone_eq_of_greenRLE`, `principalCone_greenRLE_iff`, `principalCone_greenR_iff`,
   `principalConeGreenRClassEquiv`, `principalConeGreenROrderEmbedding`,
   `isLowerSet_range_principalConeGreenROrderEmbedding`).
4. **Cone left reductivity, $\mathbb{L}(\widehat{C}) \cong C$, normal category characterization,
   and functoriality** (`isLeftReductive_cone`, `Cone.leftIdealObj`,
   `coneLeftIdealCatNormalCatIso`, `coneLeftIdealCatNormalCatIso_mapCone_principalCone`,
   `bijective_principalConeHom_cone`, `exists_normalCategory_extending_iff`,
   `nonempty_normalCatIso_leftIdealCat_iff`, `LeftIdealCat.mapFunctor`,
   `LeftIdealCat.mapNormalCatIso`).
5. **Concrete `[Nontrivial]` witnesses** (`not_isRegularSemigroup_int`,
   `rightZeroSemigroup_bool_idealCat_witnesses`,
   `not_injective_principalConeHom_leftZeroSemigroup_bool`).

## Main declarations

- `Semigroup.IsRegularSemigroup`, `Semigroup.isRegularSemigroup_iff`, `Semigroup.SubobjectOrder`,
  `Semigroup.toSubobjectOrder`, `Semigroup.ofSubobjectOrder`,
  `Semigroup.instPartialOrderSubobjectOrder`, `Semigroup.NormalCatIso.subobjectOrderIso`,
  `Semigroup.NormalCatIso.normalCategoryOfRight`.
- `Semigroup.LeftIdealCat`, `Semigroup.LeftIdealCat.gen`, `Semigroup.LeftIdealCat.genMem`,
  `Semigroup.LeftIdealCat.isIdempotentElem_gen`, `Semigroup.LeftIdealCat.isRegular_gen`,
  `Semigroup.LeftIdealCat.Hom`, `Semigroup.LeftIdealCat.instSmallCategory`,
  `Semigroup.LeftIdealCat.instSubobjectCategory`, `Semigroup.LeftIdealCat.mkObj`,
  `Semigroup.LeftIdealCat.rMor`, `Semigroup.LeftIdealCat.homVal`,
  `Semigroup.LeftIdealCat.rMor_eq_iff`, `Semigroup.LeftIdealCat.isIso_rMor_iff`,
  `Semigroup.LeftIdealCat.rMor_eq_iff_of_isLUnipotent`,
  `Semigroup.LeftIdealCat.retraction_mkObj_eq_rMor_of_isLUnipotent`,
  `Semigroup.LeftIdealCat.existsUnique_retraction_of_isLUnipotent`.
- `Semigroup.instNormalCategoryLeftIdealCat`, `Semigroup.LeftIdealCat.idealObj`,
  `Semigroup.principalCone`, `Semigroup.principalConeHom`,
  `Semigroup.principalConeHom_injective_iff_isLeftReductive`,
  `Semigroup.bijective_principalConeHom_srangeRestrict_iff_isLeftReductive`,
  `Semigroup.exists_principalCone_eq_of_greenRLE`, `Semigroup.principalCone_greenRLE_iff`,
  `Semigroup.principalCone_greenR_iff`, `Semigroup.principalConeGreenRClassEquiv`,
  `Semigroup.principalConeGreenROrderEmbedding`,
  `Semigroup.isLowerSet_range_principalConeGreenROrderEmbedding`.
- `Semigroup.isLeftReductive_cone`, `Semigroup.Cone.leftIdealObj`,
  `Semigroup.coneLeftIdealCatNormalCatIso`,
  `Semigroup.coneLeftIdealCatNormalCatIso_mapCone_principalCone`,
  `Semigroup.bijective_principalConeHom_cone`, `Semigroup.exists_normalCategory_extending_iff`,
  `Semigroup.nonempty_normalCatIso_leftIdealCat_iff`.
- `Semigroup.LeftIdealCat.mapFunctor`, `Semigroup.LeftIdealCat.instIsInclusionPreservingMapFunctor`,
  `Semigroup.LeftIdealCat.mapFunctor_id`, `Semigroup.LeftIdealCat.mapFunctor_comp`,
  `Semigroup.LeftIdealCat.mapNormalCatIso`.
- `Semigroup.not_isRegularSemigroup_int`, `Semigroup.rightZeroSemigroup_bool_idealCat_witnesses`,
  `Semigroup.not_injective_principalConeHom_leftZeroSemigroup_bool`.

## References

* C S Preenu, A R Rajan, K S Zeenath, *Partial Order in the Normal Category Arising from Normal
  Bands*, arXiv:2105.01135 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

open CategoryTheory

universe u v u₁ v₁ u₂ v₂ u₃

/-! ### 1. Regular Semigroup Class, Subobject Order, and Normal Category Transfer -/

section RegularClassAndOrder

/-- Typeclass asserting that a semigroup $S$ is von Neumann regular (`Semigroup.IsRegular S`). -/
class IsRegularSemigroup (S : Type u) [Semigroup S] : Prop where
  /-- Every element of $S$ is von Neumann regular. -/
  isRegular : IsRegular S

@[simp, grind =] theorem isRegularSemigroup_iff {S : Type u} [Semigroup S] :
    IsRegularSemigroup S ↔ IsRegular S := ⟨fun h ↦ h.isRegular, fun h ↦ ⟨h⟩⟩

/-- Every group is a regular semigroup. -/
instance instIsRegularSemigroupGroup (G : Type u) [Group G] : IsRegularSemigroup G :=
  ⟨Group.isRegular G⟩

/-- Every inverse semigroup is a regular semigroup. -/
instance instIsRegularSemigroupInverse (S : Type u) [InverseSemigroup S] :
    IsRegularSemigroup S := ⟨InverseSemigroup.isRegular S⟩

/-- The opposite of a regular semigroup is a regular semigroup. -/
instance instIsRegularSemigroupMulOpposite (S : Type u) [Semigroup S] [h : IsRegularSemigroup S] :
    IsRegularSemigroup Sᵐᵒᵖ := ⟨isRegular_mulOpposite_iff.mpr h.isRegular⟩

/-- The cone semigroup of any normal category is a regular semigroup. -/
instance instIsRegularSemigroupCone (C : Type u) [Category.{v} C] [NormalCategory C] :
    IsRegularSemigroup (Cone C) := ⟨isRegular_cone⟩

/-- Every right-zero semigroup is a regular semigroup. -/
instance instIsRegularSemigroupRightZero (α : Type u) :
    IsRegularSemigroup (RightZeroSemigroup α) :=
  ⟨(isLUnipotent_rightZeroSemigroup α).isRegular⟩

/-- Every left-zero semigroup is a regular semigroup. -/
instance instIsRegularSemigroupLeftZero (α : Type u) :
    IsRegularSemigroup (LeftZeroSemigroup α) := ⟨fun a ↦ ⟨a, rfl⟩⟩

/-- Type synonym equipping the object type of a `SubobjectCategory` with its inclusion
`PartialOrder` $a \le b \iff \mathrm{subLE}\ a\ b$. -/
def SubobjectOrder (C : Type u) : Type u := C

/-- Canonical bijection from `C` to `SubobjectOrder C`. -/
def toSubobjectOrder {C : Type u} : C ≃ SubobjectOrder C := Equiv.refl C

/-- Canonical bijection from `SubobjectOrder C` to `C`. -/
def ofSubobjectOrder {C : Type u} : SubobjectOrder C ≃ C := Equiv.refl C

@[simp, grind =] theorem ofSubobjectOrder_toSubobjectOrder {C : Type u} (c : C) :
    ofSubobjectOrder (toSubobjectOrder c) = c := rfl

@[simp, grind =] theorem toSubobjectOrder_ofSubobjectOrder {C : Type u} (x : SubobjectOrder C) :
    toSubobjectOrder (ofSubobjectOrder x) = x := rfl

/-- Inclusion partial order on `SubobjectOrder C` induced by `SubobjectCategory.subLE`. -/
instance instPartialOrderSubobjectOrder (C : Type u) [Category.{v} C] [SubobjectCategory C] :
    PartialOrder (SubobjectOrder C) where
  le a b := subLE (ofSubobjectOrder a) (ofSubobjectOrder b)
  le_refl a := subLE_refl (ofSubobjectOrder a)
  le_trans _ _ _ h1 h2 := subLE_trans h1 h2
  le_antisymm _ _ h1 h2 := ofSubobjectOrder.injective (subLE_antisymm h1 h2)

@[simp, grind =] theorem subobjectOrder_le_iff {C : Type u} [Category.{v} C] [SubobjectCategory C]
    {a b : C} : toSubobjectOrder a ≤ toSubobjectOrder b ↔ subLE a b := Iff.rfl

/-- An isomorphism of categories with subobjects induces an order isomorphism on
`SubobjectOrder`. -/
def NormalCatIso.subobjectOrderIso {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [SubobjectCategory C] [SubobjectCategory D]
    (e : NormalCatIso C D) : SubobjectOrder C ≃o SubobjectOrder D where
  toFun x := toSubobjectOrder (e.functor.obj (ofSubobjectOrder x))
  invFun y := toSubobjectOrder (e.inverse.obj (ofSubobjectOrder y))
  left_inv x := e.inv_obj_functor (ofSubobjectOrder x)
  right_inv y := e.functor_obj_inv (ofSubobjectOrder y)
  map_rel_iff' := e.subLE_iff

@[simp, grind =] theorem NormalCatIso.subobjectOrderIso_apply {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [SubobjectCategory C] [SubobjectCategory D]
    (e : NormalCatIso C D) (c : C) :
    e.subobjectOrderIso (toSubobjectOrder c) = toSubobjectOrder (e.functor.obj c) := rfl

@[simp, grind =] theorem NormalCatIso.subobjectOrderIso_symm_apply {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [SubobjectCategory C] [SubobjectCategory D]
    (e : NormalCatIso C D) (d : D) :
    e.subobjectOrderIso.symm (toSubobjectOrder d) = toSubobjectOrder (e.inverse.obj d) := rfl

private lemma functor_map_eqToHom {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] (F : C ⥤ D) {a b : C} (h : a = b) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by subst h; simp

private lemma cone_app_congr_left {C : Type u₁} [Category.{v₁} C] [SubobjectCategory C]
    (γ : Cone C) {a b : C} (h : a = b) : γ.app a = eqToHom h ≫ γ.app b := by subst h; simp

private lemma incl_eq_eqToHom_of_eq {C : Type u₁} [Category.{v₁} C] [SubobjectCategory C]
    {a b : C} (hsub : subLE a b) (heq : a = b) : incl hsub = eqToHom heq := by subst heq; simp

/-- Transport a `NormalCategory` structure from $D$ to $C$ along a `NormalCatIso C D`. -/
@[instance_reducible]
def NormalCatIso.normalCategoryOfRight {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [instC : SubobjectCategory C] [hD : NormalCategory D]
    (e : @NormalCatIso C D _ _ instC hD.toSubobjectCategory) : NormalCategory C where
  toSubobjectCategory := instC
  split_incl {a b} h := by
    have hsubD := e.isInclusionPreserving_functor.map_subLE h
    obtain ⟨qD, hqD⟩ := split_incl hsubD
    refine ⟨eqToHom (e.inv_obj_functor b).symm ≫ e.inverse.map qD ≫
        eqToHom (e.inv_obj_functor a), ?_⟩
    have hincl : incl h = eqToHom (e.inv_obj_functor a).symm ≫ e.inverse.map (incl hsubD) ≫
        eqToHom (e.inv_obj_functor b) := by
      rw [← e.isInclusionPreserving_functor.map_incl_eq h]
      exact (e.inv_map_functor (incl h)).symm
    rw [hincl]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (e.inverse.map (incl hsubD)), ← e.inverse.map_comp, hqD,
      e.inverse.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  has_normal_fac {a b} f := by
    obtain ⟨c', d', q', u', hd'b', ⟨hc'a', hq_eq⟩, hu', hfac'⟩ :=
      e.isInclusionPreserving_inverse.preserves_normal_fac (has_normal_fac (e.functor.map f))
    obtain ⟨hd', hincl'⟩ := eqToHom_comp_incl_comp_eqToHom rfl (e.inv_obj_functor b) hd'b'
    obtain ⟨hca, hincl_q⟩ := eqToHom_comp_incl_comp_eqToHom rfl (e.inv_obj_functor a) hc'a'
    refine ⟨c', d', eqToHom (e.inv_obj_functor a).symm ≫ q', u', hd',
      ⟨hca, by rw [← hincl_q]; simpa [Category.assoc] using hq_eq⟩, hu', ?_⟩
    rw [← e.inv_map_functor f, hfac', ← hincl']; simp [Category.assoc]
  exists_idempotent_cone c := by
    obtain ⟨εD, hεDv, hεDid⟩ := exists_idempotent_cone (e.functor.obj c)
    refine ⟨e.symm.mapCone εD,
      by change e.inverse.obj εD.vertex = c; rw [hεDv, e.inv_obj_functor], ?_⟩
    let d : C := e.inverse.obj εD.vertex
    change eqToHom (e.inv_obj_functor d).symm ≫ e.inverse.map (εD.app (e.functor.obj d)) = 𝟙 d
    rw [cone_app_congr_left εD (e.functor_obj_inv εD.vertex), hεDid, Category.comp_id,
      functor_map_eqToHom, eqToHom_trans, eqToHom_refl]

end RegularClassAndOrder

/-! ### 2. Nambooripad's Left Ideal Category $\mathbb{L}(S)$ -/

section LeftIdealCatSection

private lemma mul_left_of_idem_mul_idem {S : Type u} [Semigroup S] {e f u : S}
    (he : IsIdempotentElem e) (hu : e * u * f = u) : e * u = u := by
  calc e * u = e * (e * u * f) := by rw [hu]
    _ = (e * e) * u * f := by simp only [mul_assoc]
    _ = u := by rw [he.eq, hu]

private lemma mul_right_of_idem_mul_idem {S : Type u} [Semigroup S] {e f u : S}
    (hf : IsIdempotentElem f) (hu : e * u * f = u) : u * f = u := by
  calc u * f = (e * u * f) * f := by rw [hu]
    _ = e * u * (f * f) := by simp only [mul_assoc]
    _ = u := by rw [hf.eq, hu]

private lemma greenLLE_cases {S : Type u} [Semigroup S] {x a : S} (h : GreenLLE x a) :
    x = a ∨ ∃ s : S, s * a = x := by
  rcases greenLLE_iff.mp h with ⟨_ | s, hw⟩
  · exact Or.inl (WithOne.coe_inj.mp ((one_mul _).symm.trans hw)).symm
  · exact Or.inr ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul s a).trans hw)⟩

private lemma greenRLE_cases {S : Type u} [Semigroup S] {x a : S} (h : GreenRLE x a) :
    x = a ∨ ∃ s : S, a * s = x := by
  rcases greenRLE_iff.mp h with ⟨_ | s, hw⟩
  · exact Or.inl (WithOne.coe_inj.mp ((mul_one _).symm.trans hw)).symm
  · exact Or.inr ⟨s, WithOne.coe_inj.mp ((WithOne.coe_mul a s).trans hw)⟩

/-- Nambooripad's category $\mathbb{L}(S)$ of principal left ideals generated by idempotents of a
semigroup $S$: objects are subsets $I \subseteq S$ of the form $I = S^1 e = S e$ for $e \in E(S)$.
-/
@[ext]
structure LeftIdealCat (S : Type u) [Semigroup S] where
  /-- Underlying subset $I \subseteq S$. -/
  carrier : Set S
  /-- Existence of an idempotent generator $e \in E(S)$ with $I = \mathrm{leftPrincipalIdeal}\ e$.
-/
  exists_idempotent' : ∃ e : S, IsIdempotentElem e ∧ carrier = leftPrincipalIdeal e

/-- For an idempotent $e \in E(S)$, `leftPrincipalIdeal e` coincides with $\{s e \mid s \in S\}$. -/
theorem leftPrincipalIdeal_eq_range_mul_of_isIdempotentElem {S : Type u} [Semigroup S] {e : S}
    (he : IsIdempotentElem e) : leftPrincipalIdeal e = Set.range (· * e) := by
  ext x; rw [mem_leftPrincipalIdeal_iff, Set.mem_range]
  exact ⟨fun hx ↦ ⟨x, he.mul_eq_left_of_greenLLE hx⟩,
    fun ⟨s, hs⟩ ↦ hs ▸ greenLLE_mul_left s e⟩

/-- For idempotents $e, f \in E(S)$, an element $u \in S$ belongs to $e S f$ iff $e u f = u$. -/
theorem exists_idem_mul_mul_idem_iff {S : Type u} [Semigroup S] {e f u : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    (∃ s : S, e * s * f = u) ↔ e * u * f = u :=
  ⟨fun ⟨s, hs⟩ ↦ by
    rw [← hs]; calc e * (e * s * f) * f = (e * e) * s * (f * f) := by simp only [mul_assoc]
      _ = e * s * f := by rw [he.eq, hf.eq],
   fun hu ↦ ⟨u, hu⟩⟩

namespace LeftIdealCat

section GeneratorsAndHom

variable {S : Type u} [Semigroup S]

/-- Every object of `LeftIdealCat S` admits an idempotent generator. -/
theorem exists_idempotent (I : LeftIdealCat S) :
    ∃ e : S, IsIdempotentElem e ∧ I.carrier = leftPrincipalIdeal e := I.exists_idempotent'

/-- Chosen idempotent generator $e \in E(S)$ of an object $I \in \mathbb{L}(S)$. -/
noncomputable def gen (I : LeftIdealCat S) : S := Classical.choose I.exists_idempotent

/-- The chosen generator `I.gen` is idempotent. -/
theorem isIdempotentElem_gen (I : LeftIdealCat S) : IsIdempotentElem I.gen :=
  (Classical.choose_spec I.exists_idempotent).1

/-- The chosen generator `I.gen` is von Neumann regular. -/
theorem isRegular_gen (I : LeftIdealCat S) : IsVonNeumannRegularElem I.gen :=
  ⟨I.gen, isInnerInverse_iff.mpr (by rw [I.isIdempotentElem_gen.eq, I.isIdempotentElem_gen.eq])⟩

/-- The carrier of `I` equals `leftPrincipalIdeal I.gen`. -/
theorem carrier_eq_gen (I : LeftIdealCat S) : I.carrier = leftPrincipalIdeal I.gen :=
  (Classical.choose_spec I.exists_idempotent).2

/-- Chosen generator `I.gen` viewed as an element of `I.carrier`. -/
noncomputable def genMem (I : LeftIdealCat S) : I.carrier :=
  ⟨I.gen, I.carrier_eq_gen ▸ mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl I.gen)⟩

@[simp, grind =] theorem coe_genMem (I : LeftIdealCat S) : (I.genMem : S) = I.gen := rfl

/-- Right multiplication by `I.gen` acts as the identity on every element of `I.carrier`. -/
theorem mul_gen_eq (I : LeftIdealCat S) (x : I.carrier) : x.val * I.gen = x.val :=
  I.isIdempotentElem_gen.mul_eq_left_of_greenLLE
    (mem_leftPrincipalIdeal_iff.mp (I.carrier_eq_gen ▸ x.property))

/-- A morphism $I \to J$ in $\mathbb{L}(S)$ is a map $I \to J$ given by right multiplication
$x \mapsto x u$ for some $u \in S$. -/
@[ext]
structure Hom (I J : LeftIdealCat S) where
  /-- Underlying map between the carriers of $I$ and $J$. -/
  toFun : I.carrier → J.carrier
  /-- Existence of $u \in S$ representing `toFun` by right multiplication $x \mapsto x u$. -/
  exists_mul_right' : ∃ u : S, ∀ x : I.carrier, (toFun x).val = x.val * u

/-- Every morphism in `LeftIdealCat S` is induced by right multiplication by some element of $S$. -/
theorem Hom.exists_mul_right {I J : LeftIdealCat S} (f : Hom I J) :
    ∃ u : S, ∀ x : I.carrier, (f.toFun x).val = x.val * u := f.exists_mul_right'

/-- Extensionality for morphisms in `LeftIdealCat S` by underlying values in $S$. -/
theorem Hom.ext_val {I J : LeftIdealCat S} {f g : Hom I J}
    (h : ∀ x : I.carrier, (f.toFun x).val = (g.toFun x).val) : f = g :=
  Hom.ext (funext fun x ↦ Subtype.ext (h x))

end GeneratorsAndHom

section CategoryInstances

/-- Small category structure on `LeftIdealCat S` with morphisms given by right translations. -/
instance instSmallCategory (S : Type u) [Semigroup S] : SmallCategory (LeftIdealCat S) where
  Hom := Hom
  id I := ⟨id, let ⟨e, he, hI⟩ := I.exists_idempotent
    ⟨e, fun x ↦
      (he.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp (hI ▸ x.property))).symm⟩⟩
  comp f g := ⟨g.toFun ∘ f.toFun,
    let ⟨u, hu⟩ := f.exists_mul_right; let ⟨v, hv⟩ := g.exists_mul_right
    ⟨u * v, fun x ↦ by rw [Function.comp_apply, hv, hu, mul_assoc]⟩⟩

/-- Subobject category structure on `LeftIdealCat S` ordered by subset inclusion of ideals. -/
instance instSubobjectCategory (S : Type u) [Semigroup S] :
    SubobjectCategory (LeftIdealCat S) where
  subLE I J := I.carrier ⊆ J.carrier
  subLE_refl _ := Set.Subset.rfl
  subLE_trans h1 h2 := Set.Subset.trans h1 h2
  subLE_antisymm h1 h2 := LeftIdealCat.ext (Set.Subset.antisymm h1 h2)
  incl {I _} h := ⟨fun x ↦ ⟨x.val, h x.property⟩, let ⟨e, he, hI⟩ := I.exists_idempotent
    ⟨e, fun x ↦
      (he.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp (hI ▸ x.property))).symm⟩⟩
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

@[simp, grind =] theorem id_toFun (I : LeftIdealCat S) (x : I.carrier) :
    (𝟙 I : I ⟶ I).toFun x = x := rfl

@[simp, grind =] theorem comp_toFun {I J K : LeftIdealCat S} (f : I ⟶ J) (g : J ⟶ K)
    (x : I.carrier) : (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- Underlying value of `eqToHom h` on an element of `I.carrier`. -/
theorem eqToHom_toFun_coe {I J : LeftIdealCat S} (h : I = J) (x : I.carrier) :
    ((eqToHom h).toFun x).val = x.val := by cases h; rfl

/-- Any morphism `f : I ⟶ J` in `LeftIdealCat S` acts by right multiplication by `f(I.gen)`. -/
theorem toFun_coe_eq_mul_genMem {I J : LeftIdealCat S} (f : I ⟶ J) (x : I.carrier) :
    (f.toFun x).val = x.val * (f.toFun I.genMem).val := by
  obtain ⟨u, hu⟩ := f.exists_mul_right
  rw [hu x, hu I.genMem, coe_genMem, ← mul_assoc, I.mul_gen_eq x]

/-- Every morphism in `LeftIdealCat S` with surjective underlying map is an epimorphism. -/
theorem epi_of_surjective {I J : LeftIdealCat S} {f : I ⟶ J}
    (hsurj : Function.Surjective f.toFun) : Epi f :=
  ⟨fun _ _ hEq ↦ Hom.ext_val fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    exact congrArg Subtype.val (congrFun (congrArg Hom.toFun hEq) x)⟩

@[simp, grind =] theorem subLE_iff {I J : LeftIdealCat S} :
    subLE I J ↔ I.carrier ⊆ J.carrier := Iff.rfl

@[simp, grind =] theorem incl_toFun_coe {I J : LeftIdealCat S} (h : subLE I J) (x : I.carrier) :
    ((incl h).toFun x).val = x.val := rfl

/-- Object $S e \in \mathbb{L}(S)$ associated to an idempotent $e \in E(S)$. -/
def mkObj {e : S} (he : IsIdempotentElem e) : LeftIdealCat S :=
  ⟨leftPrincipalIdeal e, ⟨e, he, rfl⟩⟩

@[simp, grind =] theorem mkObj_carrier {e : S} (he : IsIdempotentElem e) :
    (mkObj he).carrier = leftPrincipalIdeal e := rfl

/-- Reconstructing an object `I : LeftIdealCat S` from its chosen idempotent generator `I.gen`. -/
theorem mkObj_gen (I : LeftIdealCat S) : mkObj I.isIdempotentElem_gen = I :=
  LeftIdealCat.ext I.carrier_eq_gen.symm

/-- Every object `I : LeftIdealCat S` is of the form `mkObj he` for an idempotent $e \in E(S)$. -/
theorem exists_mkObj (I : LeftIdealCat S) : ∃ (e : S) (he : IsIdempotentElem e), I = mkObj he :=
  ⟨I.gen, I.isIdempotentElem_gen, I.mkObj_gen.symm⟩

@[simp, grind =] theorem mkObj_eq_mkObj_iff {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) : mkObj he = mkObj hf ↔ GreenL e f :=
  LeftIdealCat.ext_iff.trans greenL_iff_leftPrincipalIdeal_eq.symm

/-- Subobject inclusion between `mkObj he` and `mkObj hf` coincides with Green's
$\mathcal{L}$-preorder on idempotents. -/
theorem subLE_mkObj_iff {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) : subLE (mkObj he) (mkObj hf) ↔ GreenLLE e f :=
  greenLLE_iff_leftPrincipalIdeal_subset.symm

/-- Nambooripad's morphism $r(e, u, f) : S e \to S f$ in $\mathbb{L}(S)$ for $e, f \in E(S)$ and
$e u f = u$, acting by $x \mapsto x u$. -/
def rMor {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (u : S)
    (hu : e * u * f = u) : mkObj he ⟶ mkObj hf where
  toFun x := ⟨x.val * u, mem_leftPrincipalIdeal_iff.mpr <| by
    have hmul : (x.val * u) * f = x.val * u := by rw [mul_assoc, mul_right_of_idem_mul_idem hf hu]
    exact hmul ▸ greenLLE_mul_left (x.val * u) f⟩
  exists_mul_right' := ⟨u, fun _ ↦ rfl⟩

@[simp, grind =] theorem rMor_toFun_coe {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (u : S) (hu : e * u * f = u) (x : (mkObj he).carrier) :
    ((rMor he hf u hu).toFun x).val = x.val * u := rfl

/-- The identity morphism on `mkObj he` is $r(e, e, e)$. -/
theorem rMor_self {e : S} (he : IsIdempotentElem e) :
    rMor he he e (by rw [he.eq, he.eq]) = 𝟙 (mkObj he) :=
  Hom.ext_val fun x ↦ he.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp x.property)

/-- Composition formula $r(e, u, f) \gg r(f, v, h) = r(e, u v, h)$ in `LeftIdealCat S`. -/
theorem rMor_comp_rMor {e f h : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hh : IsIdempotentElem h) {u v : S} (hu : e * u * f = u) (hv : f * v * h = v) :
    rMor he hf u hu ≫ rMor hf hh v hv = rMor he hh (u * v) (by
      calc e * (u * v) * h = (e * u) * (v * h) := by simp only [mul_assoc]
        _ = u * v := by rw [mul_left_of_idem_mul_idem he hu, mul_right_of_idem_mul_idem hh hv]) :=
  Hom.ext_val fun x ↦ by simp only [comp_toFun, rMor_toFun_coe, mul_assoc]

/-- Canonical inclusion `incl h : mkObj he ⟶ mkObj hf` expressed as $r(e, e, f)$. -/
theorem incl_mkObj_eq_rMor {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : subLE (mkObj he) (mkObj hf)) : incl h = rMor he hf e
      (by rw [he.eq]; exact hf.mul_eq_left_of_greenLLE ((subLE_mkObj_iff he hf).mp h)) :=
  Hom.ext_val fun x ↦ (he.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp x.property)).symm

/-- Canonical multiplier $u = \varphi(e) \in e S f$ representing $\varphi : S e \to S f$. -/
def homVal {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (φ : mkObj he ⟶ mkObj hf) : S :=
  (φ.toFun ⟨e, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl e)⟩).val

/-- The canonical multiplier `homVal he hf φ` lies in $e S f$. -/
theorem homVal_spec {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (φ : mkObj he ⟶ mkObj hf) : e * homVal he hf φ * f = homVal he hf φ := by
  let xe : (mkObj he).carrier := ⟨e, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl e)⟩
  obtain ⟨u₀, hu₀⟩ := φ.exists_mul_right
  have he_l : e * homVal he hf φ = homVal he hf φ := by
    change e * (φ.toFun xe).val = (φ.toFun xe).val; rw [hu₀ xe, ← mul_assoc, he.eq]
  have hf_r : homVal he hf φ * f = homVal he hf φ :=
    hf.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp (φ.toFun xe).property)
  rw [he_l, hf_r]

/-- Every morphism `φ : mkObj he ⟶ mkObj hf` is represented by `rMor` via `homVal`. -/
theorem rMor_homVal {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (φ : mkObj he ⟶ mkObj hf) : rMor he hf (homVal he hf φ) (homVal_spec he hf φ) = φ := by
  let xe : (mkObj he).carrier := ⟨e, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl e)⟩
  obtain ⟨u₀, hu₀⟩ := φ.exists_mul_right
  exact Hom.ext_val fun x ↦ by
    rw [rMor_toFun_coe, homVal, hu₀ xe, ← mul_assoc,
      he.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp x.property), hu₀ x]

@[simp, grind =] theorem homVal_rMor {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (u : S) (hu : e * u * f = u) : homVal he hf (rMor he hf u hu) = u :=
  mul_left_of_idem_mul_idem he hu

/-- Equality criterion for Nambooripad morphisms $r(e, u, f)$ and $r(g, v, h)$: they coincide
(along object equalities $S e = S g$ and $S f = S h$) iff
$e \mathrel{\mathcal{L}} g \land f \mathrel{\mathcal{L}} h \land v = g u$. -/
theorem rMor_eq_iff {e f g h : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hg : IsIdempotentElem g) (hh : IsIdempotentElem h)
    {u v : S} (hu : e * u * f = u) (hv : g * v * h = v) :
    (∃ (hdom : mkObj he = mkObj hg) (hcod : mkObj hf = mkObj hh),
      eqToHom hdom.symm ≫ rMor he hf u hu ≫ eqToHom hcod = rMor hg hh v hv) ↔
      GreenL e g ∧ GreenL f h ∧ v = g * u := by
  refine ⟨fun ⟨hdom, hcod, hEq⟩ ↦ ?_, fun ⟨hLeg, hLfh, hv_eq⟩ ↦ ?_⟩
  · refine ⟨(mkObj_eq_mkObj_iff he hg).mp hdom, (mkObj_eq_mkObj_iff hf hh).mp hcod, ?_⟩
    let xg : (mkObj hg).carrier := ⟨g, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl g)⟩
    have hval := congrArg Subtype.val (congrFun (congrArg Hom.toFun hEq) xg)
    simp only [comp_toFun, eqToHom_toFun_coe, rMor_toFun_coe, xg] at hval
    exact (mul_left_of_idem_mul_idem hg hv).symm.trans hval.symm
  · refine ⟨(mkObj_eq_mkObj_iff he hg).mpr hLeg, (mkObj_eq_mkObj_iff hf hh).mpr hLfh,
      Hom.ext_val fun x ↦ ?_⟩
    simp only [comp_toFun, eqToHom_toFun_coe, rMor_toFun_coe]
    rw [hv_eq, ← mul_assoc, hg.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp x.property)]

@[simp, grind =] theorem rMor_eq_rMor_same_iff {e f : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) {u v : S} (hu : e * u * f = u) (hv : e * v * f = v) :
    rMor he hf u hu = rMor he hf v hv ↔ u = v :=
  ⟨fun h ↦ by simpa using congrArg (homVal he hf) h, fun h ↦ by subst h; rfl⟩

/-- Nambooripad's isomorphism criterion in $\mathbb{L}(S)$: $r(e, u, f)$ is an isomorphism iff
$u \mathrel{\mathcal{R}} e \land u \mathrel{\mathcal{L}} f$. -/
theorem isIso_rMor_iff {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    {u : S} (hu : e * u * f = u) : IsIso (rMor he hf u hu) ↔ GreenR u e ∧ GreenL u f := by
  have heu := mul_left_of_idem_mul_idem he hu
  have huf := mul_right_of_idem_mul_idem hf hu
  refine ⟨fun ⟨⟨ψ, h₁, h₂⟩⟩ ↦ ?_, fun ⟨hRe, hLf⟩ ↦ ?_⟩
  · let v := homVal hf he ψ
    have hψ := rMor_homVal hf he ψ
    rw [← hψ, rMor_comp_rMor, ← rMor_self he, rMor_eq_rMor_same_iff] at h₁
    rw [← hψ, rMor_comp_rMor, ← rMor_self hf, rMor_eq_rMor_same_iff] at h₂
    exact ⟨⟨heu ▸ greenRLE_mul_right e u, h₁ ▸ greenRLE_mul_right u v⟩,
      ⟨huf ▸ greenLLE_mul_left u f, h₂ ▸ greenLLE_mul_left v u⟩⟩
  · obtain ⟨s, hus⟩ : ∃ s : S, u * s = e :=
      (greenRLE_cases hRe.2).elim (fun h ↦ ⟨e, h ▸ he.eq⟩) id
    obtain ⟨t, htu⟩ : ∃ t : S, t * u = f :=
      (greenLLE_cases hLf.2).elim (fun h ↦ ⟨f, h ▸ hf.eq⟩) id
    let v : S := f * s * e
    have hv : f * v * e = v := by
      calc f * (f * s * e) * e = (f * f) * s * (e * e) := by simp only [mul_assoc]
        _ = v := by rw [hf.eq, he.eq]
    have huv : u * v = e := by
      calc u * (f * s * e) = (u * f) * s * e := by simp only [mul_assoc]
        _ = e := by rw [huf, hus, he.eq]
    have hvu : v * u = f := by
      calc v * u = (t * u) * v * u := by rw [htu, mul_left_of_idem_mul_idem hf hv]
        _ = t * (u * v) * u := by simp only [mul_assoc]
        _ = f := by rw [huv, mul_assoc, heu, htu]
    exact ⟨⟨rMor hf he v hv,
      by rw [rMor_comp_rMor, ← rMor_self he, rMor_eq_rMor_same_iff]; exact huv,
      by rw [rMor_comp_rMor, ← rMor_self hf, rMor_eq_rMor_same_iff]; exact hvu⟩⟩

/-- In an $\mathcal{L}$-unipotent semigroup $S$, Nambooripad morphisms $r(e, u, f)$ and
$r(g, v, h)$ coincide iff $e = g \land f = h \land v = u$. -/
theorem rMor_eq_iff_of_isLUnipotent (hS : IsLUnipotent S)
    {e f g h : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hg : IsIdempotentElem g) (hh : IsIdempotentElem h)
    {u v : S} (hu : e * u * f = u) (hv : g * v * h = v) :
    (∃ (hdom : mkObj he = mkObj hg) (hcod : mkObj hf = mkObj hh),
      eqToHom hdom.symm ≫ rMor he hf u hu ≫ eqToHom hcod = rMor hg hh v hv) ↔
      e = g ∧ f = h ∧ v = u := by
  rw [rMor_eq_iff he hf hg hh hu hv]
  have heu := mul_left_of_idem_mul_idem he hu
  refine ⟨fun ⟨hLeg, hLfh, hv_eq⟩ ↦ ?_,
    fun ⟨rfl, rfl, rfl⟩ ↦ ⟨GreenL.refl e, GreenL.refl f, heu.symm⟩⟩
  have heg := hS.2 he hg hLeg
  exact ⟨heg, hS.2 hf hh hLfh, hv_eq.trans (heg ▸ heu)⟩

/-- In an $\mathcal{L}$-unipotent semigroup $S$, $r(f, e, e)$ is the unique retraction of any
inclusion $j : S e \to S f$. -/
theorem retraction_mkObj_eq_rMor_of_isLUnipotent (hS : IsLUnipotent S)
    {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : subLE (mkObj he) (mkObj hf)) :
    ∃! q : mkObj hf ⟶ mkObj he, incl h ≫ q = 𝟙 (mkObj he) := by
  obtain ⟨_, hfe⟩ := (regularLE_idempotents_iff he hf).mp
    ((hS.idempotent_greenLLE_iff_regularLE he hf).mp ((subLE_mkObj_iff he hf).mp h))
  have hfee : f * e * e = e := by rw [hfe, he.eq]
  refine ⟨rMor hf he e hfee, ?_, fun q hq ↦ ?_⟩
  · change incl h ≫ rMor hf he e hfee = 𝟙 (mkObj he)
    rw [incl_mkObj_eq_rMor he hf h, rMor_comp_rMor, ← rMor_self he, rMor_eq_rMor_same_iff]
    exact he.eq
  · set u := homVal hf he q with hu_def
    have hu := homVal_spec hf he q
    have hq_eq := rMor_homVal hf he q
    rw [← hq_eq, incl_mkObj_eq_rMor he hf h, rMor_comp_rMor, ← rMor_self he,
      rMor_eq_rMor_same_iff, ← hu_def] at hq
    have hue : u * e = u := mul_right_of_idem_mul_idem he hu
    have hu_idem : IsIdempotentElem u := by
      calc u * u = u * (e * u) := by rw [← mul_assoc, hue]
        _ = u := by rw [hq, hue]
    rw [← hq_eq, rMor_eq_rMor_same_iff, ← hu_def]
    exact hS.2 hu_idem he ⟨hue ▸ greenLLE_mul_left u e, hq ▸ greenLLE_mul_left e u⟩

/-- In an $\mathcal{L}$-unipotent semigroup $S$, every inclusion in `LeftIdealCat S` admits a
unique retraction. -/
theorem existsUnique_retraction_of_isLUnipotent (hS : IsLUnipotent S)
    {I J : LeftIdealCat S} (h : subLE I J) : ∃! q : J ⟶ I, incl h ≫ q = 𝟙 I := by
  obtain ⟨e, he, rfl⟩ := I.exists_mkObj; obtain ⟨f, hf, rfl⟩ := J.exists_mkObj
  exact retraction_mkObj_eq_rMor_of_isLUnipotent hS he hf h

end MorphismCalculus

end LeftIdealCat

end LeftIdealCatSection

/-! ### 3. Normal Structure on $\mathbb{L}(S)$, Principal Cones, and Left Reductive Semigroups -/

section LeftIdealNormalAndPrincipalCone

variable {S : Type u} [Semigroup S] [IsRegularSemigroup S]

/-- Object $S a \in \mathbb{L}(S)$ generated by $a \in S$ in a regular semigroup $S$. -/
def LeftIdealCat.idealObj (a : S) : LeftIdealCat S where
  carrier := leftPrincipalIdeal a
  exists_idempotent' :=
    let ⟨f, hf, hLf⟩ := IsRegularSemigroup.isRegular.exists_isIdempotentElem_greenL a
    ⟨f, hf, (greenL_iff_leftPrincipalIdeal_eq.mp hLf).symm⟩

@[simp, grind =] theorem LeftIdealCat.idealObj_carrier (a : S) :
    (LeftIdealCat.idealObj a).carrier = leftPrincipalIdeal a := rfl

/-- When $a \mathrel{\mathcal{L}} f$ with $f \in E(S)$, `LeftIdealCat.idealObj a` equals
`LeftIdealCat.mkObj hf`. -/
theorem LeftIdealCat.idealObj_eq_mkObj_of_greenL {a f : S} (hf : IsIdempotentElem f)
    (hL : GreenL a f) : LeftIdealCat.idealObj a = LeftIdealCat.mkObj hf :=
  LeftIdealCat.ext (greenL_iff_leftPrincipalIdeal_eq.mp hL)

/-- Nambooripad's *principal cone* $r^a \in \widehat{\mathbb{L}(S)}$ with vertex $S a$ and
components $x \mapsto x a$. -/
def principalCone (a : S) : Cone (LeftIdealCat S) where
  vertex := LeftIdealCat.idealObj a
  app _ := ⟨fun x ↦ ⟨x.val * a, mem_leftPrincipalIdeal_iff.mpr (greenLLE_mul_left x.val a)⟩,
    ⟨a, fun _ ↦ rfl⟩⟩
  naturality' _ := rfl
  exists_isIso' := by
    obtain ⟨f, e, hf, he, hLf, hRe⟩ :=
      IsRegularSemigroup.isRegular.exists_isIdempotentElem_greenL_and_greenR a
    refine ⟨LeftIdealCat.mkObj he, ?_⟩
    have hv := LeftIdealCat.idealObj_eq_mkObj_of_greenL hf hLf.symm
    have hu : e * a * f = a := by
      rw [he.mul_eq_right_of_greenRLE hRe.2, hf.mul_eq_left_of_greenLLE hLf.2]
    have _ : IsIso (LeftIdealCat.rMor he hf a hu) :=
      (LeftIdealCat.isIso_rMor_iff he hf hu).mpr ⟨hRe.symm, hLf.symm⟩
    have hEq : ({ toFun := fun x : (LeftIdealCat.mkObj he).carrier ↦
                    (⟨x.val * a, mem_leftPrincipalIdeal_iff.mpr (greenLLE_mul_left x.val a)⟩ :
                      (LeftIdealCat.idealObj a).carrier)
                  exists_mul_right' := ⟨a, fun _ ↦ rfl⟩ } :
                    LeftIdealCat.mkObj he ⟶ LeftIdealCat.idealObj a) =
        LeftIdealCat.rMor he hf a hu ≫ eqToHom hv.symm :=
      LeftIdealCat.Hom.ext_val fun x ↦ by
        simp only [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe,
          LeftIdealCat.rMor_toFun_coe]
    rw [hEq]; infer_instance

@[simp, grind =] theorem principalCone_vertex (a : S) :
    (principalCone a).vertex = LeftIdealCat.idealObj a := rfl

@[simp, grind =] theorem principalCone_app_toFun_coe (a : S) (I : LeftIdealCat S)
    (x : I.carrier) : (((principalCone a).app I).toFun x).val = x.val * a := rfl

/-- For an idempotent $e \in E(S)$, the vertex component of `principalCone e` is the identity. -/
theorem principalCone_app_vertex_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) :
    (principalCone e).app (principalCone e).vertex = 𝟙 (principalCone e).vertex :=
  LeftIdealCat.Hom.ext_val fun x ↦ he.mul_eq_left_of_greenLLE
      (mem_leftPrincipalIdeal_iff.mp x.property)

/-- For any regular semigroup $S$, `LeftIdealCat S` carries a canonical `NormalCategory`
structure. -/
noncomputable instance instNormalCategoryLeftIdealCat : NormalCategory (LeftIdealCat S) where
  toSubobjectCategory := LeftIdealCat.instSubobjectCategory S
  split_incl {I J} hIJ := by
    obtain ⟨e, he, rfl⟩ := I.exists_mkObj; obtain ⟨f, hf, rfl⟩ := J.exists_mkObj
    have hef := hf.mul_eq_left_of_greenLLE ((LeftIdealCat.subLE_mkObj_iff he hf).mp hIJ)
    have hfe : f * (f * e) * e = f * e := by
      calc f * (f * e) * e = (f * f) * (e * e) := by simp only [mul_assoc]
        _ = f * e := by rw [hf.eq, he.eq]
    refine ⟨LeftIdealCat.rMor hf he (f * e) hfe, ?_⟩
    rw [LeftIdealCat.incl_mkObj_eq_rMor he hf hIJ, LeftIdealCat.rMor_comp_rMor,
      ← LeftIdealCat.rMor_self he, LeftIdealCat.rMor_eq_rMor_same_iff, ← mul_assoc, hef, he.eq]
  has_normal_fac {I J} φ := by
    obtain ⟨e, he, rfl⟩ := I.exists_mkObj; obtain ⟨f, hf, rfl⟩ := J.exists_mkObj
    let u := LeftIdealCat.homVal he hf φ
    have hu := LeftIdealCat.homVal_spec he hf φ
    obtain ⟨u', hu'⟩ :=
      isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp (IsRegularSemigroup.isRegular u)
    have hu'1 : u * u' * u = u := (isSemigroupInverse_iff.mp hu').1
    have heu := mul_left_of_idem_mul_idem he hu
    have huf := mul_right_of_idem_mul_idem hf hu
    let g : S := u * u' * e; let d : S := u' * u
    have hg : IsIdempotentElem g := by
      calc (u * u' * e) * (u * u' * e) = (u * u' * (e * u)) * u' * e := by simp only [mul_assoc]
        _ = g := by rw [heu, hu'1]
    have hd : IsIdempotentElem d := hu'.mul_left_idempotent
    have heg : e * g * g = g := by
      rw [show e * g = g by calc e * (u * u' * e) = (e * u) * u' * e := by simp only [mul_assoc]
        _ = g := by rw [heu], hg.eq]
    have hge := (LeftIdealCat.subLE_mkObj_iff hg he).mpr (greenLLE_mul_left (u * u') e)
    have hgu : g * u = u := by
      calc (u * u' * e) * u = u * u' * (e * u) := by simp only [mul_assoc]
        _ = u := by rw [heu, hu'1]
    have hud_r : u * d = u := by change u * (u' * u) = u; rw [← mul_assoc, hu'1]
    have hud : g * u * d = u := by rw [hgu, hud_r]
    have hiso := (LeftIdealCat.isIso_rMor_iff hg hd hud).mpr
      ⟨⟨hgu ▸ greenRLE_mul_right g u,
        (show u * (u' * e) = g by change u * (u' * e) = u * u' * e; rw [← mul_assoc]) ▸
          greenRLE_mul_right u (u' * e)⟩,
       ⟨hud_r ▸ greenLLE_mul_left u d, greenLLE_mul_left u' u⟩⟩
    have hdf := (LeftIdealCat.subLE_mkObj_iff hd hf).mpr <|
      (show d * f = d by change (u' * u) * f = u' * u; rw [mul_assoc, huf]) ▸
        greenLLE_mul_left d f
    refine ⟨LeftIdealCat.mkObj hg, LeftIdealCat.mkObj hd, LeftIdealCat.rMor he hg g heg,
      LeftIdealCat.rMor hg hd u hud, hdf, ⟨hge, ?_⟩, hiso, ?_⟩
    · rw [LeftIdealCat.incl_mkObj_eq_rMor hg he hge, LeftIdealCat.rMor_comp_rMor,
        ← LeftIdealCat.rMor_self hg, LeftIdealCat.rMor_eq_rMor_same_iff]; exact hg.eq
    · rw [← LeftIdealCat.rMor_homVal he hf φ, LeftIdealCat.incl_mkObj_eq_rMor hd hf hdf,
        LeftIdealCat.rMor_comp_rMor, LeftIdealCat.rMor_comp_rMor,
        LeftIdealCat.rMor_eq_rMor_same_iff, hud_r, hgu]
  exists_idempotent_cone I := by
    obtain ⟨e, he, rfl⟩ := I.exists_mkObj
    exact ⟨principalCone e, rfl, principalCone_app_vertex_of_isIdempotentElem he⟩

/-- The image object of $r(e, u, f)$ in `LeftIdealCat S` has carrier $S u$. -/
theorem LeftIdealCat.im_rMor_carrier {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    {u : S} (hu : e * u * f = u) :
    (im (LeftIdealCat.rMor he hf u hu)).carrier = leftPrincipalIdeal u := by
  have heu := mul_left_of_idem_mul_idem he hu
  have hsub : subLE (LeftIdealCat.idealObj u) (LeftIdealCat.mkObj hf) :=
    greenLLE_iff_leftPrincipalIdeal_subset.mp
      ((mul_right_of_idem_mul_idem hf hu) ▸ greenLLE_mul_left u f)
  let p : LeftIdealCat.mkObj he ⟶ LeftIdealCat.idealObj u :=
    ⟨fun x ↦ ⟨x.val * u, mem_leftPrincipalIdeal_iff.mpr (greenLLE_mul_left x.val u)⟩,
      ⟨u, fun _ ↦ rfl⟩⟩
  have _ : Epi p := LeftIdealCat.epi_of_surjective fun ⟨y, hy⟩ ↦ by
    rcases greenLLE_cases (mem_leftPrincipalIdeal_iff.mp hy) with rfl | ⟨s, rfl⟩
    · exact ⟨⟨e, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl e)⟩, Subtype.ext heu⟩
    · refine ⟨⟨s * e, mem_leftPrincipalIdeal_iff.mpr (greenLLE_mul_left s e)⟩,
        Subtype.ext ?_⟩
      change (s * e) * u = s * u; rw [mul_assoc, heu]
  have hfac : p ≫ incl hsub = LeftIdealCat.rMor he hf u hu :=
    LeftIdealCat.Hom.ext_val fun _ ↦ rfl
  rw [im_eq_of_epi_comp_incl p hsub hfac]; rfl

/-- In `LeftIdealCat S`, the morphism $r(e, u, f)$ is an epimorphism iff
$u \mathrel{\mathcal{L}} f$. -/
theorem LeftIdealCat.epi_rMor_iff {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    {u : S} (hu : e * u * f = u) : Epi (LeftIdealCat.rMor he hf u hu) ↔ GreenL u f := by
  rw [greenL_iff_leftPrincipalIdeal_eq]
  refine ⟨fun _ ↦ ?_, fun hEq ↦ ?_⟩
  · have him := congrArg LeftIdealCat.carrier (im_of_epi (LeftIdealCat.rMor he hf u hu))
    rwa [LeftIdealCat.im_rMor_carrier, LeftIdealCat.mkObj_carrier] at him
  · have him : im (LeftIdealCat.rMor he hf u hu) = LeftIdealCat.mkObj hf :=
      LeftIdealCat.ext ((LeftIdealCat.im_rMor_carrier he hf hu).trans hEq)
    rw [← epiPart_comp_incl (LeftIdealCat.rMor he hf u hu),
      incl_eq_eqToHom_of_eq (im_subLE _) him]
    infer_instance

/-- Every idempotent $e \in E(S)$ yields an idempotent principal cone `principalCone e`. -/
theorem isIdempotentElem_principalCone {e : S} (he : IsIdempotentElem e) :
    IsIdempotentElem (principalCone e) :=
  isIdempotentElem_cone_iff.mpr (principalCone_app_vertex_of_isIdempotentElem he)

/-- Multiplication of principal cones: $r^a \cdot r^b = r^{a b}$. -/
theorem principalCone_mul (a b : S) :
    principalCone a * principalCone b = principalCone (a * b) := by
  have hsub : subLE (principalCone (a * b)).vertex (principalCone b).vertex :=
    greenLLE_iff_leftPrincipalIdeal_subset.mp (greenLLE_mul_left a b)
  let p : (principalCone a).vertex ⟶ (principalCone (a * b)).vertex :=
    ⟨fun x ↦ ⟨x.val * b,
        mem_leftPrincipalIdeal_iff.mpr ((mem_leftPrincipalIdeal_iff.mp x.property).mul_right b)⟩,
     ⟨b, fun _ ↦ rfl⟩⟩
  have _ : Epi p := LeftIdealCat.epi_of_surjective fun ⟨y, hy⟩ ↦ by
    rcases greenLLE_cases (mem_leftPrincipalIdeal_iff.mp hy) with rfl | ⟨s, rfl⟩
    · exact ⟨⟨a, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl a)⟩, rfl⟩
    · refine ⟨⟨s * a, mem_leftPrincipalIdeal_iff.mpr (greenLLE_mul_left s a)⟩,
        Subtype.ext ?_⟩
      change (s * a) * b = s * (a * b); exact mul_assoc s a b
  have hfac : p ≫ incl hsub = (principalCone b).app (principalCone a).vertex :=
    LeftIdealCat.Hom.ext_val fun _ ↦ rfl
  have hv := im_eq_of_epi_comp_incl p hsub hfac
  have hepi := epiPart_eq_of_epi_comp_incl p hsub hfac
  refine Cone.ext_of_vertex_eq hv fun I ↦ ?_
  have hcomp : ((principalCone a * principalCone b).app I) ≫ eqToHom hv =
      (principalCone a).app I ≫ p := by
    change ((principalCone a).app I ≫
      epiPart ((principalCone b).app (principalCone a).vertex)) ≫ eqToHom hv = _
    rw [Category.assoc, hepi]
  exact hcomp.trans (LeftIdealCat.Hom.ext_val fun x ↦ mul_assoc x.val a b)

/-- Nambooripad's principal cone representation $\bar{\rho} : S \to_{\mathrm{n}*}
\widehat{\mathbb{L}(S)}$ sending $a \mapsto r^a$. -/
noncomputable def principalConeHom : S →ₙ* Cone (LeftIdealCat S) where
  toFun := principalCone
  map_mul' a b := (principalCone_mul a b).symm

/-- Definitional unfolding of `principalConeHom` as a function. -/
lemma principalConeHom_def :
    (principalConeHom (S := S) : S → Cone (LeftIdealCat S)) = principalCone := rfl

@[simp, grind =] theorem principalConeHom_apply (a : S) :
    principalConeHom a = principalCone a := rfl

/-- For a regular semigroup $S$, the principal cone homomorphism
$\bar{\rho} : S \to \widehat{\mathbb{L}(S)}$ is injective iff $S$ is left reductive. -/
theorem principalConeHom_injective_iff_isLeftReductive :
    Function.Injective (principalConeHom (S := S)) ↔ IsLeftReductive S := by
  rw [principalConeHom_def]; refine ⟨fun hInj a b hab ↦ ?_, fun hLR a b hab ↦ ?_⟩
  · obtain ⟨a', ha'⟩ := IsRegularSemigroup.isRegular a
    obtain ⟨b', hb'⟩ := IsRegularSemigroup.isRegular b
    have hLab : GreenL a b :=
      ⟨((hab (a * a')).symm.trans ha'.eq) ▸ greenLLE_mul_left (a * a') b,
       ((hab (b * b')).trans hb'.eq) ▸ greenLLE_mul_left (b * b') a⟩
    have hv : (principalCone a).vertex = (principalCone b).vertex :=
      LeftIdealCat.ext (greenL_iff_leftPrincipalIdeal_eq.mp hLab)
    refine hInj (Cone.ext_of_vertex_eq hv fun I ↦ LeftIdealCat.Hom.ext_val fun x ↦ ?_)
    rw [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe, principalCone_app_toFun_coe,
      principalCone_app_toFun_coe, hab x.val]
  · obtain ⟨_, happ⟩ := Cone.ext_iff.mp hab
    refine hLR fun x ↦ ?_
    let xx : (LeftIdealCat.idealObj x).carrier :=
      ⟨x, mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl x)⟩
    have hval := congrArg Subtype.val
      (congrFun (congrArg LeftIdealCat.Hom.toFun (happ (LeftIdealCat.idealObj x))) xx)
    rwa [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe, principalCone_app_toFun_coe,
      principalCone_app_toFun_coe] at hval

/-- The range-restricted principal cone homomorphism is bijective iff $S$ is left reductive. -/
theorem bijective_principalConeHom_srangeRestrict_iff_isLeftReductive :
    Function.Bijective (principalConeHom (S := S)).srangeRestrict ↔ IsLeftReductive S :=
  ⟨fun hbij ↦ principalConeHom_injective_iff_isLeftReductive.mp fun _ _ hab ↦
      hbij.1 (Subtype.ext hab),
   fun hLR ↦ ⟨fun _ _ hab ↦ principalConeHom_injective_iff_isLeftReductive.mpr hLR
      (congrArg Subtype.val hab), (principalConeHom (S := S)).srangeRestrict_surjective⟩⟩

/-- When a regular semigroup $S$ is left reductive, $S$ is isomorphic via `principalConeHom` to its
subsemigroup of principal cones inside `Cone (LeftIdealCat S)`. -/
noncomputable def principalConeSrangeMulEquiv (hLR : IsLeftReductive S) :
    S ≃* (principalConeHom (S := S)).srange :=
  MulEquiv.ofBijective (principalConeHom (S := S)).srangeRestrict
    (bijective_principalConeHom_srangeRestrict_iff_isLeftReductive.mpr hLR)

@[simp] theorem coe_principalConeSrangeMulEquiv_apply (hLR : IsLeftReductive S) (a : S) :
    (principalConeSrangeMulEquiv hLR a : Cone (LeftIdealCat S)) = principalCone a := rfl

/-- Every cone $\gamma \in \widehat{\mathbb{L}(S)}$ satisfying $\gamma \le_{\mathcal{R}} r^b$ is
itself a principal cone $r^u$ for some $u \in S$. -/
theorem exists_principalCone_eq_of_greenRLE {γ : Cone (LeftIdealCat S)} {b : S}
    (hR : GreenRLE γ (principalCone b)) : ∃ u : S, principalCone u = γ := by
  obtain ⟨e, he, hReb⟩ := IsRegularSemigroup.isRegular.exists_isIdempotentElem_greenR b
  obtain ⟨hEpi, hγ_comp⟩ := (cone_greenRLE_of_isIdempotentElem
    (isIdempotentElem_principalCone he)).mp (hR.trans (hReb.map principalConeHom).2)
  have _ : Epi (γ.app (principalCone e).vertex) := hEpi
  have hve : (principalCone e).vertex = LeftIdealCat.mkObj he := rfl
  have hf := γ.vertex.isIdempotentElem_gen
  have hγ_eq : γ.vertex = LeftIdealCat.mkObj hf := γ.vertex.mkObj_gen.symm
  let ψ : LeftIdealCat.mkObj he ⟶ LeftIdealCat.mkObj hf :=
    eqToHom hve.symm ≫ γ.app (principalCone e).vertex ≫ eqToHom hγ_eq
  have _ : Epi ψ := epi_comp _ _
  let u := LeftIdealCat.homVal he hf ψ
  have hu := LeftIdealCat.homVal_spec he hf ψ
  have hψ := LeftIdealCat.rMor_homVal he hf ψ
  have _ : Epi (LeftIdealCat.rMor he hf u hu) := hψ.symm ▸ inferInstance
  have hLuf := (LeftIdealCat.epi_rMor_iff he hf hu).mp inferInstance
  have heu : e * u = u := mul_left_of_idem_mul_idem he hu
  have hv : (principalCone u).vertex = γ.vertex :=
    (LeftIdealCat.idealObj_eq_mkObj_of_greenL hf hLuf).trans hγ_eq.symm
  refine ⟨u, Cone.ext_of_vertex_eq hv fun I ↦ LeftIdealCat.Hom.ext_val fun x ↦ ?_⟩
  have hγI : γ.app I = (principalCone e).app I ≫ γ.app (principalCone e).vertex := by
    have h0 := (Cone.ext_iff.mp hγ_comp).2 I
    change γ.app I ≫ 𝟙 γ.vertex =
      (principalCone e).app I ≫ γ.app (principalCone e).vertex at h0
    rwa [Category.comp_id] at h0
  have hγ_app_eq : γ.app (principalCone e).vertex =
      eqToHom hve ≫ LeftIdealCat.rMor he hf u hu ≫ eqToHom hγ_eq.symm := by
    rw [hψ]; dsimp only [ψ]
    rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe, principalCone_app_toFun_coe,
    hγI, hγ_app_eq]
  simp only [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe,
    LeftIdealCat.rMor_toFun_coe, principalCone_app_toFun_coe, mul_assoc, heu]

/-- For a left reductive regular semigroup $S$, `principalCone` preserves and reflects
Green's $\mathcal{R}$-preorder. -/
theorem principalCone_greenRLE_iff (hLR : IsLeftReductive S) {a b : S} :
    GreenRLE (principalCone a) (principalCone b) ↔ GreenRLE a b := by
  refine ⟨fun hR ↦ ?_, fun hR ↦ hR.map principalConeHom⟩
  obtain ⟨e, he, hReb⟩ := IsRegularSemigroup.isRegular.exists_isIdempotentElem_greenR b
  have hmul : principalCone e * principalCone a = principalCone a :=
    (isIdempotentElem_principalCone he).mul_eq_right_of_greenRLE
      (hR.trans (hReb.map principalConeHom).2)
  rw [principalCone_mul] at hmul
  exact ((principalConeHom_injective_iff_isLeftReductive.mpr hLR hmul) ▸
    greenRLE_mul_right e a).trans hReb.1

/-- For a left reductive regular semigroup $S$, `principalCone` preserves and reflects
Green's $\mathcal{R}$-equivalence. -/
theorem principalCone_greenR_iff (hLR : IsLeftReductive S) {a b : S} :
    GreenR (principalCone a) (principalCone b) ↔ GreenR a b :=
  and_congr (principalCone_greenRLE_iff hLR) (principalCone_greenRLE_iff hLR)

/-- Bijection from `greenRClass a` onto `greenRClass (principalCone a)` in `Cone (LeftIdealCat S)`
for a left reductive regular semigroup $S$. -/
noncomputable def principalConeGreenRClassEquiv (hLR : IsLeftReductive S) (a : S) :
    greenRClass a ≃ greenRClass (principalCone a) :=
  Equiv.ofBijective (fun x ↦ ⟨principalCone x.val, x.property.map principalConeHom⟩)
    ⟨fun _ _ hxy ↦ Subtype.ext
        (principalConeHom_injective_iff_isLeftReductive.mpr hLR (congrArg Subtype.val hxy)),
     fun ⟨γ, hγ⟩ ↦ by
       obtain ⟨u, rfl⟩ := exists_principalCone_eq_of_greenRLE hγ.1
       exact ⟨⟨u, (principalCone_greenR_iff hLR).mp hγ⟩, rfl⟩⟩

@[simp] theorem coe_principalConeGreenRClassEquiv_apply (hLR : IsLeftReductive S) (a : S)
    (x : greenRClass a) :
    (principalConeGreenRClassEquiv hLR a x : Cone (LeftIdealCat S)) = principalCone x.val := rfl

/-- Order embedding $S / \mathcal{R} \hookrightarrow_o \widehat{\mathbb{L}(S)} / \mathcal{R}$
induced by `principalCone` for a left reductive regular semigroup $S$. -/
noncomputable def principalConeGreenROrderEmbedding (hLR : IsLeftReductive S) :
    GreenRPoset S ↪o GreenRPoset (Cone (LeftIdealCat S)) where
  toFun := GreenRPoset.lift (fun a ↦ GreenRPoset.mk (principalCone a)) fun _ _ hab ↦
    GreenRPoset.mk_eq_mk_iff.mpr (hab.map principalConeHom)
  inj' x y := x.inductionOn fun a ↦ y.inductionOn fun b hEq ↦
    GreenRPoset.mk_eq_mk_iff.mpr
      ((principalCone_greenR_iff hLR (a := a) (b := b)).mp (GreenRPoset.mk_eq_mk_iff.mp hEq))
  map_rel_iff' {x y} := x.inductionOn fun a ↦ y.inductionOn fun b ↦
    principalCone_greenRLE_iff hLR (a := a) (b := b)

@[simp, grind =] theorem principalConeGreenROrderEmbedding_apply (hLR : IsLeftReductive S)
    (a : S) : principalConeGreenROrderEmbedding hLR (GreenRPoset.mk a) =
      GreenRPoset.mk (principalCone a) := rfl

/-- The image $\mathfrak{R} = \bar{\rho}(S / \mathcal{R})$ of `principalConeGreenROrderEmbedding`
is a lower set in `GreenRPoset (Cone (LeftIdealCat S))`. -/
theorem isLowerSet_range_principalConeGreenROrderEmbedding (hLR : IsLeftReductive S) :
    IsLowerSet (Set.range (principalConeGreenROrderEmbedding hLR)) := by
  rintro p q hqp ⟨x, rfl⟩
  induction x using GreenRPoset.inductionOn with | _ b =>
  induction q using GreenRPoset.inductionOn with | _ γ =>
  rw [principalConeGreenROrderEmbedding_apply, GreenRPoset.le_iff] at hqp
  obtain ⟨u, rfl⟩ := exists_principalCone_eq_of_greenRLE hqp
  exact ⟨GreenRPoset.mk u, rfl⟩

end LeftIdealNormalAndPrincipalCone

/-! ### 4. Cone Left Reductivity, $\mathbb{L}(\widehat{C}) \cong C$, and Functoriality -/

section ConeLeftIdealDualityAndFunctoriality

private lemma eqToHom_comp_incl_eq {C : Type u} [Category.{v} C] [SubobjectCategory C]
    {a₁ a₂ b₁ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : subLE a₁ b₁) (h₂ : subLE a₂ b₂) :
    eqToHom ha ≫ incl h₂ = incl h₁ ≫ eqToHom hb := by subst ha; subst hb; simp

private lemma im_eq_of_hom_eq {C : Type u} [Category.{v} C] [NormalCategory C]
    {a b : C} {f₁ f₂ : a ⟶ b} (h : f₁ = f₂) : im f₁ = im f₂ := by cases h; rfl

private lemma epiPart_eq_of_hom_eq {C : Type u} [Category.{v} C] [NormalCategory C]
    {a b : C} {f₁ f₂ : a ⟶ b} (h : f₁ = f₂) :
    epiPart f₁ ≫ eqToHom (im_eq_of_hom_eq h) = epiPart f₂ := by cases h; simp

private lemma cone_app_comp_incl_congr {C : Type u} [Category.{v} C] [SubobjectCategory C]
    {γ₁ γ₂ : Cone C} (hγ : γ₁ = γ₂) {a b : C}
    (h₁ : subLE γ₁.vertex b) (h₂ : subLE γ₂.vertex b) :
    γ₁.app a ≫ incl h₁ = γ₂.app a ≫ incl h₂ := by subst hγ; rfl

private lemma cone_mul_app_comp_incl {C : Type u} [Category.{v} C] [NormalCategory C]
    (γ₁ γ₂ : Cone C) {a b k : C} (h₁ : subLE γ₁.vertex b) (h₂ : subLE γ₂.vertex k)
    (h₁₂ : subLE (γ₁ * γ₂).vertex k) :
    (γ₁ * γ₂).app a ≫ incl h₁₂ =
      (γ₁.app a ≫ incl h₁) ≫ (γ₂.app b ≫ incl h₂) := by
  have hsub_im : subLE (im (γ₂.app γ₁.vertex)) k := h₁₂
  change (γ₁.app a ≫ epiPart (γ₂.app γ₁.vertex)) ≫ incl hsub_im = _
  rw [show incl hsub_im = incl (im_subLE (γ₂.app γ₁.vertex)) ≫ incl h₂ from
      (incl_comp _ _).symm,
    Category.assoc, ← Category.assoc (epiPart _), epiPart_comp_incl, ← γ₂.naturality h₁,
    Category.assoc, Category.assoc]

/-- For any normal category $C$, its cone semigroup `Cone C` is left reductive. -/
theorem isLeftReductive_cone {C : Type u} [Category.{v} C] [NormalCategory C] :
    IsLeftReductive (Cone C) := by
  intro γ δ hmul
  have hv_le : ∀ {α β : Cone C},
      (∀ ξ : Cone C, ξ * α = ξ * β) → subLE α.vertex β.vertex := by
    intro α β hαβ
    obtain ⟨d, hd⟩ := α.exists_isIso
    obtain ⟨μ, hμv, _⟩ := exists_idempotent_cone d
    have hEq := congrArg Cone.vertex (hαβ μ); simp only [cone_mul_vertex] at hEq
    have _ : Epi (α.app μ.vertex) := by rw [cone_app_congr_left α hμv]; infer_instance
    rw [im_of_epi (α.app μ.vertex)] at hEq; exact hEq ▸ im_subLE (β.app μ.vertex)
  have hv := subLE_antisymm (hv_le hmul) (hv_le fun ξ ↦ (hmul ξ).symm)
  refine Cone.ext_of_vertex_eq hv fun c ↦ ?_
  obtain ⟨ε, rfl, hεid⟩ := exists_idempotent_cone c
  obtain ⟨hv_ε, happ_ε⟩ := Cone.ext_iff.mp (hmul ε)
  have hv_im : im (γ.app ε.vertex) = im (δ.app ε.vertex) := hv_ε
  have hepi_eq : epiPart (γ.app ε.vertex) ≫ eqToHom hv_im = epiPart (δ.app ε.vertex) := by
    have h0 := happ_ε ε.vertex; simp only [cone_mul_app] at h0
    rwa [hεid, Category.id_comp, Category.id_comp] at h0
  calc γ.app ε.vertex ≫ eqToHom hv
      = (epiPart (γ.app ε.vertex) ≫ eqToHom hv_im) ≫ incl (im_subLE (δ.app ε.vertex)) := by
        rw [← epiPart_comp_incl_assoc (γ.app ε.vertex),
          ← eqToHom_comp_incl_eq hv_im hv (im_subLE _) (im_subLE _), Category.assoc]
    _ = δ.app ε.vertex := by rw [hepi_eq, epiPart_comp_incl]

/-- Principal left ideal `{γ : Cone C | subLE γ.vertex c}` in `LeftIdealCat (Cone C)`. -/
def Cone.leftIdealObj {C : Type u} [Category.{v} C] [NormalCategory C] (c : C) :
    LeftIdealCat (Cone C) where
  carrier := {γ : Cone C | subLE γ.vertex c}
  exists_idempotent' := by
    obtain ⟨ε, hεv, hεid⟩ := exists_idempotent_cone c
    refine ⟨ε, isIdempotentElem_cone_iff.mpr hεid, Set.ext fun γ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, mem_leftPrincipalIdeal_iff, cone_greenLLE_iff, hεv]

@[simp, grind =] theorem Cone.leftIdealObj_carrier {C : Type u} [Category.{v} C] [NormalCategory C]
    (c : C) : (Cone.leftIdealObj c).carrier = {γ : Cone C | subLE γ.vertex c} := rfl

/-- The chosen idempotent generator of `Cone.leftIdealObj c` has vertex `c`. -/
theorem Cone.leftIdealObj_gen_vertex {C : Type u} [Category.{v} C] [NormalCategory C] (c : C) :
    (Cone.leftIdealObj c).gen.vertex = c := by
  obtain ⟨εc, hεcv, _⟩ := exists_idempotent_cone c
  have hmem : εc ∈ (Cone.leftIdealObj c).carrier := by
    rw [Cone.leftIdealObj_carrier, Set.mem_ofPred_eq, hεcv]; exact subLE_refl c
  rw [(Cone.leftIdealObj c).carrier_eq_gen, mem_leftPrincipalIdeal_iff, cone_greenLLE_iff,
    hεcv] at hmem
  exact subLE_antisymm (Cone.leftIdealObj c).genMem.property hmem

/-- Every cone belonging to an object `I : LeftIdealCat (Cone C)` has vertex bounded by
`I.gen.vertex`. -/
theorem Cone.mem_leftIdeal_subLE_gen {C : Type u} [Category.{v} C] [NormalCategory C]
    {I : LeftIdealCat (Cone C)} (x : I.carrier) : subLE x.val.vertex I.gen.vertex :=
  cone_greenLLE_iff.mp (mem_leftPrincipalIdeal_iff.mp (I.carrier_eq_gen ▸ x.property))

private lemma compEpi_epiPart_comp_incl_eq {C : Type u} [Category.{v} C] [NormalCategory C]
    {c₁ c₂ : C} (γ : Cone C) (f : γ.vertex ⟶ c₁) (h : subLE c₁ c₂) :
    γ.compEpi (epiPart (f ≫ incl h)) = γ.compEpi (epiPart f) := by
  have hfac : epiPart f ≫ incl (subLE_trans (im_subLE f) h) = f ≫ incl h := by
    rw [← incl_comp (im_subLE f) h, ← Category.assoc, epiPart_comp_incl]
  have him := im_eq_of_epi_comp_incl (epiPart f) _ hfac
  have hepi := epiPart_eq_of_epi_comp_incl (epiPart f) _ hfac
  refine Cone.ext_of_vertex_eq him fun d ↦ ?_
  change (γ.app d ≫ epiPart (f ≫ incl h)) ≫ eqToHom him = γ.app d ≫ epiPart f
  rw [Category.assoc, hepi]

/-- For any normal category $C$, `LeftIdealCat (Cone C)` is isomorphic as a normal category to
$C$. -/
noncomputable def coneLeftIdealCatNormalCatIso (C : Type u) [Category.{v} C] [NormalCategory C] :
    NormalCatIso (LeftIdealCat (Cone C)) C where
  functor :=
    { obj := fun I ↦ I.gen.vertex
      map := fun {I _} φ ↦
        (φ.toFun I.genMem).val.app I.gen.vertex ≫
          incl (Cone.mem_leftIdeal_subLE_gen (φ.toFun I.genMem))
      map_id := fun I ↦ by
        change I.gen.app I.gen.vertex ≫ incl (subLE_refl I.gen.vertex) = 𝟙 I.gen.vertex
        rw [isIdempotentElem_cone_iff.mp I.isIdempotentElem_gen, incl_self, Category.comp_id]
      map_comp := fun {I J _} φ ψ ↦ by
        exact (cone_app_comp_incl_congr
          (LeftIdealCat.toFun_coe_eq_mul_genMem ψ (φ.toFun I.genMem))
          (Cone.mem_leftIdeal_subLE_gen ((φ ≫ ψ).toFun I.genMem))
          (subLE_trans (im_subLE _) (Cone.mem_leftIdeal_subLE_gen (ψ.toFun J.genMem)))).trans
          (cone_mul_app_comp_incl _ _ (Cone.mem_leftIdeal_subLE_gen (φ.toFun I.genMem))
            (Cone.mem_leftIdeal_subLE_gen (ψ.toFun J.genMem)) _) }
  inverse :=
    { obj := Cone.leftIdealObj
      map := fun {c₁ c₂} f ↦
        { toFun := fun x ↦ ⟨x.val.compEpi (epiPart (incl x.property ≫ f)), im_subLE
            (incl x.property ≫ f)⟩
          exists_mul_right' := by
            obtain ⟨ε₁, hε₁v, hε₁id⟩ := exists_idempotent_cone c₁
            let η : Cone C := ε₁.compEpi (eqToHom hε₁v ≫ epiPart f)
            have hηv : subLE η.vertex c₂ := im_subLE f
            refine ⟨η, fun x ↦ ?_⟩
            have hγ : subLE x.val.vertex c₁ := x.property
            have hε₁_app : ε₁.app x.val.vertex ≫ eqToHom hε₁v = incl hγ := by
              subst hε₁v; rw [eqToHom_refl, Category.comp_id, ← ε₁.naturality hγ, hε₁id,
                Category.comp_id]
            have hη_fac : η.app x.val.vertex ≫ incl hηv = incl hγ ≫ f := by
              change (ε₁.app x.val.vertex ≫ eqToHom hε₁v ≫ epiPart f) ≫
                incl (im_subLE f) = _
              rw [← Category.assoc (ε₁.app x.val.vertex) (eqToHom hε₁v), hε₁_app,
                Category.assoc, epiPart_comp_incl]
            have hfac_tot : epiPart (η.app x.val.vertex) ≫
                incl (subLE_trans (im_subLE (η.app x.val.vertex)) hηv) = incl hγ ≫ f := by
              rw [← incl_comp (im_subLE (η.app x.val.vertex)) hηv, ← Category.assoc,
                epiPart_comp_incl, hη_fac]
            have hEpi : Epi (epiPart (η.app x.val.vertex)) := epi_epiPart (η.app x.val.vertex)
            refine Cone.ext_of_vertex_eq
              (@im_eq_of_epi_comp_incl C _ _ _ _ _ _ (epiPart (η.app x.val.vertex)) hEpi _ hfac_tot)
              fun d ↦ ?_
            change (x.val.app d ≫ epiPart (incl hγ ≫ f)) ≫ eqToHom _ =
              x.val.app d ≫ epiPart (η.app x.val.vertex)
            rw [Category.assoc,
              @epiPart_eq_of_epi_comp_incl C _ _ _ _ _ _ (epiPart (η.app x.val.vertex)) hEpi _
                hfac_tot] }
      map_id := fun c ↦ LeftIdealCat.Hom.ext_val fun x ↦ by
        have hγ : subLE x.val.vertex c := x.property
        have hfac : (𝟙 x.val.vertex) ≫ incl hγ = incl hγ ≫ 𝟙 c := by simp
        refine Cone.ext_of_vertex_eq (im_eq_of_epi_comp_incl (𝟙 _) hγ hfac) fun d ↦ ?_
        change (x.val.app d ≫ epiPart (incl hγ ≫ 𝟙 c)) ≫ eqToHom _ = x.val.app d
        rw [Category.assoc, epiPart_eq_of_epi_comp_incl (𝟙 _) hγ hfac, Category.comp_id]
      map_comp := fun {c₁ c₂ c₃} f g ↦ LeftIdealCat.Hom.ext_val fun x ↦ by
        have hγ : subLE x.val.vertex c₁ := x.property
        have hassoc : (incl hγ ≫ f) ≫ g = incl hγ ≫ f ≫ g := Category.assoc _ _ _
        have him₁ := im_comp_eq (incl hγ ≫ f) g
        have him₂ := im_eq_of_hom_eq hassoc.symm
        have him := him₂.trans him₁
        refine Cone.ext_of_vertex_eq him fun d ↦ ?_
        have hepi : epiPart (incl hγ ≫ f ≫ g) ≫ eqToHom him =
            epiPart (incl hγ ≫ f) ≫ epiPart (incl (im_subLE (incl hγ ≫ f)) ≫ g) := by
          calc epiPart (incl hγ ≫ f ≫ g) ≫ eqToHom him
              = (epiPart (incl hγ ≫ f ≫ g) ≫ eqToHom him₂) ≫ eqToHom him₁ := by
                rw [Category.assoc (epiPart _), eqToHom_trans]
            _ = _ := by rw [epiPart_eq_of_hom_eq hassoc.symm, epiPart_comp_eq (incl hγ ≫ f) g]
        change (x.val.app d ≫ epiPart (incl hγ ≫ f ≫ g)) ≫ eqToHom him =
          (x.val.app d ≫ epiPart (incl hγ ≫ f)) ≫
            epiPart (incl (im_subLE (incl hγ ≫ f)) ≫ g)
        rw [Category.assoc (x.val.app d), hepi, Category.assoc] }
  inv_obj_functor I := by
    ext γ; rw [I.carrier_eq_gen, mem_leftPrincipalIdeal_iff, cone_greenLLE_iff]; rfl
  functor_obj_inv := Cone.leftIdealObj_gen_vertex
  inv_map_functor {I _} φ := LeftIdealCat.Hom.ext_val fun x ↦ by
    let γ : Cone C := (φ.toFun I.genMem).val
    have hγ₂ := Cone.mem_leftIdeal_subLE_gen (φ.toFun I.genMem)
    simp only [LeftIdealCat.comp_toFun, LeftIdealCat.eqToHom_toFun_coe]
    have hI_eq : I = Cone.leftIdealObj I.gen.vertex := by
      ext δ; rw [I.carrier_eq_gen, mem_leftPrincipalIdeal_iff, cone_greenLLE_iff]; rfl
    have hy_eq : ((eqToHom hI_eq).toFun x).val = x.val := LeftIdealCat.eqToHom_toFun_coe hI_eq x
    generalize ((eqToHom hI_eq).toFun x) = y at hy_eq ⊢
    rcases y with ⟨y₁, hy₂⟩
    dsimp only at hy_eq
    subst hy_eq
    change x.val.compEpi (epiPart (incl hy₂ ≫ γ.app I.gen.vertex ≫ incl hγ₂)) =
      (φ.toFun x).val
    rw [LeftIdealCat.toFun_coe_eq_mul_genMem φ x, ← Category.assoc (incl hy₂),
      γ.naturality hy₂]
    exact compEpi_epiPart_comp_incl_eq x.val (γ.app x.val.vertex) hγ₂
  functor_map_inv {c₁ c₂} f := by
    let ε₁ := (Cone.leftIdealObj c₁).gen
    have hε₁_id := isIdempotentElem_cone_iff.mp (Cone.leftIdealObj c₁).isIdempotentElem_gen
    have hv₁ := Cone.leftIdealObj_gen_vertex c₁
    have hv₂ := Cone.leftIdealObj_gen_vertex c₂
    have hε₁_sub : subLE ε₁.vertex c₁ := (Cone.leftIdealObj c₁).genMem.property
    have hγ₂ : subLE (im (incl hε₁_sub ≫ f)) (Cone.leftIdealObj c₂).gen.vertex :=
      hv₂.symm ▸ im_subLE (incl hε₁_sub ≫ f)
    have hincl_eq : incl hγ₂ ≫ eqToHom hv₂ = incl (im_subLE (incl hε₁_sub ≫ f)) := by
      rw [← eqToHom_comp_incl_eq rfl hv₂ hγ₂ (im_subLE (incl hε₁_sub ≫ f)),
        eqToHom_refl, Category.id_comp]
    change eqToHom hv₁.symm ≫
      ((ε₁.app ε₁.vertex ≫ epiPart (incl hε₁_sub ≫ f)) ≫ incl hγ₂) ≫
        eqToHom hv₂ = f
    rw [hε₁_id, Category.id_comp, Category.assoc, hincl_eq, epiPart_comp_incl,
      incl_eq_eqToHom_of_eq hε₁_sub hv₁, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  isInclusionPreserving_functor := ⟨fun {I _} hIJ ↦ by
    have hsub := Cone.mem_leftIdeal_subLE_gen ⟨I.gen, hIJ I.genMem.property⟩
    refine ⟨hsub, ?_⟩
    change I.gen.app I.gen.vertex ≫ incl hsub = incl hsub
    rw [isIdempotentElem_cone_iff.mp I.isIdempotentElem_gen, Category.id_comp]⟩
  isInclusionPreserving_inverse := ⟨fun {c₁ c₂} h ↦ by
    have hsub : subLE (Cone.leftIdealObj c₁) (Cone.leftIdealObj c₂) :=
      fun _ hγ ↦ subLE_trans hγ h
    refine ⟨hsub, LeftIdealCat.Hom.ext_val fun x ↦ ?_⟩
    have hγ : subLE x.val.vertex c₁ := x.property
    have hfac : (𝟙 x.val.vertex) ≫ incl (subLE_trans hγ h) = incl hγ ≫ incl h := by
      rw [Category.id_comp, incl_comp]
    refine Cone.ext_of_vertex_eq
      (im_eq_of_epi_comp_incl (𝟙 _) (subLE_trans hγ h) hfac) fun d ↦ ?_
    change (x.val.app d ≫ epiPart (incl hγ ≫ incl h)) ≫ eqToHom _ = x.val.app d
    rw [Category.assoc, epiPart_eq_of_epi_comp_incl (𝟙 _) (subLE_trans hγ h) hfac,
      Category.comp_id]⟩

@[simp] theorem coneLeftIdealCatNormalCatIso_inverse_obj
    {C : Type u} [Category.{v} C] [NormalCategory C] (c : C) :
    (coneLeftIdealCatNormalCatIso C).inverse.obj c = Cone.leftIdealObj c := rfl

@[simp] theorem coneLeftIdealCatNormalCatIso_functor_obj_mkObj
    {C : Type u} [Category.{v} C] [NormalCategory C] {ε : Cone C} (hε : IsIdempotentElem ε) :
    (coneLeftIdealCatNormalCatIso C).functor.obj (LeftIdealCat.mkObj hε) = ε.vertex :=
  cone_greenL_iff.mp
    (greenL_iff_leftPrincipalIdeal_eq.mpr (LeftIdealCat.mkObj hε).carrier_eq_gen.symm)

/-- Transporting a principal cone $r^\gamma \in \widehat{\mathbb{L}(\widehat{C})}$ along
`coneLeftIdealCatNormalCatIso C` recovers the original cone $\gamma \in \widehat{C}$. -/
@[simp] theorem coneLeftIdealCatNormalCatIso_mapCone_principalCone
    {C : Type u} [Category.{v} C] [NormalCategory C] (γ : Cone C) :
    (coneLeftIdealCatNormalCatIso C).mapCone (principalCone γ) = γ := by
  have hv : (LeftIdealCat.idealObj γ).gen.vertex = γ.vertex :=
    cone_greenL_iff.mp
      (greenL_iff_leftPrincipalIdeal_eq.mpr (LeftIdealCat.idealObj γ).carrier_eq_gen.symm)
  refine Cone.ext_of_vertex_eq hv fun c ↦ ?_
  let I := Cone.leftIdealObj c
  let ε := I.gen
  have hεid : ε.app ε.vertex = 𝟙 ε.vertex :=
    isIdempotentElem_cone_iff.mp I.isIdempotentElem_gen
  have hc : ε.vertex = c := Cone.leftIdealObj_gen_vertex c
  have hsub : subLE (im (γ.app ε.vertex)) (LeftIdealCat.idealObj γ).gen.vertex :=
    Cone.mem_leftIdeal_subLE_gen (((principalCone γ).app I).toFun I.genMem)
  have hincl : incl hsub ≫ eqToHom hv = incl (im_subLE (γ.app ε.vertex)) := by
    rw [← eqToHom_comp_incl_eq rfl hv hsub (im_subLE (γ.app ε.vertex)),
      eqToHom_refl, Category.id_comp]
  change (eqToHom hc.symm ≫ ((ε.app ε.vertex ≫ epiPart (γ.app ε.vertex)) ≫ incl hsub)) ≫
    eqToHom hv = γ.app c
  rw [hεid, Category.id_comp, Category.assoc, Category.assoc, hincl, epiPart_comp_incl,
    ← cone_app_congr_left γ hc.symm]

/-- For any normal category $C$, the principal cone homomorphism
$\bar{\rho} : \widehat{C} \to \widehat{\mathbb{L}(\widehat{C})}$ is bijective. -/
theorem bijective_principalConeHom_cone {C : Type u} [Category.{v} C] [NormalCategory C] :
    Function.Bijective (principalConeHom (S := Cone C)) := by
  let e := (coneLeftIdealCatNormalCatIso C).coneMulEquiv
  have hleft : ∀ γ : Cone C, e (principalConeHom γ) = γ := fun γ ↦
    coneLeftIdealCatNormalCatIso_mapCone_principalCone γ
  refine ⟨fun γ₁ γ₂ hEq ↦ by rw [← hleft γ₁, ← hleft γ₂, hEq],
    fun δ ↦ ⟨e δ, e.injective ((hleft (e δ)).trans rfl)⟩⟩

/-- A small category $C$ equipped with `inst : SubobjectCategory C` admits an extending
`NormalCategory C` structure iff $C$ is normal-category isomorphic to `LeftIdealCat S` for some
regular semigroup $S$. -/
theorem exists_normalCategory_extending_iff (C : Type u) [SmallCategory C]
    [inst : SubobjectCategory C] :
    (∃ hN : NormalCategory C, hN.toSubobjectCategory = inst) ↔
      ∃ (S : Type u) (_ : Semigroup S) (_ : IsRegularSemigroup S),
        Nonempty (NormalCatIso C (LeftIdealCat S)) :=
  ⟨fun ⟨hN, hEq⟩ ↦ by
      subst hEq; let _ : NormalCategory C := hN
      exact ⟨Cone C, inferInstance, inferInstance, ⟨(coneLeftIdealCatNormalCatIso C).symm⟩⟩,
   fun ⟨_, _, _, ⟨e⟩⟩ ↦ ⟨e.normalCategoryOfRight, rfl⟩⟩

/-- A small category $C$ admits a `NormalCategory` structure iff it admits a `SubobjectCategory`
structure normal-category isomorphic to `LeftIdealCat S` for some regular semigroup $S$. -/
theorem nonempty_normalCatIso_leftIdealCat_iff (C : Type u) [SmallCategory C] :
    Nonempty (NormalCategory C) ↔
      ∃ (S : Type u) (_ : Semigroup S) (_ : IsRegularSemigroup S) (_ : SubobjectCategory C),
        Nonempty (NormalCatIso C (LeftIdealCat S)) :=
  ⟨fun ⟨hN⟩ ↦ by
      let _ : NormalCategory C := hN
      exact ⟨Cone C, inferInstance, inferInstance, hN.toSubobjectCategory,
        ⟨(coneLeftIdealCatNormalCatIso C).symm⟩⟩,
   fun ⟨_, _, _, instSub, ⟨e⟩⟩ ↦ by
      let _ : SubobjectCategory C := instSub; exact ⟨e.normalCategoryOfRight⟩⟩

namespace LeftIdealCat

section Functoriality

/-- Covariant inclusion-preserving functor $\mathbb{L}(\varphi) : \mathbb{L}(S) \to \mathbb{L}(S')$
induced by a semigroup homomorphism $\varphi : S \to_{\mathrm{n}*} S'$. -/
noncomputable def mapFunctor {S : Type u₁} {S' : Type u₂} [Semigroup S] [Semigroup S']
    (φ : S →ₙ* S') : LeftIdealCat S ⥤ LeftIdealCat S' where
  obj I := mkObj (I.isIdempotentElem_gen.map φ)
  map {I J} f :=
    rMor (I.isIdempotentElem_gen.map φ) (J.isIdempotentElem_gen.map φ)
      (φ (homVal I.isIdempotentElem_gen J.isIdempotentElem_gen
        (eqToHom I.mkObj_gen ≫ f ≫ eqToHom J.mkObj_gen.symm)))
      (by rw [← map_mul, ← map_mul, homVal_spec])
  map_id I := by
    let he := I.isIdempotentElem_gen
    let c := eqToHom I.mkObj_gen ≫ 𝟙 I ≫ eqToHom I.mkObj_gen.symm
    have hval : homVal he he c = I.gen := by
      simp only [c, homVal, comp_toFun, id_toFun, eqToHom_toFun_coe]
    change rMor (he.map φ) (he.map φ) (φ (homVal he he c)) _ = _
    rw [← rMor_self (he.map φ), rMor_eq_rMor_same_iff, hval]
  map_comp {I J K} f g := by
    let heI := I.isIdempotentElem_gen; let heJ := J.isIdempotentElem_gen
    let heK := K.isIdempotentElem_gen
    let cf := eqToHom I.mkObj_gen ≫ f ≫ eqToHom J.mkObj_gen.symm
    let cg := eqToHom J.mkObj_gen ≫ g ≫ eqToHom K.mkObj_gen.symm
    let cfg := eqToHom I.mkObj_gen ≫ (f ≫ g) ≫ eqToHom K.mkObj_gen.symm
    have hfg' : cfg = cf ≫ cg := by simp [cf, cg, cfg, Category.assoc]
    have hval : homVal heI heK cfg = homVal heI heJ cf * homVal heJ heK cg := by
      rw [hfg']
      conv_lhs => rw [← rMor_homVal heI heJ cf, ← rMor_homVal heJ heK cg,
        rMor_comp_rMor, homVal_rMor]
    change rMor (heI.map φ) (heK.map φ) (φ (homVal heI heK cfg)) _ =
      rMor (heI.map φ) (heJ.map φ) (φ (homVal heI heJ cf)) _ ≫
        rMor (heJ.map φ) (heK.map φ) (φ (homVal heJ heK cg)) _
    rw [rMor_comp_rMor, rMor_eq_rMor_same_iff, hval, map_mul]

/-- The functor `LeftIdealCat.mapFunctor φ` preserves inclusions. -/
instance instIsInclusionPreservingMapFunctor {S : Type u₁} {S' : Type u₂}
    [Semigroup S] [Semigroup S'] (φ : S →ₙ* S') :
    IsInclusionPreserving (mapFunctor φ) where
  map_incl {I J} hIJ := by
    let heI := I.isIdempotentElem_gen; let heJ := J.isIdempotentElem_gen
    have hLeIJ : GreenLLE I.gen J.gen :=
      greenLLE_iff_leftPrincipalIdeal_subset.mpr (I.carrier_eq_gen ▸ J.carrier_eq_gen ▸ hIJ)
    have hsub' := (subLE_mkObj_iff (heI.map φ) (heJ.map φ)).mpr (hLeIJ.map φ)
    let c := eqToHom I.mkObj_gen ≫ incl hIJ ≫ eqToHom J.mkObj_gen.symm
    have hval : homVal heI heJ c = I.gen := by
      simp only [c, homVal, comp_toFun, incl_toFun_coe, eqToHom_toFun_coe]
    have hu' : φ I.gen * φ (homVal heI heJ c) * φ J.gen = φ (homVal heI heJ c) := by
      rw [← map_mul, ← map_mul, homVal_spec heI heJ c]
    refine ⟨hsub', ?_⟩
    change rMor (heI.map φ) (heJ.map φ) (φ (homVal heI heJ c)) hu' = incl hsub'
    rw [incl_mkObj_eq_rMor (heI.map φ) (heJ.map φ) hsub', rMor_eq_rMor_same_iff, hval]

@[simp] theorem mapFunctor_obj_mkObj {S : Type u₁} {S' : Type u₂} [Semigroup S] [Semigroup S']
    (φ : S →ₙ* S') {e : S} (he : IsIdempotentElem e) :
    (mapFunctor φ).obj (mkObj he) = mkObj (he.map φ) :=
  (mkObj_eq_mkObj_iff ((mkObj he).isIdempotentElem_gen.map φ) (he.map φ)).mpr
    ((greenL_iff_leftPrincipalIdeal_eq.mpr (mkObj he).carrier_eq_gen.symm).map φ)

@[simp] theorem mapFunctor_obj_idealObj {S : Type u₁} {S' : Type u₂}
    [Semigroup S] [Semigroup S'] [IsRegularSemigroup S] [IsRegularSemigroup S']
    (φ : S →ₙ* S') (a : S) :
    (mapFunctor φ).obj (idealObj a) = idealObj (φ a) := by
  obtain ⟨f, hf, hLf⟩ := IsRegularSemigroup.isRegular.exists_isIdempotentElem_greenL a
  rw [idealObj_eq_mkObj_of_greenL hf hLf.symm, mapFunctor_obj_mkObj,
    idealObj_eq_mkObj_of_greenL (hf.map φ) (hLf.symm.map φ)]

/-- Action of `LeftIdealCat.mapFunctor φ` on a Nambooripad morphism $r(e, u, f)$. -/
theorem mapFunctor_map_rMor {S : Type u₁} {S' : Type u₂} [Semigroup S] [Semigroup S']
    (φ : S →ₙ* S') {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (u : S) (hu : e * u * f = u) :
    (mapFunctor φ).map (rMor he hf u hu) =
      eqToHom (mapFunctor_obj_mkObj φ he) ≫
        rMor (he.map φ) (hf.map φ) (φ u) (by rw [← map_mul, ← map_mul, hu]) ≫
        eqToHom (mapFunctor_obj_mkObj φ hf).symm := by
  let I := mkObj he
  let J := mkObj hf
  let c := eqToHom I.mkObj_gen ≫ rMor he hf u hu ≫ eqToHom J.mkObj_gen.symm
  have hval : homVal I.isIdempotentElem_gen J.isIdempotentElem_gen c = I.gen * u := by
    simp only [c, homVal, comp_toFun, eqToHom_toFun_coe, rMor_toFun_coe]
  refine Hom.ext_val fun x ↦ ?_
  change x.val * φ (homVal I.isIdempotentElem_gen J.isIdempotentElem_gen c) = _
  simp only [comp_toFun, eqToHom_toFun_coe, rMor_toFun_coe, hval, map_mul, ← mul_assoc]
  have hx : x.val * φ I.gen = x.val :=
    (I.isIdempotentElem_gen.map φ).mul_eq_left_of_greenLLE
        (mem_leftPrincipalIdeal_iff.mp x.property)
  rw [hx]

/-- Functoriality of `LeftIdealCat.mapFunctor` on the identity semigroup homomorphism. -/
@[simp] theorem mapFunctor_id (S : Type u) [Semigroup S] :
    mapFunctor (MulHom.id S) = 𝟭 (LeftIdealCat S) := by
  refine CategoryTheory.Functor.ext (fun I ↦ I.mkObj_gen) fun I J f ↦ ?_
  exact rMor_homVal I.isIdempotentElem_gen J.isIdempotentElem_gen
    (eqToHom I.mkObj_gen ≫ f ≫ eqToHom J.mkObj_gen.symm)

/-- Functoriality of `LeftIdealCat.mapFunctor` on compositions of semigroup homomorphisms. -/
@[simp] theorem mapFunctor_comp {S : Type u₁} {S' : Type u₂} {S'' : Type u₃}
    [Semigroup S] [Semigroup S'] [Semigroup S''] (φ : S →ₙ* S') (ψ : S' →ₙ* S'') :
    mapFunctor (ψ.comp φ) = mapFunctor φ ⋙ mapFunctor ψ := by
  have hobj : ∀ I : LeftIdealCat S,
      (mapFunctor (ψ.comp φ)).obj I = (mapFunctor φ ⋙ mapFunctor ψ).obj I := fun I ↦ by
    change mkObj (I.isIdempotentElem_gen.map (ψ.comp φ)) =
      (mapFunctor ψ).obj (mkObj (I.isIdempotentElem_gen.map φ))
    rw [mapFunctor_obj_mkObj]
  refine CategoryTheory.Functor.ext hobj fun I J f ↦ ?_
  let heI := I.isIdempotentElem_gen
  let heJ := J.isIdempotentElem_gen
  let c := eqToHom I.mkObj_gen ≫ f ≫ eqToHom J.mkObj_gen.symm
  let u := homVal heI heJ c
  have hu := homVal_spec heI heJ c
  have hu' : φ I.gen * φ u * φ J.gen = φ u := by rw [← map_mul, ← map_mul, hu]
  have hmap : (mapFunctor φ ⋙ mapFunctor ψ).map f =
      eqToHom (hobj I).symm ≫ (mapFunctor (ψ.comp φ)).map f ≫ eqToHom (hobj J) :=
    mapFunctor_map_rMor ψ (heI.map φ) (heJ.map φ) (φ u) hu'
  rw [hmap]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]

/-- Normal-category isomorphism $\mathbb{L}(S) \cong \mathbb{L}(S')$ induced by a semigroup
isomorphism $e : S \simeq_* S'$. -/
noncomputable def mapNormalCatIso {S : Type u₁} {S' : Type u₂} [Semigroup S] [Semigroup S']
    (e : S ≃* S') : NormalCatIso (LeftIdealCat S) (LeftIdealCat S') where
  functor := mapFunctor e.toMulHom
  inverse := mapFunctor e.symm.toMulHom
  inv_obj_functor I := by
    have hcomp : e.symm.toMulHom.comp e.toMulHom = MulHom.id S := by
      ext x; exact e.symm_apply_apply x
    have hF : mapFunctor e.toMulHom ⋙ mapFunctor e.symm.toMulHom = 𝟭 (LeftIdealCat S) := by
      rw [← mapFunctor_comp, hcomp, mapFunctor_id]
    exact congrArg (fun F : LeftIdealCat S ⥤ LeftIdealCat S ↦ F.obj I) hF
  functor_obj_inv J := by
    have hcomp : e.toMulHom.comp e.symm.toMulHom = MulHom.id S' := by
      ext x; exact e.apply_symm_apply x
    have hF : mapFunctor e.symm.toMulHom ⋙ mapFunctor e.toMulHom = 𝟭 (LeftIdealCat S') := by
      rw [← mapFunctor_comp, hcomp, mapFunctor_id]
    exact congrArg (fun F : LeftIdealCat S' ⥤ LeftIdealCat S' ↦ F.obj J) hF
  inv_map_functor {I J} f := by
    have hcomp : e.symm.toMulHom.comp e.toMulHom = MulHom.id S := by
      ext x; exact e.symm_apply_apply x
    have hF : mapFunctor e.toMulHom ⋙ mapFunctor e.symm.toMulHom = 𝟭 (LeftIdealCat S) := by
      rw [← mapFunctor_comp, hcomp, mapFunctor_id]
    have hhom := CategoryTheory.Functor.congr_hom hF f
    simp only [Functor.comp_map, Functor.id_map] at hhom
    rw [hhom]
    simp [Category.assoc]
  functor_map_inv {I J} g := by
    have hcomp : e.toMulHom.comp e.symm.toMulHom = MulHom.id S' := by
      ext x; exact e.apply_symm_apply x
    have hF : mapFunctor e.symm.toMulHom ⋙ mapFunctor e.toMulHom = 𝟭 (LeftIdealCat S') := by
      rw [← mapFunctor_comp, hcomp, mapFunctor_id]
    have hhom := CategoryTheory.Functor.congr_hom hF g
    simp only [Functor.comp_map, Functor.id_map] at hhom
    rw [hhom]
    simp [Category.assoc]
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

end Functoriality

end LeftIdealCat

end ConeLeftIdealDualityAndFunctoriality

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Negative witness: the multiplicative semigroup $\mathbb{Z}$ is not regular. -/
theorem not_isRegularSemigroup_int : ¬ IsRegularSemigroup ℤ :=
  fun h ↦ not_isRegular_int h.isRegular

/-- `RightZeroSemigroup Bool` is a nontrivial left reductive regular semigroup with injective
`principalConeHom` and nontrivial `LeftIdealCat`. -/
theorem rightZeroSemigroup_bool_idealCat_witnesses :
    Nontrivial (LeftIdealCat (RightZeroSemigroup Bool)) ∧
      Function.Injective (principalConeHom (S := RightZeroSemigroup Bool)) := by
  let t : RightZeroSemigroup Bool := ⟨true⟩; let f : RightZeroSemigroup Bool := ⟨false⟩
  have ht : IsIdempotentElem t := rfl; have hf : IsIdempotentElem f := rfl
  have hnot : ∀ {x y : RightZeroSemigroup Bool} (hx : IsIdempotentElem x)
      (hy : IsIdempotentElem y), x.val ≠ y.val →
      ¬ subLE (LeftIdealCat.mkObj hx) (LeftIdealCat.mkObj hy) := by
    intro x y hx hy hne hsub
    rcases greenLLE_cases ((LeftIdealCat.subLE_mkObj_iff hx hy).mp hsub) with h | ⟨_, h⟩
    · exact hne (congrArg RightZeroSemigroup.val h)
    · exact hne (congrArg RightZeroSemigroup.val h.symm)
  exact ⟨⟨⟨LeftIdealCat.mkObj ht, LeftIdealCat.mkObj hf,
      fun hEq ↦ hnot ht hf Bool.noConfusion (hEq ▸ subLE_refl _)⟩⟩,
    principalConeHom_injective_iff_isLeftReductive.mpr (isLeftReductive_rightZeroSemigroup Bool)⟩

/-- Negative witness: on `LeftZeroSemigroup Bool`, the principal cone homomorphism is not
injective (reflecting failure of left reductivity). -/
theorem not_injective_principalConeHom_leftZeroSemigroup_bool :
    ¬ Function.Injective (principalConeHom (S := LeftZeroSemigroup Bool)) := by
  rw [principalConeHom_injective_iff_isLeftReductive]
  exact leftZeroSemigroup_bool_witnesses.2.2.2.1

end Witnesses

end Semigroup
