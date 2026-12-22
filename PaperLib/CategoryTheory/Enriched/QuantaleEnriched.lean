module

public import PaperLib.Algebra.Order.InvolutiveQuantale
public import PaperLib.CategoryTheory.Enriched.FunctorObj
public import PaperLib.CategoryTheory.Enriched.Representable
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
public import Mathlib.CategoryTheory.Skeletal

/-!
# Quantale-Enriched Categories, Presheaves, Kock–Zöberlein Monad, and Isbell Adjunction

This module develops the foundations of categories enriched over a commutative unital quantale `V`
(`[CommMonoid V] [CompleteLattice V] [IsQuantale V]`):

1. **Symmetric monoidal closed structure and well-pointedness**: `V` as a thin symmetric monoidal
   closed category (`instMonoidalCategory`, `instBraidedCategory`, `instSymmetricCategory`,
   `instClosed`, `instMonoidalClosed`, scoped in `CategoryTheory.QuantaleEnriched`), together with
   unconditional well-pointedness `isWellPointed_of_quantale`.
2. **Quantale-enriched categories, functors, and `[A, B]`**: constructors `ofQuantaleHom` and
   `enrichedFunctorMk`, functor-category hom-objects `natTransObj_eq_iInf`, induced preorder and
   skeletality (`inducedPreorder`, `skeletal_forgetEnrichment_iff`,
   `skeletal_forgetEnrichment_enrichedFunctor`), discrete `V`-categories `DiscreteV`, and
   self-enrichment of `V`.
3. **Enriched downsets (`D A`), Yoneda, and Kock–Zöberlein monad**: contravariant presheaves
   `Downset V A := EnrichedFunctor V Aᵒᵖ V`, pointwise `CompleteLattice`, Yoneda embedding
   `yonedaV`, enriched Yoneda lemma (`yonedaV_hom_eq`), functoriality `downsetMap`, down-closure
   `downClosure`, multiplication `downsetMul`, enriched adjunctions (`IsEnrichedAdjunction`), and
   the Kock–Zöberlein adjunction chain `D y_A ⊣ μ_A ⊣ y_{D A}`.
4. **Enriched upsets (`U A`) and Isbell adjunction**: covariant presheaf opposite `Upset V A`,
   contravariant Yoneda `coYonedaV`, Isbell polarity functors `isbellUpper` and `isbellLower`,
   Isbell adjunction (`isbellAdjunction`), and Yoneda compatibility triangles.

## Main declarations

* `CategoryTheory.QuantaleEnriched.one_le_rightMulResiduation_iff`,
  `CategoryTheory.QuantaleEnriched.instMonoidalCategory`,
  `CategoryTheory.QuantaleEnriched.instBraidedCategory`,
  `CategoryTheory.QuantaleEnriched.instSymmetricCategory`,
  `CategoryTheory.QuantaleEnriched.instMonoidalClosed`,
  `CategoryTheory.QuantaleEnriched.isWellPointed_of_quantale`
* `CategoryTheory.QuantaleEnriched.ofQuantaleHom`,
  `CategoryTheory.QuantaleEnriched.enrichedFunctorMk`,
  `CategoryTheory.QuantaleEnriched.enrichedFunctor_ext_obj`,
  `CategoryTheory.QuantaleEnriched.skeletal_forgetEnrichment_iff`,
  `CategoryTheory.QuantaleEnriched.one_le_enrichedFunctor_hom_iff`,
  `CategoryTheory.QuantaleEnriched.natTransObj_eq_iInf`,
  `CategoryTheory.QuantaleEnriched.DiscreteV`
* `CategoryTheory.QuantaleEnriched.Downset`, `CategoryTheory.QuantaleEnriched.yonedaV`,
  `CategoryTheory.QuantaleEnriched.downsetMap`, `CategoryTheory.QuantaleEnriched.downClosure`,
  `CategoryTheory.QuantaleEnriched.downsetMul`,
  `CategoryTheory.QuantaleEnriched.IsEnrichedAdjunction`,
  `CategoryTheory.QuantaleEnriched.downsetMap_yonedaV_adj_downsetMul`,
  `CategoryTheory.QuantaleEnriched.downsetMul_adj_yonedaV`
* `CategoryTheory.QuantaleEnriched.Upset`, `CategoryTheory.QuantaleEnriched.coYonedaV`,
  `CategoryTheory.QuantaleEnriched.isbellUpper`, `CategoryTheory.QuantaleEnriched.isbellLower`,
  `CategoryTheory.QuantaleEnriched.isbellAdjunction`

## References

* Adriana Balan, Alexander Kurz, *An equational approach to enriched distributivity*,
  arXiv:2112.13290 (2021) (source licensed under CC BY 4.0).
-/

public section

universe v u u₁ u₂ u₃

namespace CategoryTheory.QuantaleEnriched

open CategoryTheory MonoidalCategory BraidedCategory Opposite
open scoped Quantale

section QuantaleHelpers

/-- Monotonicity of `a ⇨ᵣ ·` in the second argument. -/
lemma rightMulResiduation_mono_right {V : Type v} [Semigroup V] [CompleteLattice V]
    [IsQuantale V] (a : V) {b c : V} (h : b ≤ c) : a ⇨ᵣ b ≤ a ⇨ᵣ c :=
  (Quantale.galoisConnection_mul_left_rightMulResiduation a).monotone_u h

/-- Antitonicity of `· ⇨ᵣ c` in the first argument. -/
lemma rightMulResiduation_mono_left {V : Type v} [Semigroup V] [CompleteLattice V]
    [IsQuantale V] {a b : V} (h : a ≤ b) (c : V) : b ⇨ᵣ c ≤ a ⇨ᵣ c := by
  rw [Quantale.le_rightMulResiduation_iff]
  exact (mul_le_mul_left h _).trans
    ((Quantale.galoisConnection_mul_left_rightMulResiduation b).l_u_le c)

/-- Evaluation bound `a * (a ⇨ᵣ b) ≤ b` (modus ponens). -/
lemma mul_rightMulResiduation_le {V : Type v} [Semigroup V] [CompleteLattice V]
    [IsQuantale V] (a b : V) : a * (a ⇨ᵣ b) ≤ b :=
  (Quantale.galoisConnection_mul_left_rightMulResiduation a).l_u_le b

/-- Right residuation preserves arbitrary infima in its second argument. -/
lemma rightMulResiduation_iInf {V : Type v} [Semigroup V] [CompleteLattice V]
    [IsQuantale V] {ι : Sort*} (a : V) (f : ι → V) : a ⇨ᵣ (⨅ i, f i) = ⨅ i, a ⇨ᵣ f i :=
  (Quantale.galoisConnection_mul_left_rightMulResiduation a).u_iInf

/-- Right residuation sends arbitrary suprema in the first argument to infima. -/
lemma iSup_rightMulResiduation {V : Type v} [Semigroup V] [CompleteLattice V]
    [IsQuantale V] {ι : Sort*} (f : ι → V) (b : V) : (⨆ i, f i) ⇨ᵣ b = ⨅ i, f i ⇨ᵣ b := by
  refine eq_of_forall_le_iff fun x ↦ ?_
  rw [Quantale.le_rightMulResiduation_iff, iSup, sSup_mul_distrib, le_iInf_iff]
  simp_rw [Quantale.le_rightMulResiduation_iff]
  constructor
  · intro h i
    exact (iSup₂_le_iff.mp h) (f i) (Set.mem_range_self i)
  · intro h
    refine iSup₂_le ?_
    rintro _ ⟨i, rfl⟩
    exact h i

/-- `1 ≤ a ⇨ᵣ b ↔ a ≤ b` in a unital quantale. -/
lemma one_le_rightMulResiduation_iff {V : Type v} [Monoid V] [CompleteLattice V]
    [IsQuantale V] {a b : V} : 1 ≤ a ⇨ᵣ b ↔ a ≤ b := by
  rw [Quantale.le_rightMulResiduation_iff, mul_one]

/-- `1 ≤ a ⇨ᵣ a` in a unital quantale. -/
lemma rightMulResiduation_self {V : Type v} [Monoid V] [CompleteLattice V]
    [IsQuantale V] (a : V) : 1 ≤ a ⇨ᵣ a :=
  one_le_rightMulResiduation_iff.mpr le_rfl

/-- Composition inequality `(a ⇨ᵣ b) * (b ⇨ᵣ c) ≤ a ⇨ᵣ c` in a commutative quantale. -/
lemma rightMulResiduation_comp {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (a b c : V) : (a ⇨ᵣ b) * (b ⇨ᵣ c) ≤ a ⇨ᵣ c := by
  rw [Quantale.le_rightMulResiduation_iff]
  calc
    a * ((a ⇨ᵣ b) * (b ⇨ᵣ c)) = (a * (a ⇨ᵣ b)) * (b ⇨ᵣ c) := (mul_assoc _ _ _).symm
    _ ≤ b * (b ⇨ᵣ c) := mul_le_mul_left (mul_rightMulResiduation_le a b) _
    _ ≤ c := mul_rightMulResiduation_le b c

end QuantaleHelpers

section MonoidalClosedStructure

variable (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- Symmetric monoidal category structure on a commutative unital quantale `V` viewed as a
preorder category, with tensor `v * w` and unit `1`. -/
@[expose, instance_reducible]
def instMonoidalCategory : MonoidalCategory V where
  tensorObj v w := v * w
  whiskerLeft v {_ _} f := homOfLE (mul_le_mul_right f.le v)
  whiskerRight {_ _} f w := homOfLE (mul_le_mul_left f.le w)
  tensorHom f g := homOfLE (mul_le_mul' f.le g.le)
  tensorUnit := (1 : V)
  associator v w u := eqToIso (mul_assoc v w u)
  leftUnitor v := eqToIso (one_mul v)
  rightUnitor v := eqToIso (mul_one v)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

attribute [scoped instance] instMonoidalCategory

/-- Braided monoidal category structure on a commutative unital quantale `V`. -/
@[expose, instance_reducible]
def instBraidedCategory : BraidedCategory V where
  braiding v w := eqToIso (mul_comm v w)
  braiding_naturality_left := fun {_ _} _ _ ↦ Subsingleton.elim _ _
  braiding_naturality_right := fun _ {_ _} _ ↦ Subsingleton.elim _ _
  hexagon_forward _ _ _ := Subsingleton.elim _ _
  hexagon_reverse _ _ _ := Subsingleton.elim _ _

attribute [scoped instance] instBraidedCategory

/-- Symmetric monoidal category structure on a commutative unital quantale `V`. -/
@[expose, instance_reducible]
def instSymmetricCategory : SymmetricCategory V where
  symmetry _ _ := Subsingleton.elim _ _

attribute [scoped instance] instSymmetricCategory

/-- Each element `v : V` of a commutative unital quantale is right-closed via `v ⇨ᵣ ·`. -/
@[expose, instance_reducible]
def instClosed (v : V) : Closed v where
  rightAdj :=
    { obj := (v ⇨ᵣ ·)
      map := fun f ↦ homOfLE (rightMulResiduation_mono_right v f.le) }
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := fun w u ↦
        { toFun := fun f ↦ homOfLE (Quantale.le_rightMulResiduation_iff.mpr f.le)
          invFun := fun g ↦ homOfLE (Quantale.le_rightMulResiduation_iff.mp g.le)
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun _ ↦ Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

attribute [scoped instance] instClosed

/-- Monoidal closed structure on a commutative unital quantale `V` with internal hom `v ⇨ᵣ w`. -/
@[expose, instance_reducible]
def instMonoidalClosed : MonoidalClosed V where
  closed v := instClosed V v

attribute [scoped instance] instMonoidalClosed

/-- Every commutative unital quantale `V` is well-pointed because `Preorder` hom-types are
subsingletons. -/
theorem isWellPointed_of_quantale : IsWellPointed V := by
  rw [isWellPointed_iff]
  exact { map_injective := fun _ ↦ Subsingleton.elim _ _ }

/-- Identification of `(𝟙_ V : V)` with `1`. -/
@[scoped simp]
lemma tensorUnit_eq_one : (𝟙_ V : V) = 1 := rfl

/-- Identification of `(v ⊗ w : V)` with `v * w`. -/
@[scoped simp]
lemma tensorObj_eq_mul (v w : V) : (v ⊗ w : V) = v * w := rfl

/-- Identification of `((ihom v).obj w : V)` with `v ⇨ᵣ w`. -/
@[scoped simp]
lemma ihom_obj_eq_rightMulResiduation (v w : V) : ((ihom v).obj w : V) = v ⇨ᵣ w := by rfl

/-- In `V` viewed as enriched over itself via `MonoidalClosed.enrichedCategorySelf V`, the
enriched hom-object `EnrichedCategory.Hom v w` coincides with `v ⇨ᵣ w`. -/
@[scoped simp]
lemma self_hom_eq_rightMulResiduation (v w : V) :
    let _ := MonoidalClosed.enrichedCategorySelf V
    EnrichedCategory.Hom (V := V) v w = v ⇨ᵣ w := by rfl

/-- In `V` viewed as enriched over itself, `1 ≤ EnrichedCategory.Hom v w ↔ v ≤ w`. -/
lemma one_le_self_hom_iff (v w : V) :
    let _ := MonoidalClosed.enrichedCategorySelf V
    1 ≤ EnrichedCategory.Hom (V := V) v w ↔ v ≤ w :=
  one_le_rightMulResiduation_iff

end MonoidalClosedStructure

section EnrichedCategoriesAndFunctors

open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed

variable {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- Construct an `EnrichedCategory V A` from a quantale-valued hom `Hom : A → A → V` satisfying
reflexivity `1 ≤ Hom a a` and transitivity `Hom a b * Hom b c ≤ Hom a c`. -/
@[expose, implicit_reducible]
def ofQuantaleHom {A : Type u} (Hom : A → A → V) (id_le : ∀ a : A, 1 ≤ Hom a a)
    (comp_le : ∀ a b c : A, Hom a b * Hom b c ≤ Hom a c) : EnrichedCategory V A where
  Hom := Hom
  id a := homOfLE (id_le a)
  comp a b c := homOfLE (comp_le a b c)
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

/-- Construct an `EnrichedFunctor V A B` from an object map `obj : A → B` satisfying
`(a ⟶[V] b) ≤ (obj a ⟶[V] obj b)`. -/
@[expose, implicit_reducible]
def enrichedFunctorMk {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    (obj : A → B) (map_le : ∀ a b : A, (a ⟶[V] b) ≤ (obj a ⟶[V] obj b)) :
    EnrichedFunctor V A B where
  obj := obj
  map a b := homOfLE (map_le a b)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ _ := Subsingleton.elim _ _

/-- Object action of `enrichedFunctorMk`. -/
@[simp]
lemma enrichedFunctorMk_obj {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] (obj : A → B) (map_le : ∀ a b : A, (a ⟶[V] b) ≤ (obj a ⟶[V] obj b))
    (a : A) : (enrichedFunctorMk obj map_le).obj a = obj a := rfl

variable (V) in
/-- Reflexivity `1 ≤ (a ⟶[V] a)` in any `V`-category. -/
lemma one_le_eHom_self {A : Type u} [EnrichedCategory V A] (a : A) : 1 ≤ (a ⟶[V] a) :=
  leOfHom (eId V a)

variable (V) in
/-- Composition inequality `(a ⟶[V] b) * (b ⟶[V] c) ≤ (a ⟶[V] c)` in any `V`-category. -/
lemma eHom_mul_eHom_le {A : Type u} [EnrichedCategory V A] (a b c : A) :
    (a ⟶[V] b) * (b ⟶[V] c) ≤ (a ⟶[V] c) :=
  leOfHom (eComp V a b c)

/-- Functoriality inequality `(a ⟶[V] b) ≤ (F.obj a ⟶[V] F.obj b)` for a `V`-functor `F`. -/
lemma eHom_le_map {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    (F : EnrichedFunctor V A B) (a b : A) : (a ⟶[V] b) ≤ (F.obj a ⟶[V] F.obj b) :=
  leOfHom (F.map a b)

/-- Extensionality for `V`-functors: agreement on objects implies equality. -/
lemma enrichedFunctor_ext_obj {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] {F G : EnrichedFunctor V A B} (h : ∀ a : A, F.obj a = G.obj a) :
    F = G :=
  EnrichedFunctor.ext V h fun _ _ ↦ Subsingleton.elim _ _

variable (V) in
/-- The underlying preorder on `A` induced by `a ≤ b ↔ 1 ≤ (a ⟶[V] b)`. -/
@[expose, implicit_reducible]
def inducedPreorder (A : Type u) [EnrichedCategory V A] : Preorder A where
  le a b := 1 ≤ (a ⟶[V] b)
  le_refl a := one_le_eHom_self V a
  le_trans a b c hab hbc := by
    calc
      (1 : V) = 1 * 1 := (one_mul 1).symm
      _ ≤ (a ⟶[V] b) * (b ⟶[V] c) := mul_le_mul' hab hbc
      _ ≤ (a ⟶[V] c) := eHom_mul_eHom_le V a b c

/-- Characterization of `ForgetEnrichment V A` morphisms as `1 ≤ (a ⟶[V] b)`. -/
lemma nonempty_forgetEnrichment_hom_iff {A : Type u} [EnrichedCategory V A] (a b : A) :
    Nonempty (ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b) ↔ 1 ≤ (a ⟶[V] b) :=
  ⟨fun ⟨f⟩ ↦ leOfHom (ForgetEnrichment.homTo V f),
    fun h ↦ ⟨ForgetEnrichment.homOf V (homOfLE h)⟩⟩

private lemma forgetEnrichment_hom_eq {A : Type u} [EnrichedCategory V A]
    {X Y : ForgetEnrichment V A} (f g : X ⟶ Y) : f = g := by
  rw [← ForgetEnrichment.homOf_homTo V f, ← ForgetEnrichment.homOf_homTo V g]
  congr 1
  exact Subsingleton.elim _ _

/-- Skeletality of `ForgetEnrichment V A` is equivalent to antisymmetry of `1 ≤ (a ⟶[V] b)`. -/
theorem skeletal_forgetEnrichment_iff (A : Type u) [EnrichedCategory V A] :
    Skeletal (ForgetEnrichment V A) ↔ ∀ a b : A, 1 ≤ (a ⟶[V] b) → 1 ≤ (b ⟶[V] a) → a = b := by
  constructor
  · intro hS a b hab hba
    have hiso : IsIsomorphic (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) :=
      ⟨{ hom := ForgetEnrichment.homOf V (homOfLE hab)
         inv := ForgetEnrichment.homOf V (homOfLE hba)
         hom_inv_id := forgetEnrichment_hom_eq _ _
         inv_hom_id := forgetEnrichment_hom_eq _ _ }⟩
    exact hS hiso
  · intro hAnti X Y ⟨i⟩
    exact hAnti X Y (leOfHom (ForgetEnrichment.homTo V i.hom))
      (leOfHom (ForgetEnrichment.homTo V i.inv))

/-- `V` itself (with `MonoidalClosed.enrichedCategorySelf V`) has skeletal `ForgetEnrichment V V`.
-/
theorem skeletal_forgetEnrichment_self :
    let _ := MonoidalClosed.enrichedCategorySelf V
    Skeletal (ForgetEnrichment V V) := by
  let _ := MonoidalClosed.enrichedCategorySelf V
  rw [skeletal_forgetEnrichment_iff]
  intro a b hab hba
  change 1 ≤ EnrichedCategory.Hom (V := V) a b at hab
  change 1 ≤ EnrichedCategory.Hom (V := V) b a at hba
  rw [self_hom_eq_rightMulResiduation, one_le_rightMulResiduation_iff] at hab hba
  exact le_antisymm hab hba

/-- Opposite preserves skeletality of `ForgetEnrichment`. -/
theorem skeletal_forgetEnrichment_op {A : Type u} [EnrichedCategory V A]
    (hA : Skeletal (ForgetEnrichment V A)) : Skeletal (ForgetEnrichment V Aᵒᵖ) := by
  rw [skeletal_forgetEnrichment_iff] at hA ⊢
  intro x y hxy hyx
  exact congrArg op (hA y.unop x.unop hxy hyx).symm

/-- Explicit formula `[C, D](F, G) = ⨅ x : C, (F.obj x ⟶[V] G.obj x)` for the enriched
hom-object of `V`-functors. -/
theorem natTransObj_eq_iInf {C : Type u₁} [EnrichedCategory V C] {D : Type u₂}
    [EnrichedCategory V D] (F G : EnrichedFunctor V C D) :
    EnrichedFunctor.natTransObj V F G = ⨅ x : C, (F.obj x ⟶[V] G.obj x) := by
  apply le_antisymm
  · refine le_iInf fun x ↦ leOfHom (EnrichedFunctor.natTransπ V F G x)
  · refine leOfHom (EnrichedFunctor.natTransLift V
      (fun x ↦ homOfLE (iInf_le (fun y ↦ F.obj y ⟶[V] G.obj y) x)) ?_)
    intro _ _; exact Subsingleton.elim _ _

/-- Enriched hom-objects in `EnrichedFunctor V C D` equal `⨅ x : C, (F.obj x ⟶[V] G.obj x)`. -/
@[scoped simp]
lemma enrichedFunctor_hom_eq_iInf {C : Type u₁} [EnrichedCategory V C] {D : Type u₂}
    [EnrichedCategory V D] (F G : EnrichedFunctor V C D) :
    (F ⟶[V] G) = ⨅ x : C, (F.obj x ⟶[V] G.obj x) :=
  natTransObj_eq_iInf F G

/-- If `D` has skeletal `ForgetEnrichment`, then so does `EnrichedFunctor V C D`. -/
theorem skeletal_forgetEnrichment_enrichedFunctor {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D] (hD : Skeletal (ForgetEnrichment V D)) :
    Skeletal (ForgetEnrichment V (EnrichedFunctor V C D)) := by
  rw [skeletal_forgetEnrichment_iff] at hD ⊢
  intro F G hFG hGF
  rw [enrichedFunctor_hom_eq_iInf, le_iInf_iff] at hFG hGF
  exact enrichedFunctor_ext_obj fun x ↦ hD (F.obj x) (G.obj x) (hFG x) (hGF x)

/-- Order characterization `1 ≤ (F ⟶[V] G) ↔ ∀ x, 1 ≤ (F.obj x ⟶[V] G.obj x)` in
`EnrichedFunctor V C D`. -/
lemma one_le_enrichedFunctor_hom_iff {C : Type u₁} [EnrichedCategory V C] {D : Type u₂}
    [EnrichedCategory V D] (F G : EnrichedFunctor V C D) :
    1 ≤ (F ⟶[V] G) ↔ ∀ x : C, 1 ≤ (F.obj x ⟶[V] G.obj x) := by
  rw [enrichedFunctor_hom_eq_iInf, le_iInf_iff]

/-- Pointwise partial order on `EnrichedFunctor V C V` (with
`MonoidalClosed.enrichedCategorySelf V`). -/
@[expose, instance_reducible]
def instPartialOrderEnrichedFunctorSelf (C : Type u₁) [EnrichedCategory V C] :
    PartialOrder (EnrichedFunctor V C V) where
  le F G := ∀ x : C, F.obj x ≤ G.obj x
  le_refl F _ := le_rfl
  le_trans _ _ _ h1 h2 x := (h1 x).trans (h2 x)
  le_antisymm _ _ h1 h2 := enrichedFunctor_ext_obj fun x ↦ le_antisymm (h1 x) (h2 x)

attribute [scoped instance] instPartialOrderEnrichedFunctorSelf

/-- Pointwise `CompleteLattice` on `EnrichedFunctor V C V`. -/
@[expose, instance_reducible]
def instCompleteLatticeEnrichedFunctorSelf (C : Type u₁) [EnrichedCategory V C] :
    CompleteLattice (EnrichedFunctor V C V) where
  __ := instPartialOrderEnrichedFunctorSelf C
  sup F G :=
    enrichedFunctorMk (fun x ↦ F.obj x ⊔ G.obj x) fun x y ↦ by
      rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff, mul_comm,
        Quantale.mul_sup_distrib]
      exact sup_le
        (le_sup_of_le_left (by
          rw [mul_comm, ← Quantale.le_rightMulResiduation_iff, ← self_hom_eq_rightMulResiduation]
          exact eHom_le_map F x y))
        (le_sup_of_le_right (by
          rw [mul_comm, ← Quantale.le_rightMulResiduation_iff, ← self_hom_eq_rightMulResiduation]
          exact eHom_le_map G x y))
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 x := sup_le (h1 x) (h2 x)
  inf F G :=
    enrichedFunctorMk (fun x ↦ F.obj x ⊓ G.obj x) fun x y ↦ by
      rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff]
      refine le_inf ((mul_le_mul_left inf_le_left _).trans ?_)
        ((mul_le_mul_left inf_le_right _).trans ?_)
      · rw [← Quantale.le_rightMulResiduation_iff, ← self_hom_eq_rightMulResiduation]
        exact eHom_le_map F x y
      · rw [← Quantale.le_rightMulResiduation_iff, ← self_hom_eq_rightMulResiduation]
        exact eHom_le_map G x y
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 x := le_inf (h1 x) (h2 x)
  top :=
    enrichedFunctorMk (fun _ ↦ ⊤) fun _ _ ↦ by
      rw [self_hom_eq_rightMulResiduation, Quantale.rightMulResiduation_top]
      exact le_top
  le_top _ _ := le_top
  bot :=
    enrichedFunctorMk (fun _ ↦ ⊥) fun _ _ ↦ by
      rw [self_hom_eq_rightMulResiduation, Quantale.bot_rightMulResiduation]
      exact le_top
  bot_le _ _ := bot_le
  sSup S :=
    enrichedFunctorMk (fun x ↦ ⨆ F ∈ S, F.obj x) fun x y ↦ by
      rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff, mul_comm,
        ← Quantale.le_rightMulResiduation_iff]
      refine iSup₂_le fun F hF ↦ ?_
      refine le_trans ?_ (rightMulResiduation_mono_right _ (le_iSup₂_of_le F hF le_rfl))
      rw [Quantale.le_rightMulResiduation_iff, mul_comm, ← Quantale.le_rightMulResiduation_iff,
        ← self_hom_eq_rightMulResiduation]
      exact eHom_le_map F x y
  isLUB_sSup S :=
    ⟨fun F hF x ↦ le_iSup₂_of_le F hF le_rfl,
      fun F hF x ↦ iSup₂_le fun G hG ↦ hF hG x⟩
  sInf S :=
    enrichedFunctorMk (fun x ↦ ⨅ F ∈ S, F.obj x) fun x y ↦ by
      rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff]
      refine le_iInf₂ fun F hF ↦ ?_
      refine (mul_le_mul_left (iInf₂_le F hF) _).trans ?_
      rw [← Quantale.le_rightMulResiduation_iff, ← self_hom_eq_rightMulResiduation]
      exact eHom_le_map F x y
  isGLB_sInf S :=
    ⟨fun F hF x ↦ iInf₂_le F hF,
      fun F hF x ↦ le_iInf₂ fun G hG ↦ hF hG x⟩

attribute [scoped instance] instCompleteLatticeEnrichedFunctorSelf

/-- Order characterization `F ≤ G ↔ ∀ x, F.obj x ≤ G.obj x` on `EnrichedFunctor V C V`. -/
@[scoped simp]
lemma enrichedFunctorSelf_le_iff {C : Type u₁} [EnrichedCategory V C]
    (F G : EnrichedFunctor V C V) : F ≤ G ↔ ∀ x : C, F.obj x ≤ G.obj x := Iff.rfl

/-- Compatibility between `F ≤ G` and `1 ≤ (F ⟶[V] G)` in `EnrichedFunctor V C V`. -/
lemma enrichedFunctorSelf_le_iff_one_le_hom {C : Type u₁} [EnrichedCategory V C]
    (F G : EnrichedFunctor V C V) : F ≤ G ↔ 1 ≤ (F ⟶[V] G) := by
  let _ := MonoidalClosed.enrichedCategorySelf V
  rw [one_le_enrichedFunctor_hom_iff]
  change (∀ x : C, F.obj x ≤ G.obj x) ↔
    ∀ x : C, 1 ≤ EnrichedCategory.Hom (V := V) (F.obj x) (G.obj x)
  simp_rw [self_hom_eq_rightMulResiduation, one_le_rightMulResiduation_iff]

/-- Pointwise evaluation of `(F ⊔ G).obj x` in `EnrichedFunctor V C V`. -/
@[scoped simp]
lemma enrichedFunctorSelf_sup_obj {C : Type u₁} [EnrichedCategory V C]
    (F G : EnrichedFunctor V C V) (x : C) : (F ⊔ G).obj x = F.obj x ⊔ G.obj x := by rfl

/-- Pointwise evaluation of `(F ⊓ G).obj x` in `EnrichedFunctor V C V`. -/
@[scoped simp]
lemma enrichedFunctorSelf_inf_obj {C : Type u₁} [EnrichedCategory V C]
    (F G : EnrichedFunctor V C V) (x : C) : (F ⊓ G).obj x = F.obj x ⊓ G.obj x := by rfl

/-- Pointwise evaluation of `(⊤ : EnrichedFunctor V C V).obj x`. -/
@[scoped simp]
lemma enrichedFunctorSelf_top_obj {C : Type u₁} [EnrichedCategory V C] (x : C) :
    (⊤ : EnrichedFunctor V C V).obj x = ⊤ := by rfl

/-- Pointwise evaluation of `(⊥ : EnrichedFunctor V C V).obj x`. -/
@[scoped simp]
lemma enrichedFunctorSelf_bot_obj {C : Type u₁} [EnrichedCategory V C] (x : C) :
    (⊥ : EnrichedFunctor V C V).obj x = ⊥ := by rfl

/-- Pointwise evaluation of `(sSup S).obj x` in `EnrichedFunctor V C V`. -/
@[scoped simp]
lemma enrichedFunctorSelf_sSup_obj {C : Type u₁} [EnrichedCategory V C]
    (S : Set (EnrichedFunctor V C V)) (x : C) :
    (sSup S).obj x = ⨆ F ∈ S, F.obj x := by rfl

/-- Pointwise evaluation of `(sInf S).obj x` in `EnrichedFunctor V C V`. -/
@[scoped simp]
lemma enrichedFunctorSelf_sInf_obj {C : Type u₁} [EnrichedCategory V C]
    (S : Set (EnrichedFunctor V C V)) (x : C) :
    (sInf S).obj x = ⨅ F ∈ S, F.obj x := by rfl

/-- Pointwise evaluation of `(⨆ i, F i).obj x` in `EnrichedFunctor V C V`. -/
@[scoped simp]
lemma enrichedFunctorSelf_iSup_obj {C : Type u₁} [EnrichedCategory V C] {ι : Sort*}
    (F : ι → EnrichedFunctor V C V) (x : C) : (⨆ i, F i).obj x = ⨆ i, (F i).obj x := by
  rw [iSup, enrichedFunctorSelf_sSup_obj]
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ ⟨i, rfl⟩
    exact le_iSup (fun j ↦ (F j).obj x) i
  · exact iSup_le fun i ↦ le_iSup₂_of_le (F i) ⟨i, rfl⟩ le_rfl

/-- Pointwise evaluation of `(⨅ i, F i).obj x` in `EnrichedFunctor V C V`. -/
@[scoped simp]
lemma enrichedFunctorSelf_iInf_obj {C : Type u₁} [EnrichedCategory V C] {ι : Sort*}
    (F : ι → EnrichedFunctor V C V) (x : C) : (⨅ i, F i).obj x = ⨅ i, (F i).obj x := by
  rw [iInf, enrichedFunctorSelf_sInf_obj]
  apply le_antisymm
  · exact le_iInf fun i ↦ iInf₂_le (F i) ⟨i, rfl⟩
  · refine le_iInf₂ ?_
    rintro _ ⟨i, rfl⟩
    exact iInf_le (fun j ↦ (F j).obj x) i

end EnrichedCategoriesAndFunctors

section DiscreteCategories

open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor

/-- Type wrapper equipping an arbitrary type `A` with the discrete `V`-category structure. -/
@[ext]
structure DiscreteV (A : Type u) : Type u where
  /-- Underlying element of `A`. -/
  of : A

namespace DiscreteV

/-- Canonical equivalence between `DiscreteV A` and `A`. -/
@[expose]
def equiv (A : Type u) : DiscreteV A ≃ A where
  toFun := DiscreteV.of
  invFun := DiscreteV.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma equiv_apply {A : Type u} (x : DiscreteV A) : equiv A x = x.of := rfl

@[simp]
lemma equiv_symm_apply {A : Type u} (a : A) : (equiv A).symm a = ⟨a⟩ := rfl

end DiscreteV

variable {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- Discrete `V`-category structure on `DiscreteV A` with `Hom x y = 1` if `x = y` and `⊥`
otherwise. -/
@[expose, instance_reducible]
noncomputable def instEnrichedCategoryDiscreteV (A : Type u) :
    EnrichedCategory V (DiscreteV A) :=
  let _ := Classical.decEq (DiscreteV A)
  ofQuantaleHom (fun x y ↦ if x = y then (1 : V) else ⊥)
    (fun x ↦ by simp)
    (fun x y z ↦ by
      by_cases hxy : x = y <;> by_cases hyz : y = z
      · subst hxy hyz; simp
      · subst hxy; simp [hyz]
      · subst hyz; simp [hxy]
      · simp [hxy, hyz])

attribute [scoped instance] instEnrichedCategoryDiscreteV

/-- Diagonal hom-object `(x ⟶[V] x) = 1` in `DiscreteV A`. -/
@[scoped simp]
lemma discreteV_hom_self {A : Type u} (x : DiscreteV A) : (x ⟶[V] x) = 1 := by
  classical
  change (if x = x then (1 : V) else ⊥) = 1
  simp

/-- Off-diagonal hom-object `(x ⟶[V] y) = ⊥` in `DiscreteV A` when `x ≠ y`. -/
@[scoped simp]
lemma discreteV_hom_ne {A : Type u} {x y : DiscreteV A} (h : x ≠ y) : (x ⟶[V] y) = ⊥ := by
  classical
  change (if x = y then (1 : V) else ⊥) = ⊥
  simp [h]

/-- Decidable formula for hom-objects in `DiscreteV A`. -/
lemma discreteV_hom_eq_ite {A : Type u} (x y : DiscreteV A) [Decidable (x = y)] :
    (x ⟶[V] y) = if x = y then 1 else ⊥ := by
  by_cases h : x = y
  · subst h; simp
  · simp [h]

/-- Every function `f : A → B` lifts to a `V`-functor `DiscreteV A → DiscreteV B`. -/
noncomputable def discreteMap {A : Type u₁} {B : Type u₂} (f : A → B) :
    EnrichedFunctor V (DiscreteV A) (DiscreteV B) :=
  enrichedFunctorMk (fun x ↦ ⟨f x.of⟩) fun x y ↦ by
    by_cases h : x = y
    · subst h; simp
    · simp [h]

@[simp]
lemma discreteMap_obj {A : Type u₁} {B : Type u₂} (f : A → B) (x : DiscreteV A) :
    (discreteMap (V := V) f).obj x = ⟨f x.of⟩ := by rfl

/-- Any function `f : A → B` extends to a `V`-functor `DiscreteV A → B` for any `V`-category `B`.
-/
noncomputable def discreteToFunctor {A : Type u₁} {B : Type u₂} [EnrichedCategory V B]
    (f : A → B) : EnrichedFunctor V (DiscreteV A) B :=
  enrichedFunctorMk (fun x ↦ f x.of) fun x y ↦ by
    by_cases h : x = y
    · subst h; simpa using one_le_eHom_self V (f x.of)
    · simp [h]

@[simp]
lemma discreteToFunctor_obj {A : Type u₁} {B : Type u₂} [EnrichedCategory V B]
    (f : A → B) (x : DiscreteV A) : (discreteToFunctor (V := V) f).obj x = f x.of := by rfl

/-- Equivalence between `V`-functors `DiscreteV A → B` and arbitrary maps `A → B`. -/
noncomputable def discreteFunEquiv (A : Type u₁) (B : Type u₂) [EnrichedCategory V B] :
    EnrichedFunctor V (DiscreteV A) B ≃ (A → B) where
  toFun F a := F.obj ⟨a⟩
  invFun f := discreteToFunctor f
  left_inv _ := enrichedFunctor_ext_obj fun ⟨_⟩ ↦ rfl
  right_inv _ := rfl

@[simp]
lemma discreteFunEquiv_apply {A : Type u₁} {B : Type u₂} [EnrichedCategory V B]
    (F : EnrichedFunctor V (DiscreteV A) B) (a : A) :
    discreteFunEquiv A B F a = F.obj ⟨a⟩ := by rfl

@[simp]
lemma discreteFunEquiv_symm_apply {A : Type u₁} {B : Type u₂} [EnrichedCategory V B]
    (f : A → B) : (discreteFunEquiv (V := V) A B).symm f = discreteToFunctor f := by rfl

end DiscreteCategories

section DownsetsAndKockZoberlein

open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed

variable (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- The `V`-category of `V`-valued downsets (contravariant presheaves) `EnrichedFunctor V Aᵒᵖ V`.
-/
abbrev Downset (A : Type u) [EnrichedCategory V A] : Type (max v u) :=
  EnrichedFunctor V Aᵒᵖ V

/-- Construct a `V`-downset `φ : Downset V A` from `f : A → V` satisfying
`(a ⟶[V] b) * f b ≤ f a`. -/
def mkDownset {A : Type u} [EnrichedCategory V A] (f : A → V)
    (hf : ∀ a b : A, (a ⟶[V] b) * f b ≤ f a) : Downset V A :=
  enrichedFunctorMk (fun x ↦ f x.unop) fun x y ↦ by
    rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff, mul_comm]
    exact hf y.unop x.unop

@[simp]
lemma mkDownset_obj {A : Type u} [EnrichedCategory V A] (f : A → V)
    (hf : ∀ a b : A, (a ⟶[V] b) * f b ≤ f a) (x : Aᵒᵖ) :
    (mkDownset V f hf).obj x = f x.unop := by rfl

variable {V} in
/-- Downset functoriality inequality `(a ⟶[V] b) * φ.obj (op b) ≤ φ.obj (op a)`. -/
lemma downset_map_le {A : Type u} [EnrichedCategory V A] (φ : Downset V A) (a b : A) :
    (a ⟶[V] b) * φ.obj (op b) ≤ φ.obj (op a) := by
  have h : (op b ⟶[V] op a) ≤ EnrichedCategory.Hom (V := V) (φ.obj (op b)) (φ.obj (op a)) :=
    eHom_le_map φ (op b) (op a)
  rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff, mul_comm] at h
  exact h

/-- Explicit formula `(φ ⟶[V] ψ) = ⨅ a : A, φ.obj (op a) ⇨ᵣ ψ.obj (op a)` in `Downset V A`. -/
lemma downset_hom_eq_iInf {A : Type u} [EnrichedCategory V A] (φ ψ : Downset V A) :
    (φ ⟶[V] ψ) = ⨅ a : A, φ.obj (op a) ⇨ᵣ ψ.obj (op a) := by
  rw [enrichedFunctor_hom_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun a ↦ ?_
    exact (iInf_le (fun x : Aᵒᵖ ↦ EnrichedCategory.Hom (V := V) (φ.obj x) (ψ.obj x)) (op a)).trans
      (by rw [self_hom_eq_rightMulResiduation])
  · refine le_iInf fun x ↦ ?_
    rw [self_hom_eq_rightMulResiduation]
    exact iInf_le (fun a : A ↦ φ.obj (op a) ⇨ᵣ ψ.obj (op a)) x.unop

/-- The `V`-enriched Yoneda embedding `y_A : A → Downset V A` sending `a` to `(· ⟶[V] a)`. -/
noncomputable def yonedaV (A : Type u) [EnrichedCategory V A] :
    EnrichedFunctor V A (Downset V A) :=
  enrichedFunctorMk
    (fun a ↦ mkDownset V (fun b ↦ b ⟶[V] a) fun b₁ b₂ ↦ eHom_mul_eHom_le V b₁ b₂ a)
    fun a₁ a₂ ↦ by
      rw [downset_hom_eq_iInf]
      refine le_iInf fun b ↦ ?_
      simp only [mkDownset_obj]
      rw [Quantale.le_rightMulResiduation_iff]
      exact eHom_mul_eHom_le V b a₁ a₂

@[simp]
lemma yonedaV_obj_obj {A : Type u} [EnrichedCategory V A] (a : A) (b : Aᵒᵖ) :
    ((yonedaV V A).obj a).obj b = (b.unop ⟶[V] a) := by rfl

/-- **Enriched Yoneda Lemma**: `(y_A a ⟶[V] φ) = φ.obj (op a)` for `a : A` and `φ : Downset V A`.
-/
theorem yonedaV_hom_eq {A : Type u} [EnrichedCategory V A] (a : A) (φ : Downset V A) :
    ((yonedaV V A).obj a ⟶[V] φ) = φ.obj (op a) := by
  rw [downset_hom_eq_iInf]
  apply le_antisymm
  · calc
      (⨅ b : A, ((yonedaV V A).obj a).obj (op b) ⇨ᵣ φ.obj (op b))
          ≤ ((yonedaV V A).obj a).obj (op a) ⇨ᵣ φ.obj (op a) := iInf_le _ a
      _ ≤ 1 ⇨ᵣ φ.obj (op a) := rightMulResiduation_mono_left (one_le_eHom_self V a) _
      _ = φ.obj (op a) := Quantale.one_rightMulResiduation _
  · refine le_iInf fun b ↦ ?_
    simp only [yonedaV_obj_obj]
    rw [Quantale.le_rightMulResiduation_iff]
    exact downset_map_le φ b a

/-- Enriched Yoneda is fully faithful: `(y_A a ⟶[V] y_A b) = (a ⟶[V] b)`. -/
@[simp]
theorem yonedaV_hom_yonedaV_eq {A : Type u} [EnrichedCategory V A] (a b : A) :
    ((yonedaV V A).obj a ⟶[V] (yonedaV V A).obj b) = (a ⟶[V] b) := by
  rw [yonedaV_hom_eq, yonedaV_obj_obj, unop_op]

variable {V} in
/-- Functorial action `D f : Downset V A → Downset V B` on downsets via left Kan extension
`D f(φ)(b) = ⨆ a, (b ⟶[V] f a) * φ a`. -/
noncomputable def downsetMap {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] (f : EnrichedFunctor V A B) :
    EnrichedFunctor V (Downset V A) (Downset V B) :=
  enrichedFunctorMk
    (fun φ ↦ mkDownset V (fun b ↦ ⨆ a : A, (b ⟶[V] f.obj a) * φ.obj (op a)) fun b₁ b₂ ↦ by
      rw [Quantale.mul_iSup_distrib]
      refine iSup_le fun a ↦ le_iSup_of_le a ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (eHom_mul_eHom_le V b₁ b₂ (f.obj a)) _)
    fun φ ψ ↦ by
      conv_rhs => rw [downset_hom_eq_iInf]
      refine le_iInf fun b ↦ ?_
      simp only [mkDownset_obj]
      rw [Quantale.le_rightMulResiduation_iff, mul_comm, Quantale.mul_iSup_distrib]
      refine iSup_le fun a ↦ le_iSup_of_le a ?_
      rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      have hφψ : (φ ⟶[V] ψ) ≤ φ.obj (op a) ⇨ᵣ ψ.obj (op a) := by
        rw [downset_hom_eq_iInf]; exact iInf_le _ a
      exact (mul_le_mul_left hφψ _).trans
        (by rw [mul_comm]; exact mul_rightMulResiduation_le _ _)

@[simp]
lemma downsetMap_obj_obj {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] (f : EnrichedFunctor V A B) (φ : Downset V A) (b : Bᵒᵖ) :
    ((downsetMap f).obj φ).obj b = ⨆ a : A, (b.unop ⟶[V] f.obj a) * φ.obj (op a) := by rfl

/-- `D (id_A) = id_{D A}`. -/
@[simp]
theorem downsetMap_id (A : Type u) [EnrichedCategory V A] :
    downsetMap (EnrichedFunctor.id V A) = EnrichedFunctor.id V (Downset V A) := by
  refine enrichedFunctor_ext_obj fun φ ↦ enrichedFunctor_ext_obj fun x ↦ ?_
  simp only [downsetMap_obj_obj, EnrichedFunctor.id_obj]
  apply le_antisymm
  · exact iSup_le fun a ↦ downset_map_le φ x.unop a
  · refine le_iSup_of_le x.unop ?_
    calc
      φ.obj x = 1 * φ.obj x := (one_mul _).symm
      _ ≤ (x.unop ⟶[V] x.unop) * φ.obj (op x.unop) :=
        mul_le_mul_left (one_le_eHom_self V x.unop) _

/-- `D (f ≫ g) = D f ≫ D g`. -/
@[simp]
theorem downsetMap_comp {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {C : Type u₃} [EnrichedCategory V C] (f : EnrichedFunctor V A B) (g : EnrichedFunctor V B C) :
    downsetMap (f.comp V g) = (downsetMap f).comp V (downsetMap g) := by
  refine enrichedFunctor_ext_obj fun φ ↦ enrichedFunctor_ext_obj fun c ↦ ?_
  simp only [downsetMap_obj_obj, EnrichedFunctor.comp_obj, Quantale.mul_iSup_distrib]
  apply le_antisymm
  · refine iSup_le fun a ↦ le_iSup_of_le (f.obj a) (le_iSup_of_le a ?_)
    exact mul_le_mul_right
      (le_trans (one_mul _).ge (mul_le_mul_left (one_le_eHom_self V (f.obj a)) _)) _
  · refine iSup_le fun b ↦ iSup_le fun a ↦ le_iSup_of_le a ?_
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    exact (mul_le_mul_right (eHom_le_map g b (f.obj a)) _).trans
      (eHom_mul_eHom_le V c.unop (g.obj b) (g.obj (f.obj a)))

/-- Enriched down-closure `f^↓ : Downset V A` of an ordinary `V`-subset `f : A → V`. -/
def downClosure {A : Type u} [EnrichedCategory V A] (f : A → V) : Downset V A :=
  mkDownset V (fun x ↦ ⨆ a : A, f a * (x ⟶[V] a)) fun x₁ x₂ ↦ by
    rw [Quantale.mul_iSup_distrib]
    refine iSup_le fun a ↦ le_iSup_of_le a ?_
    rw [mul_left_comm]
    exact mul_le_mul_right (eHom_mul_eHom_le V x₁ x₂ a) _

@[simp]
lemma downClosure_obj {A : Type u} [EnrichedCategory V A] (f : A → V) (x : Aᵒᵖ) :
    (downClosure V f).obj x = ⨆ a : A, f a * (x.unop ⟶[V] a) := by rfl

/-- Monadic multiplication `μ_A : D (D A) → D A`, given by
`μ_A(Φ)(a) = ⨆ φ : D A, φ(a) * Φ(φ)`. -/
noncomputable def downsetMul (A : Type u) [EnrichedCategory V A] :
    EnrichedFunctor V (Downset V (Downset V A)) (Downset V A) :=
  enrichedFunctorMk
    (fun Φ ↦ mkDownset V (fun a ↦ ⨆ φ : Downset V A, φ.obj (op a) * Φ.obj (op φ)) fun a₁ a₂ ↦ by
      rw [Quantale.mul_iSup_distrib]
      refine iSup_le fun φ ↦ le_iSup_of_le φ ?_
      rw [← mul_assoc]
      exact mul_le_mul_left (downset_map_le φ a₁ a₂) _)
    fun Φ Ψ ↦ by
      conv_rhs => rw [downset_hom_eq_iInf]
      refine le_iInf fun a ↦ ?_
      simp only [mkDownset_obj]
      rw [Quantale.le_rightMulResiduation_iff, mul_comm, Quantale.mul_iSup_distrib]
      refine iSup_le fun φ ↦ le_iSup_of_le φ ?_
      rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      have hΦΨ : (Φ ⟶[V] Ψ) ≤ Φ.obj (op φ) ⇨ᵣ Ψ.obj (op φ) := by
        rw [downset_hom_eq_iInf]; exact iInf_le _ φ
      exact (mul_le_mul_left hΦΨ _).trans
        (by rw [mul_comm]; exact mul_rightMulResiduation_le _ _)

@[simp]
lemma downsetMul_obj_obj {A : Type u} [EnrichedCategory V A] (Φ : Downset V (Downset V A))
    (a : Aᵒᵖ) :
    ((downsetMul V A).obj Φ).obj a = ⨆ φ : Downset V A, φ.obj a * Φ.obj (op φ) := by rfl

variable {V} in
/-- A `V`-enriched adjunction `L ⊣ R` between `V`-functors `L : C → D` and `R : D → C` is
the hom-object identity `(L c ⟶[V] d) = (c ⟶[V] R d)` for all `c : C` and `d : D`. -/
def IsEnrichedAdjunction {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (L : EnrichedFunctor V C D) (R : EnrichedFunctor V D C) : Prop :=
  ∀ (c : C) (d : D), (L.obj c ⟶[V] d) = (c ⟶[V] R.obj d)

/-- Unfolding characterization of `IsEnrichedAdjunction L R`. -/
lemma isEnrichedAdjunction_iff {C : Type u₁} [EnrichedCategory V C] {D : Type u₂}
    [EnrichedCategory V D] (L : EnrichedFunctor V C D) (R : EnrichedFunctor V D C) :
    IsEnrichedAdjunction L R ↔ ∀ (c : C) (d : D), (L.obj c ⟶[V] d) = (c ⟶[V] R.obj d) :=
  Iff.rfl

/-- Characterization of `V`-enriched adjunctions by unit `1 ≤ (c ⟶[V] R (L c))` and counit
`1 ≤ (L (R d) ⟶[V] d)`. -/
theorem isEnrichedAdjunction_iff_unit_counit {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D] (L : EnrichedFunctor V C D) (R : EnrichedFunctor V D C) :
    IsEnrichedAdjunction L R ↔
      (∀ c : C, 1 ≤ (c ⟶[V] R.obj (L.obj c))) ∧ (∀ d : D, 1 ≤ (L.obj (R.obj d) ⟶[V] d)) := by
  constructor
  · intro h
    exact ⟨fun c ↦ (one_le_eHom_self V (L.obj c)).trans_eq (h c (L.obj c)),
      fun d ↦ (one_le_eHom_self V (R.obj d)).trans_eq (h (R.obj d) d).symm⟩
  · rintro ⟨hunit, hcounit⟩ c d
    apply le_antisymm
    · calc
        (L.obj c ⟶[V] d) = 1 * (L.obj c ⟶[V] d) := (one_mul _).symm
        _ ≤ (c ⟶[V] R.obj (L.obj c)) * (R.obj (L.obj c) ⟶[V] R.obj d) :=
          mul_le_mul' (hunit c) (eHom_le_map R (L.obj c) d)
        _ ≤ (c ⟶[V] R.obj d) := eHom_mul_eHom_le V c (R.obj (L.obj c)) (R.obj d)
    · calc
        (c ⟶[V] R.obj d) = (c ⟶[V] R.obj d) * 1 := (mul_one _).symm
        _ ≤ (L.obj c ⟶[V] L.obj (R.obj d)) * (L.obj (R.obj d) ⟶[V] d) :=
          mul_le_mul' (eHom_le_map L c (R.obj d)) (hcounit d)
        _ ≤ (L.obj c ⟶[V] d) := eHom_mul_eHom_le V (L.obj c) (L.obj (R.obj d)) d

/-- Composition of `V`-enriched adjunctions. -/
theorem IsEnrichedAdjunction.comp {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D] {E : Type u₃} [EnrichedCategory V E]
    {L₁ : EnrichedFunctor V C D} {R₁ : EnrichedFunctor V D C}
    {L₂ : EnrichedFunctor V D E} {R₂ : EnrichedFunctor V E D}
    (h₁ : IsEnrichedAdjunction L₁ R₁) (h₂ : IsEnrichedAdjunction L₂ R₂) :
    IsEnrichedAdjunction (L₁.comp V L₂) (R₂.comp V R₁) := fun c e ↦
  (h₂ (L₁.obj c) e).trans (h₁ c (R₂.obj e))

/-- Left `V`-adjoints of a fixed functor are unique into a skeletal `V`-category. -/
theorem IsEnrichedAdjunction.unique_left {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D] (hD : Skeletal (ForgetEnrichment V D))
    {L₁ L₂ : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (h₁ : IsEnrichedAdjunction L₁ R) (h₂ : IsEnrichedAdjunction L₂ R) : L₁ = L₂ := by
  rw [skeletal_forgetEnrichment_iff] at hD
  refine enrichedFunctor_ext_obj fun c ↦ hD (L₁.obj c) (L₂.obj c) ?_ ?_
  · rw [h₁ c (L₂.obj c), ← h₂ c (L₂.obj c)]; exact one_le_eHom_self V (L₂.obj c)
  · rw [h₂ c (L₁.obj c), ← h₁ c (L₁.obj c)]; exact one_le_eHom_self V (L₁.obj c)

/-- Right `V`-adjoints of a fixed functor are unique into a skeletal `V`-category. -/
theorem IsEnrichedAdjunction.unique_right {C : Type u₁} [EnrichedCategory V C]
    {D : Type u₂} [EnrichedCategory V D] (hC : Skeletal (ForgetEnrichment V C))
    {L : EnrichedFunctor V C D} {R₁ R₂ : EnrichedFunctor V D C}
    (h₁ : IsEnrichedAdjunction L R₁) (h₂ : IsEnrichedAdjunction L R₂) : R₁ = R₂ := by
  rw [skeletal_forgetEnrichment_iff] at hC
  refine enrichedFunctor_ext_obj fun d ↦ hC (R₁.obj d) (R₂.obj d) ?_ ?_
  · rw [← h₂ (R₁.obj d) d, h₁ (R₁.obj d) d]; exact one_le_eHom_self V (R₁.obj d)
  · rw [← h₁ (R₂.obj d) d, h₂ (R₂.obj d) d]; exact one_le_eHom_self V (R₂.obj d)

/-- Kock–Zöberlein right adjunction `μ_A ⊣ y_{D A}`. -/
theorem downsetMul_adj_yonedaV (A : Type u) [EnrichedCategory V A] :
    IsEnrichedAdjunction (downsetMul V A) (yonedaV V (Downset V A)) := by
  intro Φ ψ
  rw [downset_hom_eq_iInf, downset_hom_eq_iInf]
  calc
    (⨅ a : A, ((downsetMul V A).obj Φ).obj (op a) ⇨ᵣ ψ.obj (op a))
        = ⨅ a : A, (⨆ φ : Downset V A, φ.obj (op a) * Φ.obj (op φ)) ⇨ᵣ ψ.obj (op a) := by
          simp_rw [downsetMul_obj_obj]
    _ = ⨅ a : A, ⨅ φ : Downset V A, (φ.obj (op a) * Φ.obj (op φ)) ⇨ᵣ ψ.obj (op a) := by
        simp_rw [iSup_rightMulResiduation]
    _ = ⨅ φ : Downset V A, ⨅ a : A, Φ.obj (op φ) ⇨ᵣ (φ.obj (op a) ⇨ᵣ ψ.obj (op a)) := by
        rw [iInf_comm]
        refine iInf_congr fun φ ↦ iInf_congr fun a ↦ ?_
        exact (Quantale.rightMulResiduation_rightMulResiduation _ _ _).symm
    _ = ⨅ φ : Downset V A, Φ.obj (op φ) ⇨ᵣ (φ ⟶[V] ψ) := by
        simp_rw [← rightMulResiduation_iInf, ← downset_hom_eq_iInf]
    _ = (⨅ φ : Downset V A, Φ.obj (op φ) ⇨ᵣ ((yonedaV V (Downset V A)).obj ψ).obj (op φ)) := by
        simp_rw [yonedaV_obj_obj]

/-- Kock–Zöberlein left adjunction `D y_A ⊣ μ_A`. -/
theorem downsetMap_yonedaV_adj_downsetMul (A : Type u) [EnrichedCategory V A] :
    IsEnrichedAdjunction (downsetMap (yonedaV V A)) (downsetMul V A) := by
  intro φ Ψ
  have hL : ∀ a : A, (⨅ ψ : Downset V A, (ψ ⟶[V] (yonedaV V A).obj a) ⇨ᵣ Ψ.obj (op ψ)) =
      Ψ.obj (op ((yonedaV V A).obj a)) := by
    intro a
    apply le_antisymm
    · calc
        (⨅ ψ : Downset V A, (ψ ⟶[V] (yonedaV V A).obj a) ⇨ᵣ Ψ.obj (op ψ))
            ≤ ((yonedaV V A).obj a ⟶[V] (yonedaV V A).obj a) ⇨ᵣ
                Ψ.obj (op ((yonedaV V A).obj a)) := iInf_le _ ((yonedaV V A).obj a)
        _ ≤ 1 ⇨ᵣ Ψ.obj (op ((yonedaV V A).obj a)) :=
          rightMulResiduation_mono_left (one_le_eHom_self V ((yonedaV V A).obj a)) _
        _ = Ψ.obj (op ((yonedaV V A).obj a)) := Quantale.one_rightMulResiduation _
    · refine le_iInf fun ψ ↦ ?_
      rw [Quantale.le_rightMulResiduation_iff]
      exact downset_map_le Ψ ψ ((yonedaV V A).obj a)
  have hR : ∀ a : A, ((downsetMul V A).obj Ψ).obj (op a) = Ψ.obj (op ((yonedaV V A).obj a)) := by
    intro a
    rw [downsetMul_obj_obj]
    apply le_antisymm
    · refine iSup_le fun ψ ↦ ?_
      rw [← yonedaV_hom_eq V a ψ]
      exact downset_map_le Ψ ((yonedaV V A).obj a) ψ
    · refine le_iSup_of_le ((yonedaV V A).obj a) ?_
      calc
        Ψ.obj (op ((yonedaV V A).obj a)) = 1 * Ψ.obj (op ((yonedaV V A).obj a)) := (one_mul _).symm
        _ ≤ ((yonedaV V A).obj a).obj (op a) * Ψ.obj (op ((yonedaV V A).obj a)) :=
          mul_le_mul_left (one_le_eHom_self V a) _
  rw [downset_hom_eq_iInf, downset_hom_eq_iInf]
  calc
    (⨅ ψ : Downset V A, ((downsetMap (yonedaV V A)).obj φ).obj (op ψ) ⇨ᵣ Ψ.obj (op ψ))
        = ⨅ ψ : Downset V A,
            (⨆ a : A, (ψ ⟶[V] (yonedaV V A).obj a) * φ.obj (op a)) ⇨ᵣ Ψ.obj (op ψ) := by
          simp_rw [downsetMap_obj_obj]
    _ = ⨅ ψ : Downset V A, ⨅ a : A,
            ((ψ ⟶[V] (yonedaV V A).obj a) * φ.obj (op a)) ⇨ᵣ Ψ.obj (op ψ) := by
        simp_rw [iSup_rightMulResiduation]
    _ = ⨅ a : A, φ.obj (op a) ⇨ᵣ
            (⨅ ψ : Downset V A, (ψ ⟶[V] (yonedaV V A).obj a) ⇨ᵣ Ψ.obj (op ψ)) := by
        rw [iInf_comm]
        refine iInf_congr fun a ↦ ?_
        rw [rightMulResiduation_iInf]
        refine iInf_congr fun ψ ↦ ?_
        exact (Quantale.rightMulResiduation_rightMulResiduation _ _ _).symm
    _ = ⨅ a : A, φ.obj (op a) ⇨ᵣ ((downsetMul V A).obj Ψ).obj (op a) := by
        refine iInf_congr fun a ↦ ?_
        rw [hL a, hR a]

end DownsetsAndKockZoberlein

section UpsetsAndIsbell

open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed

variable (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- The `V`-category of `V`-valued upsets `(EnrichedFunctor V A V)ᵒᵖ`. -/
abbrev Upset (A : Type u) [EnrichedCategory V A] : Type (max v u) :=
  (EnrichedFunctor V A V)ᵒᵖ

/-- Construct a `V`-upset `ψ : Upset V A` from `g : A → V` satisfying
`(a ⟶[V] b) * g a ≤ g b`. -/
def mkUpset {A : Type u} [EnrichedCategory V A] (g : A → V)
    (hg : ∀ a b : A, (a ⟶[V] b) * g a ≤ g b) : Upset V A :=
  op (enrichedFunctorMk g fun a b ↦ by
    rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff, mul_comm]
    exact hg a b)

@[simp]
lemma mkUpset_unop_obj {A : Type u} [EnrichedCategory V A] (g : A → V)
    (hg : ∀ a b : A, (a ⟶[V] b) * g a ≤ g b) (a : A) :
    (mkUpset V g hg).unop.obj a = g a := by rfl

variable {V} in
/-- Upset functoriality inequality `(a ⟶[V] b) * ψ.unop.obj a ≤ ψ.unop.obj b`. -/
lemma upset_map_le {A : Type u} [EnrichedCategory V A] (ψ : Upset V A) (a b : A) :
    (a ⟶[V] b) * ψ.unop.obj a ≤ ψ.unop.obj b := by
  have h : (a ⟶[V] b) ≤ EnrichedCategory.Hom (V := V) (ψ.unop.obj a) (ψ.unop.obj b) :=
    eHom_le_map ψ.unop a b
  rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff, mul_comm] at h
  exact h

/-- Hom-object formula `(ψ₁ ⟶[V] ψ₂) = ⨅ a : A, ψ₂.unop.obj a ⇨ᵣ ψ₁.unop.obj a` in `Upset V A`.
-/
lemma upset_hom_eq_iInf {A : Type u} [EnrichedCategory V A] (ψ₁ ψ₂ : Upset V A) :
    (ψ₁ ⟶[V] ψ₂) = ⨅ a : A, ψ₂.unop.obj a ⇨ᵣ ψ₁.unop.obj a := by
  change (ψ₂.unop ⟶[V] ψ₁.unop) = _
  rw [enrichedFunctor_hom_eq_iInf]
  simp_rw [self_hom_eq_rightMulResiduation]

/-- Contravariant/upset Yoneda embedding `y'_A : A → Upset V A` sending `a` to `(a ⟶[V] ·)`. -/
noncomputable def coYonedaV (A : Type u) [EnrichedCategory V A] :
    EnrichedFunctor V A (Upset V A) :=
  enrichedFunctorMk
    (fun a ↦ mkUpset V (fun b ↦ a ⟶[V] b) fun b₁ b₂ ↦ by
      rw [mul_comm]; exact eHom_mul_eHom_le V a b₁ b₂)
    fun a₁ a₂ ↦ by
      rw [upset_hom_eq_iInf]
      refine le_iInf fun b ↦ ?_
      simp only [mkUpset_unop_obj]
      rw [Quantale.le_rightMulResiduation_iff, mul_comm]
      exact eHom_mul_eHom_le V a₁ a₂ b

@[simp]
lemma coYonedaV_obj_unop_obj {A : Type u} [EnrichedCategory V A] (a b : A) :
    ((coYonedaV V A).obj a).unop.obj b = (a ⟶[V] b) := by rfl

/-- Isbell upper-bounds functor `↑ : Downset V A → Upset V A`,
`(↑φ)(b) = ⨅ a : A, φ(a) ⇨ᵣ A(a, b)`. -/
noncomputable def isbellUpper (A : Type u) [EnrichedCategory V A] :
    EnrichedFunctor V (Downset V A) (Upset V A) :=
  enrichedFunctorMk
    (fun φ ↦ mkUpset V (fun b ↦ ⨅ a : A, φ.obj (op a) ⇨ᵣ (a ⟶[V] b)) fun b₁ b₂ ↦ by
      refine le_iInf fun a ↦ ?_
      rw [mul_comm]
      calc
        (⨅ a' : A, φ.obj (op a') ⇨ᵣ (a' ⟶[V] b₁)) * (b₁ ⟶[V] b₂)
            ≤ (φ.obj (op a) ⇨ᵣ (a ⟶[V] b₁)) * (b₁ ⟶[V] b₂) :=
              mul_le_mul_left (iInf_le _ a) _
        _ ≤ φ.obj (op a) ⇨ᵣ (a ⟶[V] b₂) := by
            rw [Quantale.le_rightMulResiduation_iff]
            calc
              φ.obj (op a) * ((φ.obj (op a) ⇨ᵣ (a ⟶[V] b₁)) * (b₁ ⟶[V] b₂))
                  = (φ.obj (op a) * (φ.obj (op a) ⇨ᵣ (a ⟶[V] b₁))) * (b₁ ⟶[V] b₂) :=
                    (mul_assoc _ _ _).symm
              _ ≤ (a ⟶[V] b₁) * (b₁ ⟶[V] b₂) :=
                    mul_le_mul_left (mul_rightMulResiduation_le _ _) _
              _ ≤ (a ⟶[V] b₂) := eHom_mul_eHom_le V a b₁ b₂)
    fun φ₁ φ₂ ↦ by
      rw [downset_hom_eq_iInf, upset_hom_eq_iInf]
      refine le_iInf fun b ↦ ?_
      simp only [mkUpset_unop_obj]
      rw [Quantale.le_rightMulResiduation_iff]
      refine le_iInf fun a ↦ ?_
      rw [Quantale.le_rightMulResiduation_iff]
      calc
        φ₁.obj (op a) * ((⨅ a' : A, φ₂.obj (op a') ⇨ᵣ (a' ⟶[V] b)) *
            ⨅ a' : A, φ₁.obj (op a') ⇨ᵣ φ₂.obj (op a'))
            ≤ φ₁.obj (op a) * ((φ₂.obj (op a) ⇨ᵣ (a ⟶[V] b)) *
                (φ₁.obj (op a) ⇨ᵣ φ₂.obj (op a))) :=
              mul_le_mul_right (mul_le_mul' (iInf_le _ a) (iInf_le _ a)) _
        _ = (φ₂.obj (op a) ⇨ᵣ (a ⟶[V] b)) *
              (φ₁.obj (op a) * (φ₁.obj (op a) ⇨ᵣ φ₂.obj (op a))) := by ac_rfl
        _ ≤ (φ₂.obj (op a) ⇨ᵣ (a ⟶[V] b)) * φ₂.obj (op a) :=
              mul_le_mul_right (mul_rightMulResiduation_le _ _) _
        _ ≤ (a ⟶[V] b) := by rw [mul_comm]; exact mul_rightMulResiduation_le _ _

@[simp]
lemma isbellUpper_obj_unop_obj {A : Type u} [EnrichedCategory V A] (φ : Downset V A) (b : A) :
    ((isbellUpper V A).obj φ).unop.obj b = ⨅ a : A, φ.obj (op a) ⇨ᵣ (a ⟶[V] b) := by rfl

/-- Isbell lower-bounds functor `↓ : Upset V A → Downset V A`,
`(↓ψ)(a) = ⨅ b : A, ψ(b) ⇨ᵣ A(a, b)`. -/
noncomputable def isbellLower (A : Type u) [EnrichedCategory V A] :
    EnrichedFunctor V (Upset V A) (Downset V A) :=
  enrichedFunctorMk
    (fun ψ ↦ mkDownset V (fun a ↦ ⨅ b : A, ψ.unop.obj b ⇨ᵣ (a ⟶[V] b)) fun a₁ a₂ ↦ by
      refine le_iInf fun b ↦ ?_
      rw [Quantale.le_rightMulResiduation_iff]
      calc
        ψ.unop.obj b * ((a₁ ⟶[V] a₂) * ⨅ b' : A, ψ.unop.obj b' ⇨ᵣ (a₂ ⟶[V] b'))
            ≤ ψ.unop.obj b * ((a₁ ⟶[V] a₂) * (ψ.unop.obj b ⇨ᵣ (a₂ ⟶[V] b))) :=
              mul_le_mul_right (mul_le_mul_right (iInf_le _ b) _) _
        _ = (a₁ ⟶[V] a₂) * (ψ.unop.obj b * (ψ.unop.obj b ⇨ᵣ (a₂ ⟶[V] b))) := by ac_rfl
        _ ≤ (a₁ ⟶[V] a₂) * (a₂ ⟶[V] b) :=
              mul_le_mul_right (mul_rightMulResiduation_le _ _) _
        _ ≤ (a₁ ⟶[V] b) := eHom_mul_eHom_le V a₁ a₂ b)
    fun ψ₁ ψ₂ ↦ by
      rw [upset_hom_eq_iInf, downset_hom_eq_iInf]
      refine le_iInf fun a ↦ ?_
      simp only [mkDownset_obj]
      rw [Quantale.le_rightMulResiduation_iff]
      refine le_iInf fun b ↦ ?_
      rw [Quantale.le_rightMulResiduation_iff]
      calc
        ψ₂.unop.obj b * ((⨅ b' : A, ψ₁.unop.obj b' ⇨ᵣ (a ⟶[V] b')) *
            ⨅ b' : A, ψ₂.unop.obj b' ⇨ᵣ ψ₁.unop.obj b')
            ≤ ψ₂.unop.obj b * ((ψ₁.unop.obj b ⇨ᵣ (a ⟶[V] b)) *
                (ψ₂.unop.obj b ⇨ᵣ ψ₁.unop.obj b)) :=
              mul_le_mul_right (mul_le_mul' (iInf_le _ b) (iInf_le _ b)) _
        _ = (ψ₁.unop.obj b ⇨ᵣ (a ⟶[V] b)) *
              (ψ₂.unop.obj b * (ψ₂.unop.obj b ⇨ᵣ ψ₁.unop.obj b)) := by ac_rfl
        _ ≤ (ψ₁.unop.obj b ⇨ᵣ (a ⟶[V] b)) * ψ₁.unop.obj b :=
              mul_le_mul_right (mul_rightMulResiduation_le _ _) _
        _ ≤ (a ⟶[V] b) := by rw [mul_comm]; exact mul_rightMulResiduation_le _ _

@[simp]
lemma isbellLower_obj_obj {A : Type u} [EnrichedCategory V A] (ψ : Upset V A) (a : Aᵒᵖ) :
    ((isbellLower V A).obj ψ).obj a = ⨅ b : A, ψ.unop.obj b ⇨ᵣ (a.unop ⟶[V] b) := by rfl

/-- The **Isbell adjunction** `↑ ⊣ ↓` between `Downset V A` and `Upset V A`. -/
theorem isbellAdjunction (A : Type u) [EnrichedCategory V A] :
    IsEnrichedAdjunction (isbellUpper V A) (isbellLower V A) := by
  intro φ ψ
  rw [upset_hom_eq_iInf, downset_hom_eq_iInf]
  calc
    (⨅ b : A, ψ.unop.obj b ⇨ᵣ ((isbellUpper V A).obj φ).unop.obj b)
        = ⨅ b : A, ψ.unop.obj b ⇨ᵣ ⨅ a : A, φ.obj (op a) ⇨ᵣ (a ⟶[V] b) := by
          simp_rw [isbellUpper_obj_unop_obj]
    _ = ⨅ b : A, ⨅ a : A, ψ.unop.obj b ⇨ᵣ (φ.obj (op a) ⇨ᵣ (a ⟶[V] b)) := by
        simp_rw [rightMulResiduation_iInf]
    _ = ⨅ a : A, ⨅ b : A, φ.obj (op a) ⇨ᵣ (ψ.unop.obj b ⇨ᵣ (a ⟶[V] b)) := by
        rw [iInf_comm]
        refine iInf_congr fun a ↦ iInf_congr fun b ↦ ?_
        rw [Quantale.rightMulResiduation_rightMulResiduation,
          Quantale.rightMulResiduation_rightMulResiduation, mul_comm (φ.obj (op a)) _]
    _ = ⨅ a : A, φ.obj (op a) ⇨ᵣ ((isbellLower V A).obj ψ).obj (op a) := by
        simp_rw [← rightMulResiduation_iInf, isbellLower_obj_obj]

/-- Isbell compatibility with Yoneda: `↑(y_A a) = y'_A a`. -/
@[simp]
theorem isbellUpper_yonedaV (A : Type u) [EnrichedCategory V A] (a : A) :
    (isbellUpper V A).obj ((yonedaV V A).obj a) = (coYonedaV V A).obj a := by
  refine unop_injective (enrichedFunctor_ext_obj fun b ↦ ?_)
  simp only [isbellUpper_obj_unop_obj, yonedaV_obj_obj, coYonedaV_obj_unop_obj]
  apply le_antisymm
  · calc
      (⨅ x : A, (x ⟶[V] a) ⇨ᵣ (x ⟶[V] b)) ≤ (a ⟶[V] a) ⇨ᵣ (a ⟶[V] b) := iInf_le _ a
      _ ≤ 1 ⇨ᵣ (a ⟶[V] b) := rightMulResiduation_mono_left (one_le_eHom_self V a) _
      _ = (a ⟶[V] b) := Quantale.one_rightMulResiduation _
  · refine le_iInf fun x ↦ ?_
    rw [Quantale.le_rightMulResiduation_iff]
    exact eHom_mul_eHom_le V x a b

/-- Functorial Isbell compatibility with Yoneda: `y_A ≫ ↑ = y'_A`. -/
theorem isbellUpper_comp_yonedaV (A : Type u) [EnrichedCategory V A] :
    (yonedaV V A).comp V (isbellUpper V A) = coYonedaV V A :=
  enrichedFunctor_ext_obj fun a ↦ isbellUpper_yonedaV V A a

/-- Isbell compatibility with contravariant Yoneda: `↓(y'_A a) = y_A a`. -/
@[simp]
theorem isbellLower_coYonedaV (A : Type u) [EnrichedCategory V A] (a : A) :
    (isbellLower V A).obj ((coYonedaV V A).obj a) = (yonedaV V A).obj a := by
  refine enrichedFunctor_ext_obj fun b ↦ ?_
  simp only [isbellLower_obj_obj, coYonedaV_obj_unop_obj, yonedaV_obj_obj]
  apply le_antisymm
  · calc
      (⨅ x : A, (a ⟶[V] x) ⇨ᵣ (b.unop ⟶[V] x)) ≤ (a ⟶[V] a) ⇨ᵣ (b.unop ⟶[V] a) := iInf_le _ a
      _ ≤ 1 ⇨ᵣ (b.unop ⟶[V] a) := rightMulResiduation_mono_left (one_le_eHom_self V a) _
      _ = (b.unop ⟶[V] a) := Quantale.one_rightMulResiduation _
  · refine le_iInf fun x ↦ ?_
    rw [Quantale.le_rightMulResiduation_iff, mul_comm]
    exact eHom_mul_eHom_le V b.unop a x

/-- Functorial Isbell compatibility with contravariant Yoneda: `y'_A ≫ ↓ = y_A`. -/
theorem isbellLower_comp_coYonedaV (A : Type u) [EnrichedCategory V A] :
    (coYonedaV V A).comp V (isbellLower V A) = yonedaV V A :=
  enrichedFunctor_ext_obj fun a ↦ isbellLower_coYonedaV V A a

end UpsetsAndIsbell

end CategoryTheory.QuantaleEnriched
