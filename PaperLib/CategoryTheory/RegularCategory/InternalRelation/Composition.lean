module

public import PaperLib.CategoryTheory.RegularCategory.InternalRelation.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-!
# Relational Composition, Freyd's Modular Laws, and Regular Functor Transport

This module develops the composition calculus of internal binary relations in regular categories,
following Carboni, Kelly, and Pedicchio:
1. Permanence properties of regular epimorphisms (equivalence with strong epimorphisms, closure
   under composition and binary products, right-cancellation, and common refinement of finite
   families) together with generalized-element characterizations of regular image subobjects
   `Limits.imageSubobject` and direct-image functors `Subobject.«exists»`.
2. Relational composition `relComp R S : Subobject (X ⨯ Z)` of internal binary relations
   `R : Subobject (X ⨯ Y)` and `S : Subobject (Y ⨯ Z)`, the Carboni--Kelly--Pedicchio
   generalized-element formula, monotonicity, associativity, identity and opposite-involution laws,
   relational characterizations of transitivity and equivalence-relation permutability, bundled
   permuting composites `EqRel.ofRelCompComm`, and product projection kernel-pair composites.
3. Freyd's modular laws `relComp R S ⊓ T ≤ relComp (R ⊓ relComp T (opRel S)) S` and
   `T ⊓ relComp R S ≤ relComp R (relComp (opRel R) T ⊓ S)`.
4. Pointwise regularity of functor categories `D ⥤ C`, functorial transport `Functor.mapRel` and
   `EqRel.map` of internal relations along finite-limit-preserving and regular functors, and order
   reflection along jointly conservative families of finite-limit-preserving functors.

## Main declarations
- `CategoryTheory.Regular.isRegularEpi_comp`, `CategoryTheory.Regular.isRegularEpi_of_comp`,
  `CategoryTheory.Regular.isRegularEpi_prod_map`,
  `CategoryTheory.Regular.exists_common_regularEpi_fin`,
  `CategoryTheory.Regular.imageSubobject_factors_iff`,
  `CategoryTheory.Regular.exists_factors_iff`: permanence of regular epimorphisms and
  generalized-element characterizations of regular images.
- `CategoryTheory.relComp`, `CategoryTheory.relates_relComp_iff`, `CategoryTheory.relComp_assoc`,
  `CategoryTheory.diagRel_relComp`, `CategoryTheory.relComp_diagRel`,
  `CategoryTheory.opRel_relComp`, `CategoryTheory.isTransRel_iff_relComp_le`,
  `CategoryTheory.isEquivRel_relComp_iff_comm`, `CategoryTheory.EqRel.ofRelCompComm`,
  `CategoryTheory.kerPairRel_relComp_of_isLimit_binaryFan`: internal relation composition calculus.
- `CategoryTheory.relComp_inf_le`, `CategoryTheory.inf_relComp_le`: Freyd's modular laws.
- `CategoryTheory.NatTrans.isRegularEpi_iff_app`,
  `CategoryTheory.InternalRelation.instRegularFunctor`, `CategoryTheory.Functor.mapRel`,
  `CategoryTheory.EqRel.map`, `CategoryTheory.Functor.mapRel_relComp`,
  `CategoryTheory.Functor.rel_le_of_forall_mapRel_le`: functor category regularity, regular functor
  transport of relations, and jointly conservative order reflection.

## References

* Michael Hoefnagel, Diana Rodelo, *Categorical aspects of congruence distributivity*,
  arXiv:2401.05325 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CategoryTheory
universe w v₂ u₂ v₁ u₁ v u

private lemma subobject_mk_factors_iff_exists {C : Type u} [Category.{v} C] {M X W : C}
    (m : M ⟶ X) [Mono m] (g : W ⟶ X) :
    (Subobject.mk m).Factors g ↔ ∃ u : W ⟶ M, u ≫ m = g := Iff.rfl

section RegularEpimorphismsAndImages
variable {C : Type u} [Category.{v} C] [Regular C]

namespace Regular

/-- In a regular category, a morphism is a regular epimorphism if and only if it is a strong
epimorphism. -/
theorem isRegularEpi_iff_strongEpi {X Y : C} (f : X ⟶ Y) : IsRegularEpi f ↔ StrongEpi f :=
  ⟨fun _ ↦ by have := IsRegularEpi.getStruct f; infer_instance,
    fun _ ↦ isRegularEpi_of_strongEpi f⟩

/-- In a regular category, the composition `f ≫ g` of two regular epimorphisms is a regular
epimorphism. -/
lemma isRegularEpi_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsRegularEpi f] [IsRegularEpi g] :
    IsRegularEpi (f ≫ g) := by
  have := IsRegularEpi.getStruct f; have := IsRegularEpi.getStruct g
  exact isRegularEpi_of_strongEpi (f ≫ g)

/-- Right-cancellation of regular epimorphisms in a regular category: if `f ≫ g` is a regular
epimorphism, then `g` is a regular epimorphism. -/
lemma isRegularEpi_of_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsRegularEpi (f ≫ g)] :
    IsRegularEpi g := by
  have := IsRegularEpi.getStruct (f ≫ g); have := strongEpi_of_strongEpi f g
  exact isRegularEpi_of_strongEpi g

private lemma isRegularEpi_prod_map_id_right {X₁ Y₁ : C} (f : X₁ ⟶ Y₁) (X₂ : C)
    [IsRegularEpi f] : IsRegularEpi (Limits.prod.map f (𝟙 X₂)) :=
  Regular.regularEpiIsStableUnderBaseChange.of_isPullback
    (IsPullback.of_prod_fst_with_id f X₂) (by dsimp [MorphismProperty.regularEpi]; infer_instance)

private lemma isRegularEpi_prod_map_id_left (Y₁ : C) {X₂ Y₂ : C} (g : X₂ ⟶ Y₂)
    [IsRegularEpi g] : IsRegularEpi (Limits.prod.map (𝟙 Y₁) g) := by
  have : IsRegularEpi (Limits.prod.map g (𝟙 Y₁)) := isRegularEpi_prod_map_id_right g Y₁
  have : IsRegularEpi ((Limits.prod.braiding Y₁ X₂).hom ≫ Limits.prod.map g (𝟙 Y₁)) :=
    isRegularEpi_comp (Limits.prod.braiding Y₁ X₂).hom (Limits.prod.map g (𝟙 Y₁))
  have h3 := isRegularEpi_comp ((Limits.prod.braiding Y₁ X₂).hom ≫ Limits.prod.map g (𝟙 Y₁))
    (Limits.prod.braiding Y₂ Y₁).hom
  have heq : ((Limits.prod.braiding Y₁ X₂).hom ≫ Limits.prod.map g (𝟙 Y₁)) ≫
      (Limits.prod.braiding Y₂ Y₁).hom = Limits.prod.map (𝟙 Y₁) g := by ext <;> simp
  rwa [heq] at h3

/-- In a regular category, the binary product `prod.map f g` of two regular epimorphisms is a
regular epimorphism. -/
theorem isRegularEpi_prod_map {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    [IsRegularEpi f] [IsRegularEpi g] : IsRegularEpi (Limits.prod.map f g) := by
  have := isRegularEpi_prod_map_id_right f X₂
  have := isRegularEpi_prod_map_id_left Y₁ g
  have hcomp := isRegularEpi_comp (Limits.prod.map f (𝟙 X₂)) (Limits.prod.map (𝟙 Y₁) g)
  rwa [Limits.prod.map_map, comp_id, id_comp] at hcomp

/-- Common refinement of any finite family of regular epimorphisms `u i : X i ⟶ B` in a regular
category: there exist an object `E`, a regular epimorphism `e : E ⟶ B`, and morphisms
`q i : E ⟶ X i` satisfying `q i ≫ u i = e` for all `i : Fin n`. -/
theorem exists_common_regularEpi_fin {B : C} :
    ∀ (n : ℕ) (X : Fin n → C) (u : ∀ i : Fin n, X i ⟶ B),
      (∀ i : Fin n, IsRegularEpi (u i)) →
        ∃ (E : C) (e : E ⟶ B) (_ : IsRegularEpi e) (q : ∀ i : Fin n, E ⟶ X i),
          ∀ i : Fin n, q i ≫ u i = e
  | 0, _, _, _ => ⟨B, 𝟙 B, inferInstance, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1, X, u, hu => by
      obtain ⟨E', e', he', q', hq'⟩ :=
        exists_common_regularEpi_fin n (fun i ↦ X i.succ) (fun i ↦ u i.succ) (fun i ↦ hu i.succ)
      have : IsRegularEpi (u 0) := hu 0
      have : IsRegularEpi e' := he'
      let p₀ : pullback (u 0) e' ⟶ X 0 := pullback.fst (u 0) e'
      let p' : pullback (u 0) e' ⟶ E' := pullback.snd (u 0) e'
      refine ⟨pullback (u 0) e', p' ≫ e', isRegularEpi_comp p' e',
        Fin.cases p₀ (fun i ↦ p' ≫ q' i), Fin.cases pullback.condition fun j ↦ ?_⟩
      dsimp; rw [assoc, hq' j]

/-- Generalized-element characterization of regular images: in a regular category, `h : W ⟶ Y`
factors through `Limits.imageSubobject f` if and only if after pulling back along some regular
epimorphism `e : E ⟶ W`, `e ≫ h` lifts to `u : E ⟶ X` with `u ≫ f = e ≫ h`. -/
theorem imageSubobject_factors_iff {X Y W : C} (f : X ⟶ Y) (h : W ⟶ Y) :
    (Limits.imageSubobject f).Factors h ↔
      ∃ (E : C) (e : E ⟶ W) (_ : IsRegularEpi e) (u : E ⟶ X), u ≫ f = e ≫ h := by
  refine ⟨fun hf ↦ ?_, fun ⟨E, e, he, u, hu⟩ ↦ ?_⟩
  · let F := Regular.strongEpiMonoFactorisation f
    rw [← Subobject.mk_eq_imageSubobject_of_mono F.e F.m F.fac, subobject_mk_factors_iff_exists]
      at hf
    obtain ⟨v, hv⟩ := hf
    refine ⟨pullback F.e v, pullback.snd F.e v, inferInstance, pullback.fst F.e v, ?_⟩
    calc pullback.fst F.e v ≫ f
      _ = (pullback.fst F.e v ≫ F.e) ≫ F.m := by rw [assoc, F.fac]
      _ = (pullback.snd F.e v ≫ v) ≫ F.m := by rw [pullback.condition]
      _ = pullback.snd F.e v ≫ h := by rw [assoc, hv]
  · have : IsRegularEpi e := he
    exact (Limits.imageSubobject f).factors_of_comp_isRegularEpi e
      (hu ▸ Limits.imageSubobject_factors_comp_self f u)

/-- Generalized-element characterization of the direct-image functor `Subobject.«exists» f` in a
regular category: `h : W ⟶ Y` factors through `(Subobject.«exists» f).obj S` if and only if there
exist a regular epimorphism `e : E ⟶ W` and a morphism `u : E ⟶ X` factoring through `S` with
`u ≫ f = e ≫ h`. -/
theorem exists_factors_iff {X Y W : C} (f : X ⟶ Y) (S : Subobject X) (h : W ⟶ Y) :
    ((Subobject.«exists» f).obj S).Factors h ↔
      ∃ (E : C) (e : E ⟶ W) (_ : IsRegularEpi e) (u : E ⟶ X),
        S.Factors u ∧ u ≫ f = e ≫ h := by
  rw [Subobject.exists_eq_imageSubobject f S, imageSubobject_factors_iff]
  exact ⟨fun ⟨E, e, he, v, hv⟩ ↦
      ⟨E, e, he, v ≫ S.arrow, Subobject.factors_comp_arrow v, by rwa [assoc]⟩,
    fun ⟨E, e, he, u, huS, huf⟩ ↦
      ⟨E, e, he, S.factorThru u huS, by rw [← assoc, S.factorThru_arrow, huf]⟩⟩

end Regular
end RegularEpimorphismsAndImages

section RelationComposition
variable {C : Type u} [Category.{v} C] [Regular C]

/-- Relational composite `relComp R S : Subobject (X ⨯ Z)` of internal binary relations
`R : Subobject (X ⨯ Y)` and `S : Subobject (Y ⨯ Z)` in a regular category `C`, defined in
diagrammatic order as the regular image subobject of the span-composite morphism from the pullback
of `R.arrow ≫ prod.snd` and `S.arrow ≫ prod.fst` to `X ⨯ Z`. -/
noncomputable def relComp {X Y Z : C} (R : Subobject (X ⨯ Y)) (S : Subobject (Y ⨯ Z)) :
    Subobject (X ⨯ Z) :=
  Limits.imageSubobject
    (Limits.prod.lift
      (pullback.fst (R.arrow ≫ Limits.prod.snd) (S.arrow ≫ Limits.prod.fst) ≫
        R.arrow ≫ Limits.prod.fst)
      (pullback.snd (R.arrow ≫ Limits.prod.snd) (S.arrow ≫ Limits.prod.fst) ≫
        S.arrow ≫ Limits.prod.snd))

/-- Definitional unfolding of `CategoryTheory.relComp`. -/
lemma relComp_def {X Y Z : C} (R : Subobject (X ⨯ Y)) (S : Subobject (Y ⨯ Z)) :
    relComp R S =
      Limits.imageSubobject
        (Limits.prod.lift
          (pullback.fst (R.arrow ≫ Limits.prod.snd) (S.arrow ≫ Limits.prod.fst) ≫
            R.arrow ≫ Limits.prod.fst)
          (pullback.snd (R.arrow ≫ Limits.prod.snd) (S.arrow ≫ Limits.prod.fst) ≫
            S.arrow ≫ Limits.prod.snd)) := rfl

/-- Carboni--Kelly--Pedicchio generalized-element characterization of relational composition:
`Relates (relComp R S) x z` holds at stage `W` if and only if there exist a regular epimorphism
`e : E ⟶ W` and an intermediate generalized element `y : E ⟶ Y` such that `Relates R (e ≫ x) y`
and `Relates S y (e ≫ z)`. -/
theorem relates_relComp_iff {X Y Z W : C} (R : Subobject (X ⨯ Y)) (S : Subobject (Y ⨯ Z))
    (x : W ⟶ X) (z : W ⟶ Z) :
    Relates (relComp R S) x z ↔
      ∃ (E : C) (e : E ⟶ W) (_ : IsRegularEpi e) (y : E ⟶ Y),
        Relates R (e ≫ x) y ∧ Relates S y (e ≫ z) := by
  rw [relates_iff, relComp_def, Regular.imageSubobject_factors_iff]
  let r₁ := R.arrow ≫ Limits.prod.fst; let r₂ := R.arrow ≫ Limits.prod.snd
  let s₁ := S.arrow ≫ Limits.prod.fst; let s₂ := S.arrow ≫ Limits.prod.snd
  let q₁ := pullback.fst r₂ s₁; let q₂ := pullback.snd r₂ s₁
  refine ⟨fun ⟨E, e, he, w, hw⟩ ↦ ?_, fun ⟨E, e, he, y, hR, hS⟩ ↦ ?_⟩
  · have hx : (w ≫ q₁) ≫ r₁ = e ≫ x := by
      simpa only [assoc, Limits.prod.lift_fst] using hw =≫ Limits.prod.fst
    have hz : (w ≫ q₂) ≫ s₂ = e ≫ z := by
      simpa only [assoc, Limits.prod.lift_snd] using hw =≫ Limits.prod.snd
    have hy : (w ≫ q₁) ≫ r₂ = (w ≫ q₂) ≫ s₁ := by rw [assoc, assoc, pullback.condition]
    exact ⟨E, e, he, (w ≫ q₁) ≫ r₂,
      (relates_iff_exists R (e ≫ x) _).mpr ⟨w ≫ q₁, hx, rfl⟩,
      (relates_iff_exists S _ (e ≫ z)).mpr ⟨w ≫ q₂, hy.symm, hz⟩⟩
  · obtain ⟨a, ha₁, ha₂⟩ := (relates_iff_exists R (e ≫ x) y).mp hR
    obtain ⟨b, hb₁, hb₂⟩ := (relates_iff_exists S y (e ≫ z)).mp hS
    refine ⟨E, e, he, pullback.lift a b (ha₂.trans hb₁.symm), Limits.prod.hom_ext
      (by simp only [assoc, Limits.prod.lift_fst, pullback.lift_fst_assoc, ha₁])
      (by simp only [assoc, Limits.prod.lift_snd, pullback.lift_snd_assoc, hb₂])⟩

/-- If `Relates R x y` and `Relates S y z` at the same stage `W`, then `Relates (relComp R S) x z`
holds (witnessed along `𝟙 W`). -/
lemma Relates.relComp {X Y Z W : C} {R : Subobject (X ⨯ Y)} {S : Subobject (Y ⨯ Z)}
    {x : W ⟶ X} {y : W ⟶ Y} {z : W ⟶ Z} (hR : Relates R x y) (hS : Relates S y z) :
    Relates (CategoryTheory.relComp R S) x z :=
  (relates_relComp_iff R S x z).mpr
    ⟨W, 𝟙 W, inferInstance, y, by simpa only [id_comp] using hR,
      by simpa only [id_comp] using hS⟩

/-- Monotonicity of `relComp` in both relation arguments. -/
lemma relComp_mono {X Y Z : C} {R R' : Subobject (X ⨯ Y)} {S S' : Subobject (Y ⨯ Z)}
    (hR : R ≤ R') (hS : S ≤ S') : relComp R S ≤ relComp R' S' := by
  rw [rel_le_iff_relates]; intro W x z h
  obtain ⟨E, e, he, y, hr, hs⟩ := (relates_relComp_iff R S x z).mp h
  exact (relates_relComp_iff R' S' x z).mpr ⟨E, e, he, y, hr.of_le hR, hs.of_le hS⟩

/-- Monotonicity of `relComp` in the left relation argument. -/
lemma relComp_mono_left {X Y Z : C} {R R' : Subobject (X ⨯ Y)}
    (hR : R ≤ R') (S : Subobject (Y ⨯ Z)) : relComp R S ≤ relComp R' S :=
  relComp_mono hR le_rfl

/-- Monotonicity of `relComp` in the right relation argument. -/
lemma relComp_mono_right {X Y Z : C} (R : Subobject (X ⨯ Y)) {S S' : Subobject (Y ⨯ Z)}
    (hS : S ≤ S') : relComp R S ≤ relComp R S' :=
  relComp_mono le_rfl hS

/-- Opposite involution reverses the order of relational composition:
`opRel (relComp R S) = relComp (opRel S) (opRel R)`. -/
@[simp, grind =]
theorem opRel_relComp {X Y Z : C} (R : Subobject (X ⨯ Y)) (S : Subobject (Y ⨯ Z)) :
    opRel (relComp R S) = relComp (opRel S) (opRel R) := by
  rw [rel_eq_iff_relates]; intro W z x
  rw [relates_opRel_iff, relates_relComp_iff, relates_relComp_iff]
  exact ⟨fun ⟨E, e, he, y, hR, hS⟩ ↦ ⟨E, e, he, y,
      (relates_opRel_iff S (e ≫ z) y).mpr hS, (relates_opRel_iff R y (e ≫ x)).mpr hR⟩,
    fun ⟨E, e, he, y, hS, hR⟩ ↦ ⟨E, e, he, y,
      (relates_opRel_iff R y (e ≫ x)).mp hR, (relates_opRel_iff S (e ≫ z) y).mp hS⟩⟩

private lemma relComp_assoc_le {W X Y Z : C} (R : Subobject (W ⨯ X)) (S : Subobject (X ⨯ Y))
    (T : Subobject (Y ⨯ Z)) : relComp (relComp R S) T ≤ relComp R (relComp S T) := by
  rw [rel_le_iff_relates]; intro V w z h
  obtain ⟨E₁, e₁, he₁, y, hRS, hT⟩ := (relates_relComp_iff (relComp R S) T w z).mp h
  obtain ⟨E₂, e₂, he₂, x, hR, hS⟩ := (relates_relComp_iff R S (e₁ ≫ w) y).mp hRS
  have : IsRegularEpi e₁ := he₁; have : IsRegularEpi e₂ := he₂
  have hST : Relates (relComp S T) x ((e₂ ≫ e₁) ≫ z) := by
    rw [assoc]; exact hS.relComp (hT.precomp e₂)
  exact (relates_relComp_iff R (relComp S T) w z).mpr
    ⟨E₂, e₂ ≫ e₁, Regular.isRegularEpi_comp e₂ e₁, x, by simpa only [assoc] using hR, hST⟩

/-- Associativity of internal binary relation composition in a regular category:
`relComp (relComp R S) T = relComp R (relComp S T)`. -/
theorem relComp_assoc {W X Y Z : C} (R : Subobject (W ⨯ X)) (S : Subobject (X ⨯ Y))
    (T : Subobject (Y ⨯ Z)) : relComp (relComp R S) T = relComp R (relComp S T) :=
  le_antisymm (relComp_assoc_le R S T) <| opRel_le_iff.mp <| by
    simpa only [opRel_relComp] using relComp_assoc_le (opRel T) (opRel S) (opRel R)

/-- Left identity law for relational composition: `relComp (diagRel X) R = R`. -/
@[simp, grind =]
theorem diagRel_relComp {X Y : C} (R : Subobject (X ⨯ Y)) : relComp (diagRel X) R = R := by
  rw [rel_eq_iff_relates]; intro W x y
  refine ⟨fun h ↦ ?_, fun h ↦ Relates.relComp (by simp : Relates (diagRel X) x x) h⟩
  obtain ⟨E, e, he, x', hx, hR⟩ := (relates_relComp_iff (diagRel X) R x y).mp h
  have : IsRegularEpi e := he
  rw [relates_diagRel_iff] at hx; rw [← hx] at hR
  exact (relates_comp_iff_of_isRegularEpi R e x y).mp hR

/-- Right identity law for relational composition: `relComp R (diagRel Y) = R`. -/
@[simp, grind =]
theorem relComp_diagRel {X Y : C} (R : Subobject (X ⨯ Y)) : relComp R (diagRel Y) = R := by
  calc relComp R (diagRel Y)
    _ = opRel (opRel (relComp R (diagRel Y))) := (opRel_opRel _).symm
    _ = R := by simp

/-- If `R : Subobject (X ⨯ X)` is reflexive, then `S ≤ relComp R S` for every
`S : Subobject (X ⨯ Y)`. -/
lemma le_relComp_of_isReflRel_left {X Y : C} {R : Subobject (X ⨯ X)} (hR : IsReflRel R)
    (S : Subobject (X ⨯ Y)) : S ≤ relComp R S :=
  (diagRel_relComp S).symm.trans_le (relComp_mono_left ((isReflRel_iff_diagRel_le R).mp hR) S)

/-- If `S : Subobject (Y ⨯ Y)` is reflexive, then `R ≤ relComp R S` for every
`R : Subobject (X ⨯ Y)`. -/
lemma le_relComp_of_isReflRel_right {X Y : C} (R : Subobject (X ⨯ Y)) {S : Subobject (Y ⨯ Y)}
    (hS : IsReflRel S) : R ≤ relComp R S :=
  (relComp_diagRel R).symm.trans_le (relComp_mono_right R ((isReflRel_iff_diagRel_le S).mp hS))

/-- The relational composite `relComp R S` of two reflexive relations on `A` is reflexive. -/
lemma IsReflRel.relComp {A : C} {R S : Subobject (A ⨯ A)} (hR : IsReflRel R) (hS : IsReflRel S) :
    IsReflRel (CategoryTheory.relComp R S) :=
  (isReflRel_iff_diagRel_le _).mpr <|
    ((isReflRel_iff_diagRel_le R).mp hR).trans (le_relComp_of_isReflRel_right R hS)

/-- In a regular category, a binary relation `R : Subobject (A ⨯ A)` is transitive if and only if
`relComp R R ≤ R`. -/
theorem isTransRel_iff_relComp_le {A : C} (R : Subobject (A ⨯ A)) :
    IsTransRel R ↔ relComp R R ≤ R := by
  rw [isTransRel_iff, rel_le_iff_relates]
  refine ⟨fun htrans W x z hxz ↦ ?_, fun hle W x y z hxy hyz ↦ hle x z (hxy.relComp hyz)⟩
  obtain ⟨E, e, he, y, hxy, hyz⟩ := (relates_relComp_iff R R x z).mp hxz
  have : IsRegularEpi e := he
  exact (relates_comp_iff_of_isRegularEpi R e x z).mp (htrans hxy hyz)

/-- For a reflexive binary relation `R : Subobject (A ⨯ A)` in a regular category, `R` is
transitive if and only if `relComp R R = R`. -/
lemma IsReflRel.isTransRel_iff_relComp_eq {A : C} {R : Subobject (A ⨯ A)} (hR : IsReflRel R) :
    IsTransRel R ↔ CategoryTheory.relComp R R = R := by
  rw [isTransRel_iff_relComp_le]
  exact ⟨fun h ↦ le_antisymm h (le_relComp_of_isReflRel_right R hR), le_of_eq⟩

/-- Every internal equivalence relation `R` in a regular category is idempotent under relational
composition: `relComp R R = R`. -/
lemma IsEquivRel.relComp_self {A : C} {R : Subobject (A ⨯ A)} (h : IsEquivRel R) :
    relComp R R = R :=
  (h.isRefl.isTransRel_iff_relComp_eq).mp h.isTrans

/-- For any bundled internal equivalence relation `R : EqRel A` in a regular category,
`relComp R.rel R.rel = R.rel`. -/
@[simp, grind =]
lemma EqRel.relComp_self {A : C} (R : EqRel A) : relComp R.rel R.rel = R.rel :=
  R.isEquiv.relComp_self

/-- Permutability criterion for equivalence relations in a regular category: for `R, S : EqRel A`,
the composite `relComp R.rel S.rel` is an internal equivalence relation if and only if `R` and `S`
permute (`relComp R.rel S.rel = relComp S.rel R.rel`). -/
theorem isEquivRel_relComp_iff_comm {A : C} (R S : EqRel A) :
    IsEquivRel (relComp R.rel S.rel) ↔ relComp R.rel S.rel = relComp S.rel R.rel := by
  refine ⟨fun h ↦ h.opRel_eq.symm.trans (by rw [opRel_relComp, S.opRel_eq, R.opRel_eq]),
    fun hcomm ↦ ⟨R.isRefl.relComp S.isRefl,
      by rw [isSymmRel_iff, opRel_relComp, S.opRel_eq, R.opRel_eq, hcomm], ?_⟩⟩
  rw [isTransRel_iff_relComp_le]
  have hmid : relComp (relComp R.rel S.rel) (relComp R.rel S.rel) =
      relComp (relComp R.rel R.rel) (relComp S.rel S.rel) := by
    calc relComp (relComp R.rel S.rel) (relComp R.rel S.rel)
      _ = relComp R.rel (relComp (relComp S.rel R.rel) S.rel) := by
            rw [relComp_assoc, ← relComp_assoc S.rel]
      _ = relComp R.rel (relComp (relComp R.rel S.rel) S.rel) := by rw [← hcomm]
      _ = relComp (relComp R.rel R.rel) (relComp S.rel S.rel) := by
            rw [relComp_assoc R.rel S.rel S.rel, ← relComp_assoc R.rel R.rel]
  rw [hmid, R.relComp_self, S.relComp_self]

section PermutingEqRel
variable {A : C} (R S : EqRel A)

/-- Bundled internal equivalence relation constructed from two permuting equivalence relations
`R, S : EqRel A` satisfying `relComp R.rel S.rel = relComp S.rel R.rel`. -/
noncomputable def EqRel.ofRelCompComm (h : relComp R.rel S.rel = relComp S.rel R.rel) : EqRel A :=
  ⟨relComp R.rel S.rel, (isEquivRel_relComp_iff_comm R S).mpr h⟩

/-- Definitional unfolding of `CategoryTheory.EqRel.ofRelCompComm`. -/
lemma EqRel.ofRelCompComm_def (h : relComp R.rel S.rel = relComp S.rel R.rel) :
    EqRel.ofRelCompComm R S h =
      ⟨relComp R.rel S.rel, (isEquivRel_relComp_iff_comm R S).mpr h⟩ := rfl

/-- The underlying binary relation of `EqRel.ofRelCompComm R S h` is `relComp R.rel S.rel`. -/
@[simp, grind =] lemma EqRel.ofRelCompComm_rel (h : relComp R.rel S.rel = relComp S.rel R.rel) :
    (EqRel.ofRelCompComm R S h).rel = relComp R.rel S.rel := rfl

/-- `R` is bounded above by `EqRel.ofRelCompComm R S h`. -/
lemma EqRel.le_ofRelCompComm_left (h : relComp R.rel S.rel = relComp S.rel R.rel) :
    R ≤ EqRel.ofRelCompComm R S h :=
  EqRel.le_def.mpr (le_relComp_of_isReflRel_right R.rel S.isRefl)

/-- `S` is bounded above by `EqRel.ofRelCompComm R S h`. -/
lemma EqRel.le_ofRelCompComm_right (h : relComp R.rel S.rel = relComp S.rel R.rel) :
    S ≤ EqRel.ofRelCompComm R S h :=
  EqRel.le_def.mpr (le_relComp_of_isReflRel_left R.isRefl S.rel)

/-- `EqRel.ofRelCompComm R S h` is the least upper bound of `R` and `S` in `EqRel A`. -/
lemma EqRel.ofRelCompComm_le_iff (h : relComp R.rel S.rel = relComp S.rel R.rel) (T : EqRel A) :
    EqRel.ofRelCompComm R S h ≤ T ↔ R ≤ T ∧ S ≤ T :=
  ⟨fun hT ↦ ⟨(EqRel.le_ofRelCompComm_left R S h).trans hT,
      (EqRel.le_ofRelCompComm_right R S h).trans hT⟩,
    fun ⟨hR, hS⟩ ↦ EqRel.le_def.mpr <| (relComp_mono hR hS).trans_eq T.relComp_self⟩

end PermutingEqRel

/-- For any limit binary product cone `BinaryFan.mk p₁ p₂` with apex `A` in a regular category,
the relational composite of `kerPairRel p₁` and `kerPairRel p₂` is the top relation `⊤`. -/
theorem kerPairRel_relComp_of_isLimit_binaryFan {A X Y : C} {p₁ : A ⟶ X} {p₂ : A ⟶ Y}
    (hc : IsLimit (BinaryFan.mk p₁ p₂)) : relComp (kerPairRel p₁) (kerPairRel p₂) = ⊤ := by
  rw [eq_top_iff, rel_le_iff_relates]; intro W a b _
  let m : W ⟶ A := BinaryFan.IsLimit.lift hc (a ≫ p₁) (b ≫ p₂)
  exact Relates.relComp
    ((relates_kerPairRel_iff p₁ a m).mpr (BinaryFan.IsLimit.lift_fst hc (a ≫ p₁) (b ≫ p₂)).symm)
    ((relates_kerPairRel_iff p₂ m b).mpr (BinaryFan.IsLimit.lift_snd hc (a ≫ p₁) (b ≫ p₂)))

/-- For any binary product `X ⨯ Y` in a regular category,
`relComp (kerPairRel prod.fst) (kerPairRel prod.snd) = ⊤`. -/
@[simp]
lemma kerPairRel_fst_relComp_kerPairRel_snd (X Y : C) :
    relComp (kerPairRel (Limits.prod.fst : X ⨯ Y ⟶ X))
      (kerPairRel (Limits.prod.snd : X ⨯ Y ⟶ Y)) = ⊤ :=
  kerPairRel_relComp_of_isLimit_binaryFan (Limits.prodIsProd X Y)

end RelationComposition

section FreydModularLaw
variable {C : Type u} [Category.{v} C] [Regular C]

/-- Left Freyd modular law for internal binary relations in a regular category:
`relComp R S ⊓ T ≤ relComp (R ⊓ relComp T (opRel S)) S`. -/
theorem relComp_inf_le {X Y Z : C} (R : Subobject (X ⨯ Y)) (S : Subobject (Y ⨯ Z))
    (T : Subobject (X ⨯ Z)) :
    relComp R S ⊓ T ≤ relComp (R ⊓ relComp T (opRel S)) S := by
  rw [rel_le_iff_relates]; intro W x z h
  obtain ⟨hRS, hT⟩ := (inf_relates (relComp R S) T x z).mp h
  obtain ⟨E, e, he, y, hR, hS⟩ := (relates_relComp_iff R S x z).mp hRS
  have hTSop : Relates (relComp T (opRel S)) (e ≫ x) y :=
    (hT.precomp e).relComp ((relates_opRel_iff S (e ≫ z) y).mpr hS)
  exact (relates_relComp_iff _ S x z).mpr
    ⟨E, e, he, y, (inf_relates R _ (e ≫ x) y).mpr ⟨hR, hTSop⟩, hS⟩

/-- Right Freyd modular law for internal binary relations in a regular category:
`T ⊓ relComp R S ≤ relComp R (relComp (opRel R) T ⊓ S)`. -/
theorem inf_relComp_le {X Y Z : C} (R : Subobject (X ⨯ Y)) (S : Subobject (Y ⨯ Z))
    (T : Subobject (X ⨯ Z)) :
    T ⊓ relComp R S ≤ relComp R (relComp (opRel R) T ⊓ S) := by
  have hop := opRel_mono (relComp_inf_le (opRel S) (opRel R) (opRel T))
  simpa only [opRel_inf, opRel_relComp, opRel_opRel, inf_comm] using hop

end FreydModularLaw

section FunctorCategoryRegular
variable {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D]

private lemma exists_natTrans_regularEpi_mono_factorisation [Regular C] {F G : D ⥤ C}
    (α : F ⟶ G) :
    ∃ (I : D ⥤ C) (e : F ⟶ I) (m : I ⟶ G),
      (∀ d : D, IsRegularEpi (e.app d)) ∧ Mono m ∧ e ≫ m = α := by
  let fac : ∀ d : D, StrongEpiMonoFactorisation (α.app d) :=
    fun d ↦ Regular.strongEpiMonoFactorisation (α.app d)
  have sq : ∀ {d₁ d₂ : D} (u : d₁ ⟶ d₂),
      CommSq (F.map u ≫ (fac d₂).e) (fac d₁).e (fac d₂).m ((fac d₁).m ≫ G.map u) :=
    fun {d₁ d₂} u ↦ ⟨by
      calc (F.map u ≫ (fac d₂).e) ≫ (fac d₂).m
        _ = F.map u ≫ α.app d₂ := by rw [assoc, (fac d₂).fac]
        _ = α.app d₁ ≫ G.map u := α.naturality u
        _ = (fac d₁).e ≫ (fac d₁).m ≫ G.map u :=
              (congrArg (· ≫ G.map u) (fac d₁).fac.symm).trans (assoc _ _ _)⟩
  let I : D ⥤ C :=
    { obj := fun d ↦ (fac d).I
      map := fun u ↦ (sq u).lift
      map_id := fun d ↦ (cancel_mono (fac d).m).mp
        (by rw [(sq (𝟙 d)).fac_right, G.map_id, comp_id, id_comp])
      map_comp := fun u v ↦ (cancel_mono (fac _).m).mp <| by
        calc (sq (u ≫ v)).lift ≫ (fac _).m
          _ = (fac _).m ≫ G.map (u ≫ v) := (sq (u ≫ v)).fac_right
          _ = ((fac _).m ≫ G.map u) ≫ G.map v := by rw [G.map_comp, assoc]
          _ = ((sq u).lift ≫ (fac _).m) ≫ G.map v :=
                congrArg (· ≫ G.map v) ((sq u).fac_right).symm
          _ = (sq u).lift ≫ ((fac _).m ≫ G.map v) := assoc _ _ _
          _ = (sq u).lift ≫ ((sq v).lift ≫ (fac _).m) :=
                congrArg ((sq u).lift ≫ ·) ((sq v).fac_right).symm
          _ = ((sq u).lift ≫ (sq v).lift) ≫ (fac _).m := (assoc _ _ _).symm }
  let e : F ⟶ I := { app := fun d ↦ (fac d).e, naturality := fun _ _ u ↦ ((sq u).fac_left).symm }
  let m : I ⟶ G := { app := fun d ↦ (fac d).m, naturality := fun _ _ u ↦ (sq u).fac_right }
  exact ⟨I, e, m, fun d ↦ inferInstanceAs (IsRegularEpi (fac d).e),
    (NatTrans.mono_iff_mono_app m).mpr fun d ↦ (fac d).m_mono,
    NatTrans.ext (funext fun d ↦ (fac d).fac)⟩

/-- For any regular category `C` and any category `D`, a natural transformation `α : F ⟶ G` in
`D ⥤ C` is a regular epimorphism if and only if `α.app d` is a regular epimorphism in `C` for
every object `d : D`. -/
theorem NatTrans.isRegularEpi_iff_app [Regular C] {F G : D ⥤ C} (α : F ⟶ G) :
    IsRegularEpi α ↔ ∀ d : D, IsRegularEpi (α.app d) := by
  refine ⟨fun hα d ↦ ?_, fun hα ↦ ?_⟩
  · have : RegularEpi α := hα.getStruct
    have : StrongEpi α := inferInstance
    obtain ⟨I, e, m, he, hm, hfac⟩ := exists_natTrans_regularEpi_mono_factorisation α
    have : StrongEpi (e ≫ m) := by rwa [hfac]
    have : StrongEpi m := strongEpi_of_strongEpi e m
    have : IsIso m := isIso_of_mono_of_strongEpi m
    have : IsRegularEpi (e.app d) := he d
    have hcomp := Regular.isRegularEpi_comp (e.app d) (m.app d)
    rwa [← NatTrans.comp_app, hfac] at hcomp
  · let k₁ : pullback α α ⟶ F := pullback.fst α α
    let k₂ : pullback α α ⟶ F := pullback.snd α α
    have hcolim : IsColimit (Cofork.ofπ α (pullback.condition : k₁ ≫ α = k₂ ≫ α)) :=
      Limits.evaluationJointlyReflectsColimits _ fun d ↦ by
        have : IsRegularEpi (α.app d) := hα d
        have hkp : IsKernelPair (α.app d) (k₁.app d) (k₂.app d) :=
          (IsKernelPair.of_hasPullback α).map ((evaluation D C).obj d)
        exact (isColimitMapCoconeCoforkEquiv ((evaluation D C).obj d) pullback.condition).symm
          hkp.toCoequalizer'
    exact ⟨⟨{ W := pullback α α, left := k₁, right := k₂,
              w := pullback.condition, isColimit := hcolim }⟩⟩

end FunctorCategoryRegular

namespace InternalRelation

/-- For any regular category `C` and any category `D`, the functor category `D ⥤ C` is regular. -/
scoped instance instRegularFunctor {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D]
    [Regular C] : Regular (D ⥤ C) where
  hasCoequalizer_of_isKernelPair {_ _ _ _ g₁ g₂} hkp := by
    have : ∀ d : D, HasCoequalizer (g₁.app d) (g₂.app d) := fun d ↦
      Regular.hasCoequalizer_of_isKernelPair (hkp.map ((evaluation D C).obj d))
    have : ∀ d : D, HasColimit ((parallelPair g₁ g₂).flip.obj d) := fun d ↦
      hasColimit_of_iso (F := parallelPair (g₁.app d) (g₂.app d))
        (parallelPair.ext (Iso.refl _) (Iso.refl _))
    exact functorCategoryHasColimit (parallelPair g₁ g₂)
  regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _ _ _ _ _} hpb hreg ↦ by
    rw [MorphismProperty.regularEpi_iff, NatTrans.isRegularEpi_iff_app] at hreg ⊢
    exact fun d ↦ Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (hpb.map ((evaluation D C).obj d)) (hreg d)⟩

end InternalRelation

/-- Evaluation at `d : D` preserves regular epimorphisms on `D ⥤ C` when `C` is regular. -/
lemma evaluation_obj_map_isRegularEpi {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D]
    [Regular C] (d : D) {F G : D ⥤ C} (α : F ⟶ G)
    [IsRegularEpi α] : IsRegularEpi (((evaluation D C).obj d).map α) :=
  (NatTrans.isRegularEpi_iff_app α).mp inferInstance d

section FunctorTransport
variable {C : Type u} [Category.{v} C] {E : Type u₁} [Category.{v₁} E]

section MapRelBasic
variable {X Y : C} [HasBinaryProduct X Y] (F : C ⥤ E)
  [PreservesLimit (pair X Y) F] [F.PreservesMonomorphisms]

/-- Transport an internal binary relation `R : Subobject (X ⨯ Y)` along a functor `F : C ⥤ E`
that preserves monomorphisms and the binary product `X ⨯ Y`, via the canonical isomorphism
`prodComparison F X Y : F.obj (X ⨯ Y) ⟶ F.obj X ⨯ F.obj Y`. -/
noncomputable def Functor.mapRel (R : Subobject (X ⨯ Y)) : Subobject (F.obj X ⨯ F.obj Y) :=
  Subobject.mk (F.map R.arrow ≫ Limits.prodComparison F X Y)

/-- Definitional unfolding of `CategoryTheory.Functor.mapRel`. -/
lemma Functor.mapRel_def (R : Subobject (X ⨯ Y)) :
    F.mapRel R = Subobject.mk (F.map R.arrow ≫ Limits.prodComparison F X Y) := rfl

/-- Generalized-element characterization of `F.mapRel R`: morphisms `x : W ⟶ F.obj X` and
`y : W ⟶ F.obj Y` satisfy `Relates (F.mapRel R) x y` if and only if there exists
`u : W ⟶ F.obj (R : C)` commuting with the mapped projections of `R.arrow`. -/
lemma Functor.relates_mapRel_iff {W : E} (R : Subobject (X ⨯ Y))
    (x : W ⟶ F.obj X) (y : W ⟶ F.obj Y) :
    Relates (F.mapRel R) x y ↔
      ∃ u : W ⟶ F.obj (R : C),
        u ≫ F.map (R.arrow ≫ Limits.prod.fst) = x ∧
          u ≫ F.map (R.arrow ≫ Limits.prod.snd) = y := by
  rw [relates_iff, Functor.mapRel_def, subobject_mk_factors_iff_exists]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u,
      by simpa only [assoc, prodComparison_fst, F.map_comp, Limits.prod.lift_fst] using
        hu =≫ Limits.prod.fst,
      by simpa only [assoc, prodComparison_snd, F.map_comp, Limits.prod.lift_snd] using
        hu =≫ Limits.prod.snd⟩,
    fun ⟨u, hu₁, hu₂⟩ ↦ ⟨u, Limits.prod.hom_ext
      (by simp only [assoc, prodComparison_fst, ← F.map_comp, hu₁, Limits.prod.lift_fst])
      (by simp only [assoc, prodComparison_snd, ← F.map_comp, hu₂, Limits.prod.lift_snd])⟩⟩

/-- Applying `F` preserves `Relates`: if `Relates R x y` holds in `C`, then
`Relates (F.mapRel R) (F.map x) (F.map y)` holds in `E`. -/
lemma Functor.relates_mapRel_of_relates {S : C} {R : Subobject (X ⨯ Y)} {x : S ⟶ X} {y : S ⟶ Y}
    (h : Relates R x y) : Relates (F.mapRel R) (F.map x) (F.map y) := by
  obtain ⟨u, hu₁, hu₂⟩ := (relates_iff_exists R x y).mp h
  exact (F.relates_mapRel_iff R (F.map x) (F.map y)).mpr
    ⟨F.map u, by rw [← F.map_comp, hu₁], by rw [← F.map_comp, hu₂]⟩

/-- `F.mapRel` is monotone with respect to subobject inclusion. -/
lemma Functor.mapRel_mono {R S : Subobject (X ⨯ Y)} (h : R ≤ S) : F.mapRel R ≤ F.mapRel S :=
  Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE R S h))
    (by rw [← assoc, ← F.map_comp, Subobject.ofLE_arrow])

/-- `F.mapRel` preserves the top binary relation `⊤`. -/
@[simp, grind =]
lemma Functor.mapRel_top : F.mapRel (⊤ : Subobject (X ⨯ Y)) = ⊤ :=
  Subobject.mk_eq_top_of_isIso _

end MapRelBasic

/-- When `F` preserves finite limits, `F.mapRel` preserves binary meets `⊓`. -/
@[simp, grind =]
lemma Functor.mapRel_inf {X Y : C} [HasBinaryProduct X Y] [HasPullbacks C] [HasPullbacks E]
    (F : C ⥤ E) [PreservesFiniteLimits F] (R S : Subobject (X ⨯ Y)) :
    F.mapRel (R ⊓ S) = F.mapRel R ⊓ F.mapRel S := by
  refine le_antisymm (le_inf (F.mapRel_mono inf_le_left) (F.mapRel_mono inf_le_right)) ?_
  rw [rel_le_iff_relates]; intro W x y h
  rw [inf_relates, F.relates_mapRel_iff, F.relates_mapRel_iff] at h
  obtain ⟨⟨u₁, hu₁₁, hu₁₂⟩, ⟨u₂, hu₂₁, hu₂₂⟩⟩ := h
  have hcomm : u₁ ≫ F.map R.arrow = u₂ ≫ F.map S.arrow :=
    (cancel_mono (Limits.prodComparison F X Y)).mp <| Limits.prod.hom_ext
      (by simp only [assoc, prodComparison_fst, ← F.map_comp, hu₁₁, hu₂₁])
      (by simp only [assoc, prodComparison_snd, ← F.map_comp, hu₁₂, hu₂₂])
  have hpb := (Subobject.inf_isPullback R S).map F
  refine (F.relates_mapRel_iff (R ⊓ S) x y).mpr ⟨hpb.lift u₁ u₂ hcomm, ?_, ?_⟩
  · calc hpb.lift u₁ u₂ hcomm ≫ F.map ((R ⊓ S).arrow ≫ Limits.prod.fst)
      _ = (hpb.lift u₁ u₂ hcomm ≫ F.map (Subobject.ofLE (R ⊓ S) R (by simp))) ≫
            F.map (R.arrow ≫ Limits.prod.fst) := by
          rw [assoc, ← F.map_comp, ← assoc (Subobject.ofLE _ _ _), Subobject.ofLE_arrow]
      _ = x := by rw [hpb.lift_fst, hu₁₁]
  · calc hpb.lift u₁ u₂ hcomm ≫ F.map ((R ⊓ S).arrow ≫ Limits.prod.snd)
      _ = (hpb.lift u₁ u₂ hcomm ≫ F.map (Subobject.ofLE (R ⊓ S) S (by simp))) ≫
            F.map (S.arrow ≫ Limits.prod.snd) := by
          rw [assoc, ← F.map_comp, ← assoc (Subobject.ofLE _ _ _), Subobject.ofLE_arrow]
      _ = y := by rw [hpb.lift_snd, hu₂₂]

/-- `F.mapRel` preserves the diagonal relation `diagRel A`. -/
@[simp, grind =]
lemma Functor.mapRel_diagRel {A : C} [HasBinaryProduct A A]
    (F : C ⥤ E) [PreservesLimit (pair A A) F] [F.PreservesMonomorphisms] :
    F.mapRel (diagRel A) = diagRel (F.obj A) := by
  rw [Functor.mapRel_def, diagRel_def, diagRel_def]
  refine Subobject.mk_eq_mk_of_comm _ _ (F.mapIso (Subobject.underlyingIso (Limits.diag A))) ?_
  dsimp; rw [← Subobject.underlyingIso_hom_comp_eq_mk, F.map_comp, assoc]
  congr 1
  exact Limits.prod.hom_ext
    (by simp only [Limits.prod.lift_fst, assoc, prodComparison_fst, ← F.map_comp, F.map_id])
    (by simp only [Limits.prod.lift_snd, assoc, prodComparison_snd, ← F.map_comp, F.map_id])

/-- `F.mapRel` commutes with the opposite relation `opRel`. -/
@[simp, grind =]
lemma Functor.mapRel_opRel {X Y : C} [HasBinaryProduct X Y] [HasBinaryProduct Y X]
    [HasPullbacks C] [HasPullbacks E]
    (F : C ⥤ E) [PreservesLimit (pair X Y) F] [PreservesLimit (pair Y X) F]
    [F.PreservesMonomorphisms] (R : Subobject (X ⨯ Y)) :
    F.mapRel (opRel R) = opRel (F.mapRel R) := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := (relates_iff_exists R ((opRel R).arrow ≫ Limits.prod.snd)
    ((opRel R).arrow ≫ Limits.prod.fst)).mp ((relates_opRel_iff R _ _).mp (relates_arrow (opRel R)))
  obtain ⟨ψ, hψ₁, hψ₂⟩ := (relates_iff_exists (opRel R) (R.arrow ≫ Limits.prod.snd)
    (R.arrow ≫ Limits.prod.fst)).mp ((relates_opRel_iff R _ _).mpr (relates_arrow R))
  rw [rel_eq_iff_relates]; intro W y x
  rw [relates_opRel_iff, F.relates_mapRel_iff, F.relates_mapRel_iff]
  exact ⟨fun ⟨u, hu₁, hu₂⟩ ↦ ⟨u ≫ F.map φ,
      by rw [assoc, ← F.map_comp, hφ₁, hu₂], by rw [assoc, ← F.map_comp, hφ₂, hu₁]⟩,
    fun ⟨v, hv₁, hv₂⟩ ↦ ⟨v ≫ F.map ψ,
      by rw [assoc, ← F.map_comp, hψ₁, hv₂], by rw [assoc, ← F.map_comp, hψ₂, hv₁]⟩⟩

/-- When `F` preserves finite limits, `F.mapRel` commutes with `pullbackRel`. -/
@[simp, grind =]
lemma Functor.mapRel_pullbackRel {A B : C} [HasBinaryProduct A A] [HasBinaryProduct B B]
    [HasPullbacks C] [HasPullbacks E] (F : C ⥤ E) [PreservesFiniteLimits F]
    (g : B ⟶ A) (R : Subobject (A ⨯ A)) :
    F.mapRel (pullbackRel g R) = pullbackRel (F.map g) (F.mapRel R) := by
  have hpb := (Subobject.isPullback (Limits.prod.map g g) R).map F
  have hw := (Subobject.isPullback (Limits.prod.map g g) R).w
  rw [pullbackRel_def, rel_eq_iff_relates]; intro W x y
  rw [relates_pullbackRel_iff, F.relates_mapRel_iff, F.relates_mapRel_iff]
  refine ⟨fun ⟨u, hu₁, hu₂⟩ ↦ ⟨u ≫ F.map (Subobject.pullbackπ (Limits.prod.map g g) R), ?_, ?_⟩,
    fun ⟨v, hv₁, hv₂⟩ ↦ ?_⟩
  · have h₁ : Subobject.pullbackπ (Limits.prod.map g g) R ≫ R.arrow ≫ Limits.prod.fst =
        (((Subobject.pullback (Limits.prod.map g g)).obj R).arrow ≫ Limits.prod.fst) ≫ g := by
      rw [← assoc, hw, assoc, Limits.prod.map_fst, assoc]
    rw [assoc, ← F.map_comp, h₁, F.map_comp, ← assoc, hu₁]
  · have h₂ : Subobject.pullbackπ (Limits.prod.map g g) R ≫ R.arrow ≫ Limits.prod.snd =
        (((Subobject.pullback (Limits.prod.map g g)).obj R).arrow ≫ Limits.prod.snd) ≫ g := by
      rw [← assoc, hw, assoc, Limits.prod.map_snd, assoc]
    rw [assoc, ← F.map_comp, h₂, F.map_comp, ← assoc, hu₂]
  · let b : W ⟶ F.obj (B ⨯ B) := Limits.prod.lift x y ≫ (PreservesLimitPair.iso F B B).inv
    have hb₁ : b ≫ F.map Limits.prod.fst = x := by
      simp only [b, assoc, PreservesLimitPair.iso_inv_fst, Limits.prod.lift_fst]
    have hb₂ : b ≫ F.map Limits.prod.snd = y := by
      simp only [b, assoc, PreservesLimitPair.iso_inv_snd, Limits.prod.lift_snd]
    have hcomm : v ≫ F.map R.arrow = b ≫ F.map (Limits.prod.map g g) :=
      (cancel_mono (Limits.prodComparison F A A)).mp <| Limits.prod.hom_ext
        (by simp only [assoc, prodComparison_fst, ← F.map_comp, hv₁, Limits.prod.map_fst]
            rw [F.map_comp, ← assoc, hb₁])
        (by simp only [assoc, prodComparison_snd, ← F.map_comp, hv₂, Limits.prod.map_snd]
            rw [F.map_comp, ← assoc, hb₂])
    exact ⟨hpb.lift v b hcomm, by rw [F.map_comp, ← assoc, hpb.lift_snd, hb₁],
      by rw [F.map_comp, ← assoc, hpb.lift_snd, hb₂]⟩

/-- When `F` preserves finite limits, `F.mapRel` preserves kernel-pair relations `kerPairRel`. -/
@[simp, grind =]
lemma Functor.mapRel_kerPairRel {A B : C} [HasBinaryProduct A A] [HasEqualizers C] [HasEqualizers E]
    (F : C ⥤ E) [PreservesFiniteLimits F] (f : A ⟶ B) :
    F.mapRel (kerPairRel f) = kerPairRel (F.map f) := by
  have hkp := (isKernelPair_kerPairRel_arrow f).map F
  rw [rel_eq_iff_relates]; intro W x y
  rw [F.relates_mapRel_iff, relates_kerPairRel_iff]
  refine ⟨fun ⟨u, hu₁, hu₂⟩ ↦ ?_,
    fun hxy ↦ ⟨hkp.lift x y hxy, hkp.lift_fst x y hxy, hkp.lift_snd x y hxy⟩⟩
  calc x ≫ F.map f
    _ = u ≫ F.map ((kerPairRel f).arrow ≫ Limits.prod.fst) ≫ F.map f := by rw [← hu₁, assoc]
    _ = u ≫ F.map ((kerPairRel f).arrow ≫ Limits.prod.snd) ≫ F.map f := by rw [hkp.w]
    _ = y ≫ F.map f := by rw [← assoc, hu₂]

/-- `F.mapRel` preserves reflexivity of binary relations. -/
lemma IsReflRel.mapRel {A : C} [HasBinaryProduct A A] {R : Subobject (A ⨯ A)}
    (hR : IsReflRel R) (F : C ⥤ E) [PreservesLimit (pair A A) F] [F.PreservesMonomorphisms] :
    IsReflRel (F.mapRel R) := by
  rw [isReflRel_iff_diagRel_le, ← F.mapRel_diagRel]
  exact F.mapRel_mono ((isReflRel_iff_diagRel_le R).mp hR)

/-- `F.mapRel` preserves symmetry of binary relations. -/
lemma IsSymmRel.mapRel {A : C} [HasBinaryProduct A A] [HasPullbacks C] [HasPullbacks E]
    {R : Subobject (A ⨯ A)} (hR : IsSymmRel R) (F : C ⥤ E)
    [PreservesLimit (pair A A) F] [F.PreservesMonomorphisms] :
    IsSymmRel (F.mapRel R) := by
  rw [isSymmRel_iff, ← F.mapRel_opRel]; exact F.mapRel_mono hR

/-- When `F` preserves finite limits, `F.mapRel` preserves transitivity of binary relations. -/
lemma IsTransRel.mapRel {A : C} [HasBinaryProduct A A] [HasPullbacks C]
    {R : Subobject (A ⨯ A)} (hR : IsTransRel R) (F : C ⥤ E) [PreservesFiniteLimits F] :
    IsTransRel (F.mapRel R) := by
  let r₁ := R.arrow ≫ Limits.prod.fst; let r₂ := R.arrow ≫ Limits.prod.snd
  let q₁ := pullback.fst r₂ r₁; let q₂ := pullback.snd r₂ r₁
  have hq₁ : Relates R (q₁ ≫ r₁) (q₁ ≫ r₂) := (relates_iff_exists R _ _).mpr ⟨q₁, rfl, rfl⟩
  have hq₂ : Relates R (q₁ ≫ r₂) (q₂ ≫ r₂) :=
    (relates_iff_exists R _ _).mpr ⟨q₂, pullback.condition.symm, rfl⟩
  obtain ⟨τ, hτ₁, hτ₂⟩ := (relates_iff_exists R (q₁ ≫ r₁) (q₂ ≫ r₂)).mp (hR.trans hq₁ hq₂)
  have hpb := (IsPullback.of_hasPullback r₂ r₁).map F
  intro W x y z hxy hyz
  obtain ⟨a, ha₁, ha₂⟩ := (F.relates_mapRel_iff R x y).mp hxy
  obtain ⟨b, hb₁, hb₂⟩ := (F.relates_mapRel_iff R y z).mp hyz
  have hab : a ≫ F.map r₂ = b ≫ F.map r₁ := ha₂.trans hb₁.symm
  refine (F.relates_mapRel_iff R x z).mpr ⟨hpb.lift a b hab ≫ F.map τ, ?_, ?_⟩
  · calc (hpb.lift a b hab ≫ F.map τ) ≫ F.map (R.arrow ≫ Limits.prod.fst)
      _ = hpb.lift a b hab ≫ F.map (τ ≫ R.arrow ≫ Limits.prod.fst) := by rw [assoc, ← F.map_comp]
      _ = hpb.lift a b hab ≫ (F.map q₁ ≫ F.map r₁) :=
            congrArg (hpb.lift a b hab ≫ ·) (by rw [hτ₁, F.map_comp])
      _ = (hpb.lift a b hab ≫ F.map q₁) ≫ F.map r₁ := (assoc _ _ _).symm
      _ = x := by rw [hpb.lift_fst, ha₁]
  · calc (hpb.lift a b hab ≫ F.map τ) ≫ F.map (R.arrow ≫ Limits.prod.snd)
      _ = hpb.lift a b hab ≫ F.map (τ ≫ R.arrow ≫ Limits.prod.snd) := by rw [assoc, ← F.map_comp]
      _ = hpb.lift a b hab ≫ (F.map q₂ ≫ F.map r₂) :=
            congrArg (hpb.lift a b hab ≫ ·) (by rw [hτ₂, F.map_comp])
      _ = (hpb.lift a b hab ≫ F.map q₂) ≫ F.map r₂ := (assoc _ _ _).symm
      _ = z := by rw [hpb.lift_snd, hb₂]

/-- When `F` preserves finite limits, `F.mapRel` preserves internal equivalence relations. -/
lemma IsEquivRel.mapRel {A : C} [HasBinaryProduct A A] [HasPullbacks C] [HasPullbacks E]
    {R : Subobject (A ⨯ A)} (hR : IsEquivRel R) (F : C ⥤ E) [PreservesFiniteLimits F] :
    IsEquivRel (F.mapRel R) :=
  ⟨hR.isRefl.mapRel F, hR.isSymm.mapRel F, hR.isTrans.mapRel F⟩

section EqRelMap
variable {A : C} [HasBinaryProduct A A] [HasPullbacks C] [HasPullbacks E]
  (F : C ⥤ E) [PreservesFiniteLimits F]

/-- Transport a bundled internal equivalence relation `R : EqRel A` along a finite-limit-preserving
functor `F : C ⥤ E`. -/
noncomputable def EqRel.map (R : EqRel A) : EqRel (F.obj A) :=
  ⟨F.mapRel R.rel, R.isEquiv.mapRel F⟩

/-- Definitional unfolding of `CategoryTheory.EqRel.map`. -/
lemma EqRel.map_def (R : EqRel A) : EqRel.map F R = ⟨F.mapRel R.rel, R.isEquiv.mapRel F⟩ := rfl

/-- The underlying binary relation of `EqRel.map F R` is `F.mapRel R.rel`. -/
@[simp, grind =] lemma EqRel.map_rel (R : EqRel A) : (EqRel.map F R).rel = F.mapRel R.rel := rfl

/-- Monotonicity of `EqRel.map F` with respect to equivalence-relation inclusion. -/
lemma EqRel.map_mono {R S : EqRel A} (h : R ≤ S) : EqRel.map F R ≤ EqRel.map F S :=
  F.mapRel_mono h

/-- `EqRel.map F` preserves `⊥`. -/
@[simp] lemma EqRel.map_bot : EqRel.map F (⊥ : EqRel A) = ⊥ := by ext : 1; simp

/-- `EqRel.map F` preserves `⊤`. -/
@[simp] lemma EqRel.map_top : EqRel.map F (⊤ : EqRel A) = ⊤ := by ext : 1; simp

/-- `EqRel.map F` preserves binary meets `⊓`. -/
@[simp] lemma EqRel.map_inf (R S : EqRel A) :
    EqRel.map F (R ⊓ S) = EqRel.map F R ⊓ EqRel.map F S := by ext : 1; simp

/-- `EqRel.map F` preserves bundled kernel pairs `EqRel.kerPair`. -/
@[simp] lemma EqRel.map_kerPair {B : C} [HasEqualizers C] [HasEqualizers E] (f : A ⟶ B) :
    EqRel.map F (EqRel.kerPair f) = EqRel.kerPair (F.map f) := by ext : 1; simp

/-- `EqRel.map F` commutes with `EqRel.pullback`. -/
@[simp] lemma EqRel.map_pullback {B : C} [HasBinaryProduct B B] (g : B ⟶ A) (R : EqRel A) :
    EqRel.map F (EqRel.pullback g R) = EqRel.pullback (F.map g) (EqRel.map F R) := by
  ext : 1; simp

end EqRelMap

/-- Every regular functor `F : C ⥤ E` (preserving finite limits and regular epimorphisms between
regular categories) preserves regular image subobjects:
`Subobject.mk (F.map (Limits.imageSubobject f).arrow) = Limits.imageSubobject (F.map f)`. -/
theorem Functor.mk_map_imageSubobject_arrow [Regular C] [Regular E]
    (F : C ⥤ E) [PreservesFiniteLimits F]
    (hF : ∀ ⦃U V : C⦄ (e : U ⟶ V), IsRegularEpi e → IsRegularEpi (F.map e))
    {X Y : C} (f : X ⟶ Y) :
    Subobject.mk (F.map (Limits.imageSubobject f).arrow) = Limits.imageSubobject (F.map f) := by
  let fac := Regular.strongEpiMonoFactorisation f
  have hmk : Subobject.mk fac.m = Limits.imageSubobject f :=
    Subobject.mk_eq_imageSubobject_of_mono fac.e fac.m fac.fac
  let iso : (Limits.imageSubobject f : C) ≅ fac.I :=
    Subobject.isoOfEqMk (Limits.imageSubobject f) fac.m hmk.symm
  have hiso : iso.hom ≫ fac.m = (Limits.imageSubobject f).arrow :=
    Subobject.ofLEMk_comp hmk.symm.le
  have : IsRegularEpi (F.map fac.e) := hF fac.e inferInstance
  have : RegularEpi (F.map fac.e) := IsRegularEpi.getStruct (F.map fac.e)
  rw [← Subobject.mk_eq_imageSubobject_of_mono (F.map fac.e) (F.map fac.m)
    (by rw [← F.map_comp, fac.fac])]
  exact Subobject.mk_eq_mk_of_comm _ _ (F.mapIso iso) (by dsimp; rw [← F.map_comp, hiso])

/-- Every regular functor `F : C ⥤ E` (preserving finite limits and regular epimorphisms between
regular categories) preserves relational composition:
`F.mapRel (relComp R S) = relComp (F.mapRel R) (F.mapRel S)`. -/
theorem Functor.mapRel_relComp {X Y Z : C} [Regular C] [Regular E]
    (F : C ⥤ E) [PreservesFiniteLimits F]
    (hF : ∀ ⦃U V : C⦄ (e : U ⟶ V), IsRegularEpi e → IsRegularEpi (F.map e))
    (R : Subobject (X ⨯ Y)) (S : Subobject (Y ⨯ Z)) :
    F.mapRel (relComp R S) = relComp (F.mapRel R) (F.mapRel S) := by
  let r₁ := R.arrow ≫ Limits.prod.fst; let r₂ := R.arrow ≫ Limits.prod.snd
  let s₁ := S.arrow ≫ Limits.prod.fst; let s₂ := S.arrow ≫ Limits.prod.snd
  let q₁ := pullback.fst r₂ s₁; let q₂ := pullback.snd r₂ s₁
  let φ := Limits.prod.lift (q₁ ≫ r₁) (q₂ ≫ s₂)
  let fac := Regular.strongEpiMonoFactorisation φ
  have hmk : Subobject.mk fac.m = relComp R S :=
    Subobject.mk_eq_imageSubobject_of_mono fac.e fac.m fac.fac
  let iso : (relComp R S : C) ≅ fac.I := Subobject.isoOfEqMk (relComp R S) fac.m hmk.symm
  have hiso : iso.hom ≫ fac.m = (relComp R S).arrow := Subobject.ofLEMk_comp hmk.symm.le
  have : IsRegularEpi (F.map fac.e) := hF fac.e inferInstance
  have : RegularEpi (F.map fac.e) := IsRegularEpi.getStruct (F.map fac.e)
  let ψ : F.obj (pullback r₂ s₁) ⟶ F.obj X ⨯ F.obj Z :=
    Limits.prod.lift (F.map q₁ ≫ F.map r₁) (F.map q₂ ≫ F.map s₂)
  have hFfac : F.map fac.e ≫ (F.map fac.m ≫ Limits.prodComparison F X Z) = ψ := by
    rw [← assoc, ← F.map_comp, fac.fac]
    exact Limits.prod.hom_ext
      (by simp only [ψ, φ, assoc, prodComparison_fst, ← F.map_comp, Limits.prod.lift_fst])
      (by simp only [ψ, φ, assoc, prodComparison_snd, ← F.map_comp, Limits.prod.lift_snd])
  have himg : F.mapRel (relComp R S) = Limits.imageSubobject ψ := by
    rw [Functor.mapRel_def, ← Subobject.mk_eq_imageSubobject_of_mono (F.map fac.e)
      (F.map fac.m ≫ Limits.prodComparison F X Z) hFfac]
    exact Subobject.mk_eq_mk_of_comm _ _ (F.mapIso iso)
      (by dsimp; rw [← assoc, ← F.map_comp, hiso])
  have hpb := (IsPullback.of_hasPullback r₂ s₁).map F
  rw [himg, rel_eq_iff_relates]; intro W x z
  rw [relates_iff, Regular.imageSubobject_factors_iff, relates_relComp_iff]
  refine ⟨fun ⟨E₀, e, he, w, hw⟩ ↦ ?_, fun ⟨E₀, e, he, y, hR, hS⟩ ↦ ?_⟩
  · have hx : (w ≫ F.map q₁) ≫ F.map r₁ = e ≫ x := by
      simpa only [ψ, assoc, Limits.prod.lift_fst] using hw =≫ Limits.prod.fst
    have hz : (w ≫ F.map q₂) ≫ F.map s₂ = e ≫ z := by
      simpa only [ψ, assoc, Limits.prod.lift_snd] using hw =≫ Limits.prod.snd
    have hy : (w ≫ F.map q₁) ≫ F.map r₂ = (w ≫ F.map q₂) ≫ F.map s₁ := by rw [assoc, assoc, hpb.w]
    exact ⟨E₀, e, he, (w ≫ F.map q₁) ≫ F.map r₂,
      (F.relates_mapRel_iff R (e ≫ x) _).mpr ⟨w ≫ F.map q₁, hx, rfl⟩,
      (F.relates_mapRel_iff S _ (e ≫ z)).mpr ⟨w ≫ F.map q₂, hy.symm, hz⟩⟩
  · obtain ⟨a, ha₁, ha₂⟩ := (F.relates_mapRel_iff R (e ≫ x) y).mp hR
    obtain ⟨b, hb₁, hb₂⟩ := (F.relates_mapRel_iff S y (e ≫ z)).mp hS
    have hab : a ≫ F.map r₂ = b ≫ F.map s₁ := ha₂.trans hb₁.symm
    refine ⟨E₀, e, he, hpb.lift a b hab, Limits.prod.hom_ext ?_ ?_⟩
    · simp only [ψ, assoc, Limits.prod.lift_fst]; rw [← assoc, hpb.lift_fst, ha₁]
    · simp only [ψ, assoc, Limits.prod.lift_snd]; rw [← assoc, hpb.lift_snd, hb₂]

section
open scoped CategoryTheory.InternalRelation

/-- Evaluation at `d : D` commutes with relational composition in `D ⥤ C` when `C` is regular. -/
@[simp]
lemma evaluation_obj_mapRel_relComp {D : Type u₂} [Category.{v₂} D] [Regular C]
    (d : D) {F G H : D ⥤ C} (R : Subobject (F ⨯ G)) (S : Subobject (G ⨯ H)) :
    ((evaluation D C).obj d).mapRel (relComp R S) =
      relComp (((evaluation D C).obj d).mapRel R) (((evaluation D C).obj d).mapRel S) :=
  Functor.mapRel_relComp ((evaluation D C).obj d)
    (fun _ _ e he ↦ (NatTrans.isRegularEpi_iff_app e).mp he d) R S

end

end FunctorTransport

section ConservativeReflection
variable {C : Type u} [Category.{v} C] {ι : Type w} {E : ι → Type u₁} [∀ i, Category.{v₁} (E i)]

/-- Reflection of internal relation inclusion along a jointly conservative family of
finite-limit-preserving functors `F i : C ⥤ E i`: if `(F i).mapRel R ≤ (F i).mapRel S` holds for
every `i : ι`, then `R ≤ S`. -/
theorem Functor.rel_le_of_forall_mapRel_le {X Y : C} [HasBinaryProduct X Y]
    [HasPullbacks C] [∀ i, HasPullbacks (E i)] (F : ∀ i : ι, C ⥤ E i)
    [∀ i, PreservesFiniteLimits (F i)]
    (hCons : ∀ ⦃U V : C⦄ (f : U ⟶ V), (∀ i, IsIso ((F i).map f)) → IsIso f)
    {R S : Subobject (X ⨯ Y)} (h : ∀ i, (F i).mapRel R ≤ (F i).mapRel S) : R ≤ S := by
  let u : ((R ⊓ S : Subobject (X ⨯ Y)) : C) ⟶ (R : C) := Subobject.ofLE (R ⊓ S) R inf_le_left
  have hiso : IsIso u := hCons u fun i ↦ by
    have heq : (F i).mapRel (R ⊓ S) = (F i).mapRel R := by
      rw [(F i).mapRel_inf, inf_eq_left]; exact h i
    rw [Functor.mapRel_def, Functor.mapRel_def] at heq
    let m₁ := (F i).map (R ⊓ S).arrow ≫ Limits.prodComparison (F i) X Y
    let m₂ := (F i).map R.arrow ≫ Limits.prodComparison (F i) X Y
    have hfac : (F i).map u ≫ m₂ = m₁ := by
      simp only [m₁, m₂, ← assoc, ← (F i).map_comp, u, Subobject.ofLE_arrow]
    convert (Subobject.isoOfMkEqMk m₁ m₂ heq).isIso_hom
    rw [← cancel_mono m₂, Subobject.isoOfMkEqMk_hom, Subobject.ofMkLEMk_comp, hfac]
  exact (Subobject.le_of_comm (asIso u).inv
    (by rw [Iso.inv_comp_eq]; exact (Subobject.ofLE_arrow inf_le_left).symm)).trans inf_le_right

/-- Reflection of internal relation equality along a jointly conservative family of
finite-limit-preserving functors `F i : C ⥤ E i`: if `(F i).mapRel R = (F i).mapRel S` holds for
every `i : ι`, then `R = S`. -/
theorem Functor.rel_eq_of_forall_mapRel_eq {X Y : C} [HasBinaryProduct X Y]
    [HasPullbacks C] [∀ i, HasPullbacks (E i)] (F : ∀ i : ι, C ⥤ E i)
    [∀ i, PreservesFiniteLimits (F i)]
    (hCons : ∀ ⦃U V : C⦄ (f : U ⟶ V), (∀ i, IsIso ((F i).map f)) → IsIso f)
    {R S : Subobject (X ⨯ Y)} (h : ∀ i, (F i).mapRel R = (F i).mapRel S) : R = S :=
  le_antisymm
    (Functor.rel_le_of_forall_mapRel_le F hCons fun i ↦ (h i).le)
    (Functor.rel_le_of_forall_mapRel_le F hCons fun i ↦ (h i).ge)

/-- Pointwise characterization of relation inclusion in a functor category `D ⥤ C` when `C` has
finite limits: `R ≤ S` if and only if `((evaluation D C).obj d).mapRel R ≤
((evaluation D C).obj d).mapRel S` for every `d : D`. -/
lemma Functor.rel_le_iff_evaluation_mapRel_le {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits C]
    {F G : D ⥤ C} (R S : Subobject (F ⨯ G)) :
    R ≤ S ↔ ∀ d : D, ((evaluation D C).obj d).mapRel R ≤ ((evaluation D C).obj d).mapRel S :=
  ⟨fun h d ↦ ((evaluation D C).obj d).mapRel_mono h,
    Functor.rel_le_of_forall_mapRel_le (fun d : D ↦ (evaluation D C).obj d)
      (fun _ _ α hα ↦ @NatIso.isIso_of_isIso_app _ _ _ _ _ _ α hα)⟩

/-- Pointwise characterization of relation equality in a functor category `D ⥤ C` when `C` has
finite limits: `R = S` if and only if `((evaluation D C).obj d).mapRel R =
((evaluation D C).obj d).mapRel S` for every `d : D`. -/
lemma Functor.rel_eq_iff_evaluation_mapRel_eq {D : Type u₂} [Category.{v₂} D] [HasFiniteLimits C]
    {F G : D ⥤ C} (R S : Subobject (F ⨯ G)) :
    R = S ↔ ∀ d : D, ((evaluation D C).obj d).mapRel R = ((evaluation D C).obj d).mapRel S :=
  ⟨fun h d ↦ congrArg (((evaluation D C).obj d).mapRel) h,
    Functor.rel_eq_of_forall_mapRel_eq (fun d : D ↦ (evaluation D C).obj d)
      (fun _ _ α hα ↦ @NatIso.isIso_of_isIso_app _ _ _ _ _ _ α hα)⟩

end ConservativeReflection

section Benchmarks

/-- Non-commutativity benchmark on `ModuleCat.of ℤ ℤ`: there exist internal binary relations `R`
and `S` on `ModuleCat.of ℤ ℤ` such that `relComp R S ≠ relComp S R`, confirming that relational
permutability in `isEquivRel_relComp_iff_comm` is non-tautological on general binary relations. -/
lemma exists_relComp_ne_comm_int :
    ∃ R S : Subobject (ModuleCat.of ℤ ℤ ⨯ ModuleCat.of ℤ ℤ), relComp R S ≠ relComp S R := by
  let A := ModuleCat.of ℤ ℤ
  let m : A ⟶ A ⨯ A := Limits.prod.lift (𝟙 A) 0
  have hm : Mono m := ⟨fun u v huv ↦ by
    simpa only [m, assoc, Limits.prod.lift_fst, comp_id] using huv =≫ Limits.prod.fst⟩
  let R : Subobject (A ⨯ A) := Subobject.mk m
  refine ⟨R, opRel R, fun hcomm ↦ ?_⟩
  have h₁ : Relates R (𝟙 A) (0 : A ⟶ A) := by
    rw [relates_iff, subobject_mk_factors_iff_exists]; exact ⟨𝟙 A, id_comp m⟩
  have htop : Relates (relComp R (opRel R)) (𝟙 A) (𝟙 A) :=
    h₁.relComp ((relates_opRel_iff R 0 (𝟙 A)).mpr h₁)
  rw [hcomm] at htop
  obtain ⟨E, e, he, _, h₁', _⟩ := (relates_relComp_iff (opRel R) R (𝟙 A) (𝟙 A)).mp htop
  have : Epi e := he.getStruct.epi
  rw [relates_opRel_iff, relates_iff, subobject_mk_factors_iff_exists] at h₁'
  obtain ⟨u, hu⟩ := h₁'
  have hu2 : u ≫ (0 : A ⟶ A) = e ≫ 𝟙 A := by
    simpa only [m, assoc, Limits.prod.lift_snd] using hu =≫ Limits.prod.snd
  rw [Limits.comp_zero, comp_id] at hu2
  exact not_id_eq_zero_int ((cancel_epi e).mp (by rw [comp_id, Limits.comp_zero, ← hu2]))

/-- Non-abelian regular-category benchmark on the symmetric group `Equiv.Perm (Fin 3)` in
`GrpCat`: `EqRel (GrpCat.of (Equiv.Perm (Fin 3)))` is nontrivial (`⊥ ≠ ⊤`) and the projection
kernel pairs on `S₃ ⨯ S₃` satisfy `kerPairRel prod.fst ⊓ kerPairRel prod.snd = diagRel _` while
`relComp (kerPairRel prod.fst) (kerPairRel prod.snd) = ⊤`. -/
lemma eqRel_nontrivial_and_kerPairRel_relComp_perm_fin3 :
    Nontrivial (EqRel (GrpCat.of (Equiv.Perm (Fin 3)))) ∧
      relComp
        (kerPairRel (Limits.prod.fst :
          GrpCat.of (Equiv.Perm (Fin 3)) ⨯ GrpCat.of (Equiv.Perm (Fin 3)) ⟶
            GrpCat.of (Equiv.Perm (Fin 3))))
        (kerPairRel (Limits.prod.snd :
          GrpCat.of (Equiv.Perm (Fin 3)) ⨯ GrpCat.of (Equiv.Perm (Fin 3)) ⟶
            GrpCat.of (Equiv.Perm (Fin 3)))) = ⊤ := by
  let S₃ := GrpCat.of (Equiv.Perm (Fin 3))
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩, kerPairRel_fst_relComp_kerPairRel_snd S₃ S₃⟩
  have hrel : (diagRel S₃ : Subobject (S₃ ⨯ S₃)) = ⊤ := by
    simpa only [EqRel.bot_rel, EqRel.top_rel] using congrArg EqRel.rel h
  have hid1 : Relates (diagRel S₃) (𝟙 S₃) 1 := hrel.symm ▸ top_relates (𝟙 S₃) 1
  have hswap : (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) = 1 :=
    ConcreteCategory.congr_hom ((relates_diagRel_iff (𝟙 S₃) 1).mp hid1) (Equiv.swap 0 1)
  have h01 : (0 : Fin 3) = 1 := by simpa using Equiv.Perm.ext_iff.mp hswap 0
  exact Fin.zero_ne_one h01

end Benchmarks

end CategoryTheory
