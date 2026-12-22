module

public import PaperLib.CategoryTheory.Garside.Divisibility

/-!
# Garside Families, Perfection, Symmetric Normal Decompositions, and Quadratic Isoperimetry

Garside families on `MorphismProperty C`, closure under right-lcms and right complements
(Dehornoy et al., Corollary IV.2.41), left-lcm witnesses and perfect Garside families, symmetric
normal decompositions in enveloping groupoids `FreeGroupoid C`, and quadratic isoperimetric
inequalities for presented categories `Quotient R`.

## Main declarations

* `sharp`, `IsRightIsoClosed`, `PathAll`, `IsGenerating`, `IsGreedyPair`, `IsGreedyPath`,
  `IsNormalPath`, `IsGarsideFamily`
* `IsClosedUnderRightLcm`, `IsClosedUnderRightCompl`, `rightLcmComplClosure`, `rightLcmClosure`,
  `rightLcmComplClosure_le`, `isGarsideFamily_rightLcmComplClosure`,
  `isClosedUnderRightCompl_rightLcmClosure`, `rightLcmComplClosure_eq_rightLcmClosure`,
  `isGarsideFamily_rightLcmClosure`, `rightLcmClosure_le`
* `IsLeftLcmWitness`, `IsShortLeftLcmWitness`, `IsPerfectGarsideFamily`,
  `isPerfectGarsideFamily_of_leftCompl`
* `LeftCoprime`, `RightCoprime`, `exists_leftCoprime_factorization`,
  `exists_rightCoprime_factorization`, `exists_leftCoprime_normal_freeGroupoid`,
  `exists_rightCoprime_normal_div_freeGroupoid`
* `ElemStep`, `ElemStepN`, `Quotient.functor_map_eq_iff_exists_elemStepN`,
  `HasQuadraticIsoperimetric`, `hasQuadraticIsoperimetric_iff_quiverPath`

## References

* Davide Ferri, Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang–Baxter maps*,
  arXiv:2503.10327 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace CategoryTheory.Garside

open CategoryTheory

universe u v

/-! ### Section 1: Deformed Subfamilies, Greedy Paths, Normal Paths, and Garside Families -/

section GarsideFamilies

variable {C : Type u} [Category.{v} C]

/-- The right-invertible deformation `S^\sharp = S C^× ∪ C^×` of a morphism property `S`,
consisting of all isomorphisms together with all composites `s ≫ e` with `S s` and `IsIso e`. -/
def sharp (S : MorphismProperty C) : MorphismProperty C :=
  fun X Y f ↦ IsIso f ∨ ∃ (Z : C) (s : X ⟶ Z) (e : Z ⟶ Y), S s ∧ IsIso e ∧ s ≫ e = f

theorem sharp_def (S : MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    sharp S f ↔ IsIso f ∨ ∃ (Z : C) (s : X ⟶ Z) (e : Z ⟶ Y), S s ∧ IsIso e ∧ s ≫ e = f :=
  Iff.rfl

@[simp, grind =] theorem sharp_iff (S : MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    sharp S f ↔ IsIso f ∨ ∃ (Z : C) (s : X ⟶ Z) (e : Z ⟶ Y), S s ∧ IsIso e ∧ s ≫ e = f :=
  Iff.rfl

/-- Every morphism property is contained in its right-invertible deformation `sharp S`. -/
theorem le_sharp (S : MorphismProperty C) : S ≤ sharp S :=
  fun _ Y f hf ↦ Or.inr ⟨Y, f, 𝟙 Y, hf, inferInstance, Category.comp_id f⟩

theorem sharp_of_mem {S : MorphismProperty C} {X Y : C} {f : X ⟶ Y} (hf : S f) : sharp S f :=
  le_sharp S f hf

theorem sharp_of_isIso (S : MorphismProperty C) {X Y : C} (e : X ⟶ Y) [IsIso e] : sharp S e :=
  Or.inl ‹IsIso e›

theorem sharp_id (S : MorphismProperty C) (X : C) : sharp S (𝟙 X) := sharp_of_isIso S (𝟙 X)

theorem sharp_mono {S T : MorphismProperty C} (h : S ≤ T) : sharp S ≤ sharp T := by
  rintro X Y f (hi | ⟨Z, s, e, hs, he, rfl⟩)
  · exact Or.inl hi
  · exact Or.inr ⟨Z, s, e, h s hs, he, rfl⟩

/-- `sharp` is idempotent on `MorphismProperty C`. -/
@[simp] theorem sharp_idem (S : MorphismProperty C) : sharp (sharp S) = sharp S := by
  refine le_antisymm (fun X Y f hf ↦ ?_) (le_sharp (sharp S))
  rcases hf with hi | ⟨Z, s, e, hs, he, rfl⟩
  · exact Or.inl hi
  · rcases hs with his | ⟨W, t, e', ht, he', rfl⟩
    · exact Or.inl (@IsIso.comp_isIso _ _ _ _ _ s e his he)
    · exact Or.inr ⟨W, t, e' ≫ e, ht, @IsIso.comp_isIso _ _ _ _ _ e' e he' he,
        (Category.assoc t e' e).symm⟩

/-- In a category with no nontrivial isomorphisms, `sharp S` equals `S ⊔ identities C`. -/
theorem sharp_eq_sup_identities [HasNoNontrivialIso C] (S : MorphismProperty C) :
    sharp S = S ⊔ MorphismProperty.identities C := by
  refine le_antisymm (fun X Y f hf ↦ ?_)
    (sup_le (le_sharp S) ((MorphismProperty.ofHoms_le_iff _ _).mpr (sharp_id S)))
  rcases hf with hi | ⟨Z, s, e, hs, he, rfl⟩
  · obtain rfl : X = Y := (@HasNoNontrivialIso.obj_eq_of_isIso C _ _ X Y f hi).symm
    rw [@HasNoNontrivialIso.hom_eq_id_of_isIso C _ _ X f hi]
    exact Or.inr ⟨X⟩
  · obtain rfl : Z = Y := (@HasNoNontrivialIso.obj_eq_of_isIso C _ _ Z Y e he).symm
    rw [@HasNoNontrivialIso.hom_eq_id_of_isIso C _ _ Z e he, Category.comp_id]
    exact Or.inl hs

/-- A morphism property `S` is `=^×`-closed (`RightIsoEquiv`-closed) if `S f` and
`RightIsoEquiv (Quiver.Star.mk f) (Quiver.Star.mk g)` imply `S g`. -/
def IsRightIsoClosed (S : MorphismProperty C) : Prop :=
  ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : X ⟶ Z),
    S f → RightIsoEquiv (Quiver.Star.mk f) (Quiver.Star.mk g) → S g

theorem isRightIsoClosed_def (S : MorphismProperty C) :
    IsRightIsoClosed S ↔ ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : X ⟶ Z),
      S f → RightIsoEquiv (Quiver.Star.mk f) (Quiver.Star.mk g) → S g := Iff.rfl

@[simp, grind =] theorem isRightIsoClosed_iff (S : MorphismProperty C) :
    IsRightIsoClosed S ↔ ∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : X ⟶ Z),
      S f → RightIsoEquiv (Quiver.Star.mk f) (Quiver.Star.mk g) → S g := Iff.rfl

/-- `IsRightIsoClosed S` is equivalent to `S.RespectsRight (MorphismProperty.isomorphisms C)`. -/
theorem isRightIsoClosed_iff_respectsRight_isomorphisms (S : MorphismProperty C) :
    IsRightIsoClosed S ↔ S.RespectsRight (MorphismProperty.isomorphisms C) := by
  constructor
  · intro h
    refine ⟨fun {X Y Z} i hi f hf ↦ h f (f ≫ i) hf ?_⟩
    rw [rightIsoEquiv_iff]
    exact ⟨@asIso C _ _ _ i hi, rfl⟩
  · intro h X Y Z f g hf hfg
    rw [rightIsoEquiv_iff] at hfg
    obtain ⟨e, he⟩ := hfg; dsimp at e he; subst he
    exact h.postcomp e.hom e.isIso_hom f hf

/-- For every morphism property `S`, `sharp S` is `=^×`-closed. -/
theorem isRightIsoClosed_sharp (S : MorphismProperty C) : IsRightIsoClosed (sharp S) := by
  intro X Y Z f g hf hfg
  rw [rightIsoEquiv_iff] at hfg
  obtain ⟨e, he⟩ := hfg; dsimp at e he; subst he
  rcases hf with hi | ⟨W, s, u, hs, hu, rfl⟩
  · exact Or.inl (@IsIso.comp_isIso _ _ _ _ _ f e.hom hi inferInstance)
  · exact Or.inr ⟨W, s, u ≫ e.hom, hs, @IsIso.comp_isIso _ _ _ _ _ u e.hom hu inferInstance,
      (Category.assoc s u e.hom).symm⟩

/-- In a category with no nontrivial isomorphisms, every morphism property is `=^×`-closed. -/
theorem isRightIsoClosed_of_hasNoNontrivialIso [HasNoNontrivialIso C] (S : MorphismProperty C) :
    IsRightIsoClosed S := by
  intro X Y Z f g hf hfg
  rw [rightIsoEquiv_iff] at hfg
  obtain ⟨e, he⟩ := hfg; dsimp at e he; subst he
  obtain rfl : Z = Y := HasNoNontrivialIso.obj_eq_of_isIso e.hom
  rwa [HasNoNontrivialIso.hom_eq_id_of_isIso e.hom, Category.comp_id]

/-- An `=^×`-closed morphism property containing all identities satisfies `sharp S = S`. -/
theorem sharp_eq_self_of_isRightIsoClosed {S : MorphismProperty C} (hS : IsRightIsoClosed S)
    (hid : ∀ X : C, S (𝟙 X)) : sharp S = S := by
  refine le_antisymm (fun X Y f hf ↦ ?_) (le_sharp S)
  rcases hf with hi | ⟨Z, s, e, hs, he, rfl⟩
  · exact hS (𝟙 X) f (hid X) ((rightIsoEquiv_iff _ _).mpr ⟨@asIso C _ _ _ f hi, Category.id_comp f⟩)
  · exact hS s (s ≫ e) hs ((rightIsoEquiv_iff _ _).mpr ⟨@asIso C _ _ _ e he, rfl⟩)

/-- `PathAll P p` states that every edge of the path `p` satisfies the morphism property `P`. -/
def PathAll (P : MorphismProperty C) {X : C} : ∀ {Y : C}, Quiver.Path X Y → Prop
  | _, .nil => True
  | _, .cons p e => PathAll P p ∧ P e

theorem pathAll_nil_def (P : MorphismProperty C) (X : C) :
    PathAll P (.nil : Quiver.Path X X) ↔ True := Iff.rfl

@[simp] theorem pathAll_nil (P : MorphismProperty C) (X : C) :
    PathAll P (.nil : Quiver.Path X X) := trivial

theorem pathAll_cons_def (P : MorphismProperty C) {X Y Z : C} (p : Quiver.Path X Y) (e : Y ⟶ Z) :
    PathAll P (p.cons e) ↔ PathAll P p ∧ P e := Iff.rfl

@[simp, grind =] theorem pathAll_cons (P : MorphismProperty C) {X Y Z : C} (p : Quiver.Path X Y)
    (e : Y ⟶ Z) : PathAll P (p.cons e) ↔ PathAll P p ∧ P e := Iff.rfl

@[simp, grind =] theorem pathAll_toPath (P : MorphismProperty C) {X Y : C} (e : X ⟶ Y) :
    PathAll P e.toPath ↔ P e := by simp [Quiver.Hom.toPath]

@[simp, grind =] theorem pathAll_comp (P : MorphismProperty C) {X Y Z : C} (p : Quiver.Path X Y)
    (q : Quiver.Path Y Z) : PathAll P (p.comp q) ↔ PathAll P p ∧ PathAll P q := by
  induction q with
  | nil => simp
  | cons q e ih => rw [Quiver.Path.comp_cons, pathAll_cons, pathAll_cons, ih, and_assoc]

theorem PathAll.mono {P Q : MorphismProperty C} (h : P ≤ Q) {X Y : C} {p : Quiver.Path X Y}
    (hp : PathAll P p) : PathAll Q p := by
  induction p with
  | nil => trivial
  | cons p e ih => exact ⟨ih hp.1, h e hp.2⟩

/-- A morphism property `S` generates `C` if every morphism in `C` is the composite `composePath p`
of a finite path `p` whose edges belong to `S`. -/
def IsGenerating (S : MorphismProperty C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ p : Quiver.Path X Y, PathAll S p ∧ composePath p = f

theorem isGenerating_def (S : MorphismProperty C) :
    IsGenerating S ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ p : Quiver.Path X Y, PathAll S p ∧ composePath p = f := Iff.rfl

@[simp, grind =] theorem isGenerating_iff (S : MorphismProperty C) :
    IsGenerating S ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ p : Quiver.Path X Y, PathAll S p ∧ composePath p = f := Iff.rfl

theorem IsGenerating.mono {S T : MorphismProperty C} (hS : IsGenerating S) (hle : S ≤ T) :
    IsGenerating T :=
  fun _ _ f ↦ let ⟨p, hp, hf⟩ := hS f; ⟨p, hp.mono hle, hf⟩

/-- The top morphism property generates every category. -/
theorem isGenerating_top (C : Type u) [Category.{v} C] : IsGenerating (⊤ : MorphismProperty C) :=
  fun _ _ f ↦ ⟨f.toPath, by simp, composePath_toPath f⟩

/-- In a presented category `Quotient R`, any morphism property containing the images of all
arrows of `V` generates `Quotient R`. -/
theorem isGenerating_of_quotient_arrows {V : Type u} [Quiver.{v} V] {R : HomRel (Paths V)}
    {S : MorphismProperty (CategoryTheory.Quotient R)}
    (hS : ∀ ⦃a b : V⦄ (e : a ⟶ b),
      S ((CategoryTheory.Quotient.functor R).map ((Paths.of V).map e))) :
    IsGenerating S := by
  intro ⟨x⟩ ⟨y⟩ f
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor R).map_surjective f
  induction p using Paths.induction_fixed_source with
  | id => exact ⟨.nil, trivial, ((CategoryTheory.Quotient.functor R).map_id x).symm⟩
  | comp q e ih =>
    obtain ⟨pq, hpq, hcomp⟩ := ih
    refine ⟨pq.cons ((CategoryTheory.Quotient.functor R).map ((Paths.of V).map e)),
      ⟨hpq, hS e⟩, ?_⟩
    rw [composePath_cons, hcomp, ← (CategoryTheory.Quotient.functor R).map_comp]

/-- A composable pair `(x, y)` in `C` is `S`-greedy if for every morphism `c : W ⟶ X` and every
`s : W ⟶ U` with `S s`, `LeftDiv s (c ≫ x ≫ y)` implies `LeftDiv s (c ≫ x)`. -/
def IsGreedyPair (S : MorphismProperty C) {X Y Z : C} (x : X ⟶ Y) (y : Y ⟶ Z) : Prop :=
  ∀ ⦃W U : C⦄ (c : W ⟶ X) (s : W ⟶ U), S s → LeftDiv s (c ≫ x ≫ y) → LeftDiv s (c ≫ x)

theorem isGreedyPair_def (S : MorphismProperty C) {X Y Z : C} (x : X ⟶ Y) (y : Y ⟶ Z) :
    IsGreedyPair S x y ↔
      ∀ ⦃W U : C⦄ (c : W ⟶ X) (s : W ⟶ U), S s → LeftDiv s (c ≫ x ≫ y) → LeftDiv s (c ≫ x) :=
  Iff.rfl

@[simp, grind =] theorem isGreedyPair_iff (S : MorphismProperty C) {X Y Z : C}
    (x : X ⟶ Y) (y : Y ⟶ Z) :
    IsGreedyPair S x y ↔
      ∀ ⦃W U : C⦄ (c : W ⟶ X) (s : W ⟶ U), S s → LeftDiv s (c ≫ x ≫ y) → LeftDiv s (c ≫ x) :=
  Iff.rfl

theorem IsGreedyPair.leftDiv_of_leftDiv_comp {S : MorphismProperty C} {X Y Z U : C}
    {x : X ⟶ Y} {y : Y ⟶ Z} (h : IsGreedyPair S x y) {s : X ⟶ U} (hs : S s)
    (hdiv : LeftDiv s (x ≫ y)) : LeftDiv s x := by
  simpa using h (𝟙 X) s hs (by simpa using hdiv)

/-- A path `p` in `C` is `S`-greedy if every consecutive pair of edges in `p` is `S`-greedy. -/
def IsGreedyPath (S : MorphismProperty C) {X : C} : ∀ {Y : C}, Quiver.Path X Y → Prop
  | _, .nil => True
  | _, .cons .nil _ => True
  | _, .cons (.cons p x) y => IsGreedyPath S (p.cons x) ∧ IsGreedyPair S x y

theorem isGreedyPath_nil_def (S : MorphismProperty C) (X : C) :
    IsGreedyPath S (.nil : Quiver.Path X X) ↔ True := Iff.rfl

@[simp] theorem isGreedyPath_nil (S : MorphismProperty C) (X : C) :
    IsGreedyPath S (.nil : Quiver.Path X X) := trivial

theorem isGreedyPath_cons_nil_def (S : MorphismProperty C) {X Y : C} (x : X ⟶ Y) :
    IsGreedyPath S (Quiver.Path.nil.cons x) ↔ True := Iff.rfl

@[simp] theorem isGreedyPath_cons_nil (S : MorphismProperty C) {X Y : C} (x : X ⟶ Y) :
    IsGreedyPath S (Quiver.Path.nil.cons x) := trivial

theorem isGreedyPath_cons_cons_def (S : MorphismProperty C) {X Y Z W : C} (p : Quiver.Path X Y)
    (x : Y ⟶ Z) (y : Z ⟶ W) :
    IsGreedyPath S ((p.cons x).cons y) ↔ IsGreedyPath S (p.cons x) ∧ IsGreedyPair S x y := Iff.rfl

@[simp, grind =] theorem isGreedyPath_cons_cons (S : MorphismProperty C) {X Y Z W : C}
    (p : Quiver.Path X Y) (x : Y ⟶ Z) (y : Z ⟶ W) :
    IsGreedyPath S ((p.cons x).cons y) ↔ IsGreedyPath S (p.cons x) ∧ IsGreedyPair S x y := Iff.rfl

theorem isGreedyPath_toPath (S : MorphismProperty C) {X Y : C} (x : X ⟶ Y) :
    IsGreedyPath S x.toPath := trivial

/-- Along an `S`-greedy path `x.toPath.comp q`, any `s` with `S s` left-dividing
`c ≫ composePath (x.toPath.comp q)` already left-divides `c ≫ x`. -/
theorem IsGreedyPath.leftDiv_first {S : MorphismProperty C} {W U X Y Z : C}
    {x : X ⟶ Y} {q : Quiver.Path Y Z} (hg : IsGreedyPath S (x.toPath.comp q))
    (c : W ⟶ X) {s : W ⟶ U} (hs : S s)
    (hdiv : LeftDiv s (c ≫ composePath (x.toPath.comp q))) : LeftDiv s (c ≫ x) := by
  induction q with
  | nil => simpa [composePath_toPath] using hdiv
  | cons q y ih =>
    rw [Quiver.Path.comp_cons] at hg hdiv
    have hne : (x.toPath.comp q).length ≠ 0 := by simp [Quiver.Hom.toPath]
    obtain ⟨V, r, z, hrz⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons (x.toPath.comp q)).mp hne
    rw [hrz, isGreedyPath_cons_cons] at hg
    refine ih (hrz ▸ hg.1) ?_
    rw [hrz, composePath_cons]
    have hdiv' : LeftDiv s ((c ≫ composePath r) ≫ z ≫ y) := by
      simpa [hrz, composePath_cons, Category.assoc] using hdiv
    simpa [Category.assoc] using hg.2 (c ≫ composePath r) s hs hdiv'

/-- Prepending `x` to a nonempty path `y.toPath.comp r` preserves `IsGreedyPath S` iff `(x, y)` is
`S`-greedy and `y.toPath.comp r` is `S`-greedy. -/
theorem isGreedyPath_toPath_comp_toPath_comp {S : MorphismProperty C} {X Y Z W : C}
    (x : X ⟶ Y) (y : Y ⟶ Z) (r : Quiver.Path Z W) :
    IsGreedyPath S (x.toPath.comp (y.toPath.comp r)) ↔
      IsGreedyPair S x y ∧ IsGreedyPath S (y.toPath.comp r) := by
  induction r with
  | nil => simp [Quiver.Hom.toPath]
  | cons r z ih =>
    have hne : (y.toPath.comp r).length ≠ 0 := by simp [Quiver.Hom.toPath]
    obtain ⟨V, u, w, huw⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons (y.toPath.comp r)).mp hne
    have hcomp : x.toPath.comp (y.toPath.comp (r.cons z)) = ((x.toPath.comp u).cons w).cons z := by
      simp only [Quiver.Path.comp_cons, huw]
    rw [hcomp, isGreedyPath_cons_cons, ← Quiver.Path.comp_cons, ← huw, ih,
      Quiver.Path.comp_cons, huw, isGreedyPath_cons_cons, and_assoc]

/-- A path `p` in `C` is `S`-normal if it is `S`-greedy and every edge of `p` lies in `sharp S`. -/
def IsNormalPath (S : MorphismProperty C) {X Y : C} (p : Quiver.Path X Y) : Prop :=
  IsGreedyPath S p ∧ PathAll (sharp S) p

theorem isNormalPath_def (S : MorphismProperty C) {X Y : C} (p : Quiver.Path X Y) :
    IsNormalPath S p ↔ IsGreedyPath S p ∧ PathAll (sharp S) p := Iff.rfl

@[simp, grind =] theorem isNormalPath_iff (S : MorphismProperty C) {X Y : C}
    (p : Quiver.Path X Y) : IsNormalPath S p ↔ IsGreedyPath S p ∧ PathAll (sharp S) p := Iff.rfl

/-- A morphism property `S` is a Garside family for `C` if every morphism `f` in `C` admits an
`S`-normal path decomposition `composePath p = f`. -/
def IsGarsideFamily (S : MorphismProperty C) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ p : Quiver.Path X Y, IsNormalPath S p ∧ composePath p = f

theorem isGarsideFamily_def (S : MorphismProperty C) :
    IsGarsideFamily S ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ p : Quiver.Path X Y, IsNormalPath S p ∧ composePath p = f :=
  Iff.rfl

@[simp, grind =] theorem isGarsideFamily_iff (S : MorphismProperty C) :
    IsGarsideFamily S ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ p : Quiver.Path X Y, IsNormalPath S p ∧ composePath p = f :=
  Iff.rfl

/-- If `S` is a Garside family for `C`, then `sharp S` generates `C`. -/
theorem IsGarsideFamily.isGenerating_sharp {S : MorphismProperty C} (hS : IsGarsideFamily S) :
    IsGenerating (sharp S) :=
  fun _ _ f ↦ let ⟨p, hp, hf⟩ := hS f; ⟨p, hp.2, hf⟩

end GarsideFamilies

/-! ### Section 2: Right-LCM and Right-Complement Closures -/

section Closures

variable {C : Type u} [Category.{v} C]

/-- A morphism property `E` is closed under binary right-lcms if whenever `E f`, `E g`, and
`IsRightLcm f g m`, one has `E m`. -/
def IsClosedUnderRightLcm (E : MorphismProperty C) : Prop :=
  ∀ ⦃X Y Z W : C⦄ (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W), E f → E g → IsRightLcm f g m → E m

theorem isClosedUnderRightLcm_def (E : MorphismProperty C) :
    IsClosedUnderRightLcm E ↔
      ∀ ⦃X Y Z W : C⦄ (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W),
        E f → E g → IsRightLcm f g m → E m := Iff.rfl

@[simp, grind =] theorem isClosedUnderRightLcm_iff (E : MorphismProperty C) :
    IsClosedUnderRightLcm E ↔
      ∀ ⦃X Y Z W : C⦄ (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W),
        E f → E g → IsRightLcm f g m → E m := Iff.rfl

/-- Every morphism property closed under binary right-lcms is `=^×`-closed. -/
theorem IsClosedUnderRightLcm.isRightIsoClosed {E : MorphismProperty C}
    (hE : IsClosedUnderRightLcm E) : IsRightIsoClosed E := by
  intro X Y Z f g hf hfg
  rw [rightIsoEquiv_iff] at hfg
  obtain ⟨e, he⟩ := hfg; dsimp at e he; subst he
  refine hE f f (f ≫ e.hom) hf hf ?_
  rw [isRightLcm_iff]
  exact ⟨⟨leftDiv_comp_right f e.hom, leftDiv_comp_right f e.hom⟩, fun W' m' hm' ↦ by
    obtain ⟨u, rfl⟩ := hm'.1; exact ⟨e.inv ≫ u, by simp⟩⟩

/-- Every morphism property containing identities and closed under binary right-lcms contains all
isomorphisms. -/
theorem IsClosedUnderRightLcm.of_isIso {E : MorphismProperty C} (hE : IsClosedUnderRightLcm E)
    (hid : ∀ X : C, E (𝟙 X)) {X Y : C} (e : X ⟶ Y) [IsIso e] : E e := by
  refine hE (𝟙 X) (𝟙 X) e (hid X) (hid X) ?_
  rw [isRightLcm_iff]
  exact ⟨⟨leftDiv_id_left e, leftDiv_id_left e⟩, fun _ m' _ ↦ leftDiv_of_isIso e m'⟩

/-- A morphism property `E` is closed under right complementation if whenever `E f`, `E g`, and
`IsRightCompl f g h`, one has `E h`. -/
def IsClosedUnderRightCompl (E : MorphismProperty C) : Prop :=
  ∀ ⦃X Y Z W : C⦄ (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W), E f → E g → IsRightCompl f g h → E h

theorem isClosedUnderRightCompl_def (E : MorphismProperty C) :
    IsClosedUnderRightCompl E ↔
      ∀ ⦃X Y Z W : C⦄ (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W),
        E f → E g → IsRightCompl f g h → E h := Iff.rfl

@[simp, grind =] theorem isClosedUnderRightCompl_iff (E : MorphismProperty C) :
    IsClosedUnderRightCompl E ↔
      ∀ ⦃X Y Z W : C⦄ (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W),
        E f → E g → IsRightCompl f g h → E h := Iff.rfl

/-- Closure of `S ∪ {𝟙}` under binary right-lcms and right complementation. -/
def rightLcmComplClosure (S : MorphismProperty C) : MorphismProperty C :=
  sInf {E : MorphismProperty C |
    S ≤ E ∧ (∀ X : C, E (𝟙 X)) ∧ IsClosedUnderRightLcm E ∧ IsClosedUnderRightCompl E}

theorem rightLcmComplClosure_def (S : MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    rightLcmComplClosure S f ↔
      ∀ E : MorphismProperty C,
        S ≤ E ∧ (∀ Z : C, E (𝟙 Z)) ∧ IsClosedUnderRightLcm E ∧ IsClosedUnderRightCompl E → E f :=
  MorphismProperty.sInf_iff _ f

@[simp, grind =] theorem rightLcmComplClosure_iff (S : MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    rightLcmComplClosure S f ↔
      ∀ E : MorphismProperty C,
        S ≤ E ∧ (∀ Z : C, E (𝟙 Z)) ∧ IsClosedUnderRightLcm E ∧ IsClosedUnderRightCompl E → E f :=
  rightLcmComplClosure_def S f

theorem le_rightLcmComplClosure (S : MorphismProperty C) : S ≤ rightLcmComplClosure S :=
  fun _ _ f hf ↦ (rightLcmComplClosure_iff S f).mpr fun _ hE ↦ hE.1 f hf

theorem rightLcmComplClosure_id (S : MorphismProperty C) (X : C) :
    rightLcmComplClosure S (𝟙 X) :=
  (rightLcmComplClosure_iff S (𝟙 X)).mpr fun _ hE ↦ hE.2.1 X

theorem isClosedUnderRightLcm_rightLcmComplClosure (S : MorphismProperty C) :
    IsClosedUnderRightLcm (rightLcmComplClosure S) :=
  fun _ _ _ _ f g m hf hg hm ↦ (rightLcmComplClosure_iff S m).mpr fun E hE ↦
    hE.2.2.1 f g m ((rightLcmComplClosure_iff S f).mp hf E hE)
      ((rightLcmComplClosure_iff S g).mp hg E hE) hm

theorem isClosedUnderRightCompl_rightLcmComplClosure (S : MorphismProperty C) :
    IsClosedUnderRightCompl (rightLcmComplClosure S) :=
  fun _ _ _ _ f g h hf hg hh ↦ (rightLcmComplClosure_iff S h).mpr fun E hE ↦
    hE.2.2.2 f g h ((rightLcmComplClosure_iff S f).mp hf E hE)
      ((rightLcmComplClosure_iff S g).mp hg E hE) hh

theorem rightLcmComplClosure_le_of_closed {S E : MorphismProperty C} (hSE : S ≤ E)
    (hid : ∀ X : C, E (𝟙 X)) (hlcm : IsClosedUnderRightLcm E) (hcompl : IsClosedUnderRightCompl E) :
    rightLcmComplClosure S ≤ E :=
  sInf_le ⟨hSE, hid, hlcm, hcompl⟩

/-- Closure of `S ∪ {𝟙}` under binary right-lcms. -/
def rightLcmClosure (S : MorphismProperty C) : MorphismProperty C :=
  sInf {E : MorphismProperty C | S ≤ E ∧ (∀ X : C, E (𝟙 X)) ∧ IsClosedUnderRightLcm E}

theorem rightLcmClosure_def (S : MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    rightLcmClosure S f ↔
      ∀ E : MorphismProperty C,
        S ≤ E ∧ (∀ Z : C, E (𝟙 Z)) ∧ IsClosedUnderRightLcm E → E f :=
  MorphismProperty.sInf_iff _ f

@[simp, grind =] theorem rightLcmClosure_iff (S : MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    rightLcmClosure S f ↔
      ∀ E : MorphismProperty C,
        S ≤ E ∧ (∀ Z : C, E (𝟙 Z)) ∧ IsClosedUnderRightLcm E → E f :=
  rightLcmClosure_def S f

theorem le_rightLcmClosure (S : MorphismProperty C) : S ≤ rightLcmClosure S :=
  fun _ _ f hf ↦ (rightLcmClosure_iff S f).mpr fun _ hE ↦ hE.1 f hf

theorem rightLcmClosure_id (S : MorphismProperty C) (X : C) : rightLcmClosure S (𝟙 X) :=
  (rightLcmClosure_iff S (𝟙 X)).mpr fun _ hE ↦ hE.2.1 X

theorem isClosedUnderRightLcm_rightLcmClosure (S : MorphismProperty C) :
    IsClosedUnderRightLcm (rightLcmClosure S) :=
  fun _ _ _ _ f g m hf hg hm ↦ (rightLcmClosure_iff S m).mpr fun E hE ↦
    hE.2.2 f g m ((rightLcmClosure_iff S f).mp hf E hE)
      ((rightLcmClosure_iff S g).mp hg E hE) hm

theorem rightLcmClosure_le_of_closed {S E : MorphismProperty C} (hSE : S ≤ E)
    (hid : ∀ X : C, E (𝟙 X)) (hlcm : IsClosedUnderRightLcm E) : rightLcmClosure S ≤ E :=
  sInf_le ⟨hSE, hid, hlcm⟩

theorem rightLcmClosure_le_rightLcmComplClosure (S : MorphismProperty C) :
    rightLcmClosure S ≤ rightLcmComplClosure S :=
  rightLcmClosure_le_of_closed (le_rightLcmComplClosure S) (rightLcmComplClosure_id S)
    (isClosedUnderRightLcm_rightLcmComplClosure S)

/-- In a left-cancellative category, every `=^×`-closed Garside family containing identities is
closed under binary right-lcms. -/
theorem IsGarsideFamily.isClosedUnderRightLcm [IsLeftCancellative C] {G : MorphismProperty C}
    (hG : IsGarsideFamily G) (hGiso : IsRightIsoClosed G) (hGid : ∀ X : C, G (𝟙 X)) :
    IsClosedUnderRightLcm G := by
  have hsharp : sharp G = G := sharp_eq_self_of_isRightIsoClosed hGiso hGid
  intro X Y Z W f g m hf hg hm
  obtain ⟨p, ⟨hgp, hap⟩, hpm⟩ := hG m
  by_cases hlen : p.length = 0
  · obtain rfl := Quiver.Path.eq_of_length_zero p hlen
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p hlen
    rw [composePath_nil] at hpm
    exact hpm ▸ hGid X
  · obtain ⟨X₁, x₁, q, rfl, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp p).mp hlen
    rw [hsharp, pathAll_comp, pathAll_toPath] at hap
    have hfx₁ : LeftDiv f x₁ := by
      simpa using hgp.leftDiv_first (𝟙 X) hf (by simpa [hpm] using hm.1.1)
    have hgx₁ : LeftDiv g x₁ := by
      simpa using hgp.leftDiv_first (𝟙 X) hg (by simpa [hpm] using hm.1.2)
    obtain ⟨v, hv⟩ := hm.2 x₁ ⟨hfx₁, hgx₁⟩
    have hx₁m : x₁ ≫ composePath q = m := by simpa [composePath_comp, composePath_toPath] using hpm
    have huv : composePath q ≫ v = 𝟙 X₁ := IsLeftCancellative.cancel_left x₁
      (by rw [← Category.assoc, hx₁m, hv, Category.comp_id])
    have ⟨hiso, _⟩ := isIso_and_isIso_of_comp_eq_id huv
    exact hGiso x₁ m hap.1 ((rightIsoEquiv_iff _ _).mpr ⟨@asIso C _ _ _ (composePath q) hiso, hx₁m⟩)

/-- In a left-cancellative category, every `=^×`-closed Garside family containing identities is
closed under right complementation. -/
theorem IsGarsideFamily.isClosedUnderRightCompl [IsLeftCancellative C] {G : MorphismProperty C}
    (hG : IsGarsideFamily G) (hGiso : IsRightIsoClosed G) (hGid : ∀ X : C, G (𝟙 X)) :
    IsClosedUnderRightCompl G := by
  have hlcm : IsClosedUnderRightLcm G := hG.isClosedUnderRightLcm hGiso hGid
  have hsharp : sharp G = G := sharp_eq_self_of_isRightIsoClosed hGiso hGid
  intro X Y Z W f g h hf hg hh
  have hfh : G (f ≫ h) := hlcm f g (f ≫ h) hf hg (isRightCompl_iff f g h |>.mp hh)
  obtain ⟨p, ⟨hgp, hap⟩, hph⟩ := hG h
  by_cases hlen : p.length = 0
  · obtain rfl := Quiver.Path.eq_of_length_zero p hlen
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p hlen
    rw [composePath_nil] at hph
    exact hph ▸ hGid Y
  · obtain ⟨Y₁, y₁, q, rfl, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp p).mp hlen
    rw [hsharp, pathAll_comp, pathAll_toPath] at hap
    obtain ⟨v, hv⟩ := hgp.leftDiv_first f hfh (by rw [hph]; exact leftDiv_refl (f ≫ h))
    have hhy₁ : h ≫ v = y₁ := IsLeftCancellative.cancel_left f (by rw [← Category.assoc, hv])
    have hy₁h : y₁ ≫ composePath q = h := by simpa [composePath_comp, composePath_toPath] using hph
    have huv : composePath q ≫ v = 𝟙 Y₁ := IsLeftCancellative.cancel_left y₁
      (by rw [← Category.assoc, hy₁h, hhy₁, Category.comp_id])
    have ⟨hiso, _⟩ := isIso_and_isIso_of_comp_eq_id huv
    exact hGiso y₁ h hap.1 ((rightIsoEquiv_iff _ _).mpr ⟨@asIso C _ _ _ (composePath q) hiso, hy₁h⟩)

/-- Minimality of `rightLcmComplClosure S`: in a left-cancellative category, every `=^×`-closed
Garside family containing `S` and all identities contains `rightLcmComplClosure S`. -/
theorem rightLcmComplClosure_le [IsLeftCancellative C] {S G : MorphismProperty C}
    (hG : IsGarsideFamily G) (hGiso : IsRightIsoClosed G) (hSG : S ≤ G)
    (hGid : ∀ X : C, G (𝟙 X)) : rightLcmComplClosure S ≤ G :=
  rightLcmComplClosure_le_of_closed hSG hGid (hG.isClosedUnderRightLcm hGiso hGid)
    (hG.isClosedUnderRightCompl hGiso hGid)

private lemma exists_nonIso_leftDiv_of_pathAll [HasNoNontrivialIso C] {S : MorphismProperty C}
    {X Y : C} (p : Quiver.Path X Y) (hp : PathAll S p) (hni : ¬ IsIso (composePath p)) :
    ∃ (Z : C) (a : X ⟶ Z), S a ∧ ¬ IsIso a ∧ LeftDiv a (composePath p) := by
  generalize hlen : p.length = n
  induction n generalizing X with
  | zero =>
    obtain rfl := Quiver.Path.eq_of_length_zero p hlen
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p hlen
    exact (hni (by rw [composePath_nil]; infer_instance)).elim
  | succ n ih =>
    obtain ⟨X₁, a, q, hqlen, rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p hlen
    rw [pathAll_comp, pathAll_toPath] at hp
    by_cases ha : IsIso a
    · have hX₁ : X₁ = X := @HasNoNontrivialIso.obj_eq_of_isIso C _ _ X X₁ a ha
      subst hX₁
      have haid : a = 𝟙 X₁ := @HasNoNontrivialIso.hom_eq_id_of_isIso C _ _ X₁ a ha
      have hcomp : composePath (a.toPath.comp q) = composePath q := by
        rw [composePath_comp, composePath_toPath, haid, Category.id_comp]
      rw [hcomp] at hni ⊢
      exact ih q hp.2 hni hqlen
    · exact ⟨X₁, a, hp.1, ha, composePath q, by rw [composePath_comp, composePath_toPath]⟩

private lemma exists_rightCompl_of_pathAll [IsLeftCancellative C] [HasUniqueCondRightLcms C]
    {E : MorphismProperty C} (hcompl : IsClosedUnderRightCompl E) {W X U V : C}
    (p : Quiver.Path W X) (hp : PathAll E p) {s : W ⟶ U} (hs : E s) {m : W ⟶ V}
    (hm : IsCommonRightMultiple (composePath p) s m) :
    ∃ (U' : C) (s' : X ⟶ U'), E s' ∧ IsRightCompl (composePath p) s s' := by
  induction p with
  | nil => exact ⟨U, s, hs, by rw [composePath_nil]; exact isRightCompl_id_left s⟩
  | cons q e ih =>
    rw [pathAll_cons] at hp
    rw [composePath_cons] at hm ⊢
    obtain ⟨k, hk⟩ := hm.1
    have hmq : IsCommonRightMultiple (composePath q) s m :=
      ⟨⟨e ≫ k, by rw [← Category.assoc, hk]⟩, hm.2⟩
    obtain ⟨U₁, s₁, hs₁, hcs₁⟩ := ih hp.1 hmq
    obtain ⟨w, hw⟩ := (isRightCompl_iff _ _ _ |>.mp hcs₁).2 m hmq
    have hek : s₁ ≫ w = e ≫ k := IsLeftCancellative.cancel_left (composePath q)
      (by rw [← Category.assoc, hw, ← Category.assoc, hk])
    obtain ⟨c₂, hc₂, -⟩ := existsUnique_isRightCompl e s₁ (e ≫ k)
      ⟨leftDiv_comp_right e k, ⟨w, hek⟩⟩
    exact ⟨c₂.1, c₂.2, hcompl e s₁ c₂.2 hp.2 hs₁ hc₂, isRightCompl_comp_left hcs₁ hc₂⟩

private lemma exists_max_leftDiv_of_closed [IsLeftCancellative C] [IsRightNoetherian C]
    [HasUniqueCondRightLcms C] {S E : MorphismProperty C} (hgen : IsGenerating S) (hSE : S ≤ E)
    (hid : ∀ X : C, E (𝟙 X)) (hlcm : IsClosedUnderRightLcm E) {X Y : C} (f : X ⟶ Y)
    (hf : ¬ IsIso f) :
    ∃ (Z₀ : C) (s₀ : X ⟶ Z₀) (q₀ : Z₀ ⟶ Y),
      E s₀ ∧ s₀ ≫ q₀ = f ∧
      (∀ ⦃Z : C⦄ (s : X ⟶ Z), E s → LeftDiv s f → LeftDiv s s₀) ∧
      TotalProperRightDiv (Quiver.Total.mk Z₀ Y q₀) (Quiver.Total.mk X Y f) := by
  have : HasNoNontrivialIso C :=
    (hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso.mp inferInstance).2
  let Qset : Set (Quiver.Total C) :=
    {t | ∃ (hr : t.right = Y) (s : X ⟶ t.left), E s ∧ s ≫ t.hom ≫ eqToHom hr = f}
  have hne : Qset.Nonempty := ⟨Quiver.Total.mk X Y f, rfl, 𝟙 X, hid X, by simp⟩
  obtain ⟨⟨Z₀, Y₀, q₀⟩, ⟨hr₀, s₀, hs₀, hsq₀⟩, hmin⟩ :=
    IsRightNoetherian.wf_rightDiv.has_min Qset hne
  dsimp at hr₀ s₀ hs₀ hsq₀; subst hr₀
  rw [eqToHom_refl, Category.comp_id] at hsq₀
  have hmax : ∀ ⦃Z : C⦄ (s : X ⟶ Z), E s → LeftDiv s f → LeftDiv s s₀ := by
    intro Z s hs hsf
    have hcm : IsCommonRightMultiple s₀ s f := ⟨⟨q₀, hsq₀⟩, hsf⟩
    obtain ⟨⟨W, m⟩, hm, -⟩ := HasUniqueCondRightLcms.existsUnique_isRightLcm s₀ s f hcm
    dsimp at hm
    have hEm : E m := hlcm s₀ s m hs₀ hs hm
    obtain ⟨q₁, hmq₁⟩ := hm.2 f hcm
    obtain ⟨w, hsw⟩ := hm.1.1
    have hwq : w ≫ q₁ = q₀ := IsLeftCancellative.cancel_left s₀
      (by rw [← Category.assoc, hsw, hmq₁, hsq₀])
    have hwIso : IsIso w := by
      by_contra hnw
      exact hmin (Quiver.Total.mk W Y₀ q₁)
        ⟨rfl, m, hEm, by simpa using hmq₁⟩ ⟨rfl, w, by simpa using hwq, hnw⟩
    have hWZ : W = Z₀ := HasNoNontrivialIso.obj_eq_of_isIso w; subst hWZ
    rw [HasNoNontrivialIso.hom_eq_id_of_isIso w, Category.comp_id] at hsw
    exact hsw ▸ hm.1.2
  obtain ⟨pf, hpf, hpf_eq⟩ := hgen f
  obtain ⟨Z₁, a, ha, ha_ni, haf⟩ := exists_nonIso_leftDiv_of_pathAll pf hpf (hpf_eq.symm ▸ hf)
  obtain ⟨u, hau⟩ := hmax a (hSE a ha) (hpf_eq ▸ haf)
  have hs₀_ni : ¬ IsIso s₀ := by
    intro hs₀_iso
    have hZX : Z₀ = X := @HasNoNontrivialIso.obj_eq_of_isIso C _ _ X Z₀ s₀ hs₀_iso; subst hZX
    rw [@HasNoNontrivialIso.hom_eq_id_of_isIso C _ _ Z₀ s₀ hs₀_iso] at hau
    exact ha_ni (isIso_and_isIso_of_comp_eq_id hau).1
  exact ⟨Z₀, s₀, q₀, hs₀, hsq₀, hmax, rfl, s₀, by simpa using hsq₀, hs₀_ni⟩

/-- In a left-cancellative, right-Noetherian category admitting unique conditional right-lcms, for
any generating morphism property `S`, `rightLcmComplClosure S` is a Garside family for `C`. -/
theorem isGarsideFamily_rightLcmComplClosure [IsLeftCancellative C] [IsRightNoetherian C]
    [HasUniqueCondRightLcms C] {S : MorphismProperty C} (hgen : IsGenerating S) :
    IsGarsideFamily (rightLcmComplClosure S) := by
  have : HasNoNontrivialIso C :=
    (hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso.mp inferInstance).2
  let E := rightLcmComplClosure S
  have hSE : S ≤ E := le_rightLcmComplClosure S
  have hid : ∀ X : C, E (𝟙 X) := rightLcmComplClosure_id S
  have hlcm : IsClosedUnderRightLcm E := isClosedUnderRightLcm_rightLcmComplClosure S
  have hcompl : IsClosedUnderRightCompl E := isClosedUnderRightCompl_rightLcmComplClosure S
  have hgenE : IsGenerating E := hgen.mono hSE
  suffices hall : ∀ t : Quiver.Total C,
      ∃ p : Quiver.Path t.left t.right, IsNormalPath E p ∧ composePath p = t.hom by
    intro X Y f; exact hall (Quiver.Total.mk X Y f)
  intro t
  refine IsRightNoetherian.wf_rightDiv.induction
    (C := fun t : Quiver.Total C ↦
      ∃ p : Quiver.Path t.left t.right, IsNormalPath E p ∧ composePath p = t.hom)
    t fun x ih ↦ ?_
  rcases x with ⟨X, Y, f⟩
  dsimp at ih ⊢
  by_cases hf : IsIso f
  · have hYX : Y = X := @HasNoNontrivialIso.obj_eq_of_isIso C _ _ X Y f hf; subst hYX
    rw [@HasNoNontrivialIso.hom_eq_id_of_isIso C _ _ Y f hf]
    exact ⟨.nil, ⟨trivial, trivial⟩, rfl⟩
  · obtain ⟨Z₀, s₀, q₀, hs₀, hsq₀, hmax, hprop⟩ :=
      exists_max_leftDiv_of_closed hgen hSE hid hlcm f hf
    obtain ⟨p₀, ⟨hgp₀, hap₀⟩, hp₀⟩ := ih (Quiver.Total.mk Z₀ Y q₀) hprop
    dsimp at p₀ hgp₀ hap₀ hp₀
    refine ⟨s₀.toPath.comp p₀, ⟨?_, ?_⟩, ?_⟩
    · by_cases hlen : p₀.length = 0
      · obtain rfl := Quiver.Path.eq_of_length_zero p₀ hlen
        obtain rfl := Quiver.Path.eq_nil_of_length_zero p₀ hlen
        exact isGreedyPath_toPath E s₀
      · obtain ⟨Z₁, s₁, r₀, rfl, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp p₀).mp hlen
        rw [isGreedyPath_toPath_comp_toPath_comp]
        refine ⟨fun W U c s hs hdiv ↦ ?_, hgp₀⟩
        obtain ⟨pc, hpc, rfl⟩ := hgenE c
        obtain ⟨U', s', hs', hcs'⟩ := exists_rightCompl_of_pathAll hcompl pc hpc hs
          ⟨leftDiv_comp_right (composePath pc) (s₀ ≫ s₁), hdiv⟩
        obtain ⟨w, hw⟩ := (isRightCompl_iff _ _ _ |>.mp hcs').2
          (composePath pc ≫ s₀ ≫ s₁) ⟨leftDiv_comp_right _ _, hdiv⟩
        have hs'div : LeftDiv s' (s₀ ≫ s₁) :=
          ⟨w, IsLeftCancellative.cancel_left (composePath pc) (by rw [← Category.assoc, hw])⟩
        have hs₁q₀ : LeftDiv s₁ q₀ :=
          ⟨composePath r₀, by simpa [composePath_comp, composePath_toPath] using hp₀⟩
        have hs'f : LeftDiv s' f := leftDiv_trans hs'div
          (let ⟨k, hk⟩ := hs₁q₀; ⟨k, by rw [Category.assoc, hk, hsq₀]⟩)
        obtain ⟨v, hv⟩ := hmax s' hs' hs'f
        exact leftDiv_trans (isRightCompl_iff _ _ _ |>.mp hcs').1.2
          ⟨v, by rw [Category.assoc, hv]⟩
    · rw [pathAll_comp, pathAll_toPath]; exact ⟨le_sharp E s₀ hs₀, hap₀⟩
    · rw [composePath_comp, composePath_toPath, hp₀, hsq₀]

private inductive RightLcmRank (S : MorphismProperty C) : ℕ → MorphismProperty C where
  | base {X Y : C} {s : X ⟶ Y} (hs : S s) : RightLcmRank S 0 s
  | id (X : C) : RightLcmRank S 0 (𝟙 X)
  | step {n : ℕ} {X Y Z W : C} {f : X ⟶ Y} {g : X ⟶ Z} {m : X ⟶ W}
      (hf : RightLcmRank S n f) (hg : RightLcmRank S n g) (hm : IsRightLcm f g m) :
      RightLcmRank S (n + 1) m

private lemma RightLcmRank.mono {S : MorphismProperty C} {m n : ℕ} (hmn : m ≤ n) {X Y : C}
    {f : X ⟶ Y} (hf : RightLcmRank S m f) : RightLcmRank S n f := by
  induction hmn with
  | refl => exact hf
  | step _ ih =>
    exact RightLcmRank.step ih ih ⟨⟨leftDiv_refl f, leftDiv_refl f⟩, fun _ _ h ↦ h.1⟩

private lemma rightLcmClosure_iff_exists_rank {S : MorphismProperty C} {X Y : C} (f : X ⟶ Y) :
    rightLcmClosure S f ↔ ∃ n : ℕ, RightLcmRank S n f := by
  constructor
  · intro hf
    let E : MorphismProperty C := fun _ _ g ↦ ∃ n : ℕ, RightLcmRank S n g
    refine (rightLcmClosure_iff S f).mp hf E ⟨fun _ _ s hs ↦ ⟨0, .base hs⟩,
      fun Z ↦ ⟨0, .id Z⟩, fun _ _ _ _ u v m ⟨n₁, hu⟩ ⟨n₂, hv⟩ hm ↦ ?_⟩
    exact ⟨max n₁ n₂ + 1, .step (hu.mono (Nat.le_max_left n₁ n₂))
      (hv.mono (Nat.le_max_right n₁ n₂)) hm⟩
  · rintro ⟨n, h⟩
    induction h with
    | base hs => exact le_rightLcmClosure S _ hs
    | id Z => exact rightLcmClosure_id S Z
    | step _ _ hm ihf ihg => exact isClosedUnderRightLcm_rightLcmClosure S _ _ _ ihf ihg hm

private lemma rightLcmRank_compl_gen [IsLeftCancellative C] [HasUniqueCondRightLcms C]
    {S : MorphismProperty C}
    (hS : ∀ ⦃X Y Z W : C⦄ (x : X ⟶ Y) (y : X ⟶ Z) (h : Y ⟶ W),
      S x → S y → IsRightCompl x y h → IsIso h ∨ S h)
    {n : ℕ} {X Y Z W : C} {g : X ⟶ Z} (hg : RightLcmRank S n g) {x : X ⟶ Y} {h : Y ⟶ W}
    (hx : S x) (hh : IsRightCompl x g h) :
    RightLcmRank S n h := by
  have : HasNoNontrivialIso C :=
    (hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso.mp inferInstance).2
  induction hg generalizing Y W with
  | base hy =>
    rcases hS x _ h hx hy hh with hi | hSh
    · have hWY : W = Y := @HasNoNontrivialIso.obj_eq_of_isIso C _ _ Y W h hi; subst hWY
      rw [@HasNoNontrivialIso.hom_eq_id_of_isIso C _ _ W h hi]; exact .id W
    · exact .base hSh
  | id _ =>
    have heq := IsRightCompl.unique (h₁ := Quiver.Star.mk h) (h₂ := Quiver.Star.mk (𝟙 Y))
      hh (isRightCompl_id_right x)
    obtain rfl : W = Y := congrArg Sigma.fst heq
    rw [eq_of_heq (Sigma.mk.inj heq).2]; exact .id W
  | @step k _ Y₁ Y₂ V g₁ g₂ m _ _ hm ih₁ ih₂ =>
    have hm_div : LeftDiv m (x ≫ h) := (isRightCompl_iff x m h |>.mp hh).1.2
    have hcm₁ : IsCommonRightMultiple x g₁ (x ≫ h) :=
      ⟨leftDiv_comp_right x h, leftDiv_trans hm.1.1 hm_div⟩
    have hcm₂ : IsCommonRightMultiple x g₂ (x ≫ h) :=
      ⟨leftDiv_comp_right x h, leftDiv_trans hm.1.2 hm_div⟩
    obtain ⟨⟨W₁, h₁⟩, hh₁, -⟩ := existsUnique_isRightCompl x g₁ (x ≫ h) hcm₁
    obtain ⟨⟨W₂, h₂⟩, hh₂, -⟩ := existsUnique_isRightCompl x g₂ (x ≫ h) hcm₂
    dsimp at hh₁ hh₂
    obtain ⟨u₁, hu₁⟩ := (isRightCompl_iff x g₁ h₁ |>.mp hh₁).2 (x ≫ h) hcm₁
    obtain ⟨u₂, hu₂⟩ := (isRightCompl_iff x g₂ h₂ |>.mp hh₂).2 (x ≫ h) hcm₂
    have hcmh : IsCommonRightMultiple h₁ h₂ h :=
      ⟨⟨u₁, IsLeftCancellative.cancel_left x (by rw [← Category.assoc, hu₁])⟩,
       ⟨u₂, IsLeftCancellative.cancel_left x (by rw [← Category.assoc, hu₂])⟩⟩
    obtain ⟨⟨W₀, h₀⟩, hh₀, -⟩ := HasUniqueCondRightLcms.existsUnique_isRightLcm h₁ h₂ h hcmh
    dsimp at hh₀
    have hcm₀ : IsRightCompl x m h₀ := isRightCompl_rightLcm hm hh₁ hh₂ hh₀
    have heq := IsRightCompl.unique (h₁ := Quiver.Star.mk h) (h₂ := Quiver.Star.mk h₀) hh hcm₀
    obtain rfl : W = W₀ := congrArg Sigma.fst heq
    rw [eq_of_heq (Sigma.mk.inj heq).2]
    exact .step (ih₁ hx hh₁) (ih₂ hx hh₂) hh₀

private lemma rightLcmRank_compl_path [IsLeftCancellative C] [HasUniqueCondRightLcms C]
    {S : MorphismProperty C}
    (hS : ∀ ⦃X Y Z W : C⦄ (x : X ⟶ Y) (y : X ⟶ Z) (h : Y ⟶ W),
      S x → S y → IsRightCompl x y h → IsIso h ∨ S h)
    {n : ℕ} {X Y Z W : C} (p : Quiver.Path X Y) (hp : PathAll S p) {g : X ⟶ Z} {h : Y ⟶ W}
    (hg : RightLcmRank S n g) (hh : IsRightCompl (composePath p) g h) :
    RightLcmRank S n h := by
  have : HasNoNontrivialIso C :=
    (hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso.mp inferInstance).2
  induction p generalizing W with
  | nil =>
    rw [composePath_nil] at hh
    have heq := IsRightCompl.unique (h₁ := Quiver.Star.mk h) (h₂ := Quiver.Star.mk g)
      hh (isRightCompl_id_left g)
    obtain rfl : W = Z := congrArg Sigma.fst heq
    rwa [eq_of_heq (Sigma.mk.inj heq).2]
  | cons q e ih =>
    rw [pathAll_cons] at hp; rw [composePath_cons] at hh
    have hcm₁ : IsCommonRightMultiple (composePath q) g ((composePath q ≫ e) ≫ h) :=
      ⟨⟨e ≫ h, (Category.assoc _ _ _).symm⟩, (isRightCompl_iff _ _ _ |>.mp hh).1.2⟩
    obtain ⟨⟨W₁, h₁⟩, hh₁, -⟩ :=
      existsUnique_isRightCompl (composePath q) g ((composePath q ≫ e) ≫ h) hcm₁
    dsimp at hh₁
    obtain ⟨u, hu⟩ := (isRightCompl_iff _ _ _ |>.mp hh₁).2 ((composePath q ≫ e) ≫ h) hcm₁
    have hcme : IsCommonRightMultiple e h₁ (e ≫ h) :=
      ⟨leftDiv_comp_right e h,
       ⟨u, IsLeftCancellative.cancel_left (composePath q)
         (by rw [← Category.assoc, hu, Category.assoc])⟩⟩
    obtain ⟨⟨W₂, h₂⟩, hh₂, -⟩ := existsUnique_isRightCompl e h₁ (e ≫ h) hcme
    dsimp at hh₂
    have hh_comp : IsRightCompl (composePath q ≫ e) g h₂ := isRightCompl_comp_left hh₁ hh₂
    have heq := IsRightCompl.unique (h₁ := Quiver.Star.mk h) (h₂ := Quiver.Star.mk h₂) hh hh_comp
    obtain rfl : W = W₂ := congrArg Sigma.fst heq
    rw [eq_of_heq (Sigma.mk.inj heq).2]
    exact rightLcmRank_compl_gen hS (ih hp.1 hh₁) hp.2 hh₂

private lemma rightLcmRank_exists_path [IsLeftCancellative C] [HasUniqueCondRightLcms C]
    {S : MorphismProperty C}
    (hS : ∀ ⦃X Y Z W : C⦄ (x : X ⟶ Y) (y : X ⟶ Z) (h : Y ⟶ W),
      S x → S y → IsRightCompl x y h → IsIso h ∨ S h) :
    ∀ (n : ℕ) {X Y : C} {f : X ⟶ Y},
      RightLcmRank S n f → ∃ p : Quiver.Path X Y, PathAll S p ∧ composePath p = f := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X Y f hf
    cases hf with
    | base hs => exact ⟨f.toPath, by simp [hs], composePath_toPath f⟩
    | id Z => exact ⟨.nil, trivial, rfl⟩
    | @step k _ Y₁ Y₂ _ f₁ f₂ m hf₁ hf₂ hm =>
      obtain ⟨p₁, hp₁, rfl⟩ := ih k (Nat.lt_succ_self k) hf₁
      obtain ⟨h, rfl⟩ := hm.1.1
      have hrank : RightLcmRank S k h :=
        rightLcmRank_compl_path hS p₁ hp₁ hf₂ (isRightCompl_iff _ _ _ |>.mpr hm)
      obtain ⟨p₂, hp₂, rfl⟩ := ih k (Nat.lt_succ_self k) hrank
      exact ⟨p₁.comp p₂, (pathAll_comp S p₁ p₂).mpr ⟨hp₁, hp₂⟩, composePath_comp p₁ p₂⟩

/-- In a left-cancellative category admitting unique conditional right-lcms, if every right
complement of two morphisms in `S` is either invertible or in `S`, then `rightLcmClosure S` is
closed under right complementation. -/
theorem isClosedUnderRightCompl_rightLcmClosure [IsLeftCancellative C] [HasUniqueCondRightLcms C]
    {S : MorphismProperty C}
    (hS : ∀ ⦃X Y Z W : C⦄ (x : X ⟶ Y) (y : X ⟶ Z) (h : Y ⟶ W),
      S x → S y → IsRightCompl x y h → IsIso h ∨ S h) :
    IsClosedUnderRightCompl (rightLcmClosure S) := by
  intro X Y Z W f g h hf hg hh
  obtain ⟨n₁, hf₁⟩ := (rightLcmClosure_iff_exists_rank f).mp hf
  obtain ⟨n₂, hg₂⟩ := (rightLcmClosure_iff_exists_rank g).mp hg
  obtain ⟨p, hp, rfl⟩ := rightLcmRank_exists_path hS n₁ hf₁
  exact (rightLcmClosure_iff_exists_rank h).mpr ⟨n₂, rightLcmRank_compl_path hS p hp hg₂ hh⟩

/-- Under single-step right-complement closure of `S` up to isomorphisms, `rightLcmComplClosure S`
coincides with `rightLcmClosure S`. -/
theorem rightLcmComplClosure_eq_rightLcmClosure [IsLeftCancellative C] [HasUniqueCondRightLcms C]
    {S : MorphismProperty C}
    (hS : ∀ ⦃X Y Z W : C⦄ (x : X ⟶ Y) (y : X ⟶ Z) (h : Y ⟶ W),
      S x → S y → IsRightCompl x y h → IsIso h ∨ S h) :
    rightLcmComplClosure S = rightLcmClosure S :=
  le_antisymm
    (rightLcmComplClosure_le_of_closed (le_rightLcmClosure S) (rightLcmClosure_id S)
      (isClosedUnderRightLcm_rightLcmClosure S) (isClosedUnderRightCompl_rightLcmClosure hS))
    (rightLcmClosure_le_rightLcmComplClosure S)

/-- Under single-step right-complement closure of a generating family `S`, `rightLcmClosure S` is
a Garside family for `C`. -/
theorem isGarsideFamily_rightLcmClosure [IsLeftCancellative C] [IsRightNoetherian C]
    [HasUniqueCondRightLcms C] {S : MorphismProperty C} (hgen : IsGenerating S)
    (hS : ∀ ⦃X Y Z W : C⦄ (x : X ⟶ Y) (y : X ⟶ Z) (h : Y ⟶ W),
      S x → S y → IsRightCompl x y h → IsIso h ∨ S h) :
    IsGarsideFamily (rightLcmClosure S) := by
  rw [← rightLcmComplClosure_eq_rightLcmClosure hS]
  exact isGarsideFamily_rightLcmComplClosure hgen

/-- Minimality of `rightLcmClosure S` among `=^×`-closed Garside families containing `S` and
identities. -/
theorem rightLcmClosure_le [IsLeftCancellative C] {S G : MorphismProperty C}
    (hG : IsGarsideFamily G) (hGiso : IsRightIsoClosed G) (hSG : S ≤ G)
    (hGid : ∀ X : C, G (𝟙 X)) : rightLcmClosure S ≤ G :=
  (rightLcmClosure_le_rightLcmComplClosure S).trans (rightLcmComplClosure_le hG hGiso hSG hGid)

end Closures

/-! ### Section 3: Left-LCM Witnesses and Perfect Garside Families -/

section PerfectFamilies

variable {C : Type u} [Category.{v} C]

/-- `IsLeftLcmWitness S θ` states that `θ` is a left-lcm witness on `sharp S`: for co-terminal
morphisms `s, t` in `sharp S`, `θ s t` is defined iff `s` and `t` admit a left-lcm, its entries
lie in `sharp S`, `composePath u.2 ≫ t` and `composePath v.2 ≫ s` agree in `Quiver.Costar Z` as a
left-lcm of `s` and `t`, and `θ s s = some ⟨Y, .nil⟩`. -/
def IsLeftLcmWitness (S : MorphismProperty C)
    (θ : ∀ ⦃Y W Z : C⦄, (Y ⟶ Z) → (W ⟶ Z) → Option (Σ X : C, Quiver.Path X W)) : Prop :=
  (∀ ⦃Y Z : C⦄ (s : Y ⟶ Z), sharp S s → θ s s = some ⟨Y, .nil⟩) ∧
  ∀ ⦃Y W Z : C⦄ (s : Y ⟶ Z) (t : W ⟶ Z), sharp S s → sharp S t →
    ((θ s t).isSome ↔ ∃ (X₀ : C) (m₀ : X₀ ⟶ Z), IsLeftLcm s t m₀) ∧
    ∀ (u : Σ X : C, Quiver.Path X W) (v : Σ X : C, Quiver.Path X Y),
      θ s t = some u → θ t s = some v →
        PathAll (sharp S) u.2 ∧
        Quiver.Costar.mk (composePath u.2 ≫ t) = Quiver.Costar.mk (composePath v.2 ≫ s) ∧
        IsLeftLcm s t (composePath u.2 ≫ t)

theorem isLeftLcmWitness_def (S : MorphismProperty C)
    (θ : ∀ ⦃Y W Z : C⦄, (Y ⟶ Z) → (W ⟶ Z) → Option (Σ X : C, Quiver.Path X W)) :
    IsLeftLcmWitness S θ ↔
      (∀ ⦃Y Z : C⦄ (s : Y ⟶ Z), sharp S s → θ s s = some ⟨Y, .nil⟩) ∧
      ∀ ⦃Y W Z : C⦄ (s : Y ⟶ Z) (t : W ⟶ Z), sharp S s → sharp S t →
        ((θ s t).isSome ↔ ∃ (X₀ : C) (m₀ : X₀ ⟶ Z), IsLeftLcm s t m₀) ∧
        ∀ (u : Σ X : C, Quiver.Path X W) (v : Σ X : C, Quiver.Path X Y),
          θ s t = some u → θ t s = some v →
            PathAll (sharp S) u.2 ∧
            Quiver.Costar.mk (composePath u.2 ≫ t) = Quiver.Costar.mk (composePath v.2 ≫ s) ∧
            IsLeftLcm s t (composePath u.2 ≫ t) := Iff.rfl

@[simp, grind =] theorem isLeftLcmWitness_iff (S : MorphismProperty C)
    (θ : ∀ ⦃Y W Z : C⦄, (Y ⟶ Z) → (W ⟶ Z) → Option (Σ X : C, Quiver.Path X W)) :
    IsLeftLcmWitness S θ ↔
      (∀ ⦃Y Z : C⦄ (s : Y ⟶ Z), sharp S s → θ s s = some ⟨Y, .nil⟩) ∧
      ∀ ⦃Y W Z : C⦄ (s : Y ⟶ Z) (t : W ⟶ Z), sharp S s → sharp S t →
        ((θ s t).isSome ↔ ∃ (X₀ : C) (m₀ : X₀ ⟶ Z), IsLeftLcm s t m₀) ∧
        ∀ (u : Σ X : C, Quiver.Path X W) (v : Σ X : C, Quiver.Path X Y),
          θ s t = some u → θ t s = some v →
            PathAll (sharp S) u.2 ∧
            Quiver.Costar.mk (composePath u.2 ≫ t) = Quiver.Costar.mk (composePath v.2 ≫ s) ∧
            IsLeftLcm s t (composePath u.2 ≫ t) := Iff.rfl

/-- A left-lcm witness `θ` on `sharp S` is short if every defined witness path `θ s t` for
co-terminal `s, t` in `sharp S` has length at most `1`. -/
def IsShortLeftLcmWitness (S : MorphismProperty C)
    (θ : ∀ ⦃Y W Z : C⦄, (Y ⟶ Z) → (W ⟶ Z) → Option (Σ X : C, Quiver.Path X W)) : Prop :=
  IsLeftLcmWitness S θ ∧
    ∀ ⦃Y W Z : C⦄ (s : Y ⟶ Z) (t : W ⟶ Z), sharp S s → sharp S t →
      ∀ u : Σ X : C, Quiver.Path X W, θ s t = some u → u.2.length ≤ 1

theorem isShortLeftLcmWitness_def (S : MorphismProperty C)
    (θ : ∀ ⦃Y W Z : C⦄, (Y ⟶ Z) → (W ⟶ Z) → Option (Σ X : C, Quiver.Path X W)) :
    IsShortLeftLcmWitness S θ ↔
      IsLeftLcmWitness S θ ∧
        ∀ ⦃Y W Z : C⦄ (s : Y ⟶ Z) (t : W ⟶ Z), sharp S s → sharp S t →
          ∀ u : Σ X : C, Quiver.Path X W, θ s t = some u → u.2.length ≤ 1 := Iff.rfl

@[simp, grind =] theorem isShortLeftLcmWitness_iff (S : MorphismProperty C)
    (θ : ∀ ⦃Y W Z : C⦄, (Y ⟶ Z) → (W ⟶ Z) → Option (Σ X : C, Quiver.Path X W)) :
    IsShortLeftLcmWitness S θ ↔
      IsLeftLcmWitness S θ ∧
        ∀ ⦃Y W Z : C⦄ (s : Y ⟶ Z) (t : W ⟶ Z), sharp S s → sharp S t →
          ∀ u : Σ X : C, Quiver.Path X W, θ s t = some u → u.2.length ≤ 1 := Iff.rfl

/-- A Garside family `S` is perfect if it admits a short left-lcm witness `θ` on `sharp S` whose
left-lcm composites `composePath u.2 ≫ t` remain in `sharp S`. -/
def IsPerfectGarsideFamily (S : MorphismProperty C) : Prop :=
  IsGarsideFamily S ∧
    ∃ θ : ∀ ⦃Y W Z : C⦄, (Y ⟶ Z) → (W ⟶ Z) → Option (Σ X : C, Quiver.Path X W),
      IsShortLeftLcmWitness S θ ∧
        ∀ ⦃Y W Z : C⦄ (s : Y ⟶ Z) (t : W ⟶ Z), sharp S s → sharp S t →
          ∀ u : Σ X : C, Quiver.Path X W, θ s t = some u → sharp S (composePath u.2 ≫ t)

theorem isPerfectGarsideFamily_def (S : MorphismProperty C) :
    IsPerfectGarsideFamily S ↔
      IsGarsideFamily S ∧
        ∃ θ : ∀ ⦃Y W Z : C⦄, (Y ⟶ Z) → (W ⟶ Z) → Option (Σ X : C, Quiver.Path X W),
          IsShortLeftLcmWitness S θ ∧
            ∀ ⦃Y W Z : C⦄ (s : Y ⟶ Z) (t : W ⟶ Z), sharp S s → sharp S t →
              ∀ u : Σ X : C, Quiver.Path X W, θ s t = some u → sharp S (composePath u.2 ≫ t) :=
  Iff.rfl

@[simp, grind =] theorem isPerfectGarsideFamily_iff (S : MorphismProperty C) :
    IsPerfectGarsideFamily S ↔
      IsGarsideFamily S ∧
        ∃ θ : ∀ ⦃Y W Z : C⦄, (Y ⟶ Z) → (W ⟶ Z) → Option (Σ X : C, Quiver.Path X W),
          IsShortLeftLcmWitness S θ ∧
            ∀ ⦃Y W Z : C⦄ (s : Y ⟶ Z) (t : W ⟶ Z), sharp S s → sharp S t →
              ∀ u : Σ X : C, Quiver.Path X W, θ s t = some u → sharp S (composePath u.2 ≫ t) :=
  Iff.rfl

theorem IsPerfectGarsideFamily.isGarsideFamily {S : MorphismProperty C}
    (h : IsPerfectGarsideFamily S) : IsGarsideFamily S := h.1

/-- Criterion for perfection of a Garside family `S` in a left-Ore category with left-lcms and no
nontrivial isomorphisms: if for all co-terminal `s, t` in `S` and `IsLeftCompl t s h` both `h` and
`h ≫ t` lie in `sharp S`, then `S` is a perfect Garside family. -/
theorem isPerfectGarsideFamily_of_leftCompl [IsLeftOre C] [HasLeftLcms C] [HasNoNontrivialIso C]
    {S : MorphismProperty C} (hG : IsGarsideFamily S)
    (hcompl : ∀ ⦃Y W Z X : C⦄ (s : Y ⟶ Z) (t : W ⟶ Z) (h : X ⟶ W),
      S s → S t → IsLeftCompl t s h → sharp S h ∧ sharp S (h ≫ t)) :
    IsPerfectGarsideFamily S := by
  classical
  have : HasUniqueCondLeftLcms C :=
    hasUniqueCondLeftLcms_iff_hasCondLeftLcms_and_hasNoNontrivialIso.mpr
      ⟨inferInstance, inferInstance⟩
  have hex : ∀ {Y W Z : C} (s : Y ⟶ Z) (t : W ⟶ Z), ∃ c : Quiver.Costar W, IsLeftCompl t s c.2 := by
    intro Y W Z s t
    obtain ⟨X₀, m₀, hm₀⟩ := HasLeftLcms.exists_isLeftLcm t s
    obtain ⟨c, hc, -⟩ := existsUnique_isLeftCompl t s m₀ hm₀.1
    exact ⟨c, hc⟩
  let cOf {Y W Z : C} (s : Y ⟶ Z) (t : W ⟶ Z) : Quiver.Costar W :=
    Classical.choose (hex s t)
  have hcOf : ∀ {Y W Z : C} (s : Y ⟶ Z) (t : W ⟶ Z), IsLeftCompl t s (cOf s t).2 :=
    fun s t ↦ Classical.choose_spec (hex s t)
  let θ : ∀ ⦃Y W Z : C⦄, (Y ⟶ Z) → (W ⟶ Z) → Option (Σ X : C, Quiver.Path X W) :=
    fun {Y W Z} s t ↦
      if cOf s t = Quiver.Costar.mk (𝟙 W) then some ⟨W, .nil⟩
      else some ⟨(cOf s t).1, (cOf s t).2.toPath⟩
  have hθ_costar : ∀ {Y W Z : C} (s : Y ⟶ Z) (t : W ⟶ Z) (u : Σ X : C, Quiver.Path X W),
      θ s t = some u → Quiver.Costar.mk (composePath u.2) = cOf s t := by
    intro Y W Z s t u hu
    dsimp [θ] at hu
    split_ifs at hu with hid
    · cases hu; exact hid.symm
    · cases hu; rcases cOf s t with ⟨X, h⟩; simp [composePath_toPath]
  have hmem : ∀ {Y W Z : C} (s : Y ⟶ Z) (t : W ⟶ Z), sharp S s → sharp S t →
      sharp S (cOf s t).2 ∧ sharp S ((cOf s t).2 ≫ t) := by
    intro Y W Z s t hs ht
    rw [sharp_eq_sup_identities] at hs ht
    rcases hs with hs | hid_s
    · rcases ht with ht | hid_t
      · exact hcompl s t (cOf s t).2 hs ht (hcOf s t)
      · cases hid_t
        have heq : cOf s (𝟙 W) = Quiver.Costar.mk s :=
          IsLeftCompl.unique (h₁ := cOf s (𝟙 W)) (h₂ := Quiver.Costar.mk s)
            (hcOf s (𝟙 W)) (isLeftCompl_id_left s)
        rw [heq]; dsimp; rw [Category.comp_id]
        exact ⟨le_sharp S s hs, le_sharp S s hs⟩
    · cases hid_s
      have heq : cOf (𝟙 Y) t = Quiver.Costar.mk (𝟙 W) :=
        IsLeftCompl.unique (h₁ := cOf (𝟙 Y) t) (h₂ := Quiver.Costar.mk (𝟙 W))
          (hcOf (𝟙 Y) t) (isLeftCompl_id_right t)
      rw [heq]; dsimp; rw [Category.id_comp]
      exact ⟨sharp_id S W, by rw [sharp_eq_sup_identities]; exact ht⟩
  refine ⟨hG, θ, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro Y Z s _
    have heq : cOf s s = Quiver.Costar.mk (𝟙 Y) :=
      IsLeftCompl.unique (hcOf s s) (isLeftCompl_self s)
    simp [θ, heq]
  · intro Y W Z s t hs ht
    refine ⟨?_, fun u v hu hv ↦ ?_⟩
    · have his : (θ s t).isSome := by dsimp [θ]; split_ifs <;> rfl
      simp only [his, true_iff]
      exact HasLeftLcms.exists_isLeftLcm s t
    · have hcu := hθ_costar s t u hu
      have hcv := hθ_costar t s v hv
      have hlcm_u : IsLeftLcm s t (composePath u.2 ≫ t) := by
        have hc := hcOf s t
        rcases c : cOf s t with ⟨X₁, h₁⟩
        rw [c] at hcu hc
        obtain rfl : u.1 = X₁ := congrArg Sigma.fst hcu
        rw [eq_of_heq (Sigma.mk.inj hcu).2]
        exact (isLeftCompl_iff t s h₁ |>.mp hc).symm
      have hlcm_v : IsLeftLcm s t (composePath v.2 ≫ s) := by
        have hc := hcOf t s
        rcases c : cOf t s with ⟨X₂, h₂⟩
        rw [c] at hcv hc
        obtain rfl : v.1 = X₂ := congrArg Sigma.fst hcv
        rw [eq_of_heq (Sigma.mk.inj hcv).2]
        exact isLeftCompl_iff s t h₂ |>.mp hc
      have hpath : PathAll (sharp S) u.2 := by
        dsimp [θ] at hu
        split_ifs at hu
        · cases hu; trivial
        · cases hu; rw [pathAll_toPath]; exact (hmem s t hs ht).1
      exact ⟨hpath, rightDiv_antisymm (hlcm_u.2 _ hlcm_v.1) (hlcm_v.2 _ hlcm_u.1), hlcm_u⟩
  · intro Y W Z s t _ _ u hu
    dsimp [θ] at hu; split_ifs at hu <;> cases hu <;> simp [Quiver.Hom.toPath]
  · intro Y W Z s t hs ht u hu
    have hcu := hθ_costar s t u hu
    have hm := (hmem s t hs ht).2
    rcases c : cOf s t with ⟨X₁, h₁⟩
    rw [c] at hcu hm
    obtain rfl : u.1 = X₁ := congrArg Sigma.fst hcu
    rwa [eq_of_heq (Sigma.mk.inj hcu).2]

end PerfectFamilies

/-! ### Section 4: Symmetric Normal Decompositions in `FreeGroupoid C` -/

section SymmetricNormal

variable {C : Type u} [Category.{v} C]

/-- Co-initial morphisms `f : X ⟶ Y` and `g : X ⟶ Z` are left-coprime if every common
left-divisor `d : X ⟶ W` of `f` and `g` is an isomorphism. -/
def LeftCoprime {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) : Prop :=
  ∀ ⦃W : C⦄ (d : X ⟶ W), LeftDiv d f → LeftDiv d g → IsIso d

theorem leftCoprime_def {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    LeftCoprime f g ↔ ∀ ⦃W : C⦄ (d : X ⟶ W), LeftDiv d f → LeftDiv d g → IsIso d := Iff.rfl

@[simp, grind =] theorem leftCoprime_iff {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    LeftCoprime f g ↔ ∀ ⦃W : C⦄ (d : X ⟶ W), LeftDiv d f → LeftDiv d g → IsIso d := Iff.rfl

theorem LeftCoprime.symm {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z} (h : LeftCoprime f g) :
    LeftCoprime g f := fun _ d hg hf ↦ h d hf hg

/-- Co-terminal morphisms `f : X ⟶ Z` and `g : Y ⟶ Z` are right-coprime if every common
right-divisor `d : W ⟶ Z` of `f` and `g` is an isomorphism. -/
def RightCoprime {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  ∀ ⦃W : C⦄ (d : W ⟶ Z), RightDiv d f → RightDiv d g → IsIso d

theorem rightCoprime_def {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    RightCoprime f g ↔ ∀ ⦃W : C⦄ (d : W ⟶ Z), RightDiv d f → RightDiv d g → IsIso d := Iff.rfl

@[simp, grind =] theorem rightCoprime_iff {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    RightCoprime f g ↔ ∀ ⦃W : C⦄ (d : W ⟶ Z), RightDiv d f → RightDiv d g → IsIso d := Iff.rfl

theorem RightCoprime.symm {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} (h : RightCoprime f g) :
    RightCoprime g f := fun _ d hg hf ↦ h d hf hg

/-- In a right-Noetherian category, any co-initial pair `(x, y)` factors as `x = d ≫ u` and
`y = d ≫ v` with `LeftCoprime u v`. -/
theorem exists_leftCoprime_factorization [IsRightNoetherian C] {V X Y : C}
    (x : V ⟶ X) (y : V ⟶ Y) :
    ∃ (W : C) (d : V ⟶ W) (u : W ⟶ X) (v : W ⟶ Y),
      d ≫ u = x ∧ d ≫ v = y ∧ LeftCoprime u v := by
  let A : Set (Quiver.Total C) :=
    {t | ∃ (hr : t.right = X) (d : V ⟶ t.left) (v : t.left ⟶ Y),
      d ≫ t.hom ≫ eqToHom hr = x ∧ d ≫ v = y}
  have hne : A.Nonempty := ⟨Quiver.Total.mk V X x, rfl, 𝟙 V, y, by simp, Category.id_comp y⟩
  obtain ⟨⟨W, X₀, u⟩, ⟨hr, d, v, hdu, hdv⟩, hmin⟩ :=
    IsRightNoetherian.wf_rightDiv.has_min A hne
  dsimp at hr d v hdu hdv; subst hr
  rw [eqToHom_refl, Category.comp_id] at hdu
  refine ⟨W, d, u, v, hdu, hdv, fun W' k hku hkv ↦ ?_⟩
  obtain ⟨u', rfl⟩ := hku; obtain ⟨v', rfl⟩ := hkv
  by_contra hnk
  exact hmin (Quiver.Total.mk W' X₀ u')
    ⟨rfl, d ≫ k, v', by simpa [Category.assoc] using hdu, by simpa [Category.assoc] using hdv⟩
    ⟨rfl, k, by simp, hnk⟩

/-- In a left-Noetherian category, any co-terminal pair `(x, y)` factors as `x = u ≫ d` and
`y = v ≫ d` with `RightCoprime u v`. -/
theorem exists_rightCoprime_factorization [IsLeftNoetherian C] {X Y V : C}
    (x : X ⟶ V) (y : Y ⟶ V) :
    ∃ (W : C) (d : W ⟶ V) (u : X ⟶ W) (v : Y ⟶ W),
      u ≫ d = x ∧ v ≫ d = y ∧ RightCoprime u v := by
  let B : Set (Quiver.Total C) :=
    {t | ∃ (hl : t.left = X) (d : t.right ⟶ V) (v : Y ⟶ t.right),
      (eqToHom hl.symm ≫ t.hom) ≫ d = x ∧ v ≫ d = y}
  have hne : B.Nonempty := ⟨Quiver.Total.mk X V x, rfl, 𝟙 V, y, by simp, Category.comp_id y⟩
  obtain ⟨⟨X₀, W, u⟩, ⟨hl, d, v, hud, hvd⟩, hmin⟩ :=
    IsLeftNoetherian.wf_leftDiv.has_min B hne
  dsimp at hl d v hud hvd; subst hl
  rw [eqToHom_refl, Category.id_comp] at hud
  refine ⟨W, d, u, v, hud, hvd, fun W' k hku hkv ↦ ?_⟩
  obtain ⟨u', rfl⟩ := hku; obtain ⟨v', rfl⟩ := hkv
  by_contra hnk
  exact hmin (Quiver.Total.mk X₀ W' u')
    ⟨rfl, k ≫ d, v', by simpa [Category.assoc] using hud, by simpa [Category.assoc] using hvd⟩
    ⟨rfl, k, by simp, hnk⟩

/-- Every morphism `g : FreeGroupoid.mk X ⟶ FreeGroupoid.mk Y` in the enveloping groupoid of a
right-Noetherian left-Ore category admits a left-coprime fraction decomposition
`g = inv (FreeGroupoid.homMk u) ≫ FreeGroupoid.homMk v` where `u` and `v` have `S`-normal path
decompositions. -/
theorem exists_leftCoprime_normal_freeGroupoid [IsLeftOre C] [IsRightNoetherian C]
    {S : MorphismProperty C} (hS : IsGarsideFamily S) {X Y : C}
    (g : FreeGroupoid.mk X ⟶ FreeGroupoid.mk Y) :
    ∃ (W : C) (u : W ⟶ X) (v : W ⟶ Y) (p : Quiver.Path W X) (q : Quiver.Path W Y),
      LeftCoprime u v ∧ IsNormalPath S p ∧ composePath p = u ∧
      IsNormalPath S q ∧ composePath q = v ∧
      g = inv (FreeGroupoid.homMk u) ≫ FreeGroupoid.homMk v := by
  obtain ⟨V, x, y, rfl⟩ := (isLeftOre_iff_freeGroupoid.mp inferInstance).2 g
  obtain ⟨W, d, u, v, rfl, rfl, hcop⟩ := exists_leftCoprime_factorization x y
  obtain ⟨p, hp, hpu⟩ := hS u; obtain ⟨q, hq, hqv⟩ := hS v
  exact ⟨W, u, v, p, q, hcop, hp, hpu, hq, hqv, by simp [Functor.map_comp]⟩

/-- Every morphism of the form `FreeGroupoid.homMk x ≫ inv (FreeGroupoid.homMk y)` in the
enveloping groupoid of a left-Noetherian category admits a right-coprime decomposition
`FreeGroupoid.homMk u ≫ inv (FreeGroupoid.homMk v)` where `u` and `v` have `S`-normal path
decompositions. -/
theorem exists_rightCoprime_normal_div_freeGroupoid [IsLeftNoetherian C]
    {S : MorphismProperty C} (hS : IsGarsideFamily S) {X Y V : C}
    (x : X ⟶ V) (y : Y ⟶ V) :
    ∃ (W : C) (u : X ⟶ W) (v : Y ⟶ W) (p : Quiver.Path X W) (q : Quiver.Path Y W),
      RightCoprime u v ∧ IsNormalPath S p ∧ composePath p = u ∧
      IsNormalPath S q ∧ composePath q = v ∧
      FreeGroupoid.homMk x ≫ inv (FreeGroupoid.homMk y) =
        FreeGroupoid.homMk u ≫ inv (FreeGroupoid.homMk v) := by
  obtain ⟨W, d, u, v, rfl, rfl, hcop⟩ := exists_rightCoprime_factorization x y
  obtain ⟨p, hp, hpu⟩ := hS u; obtain ⟨q, hq, hqv⟩ := hS v
  exact ⟨W, u, v, p, q, hcop, hp, hpu, hq, hqv, by simp [Functor.map_comp]⟩

end SymmetricNormal

/-! ### Section 5: Quadratic Isoperimetric Inequality -/

section Isoperimetric

section GeneralCategory

variable {C : Type u} [Category.{v} C]

/-- An elementary `R`-step between morphisms `p, q : X ⟶ Y` replaces a factor via `R` or its
reverse: `p = u ≫ α ≫ v` and `q = u ≫ β ≫ v` with `R α β ∨ R β α`. -/
def ElemStep (R : HomRel C) : HomRel C :=
  fun X Y p q ↦ ∃ (A B : C) (u : X ⟶ A) (α β : A ⟶ B) (v : B ⟶ Y),
    (R α β ∨ R β α) ∧ p = u ≫ α ≫ v ∧ q = u ≫ β ≫ v

theorem elemStep_def (R : HomRel C) {X Y : C} (p q : X ⟶ Y) :
    ElemStep R p q ↔ ∃ (A B : C) (u : X ⟶ A) (α β : A ⟶ B) (v : B ⟶ Y),
      (R α β ∨ R β α) ∧ p = u ≫ α ≫ v ∧ q = u ≫ β ≫ v := Iff.rfl

@[simp, grind =] theorem elemStep_iff (R : HomRel C) {X Y : C} (p q : X ⟶ Y) :
    ElemStep R p q ↔ ∃ (A B : C) (u : X ⟶ A) (α β : A ⟶ B) (v : B ⟶ Y),
      (R α β ∨ R β α) ∧ p = u ≫ α ≫ v ∧ q = u ≫ β ≫ v := Iff.rfl

theorem ElemStep.symm {R : HomRel C} {X Y : C} {p q : X ⟶ Y} (h : ElemStep R p q) :
    ElemStep R q p :=
  let ⟨A, B, u, α, β, v, hr, hp, hq⟩ := h; ⟨A, B, u, β, α, v, hr.symm, hq, hp⟩

theorem ElemStep.of_rel {R : HomRel C} {X Y : C} {p q : X ⟶ Y} (h : R p q) : ElemStep R p q :=
  ⟨X, Y, 𝟙 X, p, q, 𝟙 Y, Or.inl h, by simp, by simp⟩

theorem ElemStep.comp_left {R : HomRel C} {W X Y : C} (w : W ⟶ X) {p q : X ⟶ Y}
    (h : ElemStep R p q) : ElemStep R (w ≫ p) (w ≫ q) := by
  obtain ⟨A, B, u, α, β, v, hr, rfl, rfl⟩ := h
  exact ⟨A, B, w ≫ u, α, β, v, hr, by simp [Category.assoc], by simp [Category.assoc]⟩

theorem ElemStep.comp_right {R : HomRel C} {X Y Z : C} {p q : X ⟶ Y} (w : Y ⟶ Z)
    (h : ElemStep R p q) : ElemStep R (p ≫ w) (q ≫ w) := by
  obtain ⟨A, B, u, α, β, v, hr, rfl, rfl⟩ := h
  exact ⟨A, B, u, α, β, v ≫ w, hr, by simp [Category.assoc], by simp [Category.assoc]⟩

/-- `ElemStepN R n p q` states that `p` transforms into `q` by a chain of `n` elementary
`R`-steps. -/
def ElemStepN (R : HomRel C) : ℕ → HomRel C
  | 0, _, _, p, q => p = q
  | n + 1, _, _, p, q => ∃ r, ElemStepN R n p r ∧ ElemStep R r q

theorem elemStepN_zero_def (R : HomRel C) {X Y : C} (p q : X ⟶ Y) :
    ElemStepN R 0 p q ↔ p = q := Iff.rfl

@[simp, grind =] theorem elemStepN_zero (R : HomRel C) {X Y : C} (p q : X ⟶ Y) :
    ElemStepN R 0 p q ↔ p = q := Iff.rfl

theorem elemStepN_succ_def (R : HomRel C) (n : ℕ) {X Y : C} (p q : X ⟶ Y) :
    ElemStepN R (n + 1) p q ↔ ∃ r, ElemStepN R n p r ∧ ElemStep R r q := Iff.rfl

@[simp, grind =] theorem elemStepN_succ (R : HomRel C) (n : ℕ) {X Y : C} (p q : X ⟶ Y) :
    ElemStepN R (n + 1) p q ↔ ∃ r, ElemStepN R n p r ∧ ElemStep R r q := Iff.rfl

theorem ElemStep.elemStepN_one {R : HomRel C} {X Y : C} {p q : X ⟶ Y} (h : ElemStep R p q) :
    ElemStepN R 1 p q := ⟨p, rfl, h⟩

theorem ElemStepN.trans {R : HomRel C} {m n : ℕ} {X Y : C} {p r q : X ⟶ Y}
    (h₁ : ElemStepN R m p r) (h₂ : ElemStepN R n r q) : ElemStepN R (m + n) p q := by
  induction n generalizing q with
  | zero => exact h₂ ▸ h₁
  | succ n ih => obtain ⟨s, hrs, hsq⟩ := h₂; exact ⟨s, ih hrs, hsq⟩

theorem ElemStepN.symm {R : HomRel C} {n : ℕ} {X Y : C} {p q : X ⟶ Y}
    (h : ElemStepN R n p q) : ElemStepN R n q p := by
  induction n generalizing q with
  | zero => exact Eq.symm h
  | succ n ih =>
    obtain ⟨r, hpr, hrq⟩ := h
    simpa [Nat.add_comm] using hrq.symm.elemStepN_one.trans (ih hpr)

theorem ElemStepN.comp_left {R : HomRel C} {n : ℕ} {W X Y : C} (w : W ⟶ X) {p q : X ⟶ Y}
    (h : ElemStepN R n p q) : ElemStepN R n (w ≫ p) (w ≫ q) := by
  induction n generalizing q with
  | zero => rw [elemStepN_zero] at h ⊢; rw [h]
  | succ n ih => obtain ⟨r, hpr, hrq⟩ := h; exact ⟨w ≫ r, ih hpr, hrq.comp_left w⟩

theorem ElemStepN.comp_right {R : HomRel C} {n : ℕ} {X Y Z : C} {p q : X ⟶ Y} (w : Y ⟶ Z)
    (h : ElemStepN R n p q) : ElemStepN R n (p ≫ w) (q ≫ w) := by
  induction n generalizing q with
  | zero => rw [elemStepN_zero] at h ⊢; rw [h]
  | succ n ih => obtain ⟨r, hpr, hrq⟩ := h; exact ⟨r ≫ w, ih hpr, hrq.comp_right w⟩

/-- Two morphisms `p, q : X ⟶ Y` become equal in `Quotient R` if and only if `p` transforms into
`q` by a finite chain of elementary `R`-steps. -/
theorem Quotient.functor_map_eq_iff_exists_elemStepN (R : HomRel C) {X Y : C} (p q : X ⟶ Y) :
    (CategoryTheory.Quotient.functor R).map p = (CategoryTheory.Quotient.functor R).map q ↔
      ∃ n : ℕ, ElemStepN R n p q := by
  change (CategoryTheory.Quotient.functor R).homRel p q ↔ _
  rw [CategoryTheory.Quotient.functor_homRel_eq_compClosure_eqvGen]
  constructor
  · intro h
    induction h with
    | rel _ _ hcc =>
      rcases hcc with ⟨A, B, u, α, β, v, hr⟩
      exact ⟨1, ElemStep.elemStepN_one ⟨A, B, u, α, β, v, Or.inl hr, rfl, rfl⟩⟩
    | refl _ => exact ⟨0, rfl⟩
    | symm _ _ _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n, hn.symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨m, hm⟩ := ih₁; obtain ⟨n, hn⟩ := ih₂; exact ⟨m + n, hm.trans hn⟩
  · rintro ⟨n, hn⟩
    rw [← CategoryTheory.Quotient.functor_homRel_eq_compClosure_eqvGen]
    change (CategoryTheory.Quotient.functor R).map p = (CategoryTheory.Quotient.functor R).map q
    induction n generalizing q with
    | zero => rw [hn]
    | succ n ih =>
      obtain ⟨r, hpr, A, B, u, α, β, v, hr | hr, rfl, rfl⟩ := hn
      · rw [ih _ hpr, Functor.map_comp, Functor.map_comp, CategoryTheory.Quotient.sound R hr]
        simp
      · rw [ih _ hpr, Functor.map_comp, Functor.map_comp, ← CategoryTheory.Quotient.sound R hr]
        simp

end GeneralCategory

/-- A presentation relation `R` on `Paths V` satisfies a quadratic isoperimetric inequality if
there exists `K : ℕ` such that whenever `p, q : X ⟶ Y` have equal classes in `Quotient R`, `p`
transforms into `q` in `n ≤ K * (pathsLength p + pathsLength q) ^ 2` elementary `R`-steps. -/
def HasQuadraticIsoperimetric {V : Type u} [Quiver.{v} V] (R : HomRel (Paths V)) : Prop :=
  ∃ K : ℕ, ∀ ⦃X Y : Paths V⦄ (p q : X ⟶ Y),
    (CategoryTheory.Quotient.functor R).map p = (CategoryTheory.Quotient.functor R).map q →
      ∃ n : ℕ, n ≤ K * (pathsLength p + pathsLength q) ^ 2 ∧ ElemStepN R n p q

theorem hasQuadraticIsoperimetric_def {V : Type u} [Quiver.{v} V] (R : HomRel (Paths V)) :
    HasQuadraticIsoperimetric R ↔
      ∃ K : ℕ, ∀ ⦃X Y : Paths V⦄ (p q : X ⟶ Y),
        (CategoryTheory.Quotient.functor R).map p = (CategoryTheory.Quotient.functor R).map q →
          ∃ n : ℕ, n ≤ K * (pathsLength p + pathsLength q) ^ 2 ∧ ElemStepN R n p q := Iff.rfl

@[simp, grind =] theorem hasQuadraticIsoperimetric_iff {V : Type u} [Quiver.{v} V]
    (R : HomRel (Paths V)) :
    HasQuadraticIsoperimetric R ↔
      ∃ K : ℕ, ∀ ⦃X Y : Paths V⦄ (p q : X ⟶ Y),
        (CategoryTheory.Quotient.functor R).map p = (CategoryTheory.Quotient.functor R).map q →
          ∃ n : ℕ, n ≤ K * (pathsLength p + pathsLength q) ^ 2 ∧ ElemStepN R n p q := Iff.rfl

/-- Reformulation of `HasQuadraticIsoperimetric R` directly in terms of `Quiver.Path.length`. -/
theorem hasQuadraticIsoperimetric_iff_quiverPath {V : Type u} [Quiver.{v} V]
    (R : HomRel (Paths V)) :
    HasQuadraticIsoperimetric R ↔
      ∃ K : ℕ, ∀ ⦃X Y : V⦄ (p q : Quiver.Path X Y),
        (CategoryTheory.Quotient.functor R).map
            (p : (Paths.of V).obj X ⟶ (Paths.of V).obj Y) =
          (CategoryTheory.Quotient.functor R).map
            (q : (Paths.of V).obj X ⟶ (Paths.of V).obj Y) →
          ∃ n : ℕ, n ≤ K * (p.length + q.length) ^ 2 ∧
            ElemStepN R n (p : (Paths.of V).obj X ⟶ (Paths.of V).obj Y)
              (q : (Paths.of V).obj X ⟶ (Paths.of V).obj Y) := by
  rw [hasQuadraticIsoperimetric_iff]
  refine exists_congr fun K ↦ ⟨fun h X Y p q hpq ↦ ?_, fun h X Y p q hpq ↦ ?_⟩
  · rw [← pathsLength_eq_path_length p, ← pathsLength_eq_path_length q]
    exact h p q hpq
  · exact (show ∀ (a b : V) (r s : Quiver.Path a b),
        (CategoryTheory.Quotient.functor R).map
            (r : (Paths.of V).obj a ⟶ (Paths.of V).obj b) =
          (CategoryTheory.Quotient.functor R).map
            (s : (Paths.of V).obj a ⟶ (Paths.of V).obj b) →
          ∃ n : ℕ, n ≤ K * (pathsLength (r : (Paths.of V).obj a ⟶ (Paths.of V).obj b) +
              pathsLength (s : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) ^ 2 ∧
            ElemStepN R n (r : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
              (s : (Paths.of V).obj a ⟶ (Paths.of V).obj b) from
      fun a b r s hrs ↦ by
        rw [pathsLength_eq_path_length r, pathsLength_eq_path_length s]
        exact h r s hrs) X Y p q hpq

end Isoperimetric

/-! ### Section 6: Nontrivial Witnesses -/

section Witnesses

private abbrev MulNatCat := SingleObj (Multiplicative ℕ)

private def mulNatVal {X Y : MulNatCat} (f : X ⟶ Y) : ℕ := Multiplicative.toAdd f

private lemma mulNatVal_id (X : MulNatCat) : mulNatVal (𝟙 X) = 0 := rfl

private lemma mulNatVal_comp {X Y Z : MulNatCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mulNatVal (f ≫ g) = mulNatVal g + mulNatVal f := rfl

private def mulNatHom (X Y : MulNatCat) (n : ℕ) : X ⟶ Y := Multiplicative.ofAdd n

private lemma mulNatVal_hom (X Y : MulNatCat) (n : ℕ) : mulNatVal (mulNatHom X Y n) = n := rfl

private lemma mulNat_hom_ext {X Y : MulNatCat} {f g : X ⟶ Y} (h : mulNatVal f = mulNatVal g) :
    f = g := Multiplicative.toAdd.injective h

/-- Positive witness on `SingleObj (Multiplicative ℕ)`: `{1}` generates the category and its
right-lcm closure is a perfect Garside family. -/
theorem witness_singleObj_mulNat_perfectGarsideFamily :
    Nontrivial (SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ)) ∧
      ∃ S : MorphismProperty (SingleObj (Multiplicative ℕ)),
        IsGenerating S ∧ IsPerfectGarsideFamily (rightLcmClosure S) := by
  obtain ⟨hnt, hC, hN, hUR, hNoeth, hOre⟩ := witness_singleObj_multiplicative_nat
  have hLL : HasLeftLcms MulNatCat := ⟨fun Y Z W f g ↦ by
    let m := mulNatHom Z Z (max (mulNatVal f) (mulNatVal g))
    refine ⟨Z, m, ⟨⟨mulNatHom Z Y (max (mulNatVal f) (mulNatVal g) - mulNatVal f),
        mulNat_hom_ext (by rw [mulNatVal_comp, mulNatVal_hom, mulNatVal_hom]; lia)⟩,
      ⟨mulNatHom Z W (max (mulNatVal f) (mulNatVal g) - mulNatVal g),
        mulNat_hom_ext (by rw [mulNatVal_comp, mulNatVal_hom, mulNatVal_hom]; lia)⟩⟩,
      fun X' m' ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ?_⟩
    have hfu : mulNatVal f + mulNatVal u = mulNatVal m' := by rw [← mulNatVal_comp, hu]
    have hgv : mulNatVal g + mulNatVal v = mulNatVal m' := by rw [← mulNatVal_comp, hv]
    exact ⟨mulNatHom X' Z (mulNatVal m' - max (mulNatVal f) (mulNatVal g)),
      mulNat_hom_ext (by dsimp [m]; rw [mulNatVal_comp, mulNatVal_hom, mulNatVal_hom]; lia)⟩⟩
  let S : MorphismProperty MulNatCat := fun _ _ f ↦ mulNatVal f = 1
  have hgen : IsGenerating S := by
    intro X Y f
    generalize hn : mulNatVal f = n
    induction n generalizing Y with
    | zero =>
      have hYX : Y = X := Subsingleton.elim Y X; subst hYX
      exact ⟨.nil, trivial, mulNat_hom_ext (by rw [composePath_nil, mulNatVal_id, hn])⟩
    | succ n ih =>
      obtain ⟨p, hp, hpf⟩ := ih (mulNatHom X X n) (mulNatVal_hom X X n)
      refine ⟨p.cons (mulNatHom X Y 1), ⟨hp, mulNatVal_hom X Y 1⟩, ?_⟩
      rw [composePath_cons, hpf]
      exact mulNat_hom_ext (by rw [mulNatVal_comp, mulNatVal_hom, mulNatVal_hom]; lia)
  have hcompl_S : ∀ ⦃X Y Z W : MulNatCat⦄ (x : X ⟶ Y) (y : X ⟶ Z) (h : Y ⟶ W),
      S x → S y → IsRightCompl x y h → IsIso h ∨ S h := by
    intro X Y Z W x y h hx hy hh
    cases Subsingleton.elim Y Z
    have hxy : x = y := mulNat_hom_ext (hx.trans hy.symm); subst hxy
    have heq := IsRightCompl.unique (h₁ := Quiver.Star.mk h) (h₂ := Quiver.Star.mk (𝟙 Y))
      hh (isRightCompl_self x)
    obtain rfl : W = Y := congrArg Sigma.fst heq
    rw [eq_of_heq (Sigma.mk.inj heq).2]
    exact Or.inl inferInstance
  have hGF : IsGarsideFamily (rightLcmClosure S) := isGarsideFamily_rightLcmClosure hgen hcompl_S
  let Eleq1 : MorphismProperty MulNatCat := fun _ _ f ↦ mulNatVal f ≤ 1
  have hcl_eq : rightLcmClosure S = Eleq1 := by
    refine le_antisymm (rightLcmClosure_le_of_closed
      (fun _ _ f hf ↦ by dsimp [S, Eleq1] at hf ⊢; lia)
      (fun X ↦ by dsimp [Eleq1]; rw [mulNatVal_id]; lia)
      (fun X Y Z W f g m hf hg hm ↦ ?_)) (fun X Y f hf ↦ ?_)
    · dsimp [Eleq1] at hf hg ⊢
      obtain ⟨u, hu⟩ := hm.2 (mulNatHom X X (max (mulNatVal f) (mulNatVal g)))
        ⟨⟨mulNatHom Y X (max (mulNatVal f) (mulNatVal g) - mulNatVal f),
            mulNat_hom_ext (by rw [mulNatVal_comp, mulNatVal_hom, mulNatVal_hom]; lia)⟩,
         ⟨mulNatHom Z X (max (mulNatVal f) (mulNatVal g) - mulNatVal g),
            mulNat_hom_ext (by rw [mulNatVal_comp, mulNatVal_hom, mulNatVal_hom]; lia)⟩⟩
      have hmu : mulNatVal u + mulNatVal m = max (mulNatVal f) (mulNatVal g) := by
        rw [← mulNatVal_comp, hu, mulNatVal_hom]
      lia
    · dsimp [Eleq1] at hf
      have h01 : mulNatVal f = 0 ∨ mulNatVal f = 1 := by lia
      rcases h01 with h0 | h1
      · cases Subsingleton.elim X Y
        rw [show f = 𝟙 X from mulNat_hom_ext h0]; exact rightLcmClosure_id S X
      · exact le_rightLcmClosure S f h1
  have hPerf : IsPerfectGarsideFamily (rightLcmClosure S) := by
    refine isPerfectGarsideFamily_of_leftCompl hGF fun Y W Z X s t h hs ht hlt ↦ ?_
    rw [hcl_eq] at hs ht; dsimp [Eleq1] at hs ht
    obtain ⟨u, hu⟩ := (isLeftCompl_iff t s h |>.mp hlt).2
      (mulNatHom Z Z (max (mulNatVal t) (mulNatVal s)))
      ⟨⟨mulNatHom Z W (max (mulNatVal t) (mulNatVal s) - mulNatVal t),
          mulNat_hom_ext (by rw [mulNatVal_comp, mulNatVal_hom, mulNatVal_hom]; lia)⟩,
       ⟨mulNatHom Z Y (max (mulNatVal t) (mulNatVal s) - mulNatVal s),
          mulNat_hom_ext (by rw [mulNatVal_comp, mulNatVal_hom, mulNatVal_hom]; lia)⟩⟩
    have hsum : (mulNatVal t + mulNatVal h) + mulNatVal u = max (mulNatVal t) (mulNatVal s) := by
      change mulNatVal (u ≫ h ≫ t) = _; rw [hu, mulNatVal_hom]
    have hh1 : mulNatVal h ≤ 1 := by lia
    have hht1 : mulNatVal (h ≫ t) ≤ 1 := by rw [mulNatVal_comp]; lia
    exact ⟨le_sharp _ h (hcl_eq ▸ hh1), le_sharp _ (h ≫ t) (hcl_eq ▸ hht1)⟩
  exact ⟨hnt, S, hgen, hPerf⟩

/-- Negative witness on `SingleObj (Multiplicative ℕ)`: the family of identities is neither
generating nor a Garside family (hence not a perfect Garside family). -/
theorem witness_singleObj_mulNat_identities_not_garsideFamily :
    Nontrivial (SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ)) ∧
      ¬ IsGenerating (MorphismProperty.identities (SingleObj (Multiplicative ℕ))) ∧
      ¬ IsGarsideFamily (MorphismProperty.identities (SingleObj (Multiplicative ℕ))) ∧
      ¬ IsPerfectGarsideFamily (MorphismProperty.identities (SingleObj (Multiplicative ℕ))) := by
  obtain ⟨hnt, _, hN, _, _, _⟩ := witness_singleObj_multiplicative_nat
  let IdProp := MorphismProperty.identities MulNatCat
  have hzero : ∀ {X Y : MulNatCat} (p : Quiver.Path X Y),
      PathAll (sharp IdProp) p → mulNatVal (composePath p) = 0 := by
    intro X Y p hp
    induction p with
    | nil => rfl
    | cons p e ih =>
      rw [pathAll_cons] at hp
      have he := hp.2
      rw [sharp_eq_sup_identities, sup_idem] at he
      obtain ⟨Z⟩ := he
      rw [composePath_cons, Category.comp_id]
      exact ih hp.1
  let s1 := mulNatHom (SingleObj.star (Multiplicative ℕ)) (SingleObj.star (Multiplicative ℕ)) 1
  have hnotGF : ¬ IsGarsideFamily IdProp := by
    intro hGF
    obtain ⟨p, hp, hpf⟩ := hGF s1
    have h0 := hzero p hp.2
    rw [hpf, mulNatVal_hom] at h0
    exact Nat.one_ne_zero h0
  have hnotGen : ¬ IsGenerating IdProp := by
    intro hGen
    obtain ⟨p, hp, hpf⟩ := hGen s1
    have h0 := hzero p (hp.mono (le_sharp IdProp))
    rw [hpf, mulNatVal_hom] at h0
    exact Nat.one_ne_zero h0
  exact ⟨hnt, hnotGen, hnotGF, fun hP ↦ hnotGF hP.isGarsideFamily⟩

/-- Positive witness: the empty relation on `Paths (Codiscrete Bool)` satisfies a quadratic
isoperimetric inequality on a nontrivial quiver. -/
theorem witness_codiscrete_bool_emptyRel_hasQuadraticIsoperimetric :
    Nontrivial (Codiscrete Bool) ∧
      HasQuadraticIsoperimetric (fun _ _ _ _ ↦ False : HomRel (Paths (Codiscrete Bool))) := by
  let R : HomRel (Paths (Codiscrete Bool)) := fun _ _ _ _ ↦ False
  refine ⟨⟨⟨Codiscrete.mk false, Codiscrete.mk true, fun h ↦ by cases h⟩⟩, 0, fun X Y p q hpq ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Quotient.functor_map_eq_iff_exists_elemStepN R p q).mp hpq
  have hpq_eq : p = q := by
    cases n with
    | zero => exact hn
    | succ n =>
      obtain ⟨_, _, _, _, _, _, _, _, hr | hr, _, _⟩ := hn <;> exact hr.elim
  exact ⟨0, Nat.zero_le _, hpq_eq⟩

end Witnesses

end CategoryTheory.Garside
