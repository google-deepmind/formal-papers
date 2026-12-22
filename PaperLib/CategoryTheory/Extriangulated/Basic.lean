module

public import PaperLib.CategoryTheory.Extriangulated.Defs

import PaperLib.CategoryTheory.Extriangulated.ExactSequence

/-!
# Nakaoka–Palu Extriangulated Categories

Foundations of extriangulated categories in the sense of Nakaoka and Palu (2019), unifying
Quillen exact categories and triangulated categories on an additive category `C`.

This module re-exports the canonical extriangulated structure
`CategoryTheory.ExtriangulatedStructure` from `PaperLib.CategoryTheory.Extriangulated.Defs` under
`CategoryTheory.Extriangulated.ExtriangulatedStructure`, together with the `IsETriangle` /
`SeqEquiv` API, Hom–`E` exact sequences, weak five-lemma, opposite duality, and Liu–Nakaoka
base-change and square calculus (`[LN, Prop 1.20]`, `[NP, Prop 3.15]`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `CategoryTheory.Extriangulated.SeqEquiv`: equivalence of three-term sequences `A ⟶ B ⟶ D` and
  `A ⟶ B' ⟶ D` via a compatible isomorphism `B ≅ B'`, with reflexivity, symmetry, and transitivity.
- `CategoryTheory.Extriangulated.ExtriangulatedStructure`: alias for the canonical
  `CategoryTheory.ExtriangulatedStructure` on an additive category `C`.
- `CategoryTheory.Extriangulated.ExtriangulatedStructure.bifunctor`: the canonical additive
  bifunctor `Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}` associated to `EObj`.
- `CategoryTheory.Extriangulated.ExtriangulatedStructure.IsETriangle.comp_eq_zero`,
  `IsETriangle.zero_id`, `IsETriangle.id_zero`, `IsETriangle.isETriangle_of_iso`: foundational
  zero-composition, trivial triangles, and isomorphism transport.
- `IsETriangle.exists_comp_x_eq_iff`, `IsETriangle.exists_comp_y_eq_iff`,
  `IsETriangle.exists_y_comp_eq_iff`, `IsETriangle.exists_x_comp_eq_iff`,
  `IsETriangle.pushout_x_eq_zero_iff`, `IsETriangle.pullback_y_eq_zero_iff`,
  `IsETriangle.pullback_x_eq_zero_iff`, `IsETriangle.pushout_y_eq_zero_iff`:
  six-term exact `Hom`–`E` sequences (`[NP, Prop 3.3]`).
- `IsETriangle.eq_zero_iff_isSplitMono`, `IsETriangle.eq_zero_iff_isSplitEpi`,
  `IsETriangle.iso_biprod_of_eq_zero`: splitting characterization (`[NP, Cor 3.5]`).
- `isIso_mid_of_isIso_left_right`, `isIso_right_of_isIso_left_mid`,
  `isIso_left_of_isIso_mid_right`: weak five-lemma (`[NP, Cor 3.6]`).
- `ExtriangulatedStructure.op`: the opposite extriangulated structure on `Cᵒᵖ` with `@[simp]` API.
- `pushout_etriangle`, `pushout_etriangle_of_mor`, `pullback_etriangle`,
  `pullback_etriangle_of_mor`: cobase and base change of `E`-triangles (`[LN, Prop 1.20]`).
- `pullback_square_etriangle`, `pushout_square_etriangle`: pullback and pushout squares of two
  `E`-triangles (`[NP, Prop 3.15]`).

## References

* Yu Liu, Panyue Zhou, *Hearts of twin cotorsion pairs revisited: integral and abelian hearts*,
  arXiv:2306.16603 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory.Extriangulated

open CategoryTheory CategoryTheory.Limits ZeroObject

section SeqEquiv

universe v u
variable {C : Type u} [Category.{v} C]

/-- Equivalence of three-term sequences `A ⟶ B ⟶ D` and `A ⟶ B' ⟶ D` fixing the outer
terms, witnessed by a compatible isomorphism `B ≅ B'`. -/
@[expose] def SeqEquiv {A B B' D : C} (x : A ⟶ B) (y : B ⟶ D) (x' : A ⟶ B')
    (y' : B' ⟶ D) : Prop :=
  ThreeTermSeq.Rel ⟨B, x, y⟩ ⟨B', x', y'⟩

lemma seqEquiv_def {A B B' D : C} (x : A ⟶ B) (y : B ⟶ D) (x' : A ⟶ B') (y' : B' ⟶ D) :
    SeqEquiv x y x' y' = ∃ b : B ≅ B', x ≫ b.hom = x' ∧ b.hom ≫ y' = y := rfl

@[grind =]
lemma seqEquiv_iff {A B B' D : C} (x : A ⟶ B) (y : B ⟶ D) (x' : A ⟶ B') (y' : B' ⟶ D) :
    SeqEquiv x y x' y' ↔ ∃ b : B ≅ B', x ≫ b.hom = x' ∧ b.hom ≫ y' = y := Iff.rfl

/-- `SeqEquiv` is reflexive. -/
theorem SeqEquiv.refl {A B D : C} (x : A ⟶ B) (y : B ⟶ D) : SeqEquiv x y x y :=
  ThreeTermSeq.Rel.refl ⟨B, x, y⟩

/-- `SeqEquiv` is symmetric. -/
theorem SeqEquiv.symm {A B B' D : C} {x : A ⟶ B} {y : B ⟶ D} {x' : A ⟶ B'} {y' : B' ⟶ D}
    (h : SeqEquiv x y x' y') : SeqEquiv x' y' x y :=
  ThreeTermSeq.Rel.symm h

/-- `SeqEquiv` is transitive. -/
theorem SeqEquiv.trans {A B B' B'' D : C} {x : A ⟶ B} {y : B ⟶ D}
    {x' : A ⟶ B'} {y' : B' ⟶ D} {x'' : A ⟶ B''} {y'' : B'' ⟶ D}
    (h₁ : SeqEquiv x y x' y') (h₂ : SeqEquiv x' y' x'' y'') : SeqEquiv x y x'' y'' :=
  ThreeTermSeq.Rel.trans h₁ h₂

end SeqEquiv

/-- Canonical Nakaoka–Palu **extriangulated structure** on an additive category `C`, unified
with `CategoryTheory.ExtriangulatedStructure`. -/
abbrev ExtriangulatedStructure.{w, v, u} (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] : Type (max u v (w + 1)) :=
  CategoryTheory.ExtriangulatedStructure.{w, v, u} C

namespace ExtriangulatedStructure

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

section CoreFieldsAndAxioms

/-- The group of extensions of `Z` by `X`. -/
abbrev EObj (S : ExtriangulatedStructure.{w} C) (Z X : C) : Type w :=
  (S.E.obj (Opposite.op Z)).obj X

/-- The abelian group structure on `S.EObj Z X`. -/
abbrev instAddCommGroupEObj (S : ExtriangulatedStructure.{w} C) (Z X : C) :
    AddCommGroup (S.EObj Z X) :=
  inferInstance


/-- Covariant action (pushout) along `a : X ⟶ X'`. -/
@[expose] def pushout (S : ExtriangulatedStructure.{w} C) {Z X X' : C} (a : X ⟶ X') :
    S.EObj Z X →+ S.EObj Z X' :=
  CategoryTheory.ExtriangulatedStructure.pushforward S a

/-- Pushout along the identity morphism is the identity. -/
@[simp]
theorem pushout_id (S : ExtriangulatedStructure.{w} C) {Z X : C} (δ : S.EObj Z X) :
    S.pushout (𝟙 X) δ = δ :=
  CategoryTheory.extPushforward_id S.E δ

/-- Pushout is covariantly functorial in the morphism. -/
@[simp]
theorem pushout_comp (S : ExtriangulatedStructure.{w} C) {Z X X' X'' : C}
    (a : X ⟶ X') (b : X' ⟶ X'') (δ : S.EObj Z X) :
    S.pushout (a ≫ b) δ = S.pushout b (S.pushout a δ) :=
  CategoryTheory.extPushforward_comp S.E a b δ

/-- Pushout is additive in the morphism. -/
theorem pushout_add (S : ExtriangulatedStructure.{w} C) {Z X X' : C}
    (a b : X ⟶ X') (δ : S.EObj Z X) :
    S.pushout (a + b) δ = S.pushout a δ + S.pushout b δ :=
  CategoryTheory.extPushforward_add S.E a b δ

/-- Contravariant action (pullback) along `c : Z' ⟶ Z`. -/
@[expose] def pullback (S : ExtriangulatedStructure.{w} C) {Z' Z X : C} (c : Z' ⟶ Z) :
    S.EObj Z X →+ S.EObj Z' X :=
  CategoryTheory.ExtriangulatedStructure.pullback S c

/-- Pullback along the identity morphism is the identity. -/
@[simp]
theorem pullback_id (S : ExtriangulatedStructure.{w} C) {Z X : C} (δ : S.EObj Z X) :
    S.pullback (𝟙 Z) δ = δ :=
  CategoryTheory.extPullback_id S.E δ

/-- Pullback is contravariantly functorial in the morphism. -/
@[simp]
theorem pullback_comp (S : ExtriangulatedStructure.{w} C) {Z'' Z' Z X : C}
    (c' : Z'' ⟶ Z') (c : Z' ⟶ Z) (δ : S.EObj Z X) :
    S.pullback (c' ≫ c) δ = S.pullback c' (S.pullback c δ) :=
  CategoryTheory.extPullback_comp S.E c' c δ

/-- Pullback is additive in the morphism. -/
theorem pullback_add (S : ExtriangulatedStructure.{w} C) {Z' Z X : C}
    (c d : Z' ⟶ Z) (δ : S.EObj Z X) :
    S.pullback (c + d) δ = S.pullback c δ + S.pullback d δ :=
  CategoryTheory.extPullback_add S.E c d δ

/-- Pushout and pullback commute. -/
theorem pushout_pullback (S : ExtriangulatedStructure.{w} C) {Z' Z X X' : C}
    (a : X ⟶ X') (c : Z' ⟶ Z) (δ : S.EObj Z X) :
    S.pushout a (S.pullback c δ) = S.pullback c (S.pushout a δ) :=
  CategoryTheory.extPushforward_extPullback S.E a c δ

/-- Realization predicate: `A ⟶ B ⟶ D` realizes `δ : S.EObj D A`. -/
@[expose] def IsETriangle (S : ExtriangulatedStructure.{w} C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) (δ : S.EObj D A) : Prop :=
  S.Realizes δ ⟨B, x, y⟩

/-- Every `δ : S.EObj D A` admits a realizing sequence `A ⟶ B ⟶ D`. -/
theorem exists_etriangle (S : ExtriangulatedStructure.{w} C) {A D : C} (δ : S.EObj D A) :
    ∃ (B : C) (x : A ⟶ B) (y : B ⟶ D), S.IsETriangle x y δ := by
  obtain ⟨T, hT⟩ := S.exists_realizes δ
  exact ⟨T.mid, T.hom₁, T.hom₂, hT⟩

/-- Two realizations of the same `δ` are `SeqEquiv`. -/
theorem seqEquiv_of_isETriangle (S : ExtriangulatedStructure.{w} C) {A B B' D : C}
    {x : A ⟶ B} {y : B ⟶ D} {x' : A ⟶ B'} {y' : B' ⟶ D} {δ : S.EObj D A}
    (h₁ : S.IsETriangle x y δ) (h₂ : S.IsETriangle x' y' δ) : SeqEquiv x y x' y' :=
  (ThreeTermSeqClass.mk_eq_mk_iff ⟨B, x, y⟩ ⟨B', x', y'⟩).mp (h₁.symm.trans h₂)

/-- Realization is closed under `SeqEquiv`. -/
theorem isETriangle_of_seqEquiv (S : ExtriangulatedStructure.{w} C) {A B B' D : C}
    {x : A ⟶ B} {y : B ⟶ D} {x' : A ⟶ B'} {y' : B' ⟶ D} {δ : S.EObj D A}
    (hseq : SeqEquiv x y x' y') (h : S.IsETriangle x y δ) : S.IsETriangle x' y' δ :=
  S.realizes_of_rel h hseq

/-- Realization of morphisms of extensions (`(R1)`). -/
theorem realization_mor (S : ExtriangulatedStructure.{w} C) {A B D A' B' D' : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : S.EObj D' A'} {a : A ⟶ A'} {c : D ⟶ D'}
    (h₁ : S.IsETriangle x y δ) (h₂ : S.IsETriangle x' y' δ')
    (heq : S.pushout a δ = S.pullback c δ') :
    ∃ b : B ⟶ B', x ≫ b = a ≫ x' ∧ b ≫ y' = y ≫ c :=
  S.realizes_lift heq h₁ h₂

/-- `ET1`: the split biproduct sequence realizes `0`. -/
theorem isETriangle_zero (S : ExtriangulatedStructure.{w} C) (A D : C) :
    S.IsETriangle (biprod.inl : A ⟶ A ⊞ D) (biprod.snd : A ⊞ D ⟶ D) (0 : S.EObj D A) :=
  S.split_realizes A D

/-- `ET2`: direct sums of `E`-triangles realize the direct sum extension. -/
theorem isETriangle_biprod (S : ExtriangulatedStructure.{w} C) {A B D A' B' D' : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : S.EObj D' A'}
    (h₁ : S.IsETriangle x y δ) (h₂ : S.IsETriangle x' y' δ') :
    S.IsETriangle (biprod.map x x') (biprod.map y y')
      (S.pullback biprod.fst (S.pushout biprod.inl δ) +
        S.pullback biprod.snd (S.pushout biprod.inr δ')) := by
  have hb := S.realizes_biprod h₁ h₂
  change S.Realizes (CategoryTheory.biprodExt S.E δ δ') _ at hb
  rw [CategoryTheory.biprodExt_def, CategoryTheory.extPushforward_extPullback,
    CategoryTheory.extPushforward_extPullback] at hb
  exact hb

/-- `ET3`: left-middle commutative square extends to a morphism of `E`-triangles. -/
theorem et3 (S : ExtriangulatedStructure.{w} C) {A B D A' B' D' : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : S.EObj D' A'} {a : A ⟶ A'} {b : B ⟶ B'}
    (h₁ : S.IsETriangle x y δ) (h₂ : S.IsETriangle x' y' δ') (hcomm : x ≫ b = a ≫ x') :
    ∃ c : D ⟶ D', b ≫ y' = y ≫ c ∧ S.pushout a δ = S.pullback c δ' := by
  obtain ⟨c, hc, hby⟩ := S.realizes_et3 h₁ h₂ hcomm
  exact ⟨c, hby.symm, hc⟩

/-- `ET3op`: middle-right commutative square extends to a morphism of `E`-triangles. -/
theorem et3op (S : ExtriangulatedStructure.{w} C) {A B D A' B' D' : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : S.EObj D' A'} {b : B ⟶ B'} {c : D ⟶ D'}
    (h₁ : S.IsETriangle x y δ) (h₂ : S.IsETriangle x' y' δ') (hcomm : b ≫ y' = y ≫ c) :
    ∃ a : A ⟶ A', x ≫ b = a ≫ x' ∧ S.pushout a δ = S.pullback c δ' := by
  obtain ⟨a, ha, hxb⟩ := S.realizes_et3Op h₁ h₂ hcomm
  exact ⟨a, hxb, ha⟩

/-- `ET4`: octahedral composition axiom for inflations. -/
theorem et4 (S : ExtriangulatedStructure.{w} C) {A B D C' F : C}
    {f : A ⟶ B} {f' : B ⟶ D} {δ : S.EObj D A}
    {g : B ⟶ C'} {g' : C' ⟶ F} {δ' : S.EObj F B}
    (h₁ : S.IsETriangle f f' δ) (h₂ : S.IsETriangle g g' δ') :
    ∃ (E : C) (h' : C' ⟶ E) (d : D ⟶ E) (e : E ⟶ F) (δ'' : S.EObj E A),
      S.IsETriangle (f ≫ g) h' δ'' ∧ S.IsETriangle d e (S.pushout f' δ') ∧
      f' ≫ d = g ≫ h' ∧ h' ≫ e = g' ∧ S.pullback d δ'' = δ ∧ S.pushout f δ'' = S.pullback e δ' := by
  obtain ⟨E, h', d, e, δ'', hcomp, hfd, hhe, hpush, hpull, hpf⟩ :=
    CategoryTheory.ExtriangulatedStructure.et4 S h₁ h₂
  exact ⟨E, h', d, e, δ'', hcomp, hpush, hfd, hhe, hpull, hpf⟩

/-- `ET4op`: octahedral composition axiom for deflations. -/
theorem et4op (S : ExtriangulatedStructure.{w} C) {D B C' F A : C}
    {f' : D ⟶ B} {f : B ⟶ C'} {δ : S.EObj C' D}
    {g' : F ⟶ A} {g : A ⟶ B} {δ' : S.EObj B F}
    (h₁ : S.IsETriangle f' f δ) (h₂ : S.IsETriangle g' g δ') :
    ∃ (E : C) (h' : E ⟶ A) (d : E ⟶ D) (e : F ⟶ E) (δ'' : S.EObj C' E),
      S.IsETriangle h' (g ≫ f) δ'' ∧ S.IsETriangle e d (S.pullback f' δ') ∧
      d ≫ f' = h' ≫ g ∧ e ≫ h' = g' ∧ S.pushout d δ'' = δ ∧ S.pullback f δ'' = S.pushout e δ' := by
  obtain ⟨E, h', e, d, δ'', hcomp, hdf, heh, hpull, hpush, hpf⟩ :=
    CategoryTheory.ExtriangulatedStructure.et4Op S h₁ h₂
  exact ⟨E, h', d, e, δ'', hcomp, hpull, hdf, heh, hpush, hpf⟩

end CoreFieldsAndAxioms

section BifunctorAndFunctoriality

variable (S : ExtriangulatedStructure.{w} C)

/-- Pushout along the zero morphism vanishes. -/
@[simp]
theorem pushout_zero_mor {Z X X' : C} (δ : S.EObj Z X) :
    S.pushout (0 : X ⟶ X') δ = 0 :=
  CategoryTheory.extPushforward_zero S.E δ

/-- Pullback along the zero morphism vanishes. -/
@[simp]
theorem pullback_zero_mor {Z' Z X : C} (δ : S.EObj Z X) :
    S.pullback (0 : Z' ⟶ Z) δ = 0 :=
  CategoryTheory.extPullback_zero S.E δ

/-- Pushout along `-a` is negation of pushout along `a`. -/
@[simp]
theorem pushout_neg_mor {Z X X' : C} (a : X ⟶ X') (δ : S.EObj Z X) :
    S.pushout (-a) δ = -S.pushout a δ :=
  CategoryTheory.extPushforward_neg S.E a δ

/-- Pullback along `-c` is negation of pullback along `c`. -/
@[simp]
theorem pullback_neg_mor {Z' Z X : C} (c : Z' ⟶ Z) (δ : S.EObj Z X) :
    S.pullback (-c) δ = -S.pullback c δ :=
  CategoryTheory.extPullback_neg S.E c δ

/-- The canonical additive bifunctor `Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}` sending `(Z, X)` to
`S.EObj Z.unop X`. -/
@[expose] def bifunctor : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w} :=
  S.E

lemma bifunctor_obj_obj (Z : Cᵒᵖ) (X : C) :
    ((S.bifunctor.obj Z).obj X : Type w) = S.EObj Z.unop X := rfl

@[simp]
lemma bifunctor_obj_map (Z : Cᵒᵖ) {X X' : C} (a : X ⟶ X') (δ : S.EObj Z.unop X) :
    ((S.bifunctor.obj Z).map a) δ = S.pushout a δ := rfl

@[simp]
lemma bifunctor_map_app {Z Z' : Cᵒᵖ} (c : Z ⟶ Z') (X : C) (δ : S.EObj Z.unop X) :
    ((S.bifunctor.map c).app X) δ = S.pullback c.unop δ := rfl

/-- For each `Z : Cᵒᵖ`, `(S.bifunctor.obj Z)` is an additive functor. -/
instance instAdditiveBifunctorObj (Z : Cᵒᵖ) : (S.bifunctor.obj Z).Additive :=
  CategoryTheory.ExtriangulatedStructure.instAdditiveEObj S Z

/-- For each `X : C`, `(S.bifunctor.flip.obj X)` is an additive functor. -/
instance instAdditiveBifunctorFlipObj (X : C) : (S.bifunctor.flip.obj X).Additive where
  map_add {_ _} c₁ c₂ := AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun δ ↦ S.pullback_add c₁.unop c₂.unop δ)

end BifunctorAndFunctoriality

section SectionThree

/-- The trivial `E`-triangle `0 ⟶ A = A` realizing `0`. -/
theorem IsETriangle.zero_id (S : ExtriangulatedStructure.{w} C) (A : C) :
    S.IsETriangle (0 : (0 : C) ⟶ A) (𝟙 A) (0 : S.EObj A 0) :=
  S.zero_id_realizes A

/-- The trivial `E`-triangle `A = A ⟶ 0` realizing `0`. -/
theorem IsETriangle.id_zero (S : ExtriangulatedStructure.{w} C) (A : C) :
    S.IsETriangle (𝟙 A) (0 : A ⟶ (0 : C)) (0 : S.EObj 0 A) :=
  S.id_zero_realizes A

/-- Any `E`-triangle `Z ⟶ A ⟶ B` where `Z` is a zero object and `y` is an isomorphism
realizes `δ` (and `S.EObj B Z` is a subsingleton). -/
theorem IsETriangle.of_isZero_left (S : ExtriangulatedStructure.{w} C)
    {Z A B : C} (hZ : IsZero Z) (x : Z ⟶ A) (y : A ⟶ B) [IsIso y]
    (δ : S.EObj B Z) : S.IsETriangle x y δ := by
  have hδ : δ = 0 := by
    calc δ = S.pushout (𝟙 Z) δ := (S.pushout_id δ).symm
      _ = S.pushout (0 : Z ⟶ Z) δ := by rw [hZ.eq_of_src (𝟙 Z) 0]
      _ = 0 := S.pushout_zero_mor δ
  subst hδ
  let b : Z ⊞ B ≅ A :=
    { hom := biprod.snd ≫ inv y
      inv := y ≫ biprod.inr
      hom_inv_id := by
        apply biprod.hom_ext'
        · exact hZ.eq_of_src _ _
        · simp
      inv_hom_id := by simp }
  refine S.isETriangle_of_seqEquiv ⟨b, ?_, ?_⟩ (S.isETriangle_zero Z B)
  · exact hZ.eq_of_src _ _
  · simp [b]

/-- Any `E`-triangle `A ⟶ B ⟶ Z` where `Z` is a zero object and `x` is an isomorphism
realizes `δ`. -/
theorem IsETriangle.of_isZero_right (S : ExtriangulatedStructure.{w} C)
    {A B Z : C} (hZ : IsZero Z) (x : A ⟶ B) (y : B ⟶ Z) [IsIso x]
    (δ : S.EObj Z A) : S.IsETriangle x y δ := by
  have hδ : δ = 0 := by
    calc δ = S.pullback (𝟙 Z) δ := (S.pullback_id δ).symm
      _ = S.pullback (0 : Z ⟶ Z) δ := by rw [hZ.eq_of_tgt (𝟙 Z) 0]
      _ = 0 := S.pullback_zero_mor δ
  subst hδ
  let b : A ⊞ Z ≅ B :=
    { hom := biprod.fst ≫ x
      inv := inv x ≫ biprod.inl
      hom_inv_id := by
        apply biprod.hom_ext'
        · simp
        · exact hZ.eq_of_src _ _
      inv_hom_id := by simp }
  refine S.isETriangle_of_seqEquiv ⟨b, ?_, ?_⟩ (S.isETriangle_zero A Z)
  · simp [b]
  · exact hZ.eq_of_tgt _ _

/-- The composite of the two morphisms of an `E`-triangle is zero. -/
@[reassoc]
theorem IsETriangle.comp_eq_zero {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) : x ≫ y = 0 :=
  S.comp_eq_zero_of_realizes h

/-- Exactness of `Hom(E, A) → Hom(E, B) → Hom(E, D)`. -/
theorem IsETriangle.exists_comp_x_eq_iff {S : ExtriangulatedStructure.{w} C} {A B D E : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (g : E ⟶ B) :
    g ≫ y = 0 ↔ ∃ f : E ⟶ A, f ≫ x = g :=
  ⟨fun hgy ↦ S.exists_comp_hom₁_eq_of_comp_hom₂_eq_zero h hgy,
    fun ⟨f, hf⟩ ↦ by rw [← hf, Category.assoc, h.comp_eq_zero, comp_zero]⟩

/-- Exactness of `Hom(E, B) → Hom(E, D) → EObj(E, A)`. -/
theorem IsETriangle.exists_comp_y_eq_iff {S : ExtriangulatedStructure.{w} C} {A B D E : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (k : E ⟶ D) :
    S.pullback k δ = 0 ↔ ∃ g : E ⟶ B, g ≫ y = k :=
  (S.exists_comp_hom₂_eq_iff_pullback_eq_zero h k).symm

/-- Exactness of `Hom(D, E) → Hom(B, E) → Hom(A, E)`. -/
theorem IsETriangle.exists_y_comp_eq_iff {S : ExtriangulatedStructure.{w} C} {A B D E : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (f : B ⟶ E) :
    x ≫ f = 0 ↔ ∃ g : D ⟶ E, y ≫ g = f :=
  ⟨fun hxf ↦ S.exists_hom₂_comp_eq_of_hom₁_comp_eq_zero h hxf,
    fun ⟨g, hg⟩ ↦ by rw [← hg, ← Category.assoc, h.comp_eq_zero, zero_comp]⟩

/-- Exactness of `Hom(B, E) → Hom(A, E) → EObj(D, E)`. -/
theorem IsETriangle.exists_x_comp_eq_iff {S : ExtriangulatedStructure.{w} C} {A B D E : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (f : A ⟶ E) :
    S.pushout f δ = 0 ↔ ∃ g : B ⟶ E, x ≫ g = f :=
  (S.exists_hom₁_comp_eq_iff_pushforward_eq_zero h f).symm

/-- Exactness of `Hom(W, D) → EObj(W, A) → EObj(W, B)`. -/
theorem IsETriangle.pushout_x_eq_zero_iff {S : ExtriangulatedStructure.{w} C} {A B D W : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (ξ : S.EObj W A) :
    S.pushout x ξ = 0 ↔ ∃ k : W ⟶ D, S.pullback k δ = ξ :=
  ⟨fun hx ↦ S.exists_pullback_eq_of_pushforward_eq_zero h hx,
    by rintro ⟨k, rfl⟩; rw [S.pushout_pullback,
      ((h.exists_x_comp_eq_iff x).mpr ⟨𝟙 B, by simp⟩), map_zero]⟩

/-- Exactness of `Hom(A, W) → EObj(D, W) → EObj(B, W)`. -/
theorem IsETriangle.pullback_y_eq_zero_iff {S : ExtriangulatedStructure.{w} C} {A B D W : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (ξ : S.EObj D W) :
    S.pullback y ξ = 0 ↔ ∃ f : A ⟶ W, S.pushout f δ = ξ :=
  ⟨fun hy ↦ S.exists_pushforward_eq_of_pullback_eq_zero h hy,
    by rintro ⟨f, rfl⟩; rw [← S.pushout_pullback,
      ((h.exists_comp_y_eq_iff y).mpr ⟨𝟙 B, by simp⟩), map_zero]⟩

/-- An `E`-triangle splits iff its first morphism is a split monomorphism. -/
theorem IsETriangle.eq_zero_iff_isSplitMono {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) :
    δ = 0 ↔ IsSplitMono x :=
  (CategoryTheory.ExtriangulatedStructure.ETriangle.isSplitMono_hom₁_iff_ext_eq_zero
    ⟨A, B, D, x, y, δ, h⟩).symm

/-- An `E`-triangle splits iff its second morphism is a split epimorphism. -/
theorem IsETriangle.eq_zero_iff_isSplitEpi {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) :
    δ = 0 ↔ IsSplitEpi y :=
  (CategoryTheory.ExtriangulatedStructure.ETriangle.isSplitEpi_hom₂_iff_ext_eq_zero
    ⟨A, B, D, x, y, δ, h⟩).symm

/-- Exactness of `EObj(D, W) → EObj(B, W) → EObj(A, W)`. -/
theorem IsETriangle.pullback_x_eq_zero_iff {S : ExtriangulatedStructure.{w} C} {A B D W : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (ξ : S.EObj B W) :
    S.pullback x ξ = 0 ↔ ∃ η : S.EObj D W, S.pullback y η = ξ :=
  ⟨fun hx ↦ S.exists_pullback_eq_of_pullback_eq_zero h hx,
    by rintro ⟨η, rfl⟩; rw [← S.pullback_comp, h.comp_eq_zero, S.pullback_zero_mor]⟩

/-- A split `E`-triangle (`δ = 0`) identifies its middle object with `A ⊞ D` compatibly with
`biprod.inl` and `biprod.snd`. -/
theorem IsETriangle.iso_biprod_of_eq_zero {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (hδ : δ = 0) :
    ∃ b : B ≅ A ⊞ D, x ≫ b.hom = biprod.inl ∧ b.hom ≫ biprod.snd = y :=
  S.seqEquiv_of_isETriangle (hδ ▸ h) (S.isETriangle_zero A D)

/-- **Weak five lemma (middle component)**: if `(a, b, c)` is a morphism of
`E`-triangles with `a` and `c` isomorphisms, then `b` is an isomorphism. -/
theorem isIso_mid_of_isIso_left_right {S : ExtriangulatedStructure.{w} C}
    {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : S.EObj D' A'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : D ⟶ D'}
    (h : S.IsETriangle x y δ) (h' : S.IsETriangle x' y' δ')
    (hx : x ≫ b = a ≫ x') (hy : b ≫ y' = y ≫ c) (hδ : S.pushout a δ = S.pullback c δ')
    [IsIso a] [IsIso c] : IsIso b :=
  let φ : CategoryTheory.ExtriangulatedStructure.ETriangle.Hom
      ⟨A, B, D, x, y, δ, h⟩ ⟨A', B', D', x', y', δ', h'⟩ :=
    ⟨a, b, c, hx, hy, hδ⟩
  φ.isIso_hom₂_of_isIso_hom₁_hom₃

/-- Transport `IsETriangle` along isomorphisms on the three terms. -/
theorem IsETriangle.isETriangle_of_iso {S : ExtriangulatedStructure.{w} C}
    {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'}
    (a : A ≅ A') (b : B ≅ B') (c : D ≅ D')
    (hx : x ≫ b.hom = a.hom ≫ x') (hy : b.hom ≫ y' = y ≫ c.hom)
    (h : S.IsETriangle x y δ) :
    S.IsETriangle x' y' (S.pullback c.inv (S.pushout a.hom δ)) := by
  refine S.realizes_of_iso a b c hx hy ?_ h
  change CategoryTheory.extPushforward S.E a.hom δ =
    CategoryTheory.extPullback S.E c.hom
      (CategoryTheory.extPullback S.E c.inv (CategoryTheory.extPushforward S.E a.hom δ))
  rw [← CategoryTheory.extPullback_comp, c.hom_inv_id, CategoryTheory.extPullback_id]

/-- Transport `IsETriangle` as an equivalence along isomorphisms on the three terms. -/
theorem IsETriangle.isETriangle_iff_of_iso {S : ExtriangulatedStructure.{w} C}
    {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'}
    (a : A ≅ A') (b : B ≅ B') (c : D ≅ D')
    (hx : x ≫ b.hom = a.hom ≫ x') (hy : b.hom ≫ y' = y ≫ c.hom) :
    S.IsETriangle x y δ ↔
      S.IsETriangle x' y' (S.pullback c.inv (S.pushout a.hom δ)) := by
  refine ⟨fun h ↦ h.isETriangle_of_iso a b c hx hy, fun h' ↦ ?_⟩
  have hx' : x' ≫ b.symm.hom = a.symm.hom ≫ x := by
    simp only [Iso.symm_hom]
    rw [← cancel_epi a.hom, ← Category.assoc, a.hom_inv_id_assoc, ← hx, Category.assoc,
      b.hom_inv_id, Category.comp_id]
  have hy' : b.symm.hom ≫ y = y' ≫ c.symm.hom := by
    simp only [Iso.symm_hom]
    rw [← cancel_mono c.hom, Category.assoc, Category.assoc, c.inv_hom_id, Category.comp_id, ← hy,
      b.inv_hom_id_assoc]
  have hres := h'.isETriangle_of_iso a.symm b.symm c.symm hx' hy'
  simpa [S.pushout_pullback, ← S.pullback_comp, ← S.pushout_comp] using hres

end SectionThree

section Opposite

open Opposite

/-- The **opposite extriangulated structure** on `Cᵒᵖ`: `S.op.EObj Z X := S.EObj X.unop Z.unop`,
with pushout and pullback exchanged and `S.op.IsETriangle x y δ ↔ S.IsETriangle y.unop x.unop δ`. -/
abbrev op (S : ExtriangulatedStructure.{w} C) : ExtriangulatedStructure.{w} Cᵒᵖ :=
  CategoryTheory.ExtriangulatedStructure.op S

lemma op_EObj (S : ExtriangulatedStructure.{w} C) (Z X : Cᵒᵖ) :
    S.op.EObj Z X = S.EObj X.unop Z.unop := rfl

@[simp]
lemma op_pushout (S : ExtriangulatedStructure.{w} C) {Z X X' : Cᵒᵖ} (a : X ⟶ X')
    (δ : S.op.EObj Z X) :
    S.op.pushout a δ = S.pullback a.unop δ := rfl

@[simp]
lemma op_pullback (S : ExtriangulatedStructure.{w} C) {Z' Z X : Cᵒᵖ} (c : Z' ⟶ Z)
    (δ : S.op.EObj Z X) :
    S.op.pullback c δ = S.pushout c.unop δ := rfl

@[simp]
lemma op_isETriangle (S : ExtriangulatedStructure.{w} C) {A B D : Cᵒᵖ}
    (x : A ⟶ B) (y : B ⟶ D) (δ : S.op.EObj D A) :
    S.op.IsETriangle x y δ ↔ S.IsETriangle y.unop x.unop δ :=
  S.op_realizes_iff δ ⟨B, x, y⟩

/-- `S.op` has an `E`-triangle `y.op, x.op` iff `S` has the `E`-triangle `x, y`. -/
theorem op_isETriangle_op (S : ExtriangulatedStructure.{w} C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) (δ : S.EObj D A) :
    S.op.IsETriangle y.op x.op δ ↔ S.IsETriangle x y δ :=
  S.op_realizes_op_iff δ ⟨B, x, y⟩

/-- Exactness of `EObj(W, A) → EObj(W, B) → EObj(W, D)`. -/
theorem IsETriangle.pushout_y_eq_zero_iff {S : ExtriangulatedStructure.{w} C} {A B D W : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (ξ : S.EObj W B) :
    S.pushout y ξ = 0 ↔ ∃ η : S.EObj W A, S.pushout x η = ξ :=
  IsETriangle.pullback_x_eq_zero_iff (S := S.op) ((S.op_isETriangle_op x y δ).mpr h) ξ

end Opposite

section WeakFiveLemmaRest

open Opposite

/-- **Weak five lemma (right component)**: if `(a, b, c)` is a morphism of
`E`-triangles with `a` and `b` isomorphisms, then `c` is an isomorphism. -/
theorem isIso_right_of_isIso_left_mid {S : ExtriangulatedStructure.{w} C}
    {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : S.EObj D' A'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : D ⟶ D'}
    (h : S.IsETriangle x y δ) (h' : S.IsETriangle x' y' δ')
    (hx : x ≫ b = a ≫ x') (hy : b ≫ y' = y ≫ c) (hδ : S.pushout a δ = S.pullback c δ')
    [IsIso a] [IsIso b] : IsIso c :=
  let φ : CategoryTheory.ExtriangulatedStructure.ETriangle.Hom
      ⟨A, B, D, x, y, δ, h⟩ ⟨A', B', D', x', y', δ', h'⟩ :=
    ⟨a, b, c, hx, hy, hδ⟩
  φ.isIso_hom₃_of_isIso_hom₁_hom₂

/-- **Weak five lemma (left component)**: if `(a, b, c)` is a morphism of
`E`-triangles with `b` and `c` isomorphisms, then `a` is an isomorphism. -/
theorem isIso_left_of_isIso_mid_right {S : ExtriangulatedStructure.{w} C}
    {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : S.EObj D' A'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : D ⟶ D'}
    (h : S.IsETriangle x y δ) (h' : S.IsETriangle x' y' δ')
    (hx : x ≫ b = a ≫ x') (hy : b ≫ y' = y ≫ c) (hδ : S.pushout a δ = S.pullback c δ')
    [IsIso b] [IsIso c] : IsIso a :=
  let φ : CategoryTheory.ExtriangulatedStructure.ETriangle.Hom
      ⟨A, B, D, x, y, δ, h⟩ ⟨A', B', D', x', y', δ', h'⟩ :=
    ⟨a, b, c, hx, hy, hδ⟩
  φ.isIso_hom₁_of_isIso_hom₂_hom₃

end WeakFiveLemmaRest

section BaseChangeAndSquares

open Opposite

private theorem isETriangle_graph (S : ExtriangulatedStructure.{w} C) {A D : C} (f : A ⟶ D) :
    S.IsETriangle (biprod.lift f (𝟙 A) : A ⟶ D ⊞ A)
      (biprod.desc (𝟙 D) (-f) : D ⊞ A ⟶ D) (0 : S.EObj D A) := by
  let b : A ⊞ D ≅ D ⊞ A :=
    { hom := biprod.desc (biprod.lift f (𝟙 A)) biprod.inl
      inv := biprod.desc biprod.inr (biprod.inl - f ≫ biprod.inr)
      hom_inv_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp
        · apply biprod.hom_ext <;> simp
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp
        · apply biprod.hom_ext <;> simp }
  refine S.isETriangle_of_seqEquiv ⟨b, ?_, ?_⟩ (S.isETriangle_zero A D)
  · simp [b]
  · apply biprod.hom_ext' <;> simp [b]

/-- **Pushout of an `E`-triangle**: given an `E`-triangle `A → B → C'` realizing `δ` and any
morphism `f : A ⟶ D`, there exists an `E`-triangle `D → E → C'` realizing `pushout f δ` together
with a morphism `g : B ⟶ E` completing the pushout square and making
`A → (f, x) → D ⊞ B → (-d, g) → E` an `E`-triangle realizing `pullback e δ`. -/
theorem pushout_etriangle (S : ExtriangulatedStructure.{w} C) {A B C' D : C}
    {x : A ⟶ B} {y : B ⟶ C'} {δ : S.EObj C' A} (h : S.IsETriangle x y δ) (f : A ⟶ D) :
    ∃ (E : C) (d : D ⟶ E) (e : E ⟶ C') (g : B ⟶ E),
      S.IsETriangle d e (S.pushout f δ) ∧ x ≫ g = f ≫ d ∧ g ≫ e = y ∧
        S.IsETriangle (biprod.lift f x) (biprod.desc (-d) g) (S.pullback e δ) := by
  have h1 := isETriangle_graph S f
  have h2 : S.IsETriangle (biprod.map (𝟙 D) x) (biprod.desc (0 : D ⟶ C') y)
      (S.pushout (biprod.inr : A ⟶ D ⊞ A) δ) := by
    have hb := S.isETriangle_biprod (IsETriangle.id_zero S D) h
    let cIso : (0 : C) ⊞ C' ≅ C' :=
      { hom := biprod.snd
        inv := biprod.inr
        hom_inv_id := by
          apply biprod.hom_ext'
          · exact (isZero_zero C).eq_of_src _ _
          · simp
        inv_hom_id := by simp }
    have htr := hb.isETriangle_of_iso (x' := biprod.map (𝟙 D) x)
      (y' := biprod.desc (0 : D ⟶ C') y) (Iso.refl (D ⊞ A)) (Iso.refl (D ⊞ B)) cIso
      (by simp) (by apply biprod.hom_ext' <;> simp [cIso])
    simp only [Iso.refl_hom, S.pushout_id] at htr
    have hδ : S.pullback cIso.inv
        (S.pullback biprod.fst (S.pushout biprod.inl (0 : S.EObj 0 D)) +
          S.pullback biprod.snd (S.pushout biprod.inr δ)) =
        S.pushout (biprod.inr : A ⟶ D ⊞ A) δ := by
      simp [cIso, ← S.pullback_comp]
    rwa [hδ] at htr
  obtain ⟨E, h', d0, e, δ'', hcomp, hpush, hcomm1, hcomm2, _, hpushδ⟩ := S.et4 h1 h2
  let d := -d0
  let g := (biprod.inr : B ⟶ D ⊞ B) ≫ h'
  have hd0 : (biprod.inl : D ⟶ D ⊞ B) ≫ h' = d0 := by
    have := biprod.inl ≫= hcomm1
    simpa using this.symm
  have hxg : x ≫ g = f ≫ d := by
    have := biprod.inr ≫= hcomm1
    simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc] at this
    simpa [g, d, Preadditive.comp_neg] using this.symm
  have hge : g ≫ e = y := by
    have := biprod.inr ≫= hcomm2
    simpa [g] using this
  have htri1 : S.IsETriangle d e (S.pushout f δ) := by
    let negIso : D ≅ D := ⟨-𝟙 D, -𝟙 D, by simp, by simp⟩
    have htr := hpush.isETriangle_of_iso (x' := d) (y' := e) negIso (Iso.refl E) (Iso.refl C')
      (by simp [d, negIso]) (by simp)
    have hδeq : S.pullback (Iso.refl C').inv
        (S.pushout negIso.hom (S.pushout (biprod.desc (𝟙 D) (-f))
          (S.pushout biprod.inr δ))) = S.pushout f δ := by
      simp [negIso, ← S.pushout_comp]
    rwa [hδeq] at htr
  have htri2 : S.IsETriangle (biprod.lift f x) (biprod.desc (-d) g) (S.pullback e δ) := by
    have hlift : biprod.lift f (𝟙 A) ≫ biprod.map (𝟙 D) x = biprod.lift f x := by
      apply biprod.hom_ext <;> simp
    have hdesc : h' = biprod.desc (-d) g := by
      apply biprod.hom_ext'
      · simp [d, hd0]
      · simp [g]
    have hδ'' : δ'' = S.pullback e δ := by
      have h0 := congrArg (S.pushout (biprod.snd : D ⊞ A ⟶ A)) hpushδ
      simp only [← S.pushout_comp, S.pushout_pullback] at h0
      simpa using h0
    rw [← hlift, ← hdesc, ← hδ'']
    exact hcomp
  exact ⟨E, d, e, g, htri1, hxg, hge, htri2⟩

/-- **Pushout of an `E`-triangle along a given morphism of triangles**: given a morphism
`(f, g, 𝟙 C')` from `(x, y, δ)` to `(d, e, pushout f δ)`, there exists `g' : B ⟶ E` still forming a
morphism `(f, g', 𝟙 C')` such that `A → (f, x) → D ⊞ B → (-d, g') → E` is an `E`-triangle
realizing `pullback e δ`. -/
theorem pushout_etriangle_of_mor (S : ExtriangulatedStructure.{w} C) {A B C' D E : C}
    {x : A ⟶ B} {y : B ⟶ C'} {δ : S.EObj C' A} (h : S.IsETriangle x y δ)
    (f : A ⟶ D) {d : D ⟶ E} {e : E ⟶ C'} (h' : S.IsETriangle d e (S.pushout f δ)) :
    ∃ g' : B ⟶ E, x ≫ g' = f ≫ d ∧ g' ≫ e = y ∧
      S.IsETriangle (biprod.lift f x) (biprod.desc (-d) g') (S.pullback e δ) := by
  obtain ⟨E₁, d₁, e₁, g₁, hd₁e₁, hxg₁, hg₁e₁, hbi⟩ := S.pushout_etriangle h f
  obtain ⟨φ, hφd, hφe⟩ := (seqEquiv_iff _ _ _ _).mp (S.seqEquiv_of_isETriangle hd₁e₁ h')
  refine ⟨g₁ ≫ φ.hom, ?_, ?_, ?_⟩
  · rw [reassoc_of% hxg₁, hφd]
  · rw [Category.assoc, hφe, hg₁e₁]
  · have htr := hbi.isETriangle_of_iso (x' := biprod.lift f x) (y' := biprod.desc (-d) (g₁ ≫ φ.hom))
      (Iso.refl A) (Iso.refl (D ⊞ B)) φ (by simp) (by apply biprod.hom_ext' <;> simp [hφd])
    rw [Iso.refl_hom, S.pushout_id, ← hφe, S.pullback_comp, ← S.pullback_comp φ.inv φ.hom,
      φ.inv_hom_id, S.pullback_id] at htr
    exact htr

private theorem pullback_etriangle_biproduct_helper (S : ExtriangulatedStructure.{w} C)
    {A B C' D E : C} {y : B ⟶ C'} {δ : S.EObj C' A} (f : D ⟶ C') (e : A ⟶ E)
    (d : E ⟶ D) (g : E ⟶ B)
    (htri : S.op.IsETriangle (biprod.lift f.op y.op)
      (biprod.desc (-d.op) g.op) (S.op.pullback e.op δ)) :
    S.IsETriangle (biprod.lift (-d) g) (biprod.desc f y) (S.pushout e δ) := by
  have htr := htri.isETriangle_of_iso
    (x' := (biprod.desc f y).op) (y' := (biprod.lift (-d) g).op)
    (Iso.refl (Opposite.op C')) (biprod.opIso D B).symm (Iso.refl (Opposite.op E))
    (by
      rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
      apply Quiver.Hom.unop_inj
      rw [unop_comp]
      apply biprod.hom_ext'
      · apply Quiver.Hom.op_inj
        simp only [op_comp, Quiver.Hom.op_unop, Category.assoc, biprod.opIso_inv_inl_op]
        rw [biprod.lift_fst, ← op_comp, biprod.inl_desc]
      · apply Quiver.Hom.op_inj
        simp only [op_comp, Quiver.Hom.op_unop, Category.assoc, biprod.opIso_inv_inr_op]
        rw [biprod.lift_snd, ← op_comp, biprod.inr_desc])
    (by
      rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
      apply biprod.hom_ext'
      · rw [biprod.inl_opIso_inv_assoc, ← op_comp, biprod.lift_fst, biprod.inl_desc]
        rfl
      · rw [biprod.inr_opIso_inv_assoc, ← op_comp, biprod.lift_snd, biprod.inr_desc])
  rw [Iso.refl_inv, Iso.refl_hom, S.op.pullback_id, S.op.pushout_id] at htr
  exact (S.op_isETriangle_op _ _ _).mp htr

/-- **Pullback of an `E`-triangle**: given an `E`-triangle `A → B → C'` realizing `δ` and any
morphism `f : D ⟶ C'`, there exists an `E`-triangle `A → E → D` realizing `pullback f δ` together
with `g : E ⟶ B` completing the pullback square and making
`E → (-d, g) → D ⊞ B → (f, y) → C'` an `E`-triangle realizing `pushout e δ`. -/
theorem pullback_etriangle (S : ExtriangulatedStructure.{w} C) {A B C' D : C}
    {x : A ⟶ B} {y : B ⟶ C'} {δ : S.EObj C' A} (h : S.IsETriangle x y δ) (f : D ⟶ C') :
    ∃ (E : C) (e : A ⟶ E) (d : E ⟶ D) (g : E ⟶ B),
      S.IsETriangle e d (S.pullback f δ) ∧ e ≫ g = x ∧ g ≫ y = d ≫ f ∧
        S.IsETriangle (biprod.lift (-d) g) (biprod.desc f y) (S.pushout e δ) := by
  obtain ⟨E₀, d₀, e₀, g₀, htri1, hyf, hge, htri2⟩ :=
    S.op.pushout_etriangle ((S.op_isETriangle_op x y δ).mpr h) f.op
  refine ⟨E₀.unop, e₀.unop, d₀.unop, g₀.unop, (S.op_isETriangle _ _ _).mp htri1,
    by simpa using congrArg Quiver.Hom.unop hge,
    by simpa using congrArg Quiver.Hom.unop hyf, ?_⟩
  exact pullback_etriangle_biproduct_helper S f e₀.unop d₀.unop g₀.unop htri2

/-- **Pullback of an `E`-triangle along a given morphism of triangles**: given an `E`-triangle
`A → E → D` realizing `pullback f δ`, there exists `g' : E ⟶ B` forming a morphism `(𝟙 A, g', f)`
such that `E → (-d, g') → D ⊞ B → (f, y) → C'` is an `E`-triangle realizing `pushout e δ`. -/
theorem pullback_etriangle_of_mor (S : ExtriangulatedStructure.{w} C) {A B C' D E : C}
    {x : A ⟶ B} {y : B ⟶ C'} {δ : S.EObj C' A} (h : S.IsETriangle x y δ)
    (f : D ⟶ C') {e : A ⟶ E} {d : E ⟶ D} (h' : S.IsETriangle e d (S.pullback f δ)) :
    ∃ g' : E ⟶ B, e ≫ g' = x ∧ g' ≫ y = d ≫ f ∧
      S.IsETriangle (biprod.lift (-d) g') (biprod.desc f y) (S.pushout e δ) := by
  obtain ⟨g'₀, h₁, h₂, htri⟩ := S.op.pushout_etriangle_of_mor
    ((S.op_isETriangle_op x y δ).mpr h) f.op ((S.op_isETriangle_op e d (S.pullback f δ)).mpr h')
  refine ⟨g'₀.unop, by simpa using congrArg Quiver.Hom.unop h₂,
    by simpa using congrArg Quiver.Hom.unop h₁, ?_⟩
  exact pullback_etriangle_biproduct_helper S f e d g'₀.unop htri

/-- **Pullback square of two `E`-triangles**: given two `E`-triangles `A₁ → B₁ → C'` and
`A₂ → B₂ → C'` with the same third term, there exists a commutative pullback square `(p₁, p₂)` over
`(y₁, y₂)` completing simultaneously to `E`-triangles `A₁ → M → B₂` (realizing `pullback y₂ δ₁`)
and `A₂ → M → B₁` (realizing `pullback y₁ δ₂`). -/
theorem pullback_square_etriangle (S : ExtriangulatedStructure.{w} C) {A₁ B₁ A₂ B₂ C' : C}
    {x₁ : A₁ ⟶ B₁} {y₁ : B₁ ⟶ C'} {δ₁ : S.EObj C' A₁}
    {x₂ : A₂ ⟶ B₂} {y₂ : B₂ ⟶ C'} {δ₂ : S.EObj C' A₂}
    (h₁ : S.IsETriangle x₁ y₁ δ₁) (h₂ : S.IsETriangle x₂ y₂ δ₂) :
    ∃ (M : C) (m₁ : A₁ ⟶ M) (p₂ : M ⟶ B₂) (m₂ : A₂ ⟶ M) (p₁ : M ⟶ B₁),
      S.IsETriangle m₁ p₂ (S.pullback y₂ δ₁) ∧ S.IsETriangle m₂ p₁ (S.pullback y₁ δ₂) ∧
        m₁ ≫ p₁ = x₁ ∧ m₂ ≫ p₂ = x₂ ∧ p₁ ≫ y₁ = p₂ ≫ y₂ := by
  obtain ⟨M, m₁, p₂, p₁, htri1, hm₁p₁, hp₁y₁, hbi1⟩ := S.pullback_etriangle h₁ y₂
  obtain ⟨M', m'₂, p'₁, p'₂, htri2, hm'₂p'₂, _, hbi2⟩ := S.pullback_etriangle h₂ y₁
  let negM' : M' ≅ M' := ⟨-𝟙 M', -𝟙 M', by simp, by simp⟩
  let swap : B₁ ⊞ B₂ ≅ B₂ ⊞ B₁ := biprod.braiding B₁ B₂
  have hbi2' : S.IsETriangle (biprod.lift (-p'₂) p'₁) (biprod.desc y₂ y₁)
      (S.pushout (-m'₂) δ₂) := by
    have htr := hbi2.isETriangle_of_iso (x' := biprod.lift (-p'₂) p'₁) (y' := biprod.desc y₂ y₁)
      negM' swap (Iso.refl C')
      (by apply biprod.hom_ext <;> simp [negM', swap])
      (by apply biprod.hom_ext' <;> simp [swap])
    simpa [negM', ← S.pushout_comp] using htr
  obtain ⟨a, ha1, ha2⟩ := S.et3op hbi1 hbi2' (b := 𝟙 (B₂ ⊞ B₁)) (c := 𝟙 C') (by simp)
  simp only [Category.comp_id, S.pullback_id] at ha1 ha2
  have : IsIso a := S.isIso_left_of_isIso_mid_right (b := 𝟙 (B₂ ⊞ B₁)) (c := 𝟙 C') hbi1 hbi2'
    (by simpa using ha1) (by simp) (by simpa using ha2)
  have hap₂ : a ≫ p'₂ = p₂ := by
    have h := ha1 =≫ biprod.fst
    simpa using h.symm
  have hap₁ : a ≫ p'₁ = p₁ := by
    have h := ha1 =≫ biprod.snd
    simpa using h.symm
  let m₂ := m'₂ ≫ inv a
  refine ⟨M, m₁, p₂, m₂, p₁, htri1, ?_, hm₁p₁, ?_, hp₁y₁⟩
  · have htr := htri2.isETriangle_of_iso (x' := m₂) (y' := p₁)
      (Iso.refl A₂) (asIso a).symm (Iso.refl B₁)
      (by simp [m₂]) (by simp [← hap₁])
    simpa using htr
  · simp [m₂, ← hap₂, hm'₂p'₂]

/-- **Pushout square of two `E`-triangles**: dual to `pullback_square_etriangle`. -/
theorem pushout_square_etriangle (S : ExtriangulatedStructure.{w} C) {A B₁ C₁ B₂ C₂ : C}
    {x₁ : A ⟶ B₁} {y₁ : B₁ ⟶ C₁} {δ₁ : S.EObj C₁ A}
    {x₂ : A ⟶ B₂} {y₂ : B₂ ⟶ C₂} {δ₂ : S.EObj C₂ A}
    (h₁ : S.IsETriangle x₁ y₁ δ₁) (h₂ : S.IsETriangle x₂ y₂ δ₂) :
    ∃ (M : C) (q₁ : B₁ ⟶ M) (n₂ : M ⟶ C₂) (q₂ : B₂ ⟶ M) (n₁ : M ⟶ C₁),
      S.IsETriangle q₁ n₂ (S.pushout x₁ δ₂) ∧ S.IsETriangle q₂ n₁ (S.pushout x₂ δ₁) ∧
        x₁ ≫ q₁ = x₂ ≫ q₂ ∧ q₁ ≫ n₁ = y₁ ∧ q₂ ≫ n₂ = y₂ := by
  obtain ⟨M, m₁, p₂, m₂, p₁, htri1, htri2, hmp1, hmp2, hp⟩ :=
    S.op.pullback_square_etriangle
      ((S.op_isETriangle_op x₁ y₁ δ₁).mpr h₁) ((S.op_isETriangle_op x₂ y₂ δ₂).mpr h₂)
  exact ⟨M.unop, p₁.unop, m₂.unop, p₂.unop, m₁.unop,
    (S.op_isETriangle _ _ _).mp htri2, (S.op_isETriangle _ _ _).mp htri1,
    Quiver.Hom.op_inj (by simpa using hp), Quiver.Hom.op_inj (by simpa using hmp1),
    Quiver.Hom.op_inj (by simpa using hmp2)⟩

end BaseChangeAndSquares

end ExtriangulatedStructure

end CategoryTheory.Extriangulated
