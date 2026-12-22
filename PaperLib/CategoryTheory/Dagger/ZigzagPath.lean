module

public import PaperLib.CategoryTheory.Dagger.StrictIso

/-!
# Zigzag Paths and Normal Forms in Dagger Categories

This module develops free zigzag paths over an arbitrary category `B` and establishes the
canonical normal-form theorem for zigzag paths modulo identity-edge cancellation.

Given a category `B`, a `PreZigzag B X Y` is a finite nonempty chain of cospans
`X ⟶ M₁ ⟵ Z₁ ⟶ ⋯ ⟵ Y` representing formal composites of morphisms and formal daggers.
Generating cancellation moves (`PreZigzag.ZigzagStep`) eliminate identity transport edges
`eqToHom h` along the middle junctions, generating the zigzag equivalence relation
`PreZigzag.ZigzagRel`.

The recursive normalizer `PreZigzag.norm` collapses every `PreZigzag` to a unique
reduced normal representative `PreZigzag.IsNormal` of minimal length, invariant under
`PreZigzag.ZigzagRel` and preserving evaluation `PreZigzag.eval` into any `DaggerCategory`.

## Main declarations

- `CategoryTheory.ZigzagDagger.IsIdHom`, `CategoryTheory.ZigzagDagger.isIdHom_def`,
  `CategoryTheory.ZigzagDagger.isIdHom_iff`, `CategoryTheory.ZigzagDagger.isIdHom_iff_eq_id`.
- `CategoryTheory.ZigzagDagger.PreZigzag`, `CategoryTheory.ZigzagDagger.PreZigzag.length`,
  `CategoryTheory.ZigzagDagger.PreZigzag.append`, `CategoryTheory.ZigzagDagger.PreZigzag.rev`,
  `CategoryTheory.ZigzagDagger.PreZigzag.prependLeft`,
  `CategoryTheory.ZigzagDagger.PreZigzag.headIsId`,
  `CategoryTheory.ZigzagDagger.PreZigzag.IsNormal`,
  `CategoryTheory.ZigzagDagger.PreZigzag.map`, `CategoryTheory.ZigzagDagger.PreZigzag.eval`.
- `CategoryTheory.ZigzagDagger.PreZigzag.ZigzagStep`,
  `CategoryTheory.ZigzagDagger.PreZigzag.ZigzagRel`,
  `CategoryTheory.ZigzagDagger.PreZigzag.setoid`,
  `CategoryTheory.ZigzagDagger.PreZigzag.eval_eq_of_zigzagRel`.
- `CategoryTheory.ZigzagDagger.PreZigzag.normCons`,
  `CategoryTheory.ZigzagDagger.PreZigzag.norm`,
  `CategoryTheory.ZigzagDagger.PreZigzag.norm_isNormal`,
  `CategoryTheory.ZigzagDagger.PreZigzag.zigzagRel_norm`,
  `CategoryTheory.ZigzagDagger.PreZigzag.norm_eq_iff_zigzagRel`,
  `CategoryTheory.ZigzagDagger.PreZigzag.eq_of_zigzagRel_of_isNormal`,
  `CategoryTheory.ZigzagDagger.PreZigzag.length_le_of_zigzagRel_of_isNormal`.
- `CategoryTheory.ZigzagDagger.cancellableExample`,
  `CategoryTheory.ZigzagDagger.normalLenTwoExample`.

## References

* Jean-Simon Pacaud Lemay, *Characterizing (Co)Free Dagger Categories*, arXiv:2609.14285 (2026)
  (source licensed under CC BY 4.0).
-/

public section

universe v v₁ v₂ u u₁ u₂

namespace CategoryTheory.ZigzagDagger

open scoped CategoryTheory.DaggerCategory

/-! ### 1. Equality-Transport Identity Morphisms -/

section IsIdHom

variable {B : Type u} [Category.{v} B]

/-- A morphism `f : X ⟶ Y` is an equality-transport identity morphism if `f = eqToHom h` for
some equality `h : X = Y`. -/
def IsIdHom {X Y : B} (f : X ⟶ Y) : Prop :=
  ∃ h : X = Y, f = eqToHom h

/-- Definitional characterization of `IsIdHom`. -/
theorem isIdHom_def {X Y : B} (f : X ⟶ Y) :
    IsIdHom f ↔ ∃ h : X = Y, f = eqToHom h := by rfl

/-- Characterization of `IsIdHom`. -/
theorem isIdHom_iff {X Y : B} (f : X ⟶ Y) :
    IsIdHom f ↔ ∃ h : X = Y, f = eqToHom h := by rfl

/-- Every identity morphism `𝟙 X` satisfies `IsIdHom`. -/
@[simp]
theorem isIdHom_id (X : B) : IsIdHom (𝟙 X) := by
  exact ⟨rfl, (eqToHom_refl X rfl).symm⟩

/-- Every `eqToHom h` satisfies `IsIdHom`. -/
@[simp]
theorem isIdHom_eqToHom {X Y : B} (h : X = Y) : IsIdHom (eqToHom h) := by
  exact ⟨h, rfl⟩

/-- When an object equality `h : X = Y` is supplied, `IsIdHom f` holds iff `f = eqToHom h`. -/
theorem isIdHom_eqToHom_iff {X Y : B} (h : X = Y) {f : X ⟶ Y} :
    IsIdHom f ↔ f = eqToHom h := by
  subst h
  constructor
  · rintro ⟨h', rfl⟩
    simp
  · intro hf
    exact ⟨rfl, hf⟩

/-- An endomorphism `f : X ⟶ X` satisfies `IsIdHom f` if and only if `f = 𝟙 X`. -/
theorem isIdHom_iff_eq_id {X : B} {f : X ⟶ X} : IsIdHom f ↔ f = 𝟙 X := by
  simpa only [eqToHom_refl] using isIdHom_eqToHom_iff (rfl : X = X) (f := f)

end IsIdHom

/-! ### 2. Pre-Zigzags and Structural Operations -/

/-- A pre-zigzag path from `X` to `Y` in a category `B`: a nonempty sequence of cospans
`X ⟶ M ⟵ Z` representing formal composites of morphisms and formal daggers. -/
inductive PreZigzag (B : Type u) [Category.{v} B] : B → B → Type (max u v) where
  | single {X M Y : B} (f : X ⟶ M) (g : Y ⟶ M) : PreZigzag B X Y
  | cons {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M) (rest : PreZigzag B Z Y) : PreZigzag B X Y

namespace PreZigzag

section Operations

variable {B : Type u} [Category.{v} B]

/-- Number of cospan segments in a `PreZigzag`. -/
def length {X Y : B} : PreZigzag B X Y → ℕ
  | single _ _ => 1
  | cons _ _ rest => rest.length + 1

/-- Length of a single-cospan `PreZigzag`. -/
@[simp, grind =]
theorem length_single {X M Y : B} (f : X ⟶ M) (g : Y ⟶ M) :
    (single f g).length = 1 := by rfl

/-- Length of a `cons` `PreZigzag`. -/
@[simp, grind =]
theorem length_cons {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M) (rest : PreZigzag B Z Y) :
    (cons f g rest).length = rest.length + 1 := by rfl

/-- Every `PreZigzag` has positive length. -/
@[simp]
theorem length_pos {X Y : B} (p : PreZigzag B X Y) : 0 < p.length := by
  cases p <;> simp

/-- Concatenation of two composable `PreZigzag` paths. -/
def append {X Y Z : B} : PreZigzag B X Y → PreZigzag B Y Z → PreZigzag B X Z
  | single f g, q => cons f g q
  | cons f g rest, q => cons f g (rest.append q)

/-- Appending to a single-cospan `PreZigzag` yields `cons`. -/
@[simp, grind =]
theorem append_single {X M Y Z : B} (f : X ⟶ M) (g : Y ⟶ M) (q : PreZigzag B Y Z) :
    (single f g).append q = cons f g q := by rfl

/-- Appending to a `cons` `PreZigzag` recurses on the tail. -/
@[simp, grind =]
theorem append_cons {X M W Y Z : B} (f : X ⟶ M) (g : W ⟶ M)
    (rest : PreZigzag B W Y) (q : PreZigzag B Y Z) :
    (cons f g rest).append q = cons f g (rest.append q) := by rfl

/-- Concatenation of `PreZigzag` paths is associative. -/
@[simp]
theorem append_assoc {X Y Z W : B}
    (p : PreZigzag B X Y) (q : PreZigzag B Y Z) (r : PreZigzag B Z W) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih]

/-- Length is additive under `append`. -/
@[simp, grind =]
theorem length_append {X Y Z : B} (p : PreZigzag B X Y) (q : PreZigzag B Y Z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | single f g => simp [Nat.add_comm]
  | cons f g rest ih => simp [ih, Nat.add_right_comm]

/-- Formal dagger reversal of a `PreZigzag`. -/
def rev {X Y : B} : PreZigzag B X Y → PreZigzag B Y X
  | single f g => single g f
  | cons f g rest => rest.rev.append (single g f)

/-- Reversal of a single-cospan `PreZigzag`. -/
@[simp, grind =]
theorem rev_single {X M Y : B} (f : X ⟶ M) (g : Y ⟶ M) :
    (single f g).rev = single g f := by rfl

/-- Reversal of a `cons` `PreZigzag`. -/
@[simp, grind =]
theorem rev_cons {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M) (rest : PreZigzag B Z Y) :
    (cons f g rest).rev = rest.rev.append (single g f) := by rfl

/-- Reversal reverses concatenation order. -/
@[simp]
theorem rev_append {X Y Z : B} (p : PreZigzag B X Y) (q : PreZigzag B Y Z) :
    (p.append q).rev = q.rev.append p.rev := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih]

/-- Reversal is an involution on `PreZigzag`. -/
@[simp]
theorem rev_rev {X Y : B} (p : PreZigzag B X Y) : p.rev.rev = p := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih]

/-- Length is preserved by reversal. -/
@[simp, grind =]
theorem length_rev {X Y : B} (p : PreZigzag B X Y) : p.rev.length = p.length := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih]

/-- Pre-compose the leading forward morphism of a `PreZigzag` with `u : X' ⟶ X`. -/
def prependLeft {X' X Y : B} (u : X' ⟶ X) : PreZigzag B X Y → PreZigzag B X' Y
  | single f g => single (u ≫ f) g
  | cons f g rest => cons (u ≫ f) g rest

/-- Left-prepending on a single-cospan `PreZigzag`. -/
@[simp, grind =]
theorem prependLeft_single {X' X M Y : B} (u : X' ⟶ X) (f : X ⟶ M) (g : Y ⟶ M) :
    (single f g).prependLeft u = single (u ≫ f) g := by rfl

/-- Left-prepending on a `cons` `PreZigzag`. -/
@[simp, grind =]
theorem prependLeft_cons {X' X M Z Y : B} (u : X' ⟶ X) (f : X ⟶ M) (g : Z ⟶ M)
    (rest : PreZigzag B Z Y) :
    (cons f g rest).prependLeft u = cons (u ≫ f) g rest := by rfl

/-- Left-prepending the identity morphism leaves a `PreZigzag` unchanged. -/
@[simp]
theorem prependLeft_id {X Y : B} (p : PreZigzag B X Y) : p.prependLeft (𝟙 X) = p := by
  cases p <;> simp

/-- Left-prepending is compatible with categorical composition. -/
@[simp]
theorem prependLeft_prependLeft {X'' X' X Y : B} (u : X'' ⟶ X') (v : X' ⟶ X)
    (p : PreZigzag B X Y) :
    (p.prependLeft v).prependLeft u = p.prependLeft (u ≫ v) := by
  cases p <;> simp [Category.assoc]

/-- Left-prepending preserves length. -/
@[simp, grind =]
theorem length_prependLeft {X' X Y : B} (u : X' ⟶ X) (p : PreZigzag B X Y) :
    (p.prependLeft u).length = p.length := by
  cases p <;> simp

/-- Concatenation commutes with left-prepending on the first factor. -/
theorem append_prependLeft {X' X Y Z : B} (u : X' ⟶ X)
    (p : PreZigzag B X Y) (q : PreZigzag B Y Z) :
    (p.prependLeft u).append q = (p.append q).prependLeft u := by
  cases p <;> simp

/-- Predicate holding when the initial forward leg of a `PreZigzag` satisfies `IsIdHom`. -/
def headIsId {X Y : B} : PreZigzag B X Y → Prop
  | single f _ => IsIdHom f
  | cons f _ _ => IsIdHom f

/-- Characterization of `headIsId` on `single`. -/
@[simp, grind =]
theorem headIsId_single {X M Y : B} (f : X ⟶ M) (g : Y ⟶ M) :
    (single f g).headIsId ↔ IsIdHom f := by rfl

/-- Characterization of `headIsId` on `cons`. -/
@[simp, grind =]
theorem headIsId_cons {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M) (rest : PreZigzag B Z Y) :
    (cons f g rest).headIsId ↔ IsIdHom f := by rfl

/-- Concatenation preserves `headIsId` of the prefix. -/
@[simp]
theorem headIsId_append {X Y Z : B} (p : PreZigzag B X Y) (q : PreZigzag B Y Z) :
    (p.append q).headIsId ↔ p.headIsId := by
  cases p <;> simp

/-- Normal-form predicate: no intermediate backward leg (`g`) or following forward leg
(`rest.headIsId`) is an equality-transport identity morphism. -/
def IsNormal {X Y : B} : PreZigzag B X Y → Prop
  | single _ _ => True
  | cons _ g rest => ¬ IsIdHom g ∧ ¬ rest.headIsId ∧ rest.IsNormal

/-- Every single-cospan `PreZigzag` is normal. -/
@[simp, grind =]
theorem isNormal_single {X M Y : B} (f : X ⟶ M) (g : Y ⟶ M) :
    (single f g).IsNormal ↔ True := by rfl

/-- Characterization of `IsNormal` on `cons`. -/
@[simp, grind =]
theorem isNormal_cons {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M) (rest : PreZigzag B Z Y) :
    (cons f g rest).IsNormal ↔ ¬ IsIdHom g ∧ ¬ rest.headIsId ∧ rest.IsNormal := by rfl

/-- Left-prepending preserves normality. -/
@[simp]
theorem isNormal_prependLeft {X' X Y : B} (u : X' ⟶ X) (p : PreZigzag B X Y) :
    (p.prependLeft u).IsNormal ↔ p.IsNormal := by
  cases p <;> simp

end Operations

section MapEval

/-- Functorial pushforward of a `PreZigzag` along `F : B₁ ⥤ B₂`. -/
def map {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) {X Y : B₁} : PreZigzag B₁ X Y → PreZigzag B₂ (F.obj X) (F.obj Y)
  | single f g => single (F.map f) (F.map g)
  | cons f g rest => cons (F.map f) (F.map g) (rest.map F)

/-- Action of `map` on a single-cospan `PreZigzag`. -/
@[simp, grind =]
theorem map_single {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) {X M Y : B₁} (f : X ⟶ M) (g : Y ⟶ M) :
    (single f g).map F = single (F.map f) (F.map g) := by rfl

/-- Action of `map` on a `cons` `PreZigzag`. -/
@[simp, grind =]
theorem map_cons {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) {X M Z Y : B₁} (f : X ⟶ M) (g : Z ⟶ M) (rest : PreZigzag B₁ Z Y) :
    (cons f g rest).map F = cons (F.map f) (F.map g) (rest.map F) := by rfl

/-- Pushing forward along the identity functor is the identity on `PreZigzag`. -/
@[simp]
theorem map_id {B : Type u} [Category.{v} B] {X Y : B} (p : PreZigzag B X Y) :
    p.map (𝟭 B) = p := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih]

/-- Pushing forward along a composite functor equals iterated pushforward. -/
@[simp]
theorem map_comp {B₁ : Type u₁} [Category.{v₁} B₁]
    {B₂ : Type u₂} [Category.{v₂} B₂] {B₃ : Type*} [Category B₃]
    (F : B₁ ⥤ B₂) (G : B₂ ⥤ B₃) {X Y : B₁} (p : PreZigzag B₁ X Y) :
    p.map (F ⋙ G) = (p.map F).map G := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih]

/-- Functorial pushforward preserves concatenation. -/
@[simp]
theorem map_append {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) {X Y Z : B₁} (p : PreZigzag B₁ X Y) (q : PreZigzag B₁ Y Z) :
    (p.append q).map F = (p.map F).append (q.map F) := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih]

/-- Functorial pushforward commutes with reversal. -/
@[simp]
theorem map_rev {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) {X Y : B₁} (p : PreZigzag B₁ X Y) :
    p.rev.map F = (p.map F).rev := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih]

/-- Functorial pushforward commutes with left-prepending. -/
@[simp]
theorem map_prependLeft {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) {X' X Y : B₁} (u : X' ⟶ X) (p : PreZigzag B₁ X Y) :
    (p.prependLeft u).map F = (p.map F).prependLeft (F.map u) := by
  cases p <;> simp

/-- Functorial pushforward preserves length. -/
@[simp, grind =]
theorem length_map {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    (F : B₁ ⥤ B₂) {X Y : B₁} (p : PreZigzag B₁ X Y) :
    (p.map F).length = p.length := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih]

/-- Evaluation of a `PreZigzag` in `B` along a functor `F : B ⥤ C` into a dagger category `C`. -/
def eval {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [DaggerCategory.{v₂} C]
    (F : B ⥤ C) {X Y : B} : PreZigzag B X Y → (F.obj X ⟶ F.obj Y)
  | single f g => F.map f ≫ (F.map g)†
  | cons f g rest => (F.map f ≫ (F.map g)†) ≫ rest.eval F

/-- Evaluation of a single-cospan `PreZigzag`. -/
@[simp, grind =]
theorem eval_single {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [DaggerCategory.{v₂} C]
    (F : B ⥤ C) {X M Y : B} (f : X ⟶ M) (g : Y ⟶ M) :
    (single f g).eval F = F.map f ≫ (F.map g)† := by rfl

/-- Evaluation of a `cons` `PreZigzag`. -/
@[simp, grind =]
theorem eval_cons {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [DaggerCategory.{v₂} C]
    (F : B ⥤ C) {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M) (rest : PreZigzag B Z Y) :
    (cons f g rest).eval F = (F.map f ≫ (F.map g)†) ≫ rest.eval F := by rfl

/-- Evaluation sends concatenation of `PreZigzag` paths to composition in `C`. -/
@[simp]
theorem eval_append {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [DaggerCategory.{v₂} C]
    (F : B ⥤ C) {X Y Z : B} (p : PreZigzag B X Y) (q : PreZigzag B Y Z) :
    (p.append q).eval F = p.eval F ≫ q.eval F := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih, Category.assoc]

/-- Evaluation sends reversal of `PreZigzag` paths to `(·†)` in `C`. -/
@[simp]
theorem eval_rev {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [DaggerCategory.{v₂} C]
    (F : B ⥤ C) {X Y : B} (p : PreZigzag B X Y) :
    p.rev.eval F = (p.eval F)† := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih, Category.assoc]

/-- Evaluation sends left-prepending by `u` to pre-composition with `F.map u`. -/
@[simp]
theorem eval_prependLeft {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [DaggerCategory.{v₂} C]
    (F : B ⥤ C) {X' X Y : B} (u : X' ⟶ X) (p : PreZigzag B X Y) :
    (p.prependLeft u).eval F = F.map u ≫ p.eval F := by
  cases p <;> simp [Category.assoc]

/-- Evaluation commutes with functorial pushforward along `G : B₁ ⥤ B₂`. -/
@[simp]
theorem eval_map {B₁ : Type u₁} [Category.{v₁} B₁] {B₂ : Type u₂} [Category.{v₂} B₂]
    {C : Type*} [DaggerCategory C] (G : B₁ ⥤ B₂) (F : B₂ ⥤ C) {X Y : B₁}
    (p : PreZigzag B₁ X Y) :
    (p.map G).eval F = p.eval (G ⋙ F) := by
  induction p with
  | single f g => simp
  | cons f g rest ih => simp [ih]

end MapEval

/-! ### 3. Zigzag Cancellation Steps and Equivalence Relation -/

section Relation

variable {B : Type u} [Category.{v} B]

/-- Elementary single-step cancellation relation eliminating an equality-transport identity
morphism `eqToHom h` across an interior cospan junction. -/
inductive ZigzagStep : ∀ {X Y : B}, PreZigzag B X Y → PreZigzag B X Y → Prop where
  | cancelMidRight {X M Z Y : B} (f : X ⟶ M) {h : Z = M} (rest : PreZigzag B Z Y) :
      ZigzagStep (cons f (eqToHom h) rest) (rest.prependLeft (f ≫ eqToHom h.symm))
  | cancelMidLeftSingle {X M Z M' Y : B} (f : X ⟶ M) (g : Z ⟶ M) {h : Z = M'}
      (g' : Y ⟶ M') :
      ZigzagStep (cons f g (single (eqToHom h) g')) (single f (g' ≫ eqToHom h.symm ≫ g))
  | cancelMidLeftCons {X M Z M' W Y : B} (f : X ⟶ M) (g : Z ⟶ M) {h : Z = M'}
      (g' : W ⟶ M') (rest : PreZigzag B W Y) :
      ZigzagStep (cons f g (cons (eqToHom h) g' rest))
        (cons f (g' ≫ eqToHom h.symm ≫ g) rest)
  | cong {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M) {r₁ r₂ : PreZigzag B Z Y} :
      ZigzagStep r₁ r₂ → ZigzagStep (cons f g r₁) (cons f g r₂)

/-- The zigzag equivalence relation on `PreZigzag B X Y`, defined as the reflexive symmetric
transitive closure of `ZigzagStep`. -/
def ZigzagRel {X Y : B} : PreZigzag B X Y → PreZigzag B X Y → Prop :=
  Relation.EqvGen ZigzagStep

/-- Definitional characterization of `ZigzagRel`. -/
theorem zigzagRel_def {X Y : B} (p q : PreZigzag B X Y) :
    ZigzagRel p q ↔ Relation.EqvGen ZigzagStep p q := by rfl

/-- Characterization of `ZigzagRel`. -/
theorem zigzagRel_iff {X Y : B} (p q : PreZigzag B X Y) :
    ZigzagRel p q ↔ Relation.EqvGen ZigzagStep p q := by rfl

/-- Reflexivity of `ZigzagRel`. -/
theorem zigzagRel_refl {X Y : B} (p : PreZigzag B X Y) : ZigzagRel p p := by
  exact Relation.EqvGen.refl p

/-- Symmetry of `ZigzagRel`. -/
theorem zigzagRel_symm {X Y : B} {p q : PreZigzag B X Y} (h : ZigzagRel p q) :
    ZigzagRel q p := by
  exact Relation.EqvGen.symm _ _ h

/-- Transitivity of `ZigzagRel`. -/
theorem zigzagRel_trans {X Y : B} {p q r : PreZigzag B X Y}
    (h₁ : ZigzagRel p q) (h₂ : ZigzagRel q r) : ZigzagRel p r := by
  exact Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Canonical `Setoid` on `PreZigzag B X Y` induced by `ZigzagRel`. -/
@[expose]
def setoid (B : Type u) [Category.{v} B] (X Y : B) : Setoid (PreZigzag B X Y) where
  r := ZigzagRel
  iseqv := ⟨zigzagRel_refl, zigzagRel_symm, zigzagRel_trans⟩

/-- Every elementary `ZigzagStep` induces `ZigzagRel`. -/
theorem ZigzagStep.zigzagRel {X Y : B} {p q : PreZigzag B X Y} (h : ZigzagStep p q) :
    ZigzagRel p q := by
  exact Relation.EqvGen.rel _ _ h

/-- Congruence of `ZigzagRel` under `cons`. -/
theorem zigzagRel_cong {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M) {r₁ r₂ : PreZigzag B Z Y}
    (h : ZigzagRel r₁ r₂) : ZigzagRel (cons f g r₁) (cons f g r₂) := by
  rw [zigzagRel_iff] at h
  induction h using Relation.EqvGen.rec with
  | rel _ _ hstep => exact (ZigzagStep.cong f g hstep).zigzagRel
  | refl _ => exact zigzagRel_refl _
  | symm _ _ _ ih => exact zigzagRel_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact zigzagRel_trans ih₁ ih₂

/-- Left-prepending preserves `ZigzagStep`. -/
theorem ZigzagStep.prependLeft {X' X Y : B} (u : X' ⟶ X) {p q : PreZigzag B X Y}
    (h : ZigzagStep p q) : ZigzagStep (p.prependLeft u) (q.prependLeft u) := by
  cases h with
  | cancelMidRight f rest =>
    simpa [Category.assoc] using ZigzagStep.cancelMidRight (u ≫ f) rest
  | cancelMidLeftSingle f g g' =>
    simpa using ZigzagStep.cancelMidLeftSingle (u ≫ f) g g'
  | cancelMidLeftCons f g g' rest =>
    simpa using ZigzagStep.cancelMidLeftCons (u ≫ f) g g' rest
  | cong f g hstep =>
    exact ZigzagStep.cong (u ≫ f) g hstep

/-- Left-prepending preserves `ZigzagRel`. -/
theorem zigzagRel_prependLeft {X' X Y : B} (u : X' ⟶ X) {p q : PreZigzag B X Y}
    (h : ZigzagRel p q) : ZigzagRel (p.prependLeft u) (q.prependLeft u) := by
  rw [zigzagRel_iff] at h
  induction h using Relation.EqvGen.rec with
  | rel _ _ hstep => exact (hstep.prependLeft u).zigzagRel
  | refl _ => exact zigzagRel_refl _
  | symm _ _ _ ih => exact zigzagRel_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact zigzagRel_trans ih₁ ih₂

/-- Concatenating a suffix on the right preserves `ZigzagStep`. -/
theorem ZigzagStep.append_left {X Y Z : B} {p₁ p₂ : PreZigzag B X Y}
    (h : ZigzagStep p₁ p₂) (q : PreZigzag B Y Z) :
    ZigzagStep (p₁.append q) (p₂.append q) := by
  induction h with
  | cancelMidRight f rest =>
    rw [append_cons, append_prependLeft]
    exact ZigzagStep.cancelMidRight f (rest.append q)
  | cancelMidLeftSingle f g g' =>
    exact ZigzagStep.cancelMidLeftCons f g g' q
  | cancelMidLeftCons f g g' rest =>
    exact ZigzagStep.cancelMidLeftCons f g g' (rest.append q)
  | cong f g _ ih =>
    exact ZigzagStep.cong f g (ih q)

/-- Left congruence of `ZigzagRel` under `append`. -/
theorem zigzagRel_append_left {X Y Z : B} {p₁ p₂ : PreZigzag B X Y}
    (h : ZigzagRel p₁ p₂) (q : PreZigzag B Y Z) :
    ZigzagRel (p₁.append q) (p₂.append q) := by
  rw [zigzagRel_iff] at h
  induction h using Relation.EqvGen.rec with
  | rel _ _ hstep => exact (hstep.append_left q).zigzagRel
  | refl _ => exact zigzagRel_refl _
  | symm _ _ _ ih => exact zigzagRel_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact zigzagRel_trans ih₁ ih₂

/-- Right congruence of `ZigzagRel` under `append`. -/
theorem zigzagRel_append_right {X Y Z : B} (p : PreZigzag B X Y)
    {q₁ q₂ : PreZigzag B Y Z} (h : ZigzagRel q₁ q₂) :
    ZigzagRel (p.append q₁) (p.append q₂) := by
  induction p with
  | single f g => exact zigzagRel_cong f g h
  | cons f g rest ih => exact zigzagRel_cong f g (ih h)

/-- Full congruence of `ZigzagRel` under `append`. -/
theorem zigzagRel_append {X Y Z : B} {p₁ p₂ : PreZigzag B X Y}
    {q₁ q₂ : PreZigzag B Y Z} (hp : ZigzagRel p₁ p₂) (hq : ZigzagRel q₁ q₂) :
    ZigzagRel (p₁.append q₁) (p₂.append q₂) :=
  zigzagRel_trans (zigzagRel_append_left hp q₁) (zigzagRel_append_right p₂ hq)

private theorem zigzagStep_rev {X Y : B} {p q : PreZigzag B X Y} (h : ZigzagStep p q) :
    ZigzagRel p.rev q.rev := by
  induction h with
  | @cancelMidRight _ M Z _ f h rest =>
    subst h
    cases rest with
    | single f₀ g₀ =>
      simpa [Category.assoc] using
        (ZigzagStep.cancelMidLeftSingle g₀ f₀ (h := rfl) f).zigzagRel
    | cons f₀ g₀ r₀ =>
      have hinner : ZigzagRel (cons g₀ f₀ (single (eqToHom (rfl : Z = Z)) f))
          (single g₀ ((f ≫ eqToHom (rfl : Z = Z)) ≫ f₀)) := by
        simpa [Category.assoc] using
          (ZigzagStep.cancelMidLeftSingle g₀ f₀ (h := rfl) f).zigzagRel
      simpa [append_assoc] using zigzagRel_append_right r₀.rev hinner
  | @cancelMidLeftSingle _ M Z M' _ f g h g' =>
    subst h
    simpa [Category.assoc] using
      (ZigzagStep.cancelMidRight g' (h := rfl) (single g f)).zigzagRel
  | @cancelMidLeftCons _ M Z M' W _ f g h g' rest =>
    subst h
    have hinner : ZigzagRel (cons g' (eqToHom (rfl : Z = Z)) (single g f))
        ((single g f).prependLeft (g' ≫ eqToHom (rfl : Z = Z))) :=
      (ZigzagStep.cancelMidRight g' (h := rfl) (single g f)).zigzagRel
    simpa [append_assoc, Category.assoc] using zigzagRel_append_right rest.rev hinner
  | cong f g _ ih =>
    exact zigzagRel_append_left ih (single g f)

/-- Reversal preserves `ZigzagRel`. -/
theorem zigzagRel_rev {X Y : B} {p q : PreZigzag B X Y} (h : ZigzagRel p q) :
    ZigzagRel p.rev q.rev := by
  rw [zigzagRel_iff] at h
  induction h using Relation.EqvGen.rec with
  | rel _ _ hstep => exact zigzagStep_rev hstep
  | refl _ => exact zigzagRel_refl _
  | symm _ _ _ ih => exact zigzagRel_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact zigzagRel_trans ih₁ ih₂

/-- Functorial pushforward preserves `ZigzagStep`. -/
theorem ZigzagStep.map {B₁ : Type u₁} [Category.{v₁} B₁]
    {B₂ : Type u₂} [Category.{v₂} B₂] (F : B₁ ⥤ B₂) {X Y : B₁}
    {p q : PreZigzag B₁ X Y} (h : ZigzagStep p q) :
    ZigzagStep (p.map F) (q.map F) := by
  induction h with
  | @cancelMidRight _ M Z _ f h rest =>
    subst h
    simpa [eqToHom_refl] using
      ZigzagStep.cancelMidRight (F.map f) (h := rfl) (rest.map F)
  | @cancelMidLeftSingle _ M Z M' _ f g h g' =>
    subst h
    simpa [eqToHom_refl] using
      ZigzagStep.cancelMidLeftSingle (F.map f) (F.map g) (h := rfl) (F.map g')
  | @cancelMidLeftCons _ M Z M' W _ f g h g' rest =>
    subst h
    simpa [eqToHom_refl] using
      ZigzagStep.cancelMidLeftCons (F.map f) (F.map g) (h := rfl) (F.map g') (rest.map F)
  | cong f g _ ih =>
    exact ZigzagStep.cong (F.map f) (F.map g) ih

/-- Functorial pushforward preserves `ZigzagRel`. -/
theorem zigzagRel_map {B₁ : Type u₁} [Category.{v₁} B₁]
    {B₂ : Type u₂} [Category.{v₂} B₂] (F : B₁ ⥤ B₂) {X Y : B₁}
    {p q : PreZigzag B₁ X Y} (h : ZigzagRel p q) :
    ZigzagRel (p.map F) (q.map F) := by
  rw [zigzagRel_iff] at h
  induction h using Relation.EqvGen.rec with
  | rel _ _ hstep => exact (hstep.map F).zigzagRel
  | refl _ => exact zigzagRel_refl _
  | symm _ _ _ ih => exact zigzagRel_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact zigzagRel_trans ih₁ ih₂

/-- An elementary `ZigzagStep` preserves evaluation in any dagger category `C`. -/
theorem eval_eq_of_zigzagStep {C : Type u₂} [DaggerCategory.{v₂} C]
    (F : B ⥤ C) {X Y : B} {p q : PreZigzag B X Y} (h : ZigzagStep p q) :
    p.eval F = q.eval F := by
  induction h with
  | @cancelMidRight _ M Z _ f h rest =>
    subst h
    simp
  | @cancelMidLeftSingle _ M Z M' _ f g h g' =>
    subst h
    simp [Category.assoc]
  | @cancelMidLeftCons _ M Z M' W _ f g h g' rest =>
    subst h
    simp [Category.assoc]
  | cong f g _ ih =>
    simp [ih]

/-- Zigzag-equivalent paths have equal evaluations in every dagger category `C`. -/
theorem eval_eq_of_zigzagRel {C : Type u₂} [DaggerCategory.{v₂} C]
    (F : B ⥤ C) {X Y : B} {p q : PreZigzag B X Y} (h : ZigzagRel p q) :
    p.eval F = q.eval F := by
  rw [zigzagRel_iff] at h
  induction h using Relation.EqvGen.rec with
  | rel _ _ hstep => exact eval_eq_of_zigzagStep F hstep
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Relation

/-! ### 4. Normalizer and Confluence Theorem -/

section Normalizer

variable {B : Type u} [Category.{v} B]

/-- Prepend a single cospan `(f, g)` onto a (typically normal) `PreZigzag` `rest`,
performing all resulting identity-transport cancellations greedily. -/
noncomputable def normCons {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M) :
    PreZigzag B Z Y → PreZigzag B X Y
  | single f' g' => by
    classical
    exact
      if hg : IsIdHom g then
        (single f' g').prependLeft (f ≫ eqToHom hg.choose.symm)
      else if hf' : IsIdHom f' then
        single f (g' ≫ eqToHom hf'.choose.symm ≫ g)
      else
        cons f g (single f' g')
  | cons f' g' rest' => by
    classical
    exact
      if hg : IsIdHom g then
        (cons f' g' rest').prependLeft (f ≫ eqToHom hg.choose.symm)
      else if hf' : IsIdHom f' then
        normCons f (g' ≫ eqToHom hf'.choose.symm ≫ g) rest'
      else
        cons f g (cons f' g' rest')

private theorem normCons_of_isIdHom {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M)
    (rest : PreZigzag B Z Y) (hg : IsIdHom g) :
    normCons f g rest = rest.prependLeft (f ≫ eqToHom hg.choose.symm) := by
  classical
  cases rest <;> rw [normCons, dite_eq_left hg]

private theorem normCons_single_of_isIdHom {X M Z M' Y : B} (f : X ⟶ M) (g : Z ⟶ M)
    (f' : Z ⟶ M') (g' : Y ⟶ M') (hg : ¬ IsIdHom g) (hf' : IsIdHom f') :
    normCons f g (single f' g') = single f (g' ≫ eqToHom hf'.choose.symm ≫ g) := by
  classical
  rw [normCons, dite_eq_right hg, dite_eq_left hf']

private theorem normCons_single_of_not_isIdHom {X M Z M' Y : B} (f : X ⟶ M) (g : Z ⟶ M)
    (f' : Z ⟶ M') (g' : Y ⟶ M') (hg : ¬ IsIdHom g) (hf' : ¬ IsIdHom f') :
    normCons f g (single f' g') = cons f g (single f' g') := by
  classical
  rw [normCons, dite_eq_right hg, dite_eq_right hf']

private theorem normCons_cons_of_isIdHom {X M Z M' W Y : B} (f : X ⟶ M) (g : Z ⟶ M)
    (f' : Z ⟶ M') (g' : W ⟶ M') (rest' : PreZigzag B W Y)
    (hg : ¬ IsIdHom g) (hf' : IsIdHom f') :
    normCons f g (cons f' g' rest') = normCons f (g' ≫ eqToHom hf'.choose.symm ≫ g) rest' := by
  classical
  rw [normCons, dite_eq_right hg, dite_eq_left hf']

private theorem normCons_cons_of_not_isIdHom {X M Z M' W Y : B} (f : X ⟶ M) (g : Z ⟶ M)
    (f' : Z ⟶ M') (g' : W ⟶ M') (rest' : PreZigzag B W Y)
    (hg : ¬ IsIdHom g) (hf' : ¬ IsIdHom f') :
    normCons f g (cons f' g' rest') = cons f g (cons f' g' rest') := by
  classical
  rw [normCons, dite_eq_right hg, dite_eq_right hf']

/-- Recursive normalizer reducing every `PreZigzag` to a unique normal representative. -/
noncomputable def norm {X Y : B} : PreZigzag B X Y → PreZigzag B X Y
  | single f g => single f g
  | cons f g rest => normCons f g rest.norm

/-- Normalization of a single-cospan `PreZigzag`. -/
@[simp, grind =]
theorem norm_single {X M Y : B} (f : X ⟶ M) (g : Y ⟶ M) :
    (single f g).norm = single f g := by rfl

/-- Normalization of a `cons` `PreZigzag`. -/
@[simp, grind =]
theorem norm_cons {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M) (rest : PreZigzag B Z Y) :
    (cons f g rest).norm = normCons f g rest.norm := by rfl

/-- `normCons` never increases length relative to `cons f g rest`. -/
theorem normCons_length_le {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M)
    (rest : PreZigzag B Z Y) :
    (normCons f g rest).length ≤ rest.length + 1 := by
  classical
  cases rest with
  | single f' g' =>
    by_cases hg : IsIdHom g
    · rw [normCons_of_isIdHom f g _ hg]
      simp
    · by_cases hf' : IsIdHom f'
      · rw [normCons_single_of_isIdHom f g f' g' hg hf']
        simp
      · rw [normCons_single_of_not_isIdHom f g f' g' hg hf']
        simp
  | cons f' g' rest' =>
    by_cases hg : IsIdHom g
    · rw [normCons_of_isIdHom f g _ hg]
      simp
    · by_cases hf' : IsIdHom f'
      · rw [normCons_cons_of_isIdHom f g f' g' rest' hg hf']
        exact (normCons_length_le f _ rest').trans (Nat.le_succ _)
      · rw [normCons_cons_of_not_isIdHom f g f' g' rest' hg hf']
        simp

/-- `norm` never increases length. -/
theorem norm_length_le {X Y : B} (p : PreZigzag B X Y) : p.norm.length ≤ p.length := by
  induction p with
  | single f g => simp
  | cons f g rest ih =>
    simpa using (normCons_length_le f g rest.norm).trans (Nat.succ_le_succ ih)

/-- `normCons` produces a normal `PreZigzag` whenever `rest` is normal. -/
theorem normCons_isNormal {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M)
    {rest : PreZigzag B Z Y} (hrest : rest.IsNormal) :
    (normCons f g rest).IsNormal := by
  classical
  by_cases hg : IsIdHom g
  · rw [normCons_of_isIdHom f g rest hg, isNormal_prependLeft]
    exact hrest
  · cases rest with
    | single f' g' =>
      by_cases hf' : IsIdHom f'
      · rw [normCons_single_of_isIdHom f g f' g' hg hf']
        simp
      · rw [normCons_single_of_not_isIdHom f g f' g' hg hf']
        simp only [isNormal_cons, headIsId_single, isNormal_single, hg, hf',
          not_false_eq_true, and_self]
    | cons f' g' rest' =>
      by_cases hf' : IsIdHom f'
      · rw [normCons_cons_of_isIdHom f g f' g' rest' hg hf']
        simp only [isNormal_cons] at hrest
        exact normCons_isNormal f _ hrest.2.2
      · rw [normCons_cons_of_not_isIdHom f g f' g' rest' hg hf']
        simp only [isNormal_cons, headIsId_cons, hg, hf', hrest, not_false_eq_true, and_self]

/-- Every normalized `PreZigzag` is normal. -/
theorem norm_isNormal {X Y : B} (p : PreZigzag B X Y) : p.norm.IsNormal := by
  induction p with
  | single f g => simp
  | cons f g rest ih => exact normCons_isNormal f g ih

/-- `cons f g rest` is `ZigzagRel`-equivalent to `normCons f g rest`. -/
theorem zigzagRel_normCons {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M)
    (rest : PreZigzag B Z Y) :
    ZigzagRel (cons f g rest) (normCons f g rest) := by
  classical
  by_cases hg : IsIdHom g
  · rw [normCons_of_isIdHom f g rest hg]
    conv_lhs => rw [hg.choose_spec]
    exact (ZigzagStep.cancelMidRight f rest).zigzagRel
  · cases rest with
    | single f' g' =>
      by_cases hf' : IsIdHom f'
      · rw [normCons_single_of_isIdHom f g f' g' hg hf']
        conv_lhs => rw [hf'.choose_spec]
        exact (ZigzagStep.cancelMidLeftSingle f g g').zigzagRel
      · rw [normCons_single_of_not_isIdHom f g f' g' hg hf']
        exact zigzagRel_refl _
    | cons f' g' rest' =>
      by_cases hf' : IsIdHom f'
      · rw [normCons_cons_of_isIdHom f g f' g' rest' hg hf']
        conv_lhs => rw [hf'.choose_spec]
        exact zigzagRel_trans
          (ZigzagStep.cancelMidLeftCons f g g' rest').zigzagRel
          (zigzagRel_normCons f _ rest')
      · rw [normCons_cons_of_not_isIdHom f g f' g' rest' hg hf']
        exact zigzagRel_refl _

/-- Every `PreZigzag` is `ZigzagRel`-equivalent to its normal form `p.norm`. -/
theorem zigzagRel_norm {X Y : B} (p : PreZigzag B X Y) : ZigzagRel p p.norm := by
  induction p with
  | single f g => exact zigzagRel_refl _
  | cons f g rest ih =>
    exact zigzagRel_trans (zigzagRel_cong f g ih) (zigzagRel_normCons f g rest.norm)

/-- When neither `g` nor `rest.headIsId` is an identity transport, `normCons` leaves
`cons f g rest` unchanged. -/
theorem normCons_eq_cons {X M Z Y : B} (f : X ⟶ M) (g : Z ⟶ M)
    {rest : PreZigzag B Z Y} (hg : ¬ IsIdHom g) (hhead : ¬ rest.headIsId) :
    normCons f g rest = cons f g rest := by
  cases rest with
  | single f' g' =>
    exact normCons_single_of_not_isIdHom f g f' g' hg (by simpa using hhead)
  | cons f' g' rest' =>
    exact normCons_cons_of_not_isIdHom f g f' g' rest' hg (by simpa using hhead)

/-- Left-prepending commutes with `normCons`. -/
theorem normCons_prependLeft {X' X M Z Y : B} (u : X' ⟶ X) (f : X ⟶ M) (g : Z ⟶ M)
    (rest : PreZigzag B Z Y) :
    (normCons f g rest).prependLeft u = normCons (u ≫ f) g rest := by
  classical
  by_cases hg : IsIdHom g
  · rw [normCons_of_isIdHom f g rest hg, normCons_of_isIdHom (u ≫ f) g rest hg]
    simp [Category.assoc]
  · cases rest with
    | single f' g' =>
      by_cases hf' : IsIdHom f'
      · rw [normCons_single_of_isIdHom f g f' g' hg hf',
          normCons_single_of_isIdHom (u ≫ f) g f' g' hg hf']
        simp
      · rw [normCons_single_of_not_isIdHom f g f' g' hg hf',
          normCons_single_of_not_isIdHom (u ≫ f) g f' g' hg hf']
        simp
    | cons f' g' rest' =>
      by_cases hf' : IsIdHom f'
      · rw [normCons_cons_of_isIdHom f g f' g' rest' hg hf',
          normCons_cons_of_isIdHom (u ≫ f) g f' g' rest' hg hf']
        exact normCons_prependLeft u f _ rest'
      · rw [normCons_cons_of_not_isIdHom f g f' g' rest' hg hf',
          normCons_cons_of_not_isIdHom (u ≫ f) g f' g' rest' hg hf']
        simp

/-- Left-prepending commutes with `norm`. -/
theorem norm_prependLeft {X' X Y : B} (u : X' ⟶ X) (p : PreZigzag B X Y) :
    (p.prependLeft u).norm = p.norm.prependLeft u := by
  cases p with
  | single f g => simp
  | cons f g rest => simp [normCons_prependLeft]

/-- Key confluence lemma: nested `normCons` across a left identity transport equals direct
`normCons` with the merged middle morphism whenever the tail `rn` is normal. -/
private theorem normCons_normCons_eqToHom {X M Z M' W Y : B}
    (f : X ⟶ M) (g : Z ⟶ M) (h : Z = M') (g' : W ⟶ M')
    {rn : PreZigzag B W Y} (hrn : rn.IsNormal) :
    normCons f g (normCons (eqToHom h) g' rn) =
      normCons f (g' ≫ eqToHom h.symm ≫ g) rn := by
  classical
  by_cases hg : IsIdHom g
  · obtain ⟨hg_eq, rfl⟩ := hg
    subst hg_eq
    subst h
    rw [normCons_of_isIdHom f _ _ (isIdHom_eqToHom rfl), normCons_prependLeft]
    simp [eqToHom_refl]
  · subst h
    by_cases hg' : IsIdHom g'
    · obtain ⟨hg'_eq, rfl⟩ := hg'
      subst hg'_eq
      rw [normCons_of_isIdHom (eqToHom rfl) _ rn (isIdHom_eqToHom rfl)]
      simp [eqToHom_refl]
    · cases rn with
      | single f'' g'' =>
        by_cases hf'' : IsIdHom f''
        · obtain ⟨hf''_eq, rfl⟩ := hf''
          subst hf''_eq
          rw [normCons_single_of_isIdHom (eqToHom rfl) g' _ g'' hg' (isIdHom_eqToHom rfl),
            normCons_single_of_isIdHom f g _ _ hg (isIdHom_eqToHom rfl)]
          by_cases hgg : IsIdHom (g' ≫ eqToHom (rfl : Z = Z) ≫ g)
          · rw [normCons_of_isIdHom f _ _ hgg]
            obtain ⟨hgg_eq, hgg_val⟩ := hgg
            subst hgg_eq
            have hcomp : g' ≫ g = 𝟙 W := by simpa [eqToHom_refl] using hgg_val
            simp [eqToHom_refl, Category.assoc, hcomp]
          · rw [normCons_single_of_isIdHom f _ _ g'' hgg (isIdHom_eqToHom rfl)]
            simp [eqToHom_refl, Category.assoc]
        · rw [normCons_single_of_not_isIdHom (eqToHom rfl) g' f'' g'' hg' hf'',
            normCons_cons_of_isIdHom f g (eqToHom rfl) g' (single f'' g'') hg
              (isIdHom_eqToHom rfl)]
      | cons f'' g'' rn' =>
        simp only [isNormal_cons] at hrn
        obtain ⟨hg'', hhead, hrn'⟩ := hrn
        by_cases hf'' : IsIdHom f''
        · obtain ⟨hf''_eq, rfl⟩ := hf''
          subst hf''_eq
          rw [normCons_cons_of_isIdHom (eqToHom rfl) g' _ g'' rn' hg' (isIdHom_eqToHom rfl),
            normCons_normCons_eqToHom f g rfl _ hrn']
          simp only [eqToHom_refl, Category.id_comp]
          by_cases hgg : IsIdHom (g' ≫ g)
          · rw [normCons_of_isIdHom f _ _ hgg]
            obtain ⟨hgg_eq, hgg_val⟩ := hgg
            subst hgg_eq
            have hcomp : g' ≫ g = 𝟙 W := by simpa [eqToHom_refl] using hgg_val
            conv_lhs => rw [Category.assoc, hcomp, Category.comp_id]
            rw [normCons_eq_cons f g'' hg'' hhead]
            simp [eqToHom_refl]
          · rw [normCons_cons_of_isIdHom f (g' ≫ g) (𝟙 W) g'' rn' hgg (isIdHom_id W)]
            simp [eqToHom_refl, Category.assoc]
        · rw [normCons_cons_of_not_isIdHom (eqToHom rfl) g' f'' g'' rn' hg' hf'',
            normCons_cons_of_isIdHom f g (eqToHom rfl) g' (cons f'' g'' rn') hg
              (isIdHom_eqToHom rfl)]

/-- Elementary `ZigzagStep` moves leave `norm` strictly invariant. -/
theorem norm_eq_of_zigzagStep {X Y : B} {p q : PreZigzag B X Y} (h : ZigzagStep p q) :
    p.norm = q.norm := by
  classical
  induction h with
  | @cancelMidRight _ M Z _ f h rest =>
    subst h
    rw [norm_cons, normCons_of_isIdHom f _ _ (isIdHom_eqToHom rfl), norm_prependLeft]
  | @cancelMidLeftSingle _ M Z M' _ f g h g' =>
    subst h
    by_cases hg : IsIdHom g
    · obtain ⟨hg_eq, rfl⟩ := hg
      subst hg_eq
      rw [norm_cons, norm_single, normCons_of_isIdHom f _ _ (isIdHom_eqToHom rfl)]
      simp [eqToHom_refl]
    · rw [norm_cons, norm_single,
        normCons_single_of_isIdHom f g _ g' hg (isIdHom_eqToHom rfl)]
      simp [eqToHom_refl]
  | @cancelMidLeftCons _ M Z M' W _ f g h g' rest =>
    simpa [norm_cons] using normCons_normCons_eqToHom f g h g' (norm_isNormal rest)
  | cong f g _ ih =>
    simp [ih]

/-- Zigzag-equivalent paths have identical normal forms. -/
theorem norm_eq_of_zigzagRel {X Y : B} {p q : PreZigzag B X Y} (h : ZigzagRel p q) :
    p.norm = q.norm := by
  rw [zigzagRel_iff] at h
  induction h using Relation.EqvGen.rec with
  | rel _ _ hstep => exact norm_eq_of_zigzagStep hstep
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Normal-form completeness: two `PreZigzag` paths are `ZigzagRel`-equivalent if and only if
they have identical normal forms. -/
theorem norm_eq_iff_zigzagRel {X Y : B} (p q : PreZigzag B X Y) :
    p.norm = q.norm ↔ ZigzagRel p q := by
  refine ⟨fun h ↦ ?_, norm_eq_of_zigzagRel⟩
  exact zigzagRel_trans (zigzagRel_norm p) (h ▸ zigzagRel_symm (zigzagRel_norm q))

/-- Normal `PreZigzag` paths are fixed points of `norm`. -/
theorem norm_eq_self_of_isNormal {X Y : B} {p : PreZigzag B X Y} (hp : p.IsNormal) :
    p.norm = p := by
  induction p with
  | single f g => rfl
  | cons f g rest ih =>
    simp only [isNormal_cons] at hp
    obtain ⟨hg, hhead, hrest⟩ := hp
    rw [norm_cons, ih hrest, normCons_eq_cons f g hg hhead]

/-- Uniqueness of normal forms: two normal `PreZigzag` paths that are `ZigzagRel`-equivalent
must be equal. -/
theorem eq_of_zigzagRel_of_isNormal {X Y : B} {p q : PreZigzag B X Y}
    (hp : p.IsNormal) (hq : q.IsNormal) (h : ZigzagRel p q) : p = q := by
  calc
    p = p.norm := (norm_eq_self_of_isNormal hp).symm
    _ = q.norm := norm_eq_of_zigzagRel h
    _ = q := norm_eq_self_of_isNormal hq

/-- Minimality of normal forms: a normal `PreZigzag` has minimal length in its `ZigzagRel`
equivalence class. -/
theorem length_le_of_zigzagRel_of_isNormal {X Y : B} {p q : PreZigzag B X Y}
    (hp : p.IsNormal) (h : ZigzagRel p q) : p.length ≤ q.length := by
  calc
    p.length = p.norm.length := by rw [norm_eq_self_of_isNormal hp]
    _ = q.norm.length := by rw [norm_eq_of_zigzagRel h]
    _ ≤ q.length := norm_length_le q

end Normalizer

end PreZigzag

/-! ### 5. Nontrivial Single-Object Witness -/

section Witness

/-- Non-identity generator in `SingleObj (Multiplicative ℤ)` corresponding to `1 : ℤ`. -/
def nontrivialGenerator :
    (SingleObj.star (Multiplicative ℤ)) ⟶ (SingleObj.star (Multiplicative ℤ)) :=
  Multiplicative.ofAdd (1 : ℤ)

/-- `nontrivialGenerator` does not satisfy `IsIdHom`. -/
theorem not_isIdHom_nontrivialGenerator : ¬ IsIdHom nontrivialGenerator := by
  rw [isIdHom_iff_eq_id]
  intro h
  change Multiplicative.ofAdd (1 : ℤ) = Multiplicative.ofAdd (0 : ℤ) at h
  have h01 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective h
  omega

/-- Every nontrivial monoid admits a non-identity endomorphism in `SingleObj M` that fails
`IsIdHom`. -/
theorem exists_not_isIdHom_of_nontrivial (M : Type u) [Monoid M] [Nontrivial M] :
    ∃ f : (SingleObj.star M) ⟶ (SingleObj.star M), ¬ IsIdHom f := by
  obtain ⟨a, ha⟩ := exists_ne (1 : M)
  refine ⟨a, ?_⟩
  rw [isIdHom_iff_eq_id]
  exact ha

/-- Concrete length-2 pre-zigzag over `SingleObj (Multiplicative ℤ)` with an interior
identity leg that cancels to a length-1 normal path. -/
def cancellableExample :
    PreZigzag (SingleObj (Multiplicative ℤ))
      (SingleObj.star (Multiplicative ℤ)) (SingleObj.star (Multiplicative ℤ)) :=
  PreZigzag.cons nontrivialGenerator (𝟙 (SingleObj.star (Multiplicative ℤ)))
    (PreZigzag.single nontrivialGenerator nontrivialGenerator)

/-- `cancellableExample` has length `2`. -/
theorem cancellableExample_length : cancellableExample.length = 2 := by rfl

/-- `cancellableExample` normalizes to a single-cospan path. -/
theorem cancellableExample_norm_eq :
    cancellableExample.norm =
      PreZigzag.single (nontrivialGenerator ≫ nontrivialGenerator) nontrivialGenerator := by
  have hstep : PreZigzag.ZigzagStep cancellableExample
      (PreZigzag.single (nontrivialGenerator ≫ nontrivialGenerator) nontrivialGenerator) := by
    simpa [cancellableExample, eqToHom_refl] using
      PreZigzag.ZigzagStep.cancelMidRight nontrivialGenerator (h := rfl)
        (PreZigzag.single nontrivialGenerator nontrivialGenerator)
  have hnorm := PreZigzag.norm_eq_of_zigzagStep hstep
  simpa using hnorm

/-- The normal form of `cancellableExample` has length `1`. -/
theorem cancellableExample_norm_length : cancellableExample.norm.length = 1 := by
  rw [cancellableExample_norm_eq, PreZigzag.length_single]

/-- `cancellableExample` is `ZigzagRel`-equivalent to its collapsed length-1 representative. -/
theorem cancellableExample_zigzagRel :
    PreZigzag.ZigzagRel cancellableExample
      (PreZigzag.single (nontrivialGenerator ≫ nontrivialGenerator) nontrivialGenerator) := by
  rw [← cancellableExample_norm_eq]
  exact PreZigzag.zigzagRel_norm cancellableExample

/-- Concrete length-2 normal pre-zigzag over `SingleObj (Multiplicative ℤ)` with no interior
identity legs. -/
def normalLenTwoExample :
    PreZigzag (SingleObj (Multiplicative ℤ))
      (SingleObj.star (Multiplicative ℤ)) (SingleObj.star (Multiplicative ℤ)) :=
  PreZigzag.cons nontrivialGenerator nontrivialGenerator
    (PreZigzag.single nontrivialGenerator nontrivialGenerator)

/-- `normalLenTwoExample` is normal. -/
theorem normalLenTwoExample_isNormal : normalLenTwoExample.IsNormal := by
  rw [normalLenTwoExample, PreZigzag.isNormal_cons, PreZigzag.headIsId_single,
    PreZigzag.isNormal_single]
  exact ⟨not_isIdHom_nontrivialGenerator, not_isIdHom_nontrivialGenerator, trivial⟩

/-- `normalLenTwoExample` has length `2`. -/
theorem normalLenTwoExample_length : normalLenTwoExample.length = 2 := by rfl

/-- `normalLenTwoExample` is not `ZigzagRel`-equivalent to any length-1 pre-zigzag. -/
theorem normalLenTwoExample_not_zigzagRel_of_length_eq_one
    (q : PreZigzag (SingleObj (Multiplicative ℤ))
      (SingleObj.star (Multiplicative ℤ)) (SingleObj.star (Multiplicative ℤ)))
    (hq : q.length = 1) :
    ¬ PreZigzag.ZigzagRel normalLenTwoExample q := by
  intro hrel
  have hle := PreZigzag.length_le_of_zigzagRel_of_isNormal normalLenTwoExample_isNormal hrel
  rw [normalLenTwoExample_length] at hle
  omega

/-- `normalLenTwoExample` is not `ZigzagRel`-equivalent to any single-cospan `PreZigzag`. -/
theorem normalLenTwoExample_not_zigzagRel_single
    (u v : (SingleObj.star (Multiplicative ℤ)) ⟶ (SingleObj.star (Multiplicative ℤ))) :
    ¬ PreZigzag.ZigzagRel normalLenTwoExample (PreZigzag.single u v) :=
  normalLenTwoExample_not_zigzagRel_of_length_eq_one (PreZigzag.single u v) (by rfl)

end Witness

end CategoryTheory.ZigzagDagger
