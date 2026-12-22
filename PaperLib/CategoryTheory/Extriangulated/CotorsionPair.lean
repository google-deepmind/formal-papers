module

public import PaperLib.CategoryTheory.Extriangulated.ExactBridge
public import PaperLib.CategoryTheory.Extriangulated.ExtensionClosed
public import PaperLib.CategoryTheory.Exact.QuillenExact.CotorsionPair
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Basic

import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness

/-!
# Orthogonality, Extension Closure, Direct Sum Closure, and (Twin) Cotorsion Pairs

General theory of `E`-orthogonality, extension closure, extension products `X * Y`, direct sum
closures `X ⊕ Y`, complete cotorsion pairs, and twin cotorsion pairs in an arbitrary Nakaoka–Palu
extriangulated category `(C, S)`, together with exact-structure bridges and `[Nontrivial]` witnesses
on `ModuleCat.{0} ℤ`.

## Main declarations

- `CategoryTheory.Extriangulated.IsEOrthogonal`, `rightEOrthogonal`, `leftEOrthogonal`:
  `E`-orthogonality (`Subsingleton (S.EObj X Y)`), splitting criteria, retract/iso/zero/biproduct
  stability, extension closure, and the antitone Galois connection.
- `CategoryTheory.Extriangulated.IsExtensionClosed`: extension-closed object properties, binary
  biproduct and isomorphism stability, and `op` duality.
- `CategoryTheory.Extriangulated.extensionProduct`: extension product `X * Y` with monotonicity,
  inclusion of summands, isomorphism closure, `op` duality, and associativity via `ET4`/`ET4op`.
- `CategoryTheory.Extriangulated.directSumClosure`: retract-closed direct sum `X ⊕ Y`, and
  `directSumClosure_eq_biprod_of_isKrullSchmidt` identifying `X ⊕ Y` with biproducts in a
  Krull–Schmidt category (`TauCeti.IsKrullSchmidt C`).
- `CategoryTheory.Extriangulated.IsCotorsionPair`: Nakaoka–Palu cotorsion pairs `[NP, Def 4.12]`
  with orthogonal stabilization, extension/zero/product closure, and `op` duality.
- `CategoryTheory.Extriangulated.IsTwinCotorsionPair`: twin cotorsion pairs `((S₁, T), (U, V))`
  with `V ≤ T`, `S₁ ⊥ V`, extension closure of `S₁, T, U, V, U ⊓ T`, and `op` duality.
- `TauCeti.ExactStructure.toExtriangulatedStructure_isEOrthogonal_iff`,
  `toExtriangulatedStructure_isExtensionClosed_iff`,
  `toExtriangulatedStructure_isCotorsionPair_iff`: bridges to `TauCeti.ExactStructure`.
- `CategoryTheory.Extriangulated.isTwinCotorsionPair_isProjective_top_top_isInjective_ab`,
  `not_isCotorsionPair_top_top_ab`, `not_isTwinCotorsionPair_top_top_ab`: `[Nontrivial]`
  witnesses on `ModuleCat.{0} ℤ`.

## References

* Yu Liu, Panyue Zhou, *Hearts of twin cotorsion pairs revisited: integral and abelian hearts*,
  arXiv:2306.16603 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory.Extriangulated

open CategoryTheory CategoryTheory.Limits ZeroObject Opposite

universe w v u

namespace ExtriangulatedStructure

section EOrthogonal

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Objects `X, Y : C` are **`E`-orthogonal** relative to `S` (`E(X, Y) = 0`) if
`S.EObj X Y` is a subsingleton (every `E`-triangle `Y ⟶ B ⟶ X` splits). -/
@[expose] def IsEOrthogonal (S : ExtriangulatedStructure.{w} C) (X Y : C) : Prop :=
  Subsingleton (S.EObj X Y)

lemma isEOrthogonal_def (S : ExtriangulatedStructure.{w} C) (X Y : C) :
    S.IsEOrthogonal X Y = Subsingleton (S.EObj X Y) := rfl

@[grind =]
lemma isEOrthogonal_iff (S : ExtriangulatedStructure.{w} C) (X Y : C) :
    S.IsEOrthogonal X Y ↔ Subsingleton (S.EObj X Y) := Iff.rfl

/-- `S.IsEOrthogonal X Y` holds iff every element of `S.EObj X Y` equals `0`. -/
theorem isEOrthogonal_iff_forall_eq_zero (S : ExtriangulatedStructure.{w} C) {X Y : C} :
    S.IsEOrthogonal X Y ↔ ∀ δ : S.EObj X Y, δ = 0 :=
  ⟨fun h δ ↦ @Subsingleton.elim _ h δ 0, fun h ↦ subsingleton_of_forall_eq 0 h⟩

/-- Every element of `S.EObj X Y` vanishes when `S.IsEOrthogonal X Y`. -/
theorem IsEOrthogonal.eq_zero {S : ExtriangulatedStructure.{w} C} {X Y : C}
    (h : S.IsEOrthogonal X Y) (δ : S.EObj X Y) : δ = 0 :=
  (isEOrthogonal_iff_forall_eq_zero S).mp h δ

/-- `S.IsEOrthogonal X Y` holds iff every `E`-triangle `Y ⟶ B ⟶ X` has split monomorphic
first arrow. -/
theorem isEOrthogonal_iff_forall_isSplitMono (S : ExtriangulatedStructure.{w} C) {X Y : C} :
    S.IsEOrthogonal X Y ↔
      ∀ {B : C} {x : Y ⟶ B} {y : B ⟶ X} {δ : S.EObj X Y}, S.IsETriangle x y δ → IsSplitMono x := by
  rw [isEOrthogonal_iff_forall_eq_zero]
  refine ⟨fun h _ _ _ _ htri ↦ (htri.eq_zero_iff_isSplitMono).mp (h _), fun h δ ↦ ?_⟩
  obtain ⟨B, x, y, htri⟩ := S.exists_etriangle δ
  exact (htri.eq_zero_iff_isSplitMono).mpr (h htri)

/-- `S.IsEOrthogonal X Y` holds iff every `E`-triangle `Y ⟶ B ⟶ X` has split epimorphic
second arrow. -/
theorem isEOrthogonal_iff_forall_isSplitEpi (S : ExtriangulatedStructure.{w} C) {X Y : C} :
    S.IsEOrthogonal X Y ↔
      ∀ {B : C} {x : Y ⟶ B} {y : B ⟶ X} {δ : S.EObj X Y}, S.IsETriangle x y δ → IsSplitEpi y := by
  rw [isEOrthogonal_iff_forall_eq_zero]
  refine ⟨fun h _ _ _ _ htri ↦ (htri.eq_zero_iff_isSplitEpi).mp (h _), fun h δ ↦ ?_⟩
  obtain ⟨B, x, y, htri⟩ := S.exists_etriangle δ
  exact (htri.eq_zero_iff_isSplitEpi).mpr (h htri)

/-- `E`-orthogonality implies split-monomorphy of the first map of any `E`-triangle `Y → B → X`. -/
theorem IsEOrthogonal.isSplitMono {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    (h : S.IsEOrthogonal D A) (htri : S.IsETriangle x y δ) : IsSplitMono x :=
  (S.isEOrthogonal_iff_forall_isSplitMono.mp h) htri

/-- `E`-orthogonality implies split-epimorphy of the second map of any `E`-triangle `Y → B → X`. -/
theorem IsEOrthogonal.isSplitEpi {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    (h : S.IsEOrthogonal D A) (htri : S.IsETriangle x y δ) : IsSplitEpi y :=
  (S.isEOrthogonal_iff_forall_isSplitEpi.mp h) htri

/-- `E`-orthogonality yields a section of the second map of any `E`-triangle `Y → B → X`. -/
theorem IsEOrthogonal.exists_section {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    (h : S.IsEOrthogonal D A) (htri : S.IsETriangle x y δ) : ∃ s : D ⟶ B, s ≫ y = 𝟙 D :=
  have := h.isSplitEpi htri
  ⟨section_ y, IsSplitEpi.id y⟩

/-- `E`-orthogonality yields a retraction of the first map of any `E`-triangle `Y → B → X`. -/
theorem IsEOrthogonal.exists_retraction {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    (h : S.IsEOrthogonal D A) (htri : S.IsETriangle x y δ) : ∃ r : B ⟶ A, x ≫ r = 𝟙 A :=
  have := h.isSplitMono htri
  ⟨retraction x, IsSplitMono.id x⟩

/-- `E`-orthogonality is stable under retracts in the contravariant (first) argument. -/
theorem isEOrthogonal_of_retract_left (S : ExtriangulatedStructure.{w} C) {X X' Y : C}
    (r : Retract X X') (h : S.IsEOrthogonal X' Y) : S.IsEOrthogonal X Y := by
  rw [isEOrthogonal_iff_forall_eq_zero] at h ⊢
  intro δ
  calc δ = S.pullback (𝟙 X) δ := (S.pullback_id δ).symm
    _ = S.pullback (r.i ≫ r.r) δ := by rw [r.retract]
    _ = S.pullback r.i (S.pullback r.r δ) := S.pullback_comp r.i r.r δ
    _ = S.pullback r.i 0 := by rw [h (S.pullback r.r δ)]
    _ = 0 := map_zero _

/-- `E`-orthogonality is stable under retracts in the covariant (second) argument. -/
theorem isEOrthogonal_of_retract_right (S : ExtriangulatedStructure.{w} C) {X Y Y' : C}
    (r : Retract Y Y') (h : S.IsEOrthogonal X Y') : S.IsEOrthogonal X Y := by
  rw [isEOrthogonal_iff_forall_eq_zero] at h ⊢
  intro δ
  calc δ = S.pushout (𝟙 Y) δ := (S.pushout_id δ).symm
    _ = S.pushout (r.i ≫ r.r) δ := by rw [r.retract]
    _ = S.pushout r.r (S.pushout r.i δ) := S.pushout_comp r.i r.r δ
    _ = S.pushout r.r 0 := by rw [h (S.pushout r.i δ)]
    _ = 0 := map_zero _

/-- `E`-orthogonality is invariant under isomorphisms in the first argument. -/
theorem isEOrthogonal_of_iso_left (S : ExtriangulatedStructure.{w} C) {X X' Y : C}
    (e : X ≅ X') : S.IsEOrthogonal X Y ↔ S.IsEOrthogonal X' Y :=
  ⟨S.isEOrthogonal_of_retract_left e.symm.retract,
    S.isEOrthogonal_of_retract_left e.retract⟩

/-- `E`-orthogonality is invariant under isomorphisms in the second argument. -/
theorem isEOrthogonal_of_iso_right (S : ExtriangulatedStructure.{w} C) {X Y Y' : C}
    (e : Y ≅ Y') : S.IsEOrthogonal X Y ↔ S.IsEOrthogonal X Y' :=
  ⟨S.isEOrthogonal_of_retract_right e.symm.retract,
    S.isEOrthogonal_of_retract_right e.retract⟩

/-- Zero objects are `E`-orthogonal on the left to every object. -/
theorem isEOrthogonal_of_isZero_left (S : ExtriangulatedStructure.{w} C) {X Y : C}
    (hX : IsZero X) : S.IsEOrthogonal X Y := by
  rw [isEOrthogonal_iff_forall_eq_zero]
  intro δ
  calc δ = S.pullback (𝟙 X) δ := (S.pullback_id δ).symm
    _ = S.pullback (0 : X ⟶ X) δ := by rw [hX.eq_of_src (𝟙 X) 0]
    _ = 0 := S.pullback_zero_mor δ

/-- Zero objects are `E`-orthogonal on the right to every object. -/
theorem isEOrthogonal_of_isZero_right (S : ExtriangulatedStructure.{w} C) {X Y : C}
    (hY : IsZero Y) : S.IsEOrthogonal X Y := by
  rw [isEOrthogonal_iff_forall_eq_zero]
  intro δ
  calc δ = S.pushout (𝟙 Y) δ := (S.pushout_id δ).symm
    _ = S.pushout (0 : Y ⟶ Y) δ := by rw [hY.eq_of_tgt (𝟙 Y) 0]
    _ = 0 := S.pushout_zero_mor δ

/-- Extension closure of `E`-orthogonality in the first argument along any `E`-triangle. -/
theorem isEOrthogonal_mid_left (S : ExtriangulatedStructure.{w} C) {A B D W : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ)
    (hA : S.IsEOrthogonal A W) (hD : S.IsEOrthogonal D W) : S.IsEOrthogonal B W := by
  rw [isEOrthogonal_iff_forall_eq_zero] at hA hD ⊢
  intro ξ
  obtain ⟨η, rfl⟩ := (h.pullback_x_eq_zero_iff ξ).mp (hA (S.pullback x ξ))
  rw [hD η, map_zero]

/-- Extension closure of `E`-orthogonality in the second argument along any `E`-triangle. -/
theorem isEOrthogonal_mid_right (S : ExtriangulatedStructure.{w} C) {A B D W : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ)
    (hA : S.IsEOrthogonal W A) (hD : S.IsEOrthogonal W D) : S.IsEOrthogonal W B := by
  rw [isEOrthogonal_iff_forall_eq_zero] at hA hD ⊢
  intro ξ
  obtain ⟨η, rfl⟩ := (h.pushout_y_eq_zero_iff ξ).mp (hD (S.pushout y ξ))
  rw [hA η, map_zero]

/-- Binary biproduct decomposition of `E`-orthogonality in the first argument. -/
@[simp]
theorem isEOrthogonal_biprod_left (S : ExtriangulatedStructure.{w} C) {X₁ X₂ Y : C} :
    S.IsEOrthogonal (X₁ ⊞ X₂) Y ↔ S.IsEOrthogonal X₁ Y ∧ S.IsEOrthogonal X₂ Y :=
  ⟨fun h ↦ ⟨S.isEOrthogonal_of_retract_left ⟨biprod.inl, biprod.fst, by simp⟩ h,
      S.isEOrthogonal_of_retract_left ⟨biprod.inr, biprod.snd, by simp⟩ h⟩,
    fun ⟨h₁, h₂⟩ ↦ S.isEOrthogonal_mid_left (S.isETriangle_zero X₁ X₂) h₁ h₂⟩

/-- Binary biproduct decomposition of `E`-orthogonality in the second argument. -/
@[simp]
theorem isEOrthogonal_biprod_right (S : ExtriangulatedStructure.{w} C) {X Y₁ Y₂ : C} :
    S.IsEOrthogonal X (Y₁ ⊞ Y₂) ↔ S.IsEOrthogonal X Y₁ ∧ S.IsEOrthogonal X Y₂ :=
  ⟨fun h ↦ ⟨S.isEOrthogonal_of_retract_right ⟨biprod.inl, biprod.fst, by simp⟩ h,
      S.isEOrthogonal_of_retract_right ⟨biprod.inr, biprod.snd, by simp⟩ h⟩,
    fun ⟨h₁, h₂⟩ ↦ S.isEOrthogonal_mid_right (S.isETriangle_zero Y₁ Y₂) h₁ h₂⟩

/-- Opposite duality for `IsEOrthogonal`. -/
@[simp]
theorem isEOrthogonal_op_iff (S : ExtriangulatedStructure.{w} C) (X Y : Cᵒᵖ) :
    S.op.IsEOrthogonal X Y ↔ S.IsEOrthogonal Y.unop X.unop := Iff.rfl

end EOrthogonal

section OrthogonalClasses

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The **right `E`-orthogonal** `D^{⊥₁}` of `D : ObjectProperty C` relative to `S`:
objects `Y` such that `S.EObj X Y = 0` for all `X` satisfying `D`. -/
@[expose] def rightEOrthogonal (S : ExtriangulatedStructure.{w} C) (D : ObjectProperty C) :
    ObjectProperty C :=
  fun Y ↦ ∀ ⦃X : C⦄, D X → S.IsEOrthogonal X Y

lemma rightEOrthogonal_def (S : ExtriangulatedStructure.{w} C) (D : ObjectProperty C) :
    S.rightEOrthogonal D = fun Y ↦ ∀ ⦃X : C⦄, D X → S.IsEOrthogonal X Y := rfl

@[grind =]
lemma rightEOrthogonal_iff (S : ExtriangulatedStructure.{w} C) (D : ObjectProperty C) (Y : C) :
    S.rightEOrthogonal D Y ↔ ∀ ⦃X : C⦄, D X → S.IsEOrthogonal X Y := Iff.rfl

/-- The **left `E`-orthogonal** `^{⊥₁}D` of `D : ObjectProperty C` relative to `S`:
objects `X` such that `S.EObj X Y = 0` for all `Y` satisfying `D`. -/
@[expose] def leftEOrthogonal (S : ExtriangulatedStructure.{w} C) (D : ObjectProperty C) :
    ObjectProperty C :=
  fun X ↦ ∀ ⦃Y : C⦄, D Y → S.IsEOrthogonal X Y

lemma leftEOrthogonal_def (S : ExtriangulatedStructure.{w} C) (D : ObjectProperty C) :
    S.leftEOrthogonal D = fun X ↦ ∀ ⦃Y : C⦄, D Y → S.IsEOrthogonal X Y := rfl

@[grind =]
lemma leftEOrthogonal_iff (S : ExtriangulatedStructure.{w} C) (D : ObjectProperty C) (X : C) :
    S.leftEOrthogonal D X ↔ ∀ ⦃Y : C⦄, D Y → S.IsEOrthogonal X Y := Iff.rfl

/-- `(S.rightEOrthogonal, S.leftEOrthogonal)` forms an antitone Galois connection between
`ObjectProperty C` and `(ObjectProperty C)ᵒᵈ`. -/
theorem gc_rightEOrthogonal_leftEOrthogonal (S : ExtriangulatedStructure.{w} C) :
    GaloisConnection
      (OrderDual.toDual (α := ObjectProperty C) ∘ S.rightEOrthogonal)
      (S.leftEOrthogonal ∘ OrderDual.ofDual) :=
  fun _ _ ↦ ⟨fun h _ hA _ hB ↦ h _ hB hA, fun h _ hB _ hA ↦ h _ hA hB⟩

/-- Antitone Galois equivalence `A ≤ S.leftEOrthogonal B ↔ B ≤ S.rightEOrthogonal A`. -/
theorem le_leftEOrthogonal_iff_le_rightEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (A B : ObjectProperty C) :
    A ≤ S.leftEOrthogonal B ↔ B ≤ S.rightEOrthogonal A :=
  (S.gc_rightEOrthogonal_leftEOrthogonal A (OrderDual.toDual B)).symm

/-- `S.rightEOrthogonal` is antitone. -/
theorem antitone_rightEOrthogonal (S : ExtriangulatedStructure.{w} C) :
    Antitone S.rightEOrthogonal := fun _ _ h _ hY _ hX ↦ hY (h _ hX)

/-- `S.leftEOrthogonal` is antitone. -/
theorem antitone_leftEOrthogonal (S : ExtriangulatedStructure.{w} C) :
    Antitone S.leftEOrthogonal := fun _ _ h _ hX _ hY ↦ hX (h _ hY)

/-- Inflationary law `A ≤ S.leftEOrthogonal (S.rightEOrthogonal A)`. -/
theorem le_leftEOrthogonal_rightEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (A : ObjectProperty C) : A ≤ S.leftEOrthogonal (S.rightEOrthogonal A) :=
  S.gc_rightEOrthogonal_leftEOrthogonal.le_u_l A

/-- Inflationary law `B ≤ S.rightEOrthogonal (S.leftEOrthogonal B)`. -/
theorem le_rightEOrthogonal_leftEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (B : ObjectProperty C) : B ≤ S.rightEOrthogonal (S.leftEOrthogonal B) :=
  S.gc_rightEOrthogonal_leftEOrthogonal.dual.le_u_l B

/-- Triple-orthogonal stabilization on the right. -/
@[simp]
theorem rightEOrthogonal_leftEOrthogonal_rightEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (A : ObjectProperty C) :
    S.rightEOrthogonal (S.leftEOrthogonal (S.rightEOrthogonal A)) = S.rightEOrthogonal A :=
  S.gc_rightEOrthogonal_leftEOrthogonal.l_u_l_eq_l A

/-- Triple-orthogonal stabilization on the left. -/
@[simp]
theorem leftEOrthogonal_rightEOrthogonal_leftEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (B : ObjectProperty C) :
    S.leftEOrthogonal (S.rightEOrthogonal (S.leftEOrthogonal B)) = S.leftEOrthogonal B :=
  S.gc_rightEOrthogonal_leftEOrthogonal.dual.l_u_l_eq_l B

/-- `S.rightEOrthogonal D` is stable under retracts (hence closed under isomorphisms). -/
instance instIsStableUnderRetractsRightEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (D : ObjectProperty C) : (S.rightEOrthogonal D).IsStableUnderRetracts where
  of_retract r hY _ hX := S.isEOrthogonal_of_retract_right r (hY hX)

/-- `S.leftEOrthogonal D` is stable under retracts (hence closed under isomorphisms). -/
instance instIsStableUnderRetractsLeftEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (D : ObjectProperty C) : (S.leftEOrthogonal D).IsStableUnderRetracts where
  of_retract r hX _ hY := S.isEOrthogonal_of_retract_left r (hX hY)

/-- `S.rightEOrthogonal D` contains a zero object. -/
instance instContainsZeroRightEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (D : ObjectProperty C) : (S.rightEOrthogonal D).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun _ _ ↦ S.isEOrthogonal_of_isZero_right (isZero_zero C)⟩

/-- `S.leftEOrthogonal D` contains a zero object. -/
instance instContainsZeroLeftEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (D : ObjectProperty C) : (S.leftEOrthogonal D).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun _ _ ↦ S.isEOrthogonal_of_isZero_left (isZero_zero C)⟩

/-- Opposite duality: `(S.rightEOrthogonal D).op = S.op.leftEOrthogonal D.op`. -/
@[simp]
theorem rightEOrthogonal_op (S : ExtriangulatedStructure.{w} C) (D : ObjectProperty C) :
    (S.rightEOrthogonal D).op = S.op.leftEOrthogonal D.op := by
  ext X
  exact ⟨fun h Y hY ↦ h hY, fun h Y hY ↦ h hY⟩

/-- Opposite duality: `(S.leftEOrthogonal D).op = S.op.rightEOrthogonal D.op`. -/
@[simp]
theorem leftEOrthogonal_op (S : ExtriangulatedStructure.{w} C) (D : ObjectProperty C) :
    (S.leftEOrthogonal D).op = S.op.rightEOrthogonal D.op := by
  ext X
  exact ⟨fun h Y hY ↦ h hY, fun h Y hY ↦ h hY⟩

end OrthogonalClasses

section ExtensionClosed

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- An object property `P` is **extension-closed** for an extriangulated structure `S` when
for every `E`-triangle `A → B → D`, `P A` and `P D` imply `P B`. Unified with
`CategoryTheory.ExtriangulatedStructure.IsExtensionClosed`. -/
abbrev IsExtensionClosed (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C) : Prop :=
  CategoryTheory.ExtriangulatedStructure.IsExtensionClosed S P

/-- The middle term of an `E`-triangle with outer terms in `P` lies in `P`. -/
theorem IsExtensionClosed.prop_mid {S : ExtriangulatedStructure.{w} C} {P : ObjectProperty C}
    [self : S.IsExtensionClosed P] {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    (htri : S.IsETriangle x y δ) (hA : P A) (hD : P D) : P B :=
  @CategoryTheory.ExtriangulatedStructure.prop_mid_of_realizes
    _ _ _ _ _ S P self A D δ ⟨B, x, y⟩ htri hA hD

lemma isExtensionClosed_def (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C) :
    S.IsExtensionClosed P =
      (∀ {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A},
        S.IsETriangle x y δ → P A → P D → P B) :=
  propext ⟨fun h ↦ h.prop_mid, fun h ↦ ⟨fun htri hA hD ↦ h htri hA hD⟩⟩

@[grind =]
lemma isExtensionClosed_iff (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C) :
    S.IsExtensionClosed P ↔
      ∀ {A B D : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A},
        S.IsETriangle x y δ → P A → P D → P B :=
  ⟨fun h ↦ h.prop_mid, fun h ↦ ⟨fun htri hA hD ↦ h htri hA hD⟩⟩

/-- An extension-closed property is closed under binary biproducts. -/
theorem IsExtensionClosed.prop_biprod {S : ExtriangulatedStructure.{w} C} {P : ObjectProperty C}
    (hP : S.IsExtensionClosed P) {X Y : C} (hX : P X) (hY : P Y) : P (X ⊞ Y) :=
  @CategoryTheory.ExtriangulatedStructure.prop_biprod_of_isExtensionClosed
    _ _ _ _ _ S P hP X Y hX hY

/-- An extension-closed property containing a zero object is closed under isomorphisms. -/
theorem IsExtensionClosed.isClosedUnderIsomorphisms {S : ExtriangulatedStructure.{w} C}
    {P : ObjectProperty C} (hP : S.IsExtensionClosed P) [P.ContainsZero] :
    P.IsClosedUnderIsomorphisms :=
  @CategoryTheory.ExtriangulatedStructure.IsExtensionClosed.isClosedUnderIsomorphisms
    _ _ _ _ _ S P inferInstance hP

/-- An isomorphism-closed extension-closed property is closed under binary products. -/
theorem IsExtensionClosed.isClosedUnderBinaryProducts {S : ExtriangulatedStructure.{w} C}
    {P : ObjectProperty C} (hP : S.IsExtensionClosed P) [P.IsClosedUnderIsomorphisms] :
    P.IsClosedUnderBinaryProducts :=
  P.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ hX hY ↦ hP.prop_biprod hX hY

/-- Opposite duality for extension closure. -/
theorem isExtensionClosed_op_iff (S : ExtriangulatedStructure.{w} C) (P : ObjectProperty C) :
    S.op.IsExtensionClosed P.op ↔ S.IsExtensionClosed P :=
  CategoryTheory.ExtriangulatedStructure.isExtensionClosed_op_iff S P

/-- `S.rightEOrthogonal D` is extension-closed. -/
theorem isExtensionClosed_rightEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (D : ObjectProperty C) : S.IsExtensionClosed (S.rightEOrthogonal D) where
  prop_mid_of_realizes htri h₁ h₃ _ hX := S.isEOrthogonal_mid_right htri (h₁ hX) (h₃ hX)

/-- `S.leftEOrthogonal D` is extension-closed. -/
theorem isExtensionClosed_leftEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (D : ObjectProperty C) : S.IsExtensionClosed (S.leftEOrthogonal D) where
  prop_mid_of_realizes htri h₁ h₃ _ hY := S.isEOrthogonal_mid_left htri (h₁ hY) (h₃ hY)

/-- `S.rightEOrthogonal D` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsRightEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (D : ObjectProperty C) : (S.rightEOrthogonal D).IsClosedUnderBinaryProducts :=
  (S.isExtensionClosed_rightEOrthogonal D).isClosedUnderBinaryProducts

/-- `S.leftEOrthogonal D` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsLeftEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (D : ObjectProperty C) : (S.leftEOrthogonal D).IsClosedUnderBinaryProducts :=
  (S.isExtensionClosed_leftEOrthogonal D).isClosedUnderBinaryProducts

/-- `S.rightEOrthogonal D` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsRightEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (D : ObjectProperty C) : (S.rightEOrthogonal D).IsClosedUnderFiniteProducts := by
  let _ : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- `S.leftEOrthogonal D` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsLeftEOrthogonal (S : ExtriangulatedStructure.{w} C)
    (D : ObjectProperty C) : (S.leftEOrthogonal D).IsClosedUnderFiniteProducts := by
  let _ : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'

end ExtensionClosed

section ExtensionProduct

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- The **extension product** `X * Y` of two object properties relative to `S`: objects `Z`
sitting in an `E`-triangle `A ⟶ Z ⟶ B` with `X A` and `Y B`. -/
@[expose] def extensionProduct (S : ExtriangulatedStructure.{w} C)
    (X Y : ObjectProperty C) : ObjectProperty C :=
  fun Z ↦ ∃ (A B : C) (x : A ⟶ Z) (y : Z ⟶ B) (δ : S.EObj B A),
    S.IsETriangle x y δ ∧ X A ∧ Y B

lemma extensionProduct_def (S : ExtriangulatedStructure.{w} C) (X Y : ObjectProperty C) :
    S.extensionProduct X Y = fun Z ↦
      ∃ (A B : C) (x : A ⟶ Z) (y : Z ⟶ B) (δ : S.EObj B A),
        S.IsETriangle x y δ ∧ X A ∧ Y B := rfl

@[grind =]
lemma extensionProduct_iff (S : ExtriangulatedStructure.{w} C) (X Y : ObjectProperty C) (Z : C) :
    S.extensionProduct X Y Z ↔
      ∃ (A B : C) (x : A ⟶ Z) (y : Z ⟶ B) (δ : S.EObj B A),
        S.IsETriangle x y δ ∧ X A ∧ Y B := Iff.rfl

/-- `extensionProduct` is monotone in both arguments. -/
theorem extensionProduct_mono {S : ExtriangulatedStructure.{w} C}
    {X₁ X₂ Y₁ Y₂ : ObjectProperty C} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    S.extensionProduct X₁ Y₁ ≤ S.extensionProduct X₂ Y₂ :=
  fun _ ⟨A, B, x, y, δ, htri, hA, hB⟩ ↦ ⟨A, B, x, y, δ, htri, hX _ hA, hY _ hB⟩

/-- If `Y 0`, then `X ≤ S.extensionProduct X Y`. -/
theorem le_extensionProduct_left (S : ExtriangulatedStructure.{w} C)
    {X Y : ObjectProperty C} (hY0 : Y 0) : X ≤ S.extensionProduct X Y :=
  fun Z hZ ↦ ⟨Z, 0, 𝟙 Z, 0, 0, ExtriangulatedStructure.IsETriangle.id_zero S Z, hZ, hY0⟩

/-- If `X 0`, then `Y ≤ S.extensionProduct X Y`. -/
theorem le_extensionProduct_right (S : ExtriangulatedStructure.{w} C)
    {X Y : ObjectProperty C} (hX0 : X 0) : Y ≤ S.extensionProduct X Y :=
  fun Z hZ ↦ ⟨0, Z, 0, 𝟙 Z, 0, ExtriangulatedStructure.IsETriangle.zero_id S Z, hX0, hZ⟩

/-- Binary biproducts `A ⊞ B` with `X A` and `Y B` belong to `S.extensionProduct X Y`. -/
theorem biprod_mem_extensionProduct (S : ExtriangulatedStructure.{w} C)
    {X Y : ObjectProperty C} {A B : C} (hA : X A) (hB : Y B) :
    S.extensionProduct X Y (A ⊞ B) :=
  ⟨A, B, biprod.inl, biprod.snd, 0, S.isETriangle_zero A B, hA, hB⟩

/-- `S.extensionProduct X Y` is always closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsExtensionProduct (S : ExtriangulatedStructure.{w} C)
    (X Y : ObjectProperty C) : (S.extensionProduct X Y).IsClosedUnderIsomorphisms where
  of_iso {Z Z'} e := by
    rintro ⟨A, B, x, y, δ, htri, hA, hB⟩
    refine ⟨A, B, x ≫ e.hom, e.inv ≫ y, δ, ?_, hA, hB⟩
    exact S.isETriangle_of_seqEquiv ⟨e, rfl, by simp⟩ htri

/-- Opposite duality for `extensionProduct`:
`(S.extensionProduct X Y).op = S.op.extensionProduct Y.op X.op`. -/
@[simp]
theorem extensionProduct_op (S : ExtriangulatedStructure.{w} C) (X Y : ObjectProperty C) :
    (S.extensionProduct X Y).op = S.op.extensionProduct Y.op X.op := by
  ext Z
  constructor
  · rintro ⟨A, B, x, y, δ, htri, hA, hB⟩
    exact ⟨Opposite.op B, Opposite.op A, y.op, x.op, δ,
      (S.op_isETriangle_op x y δ).mpr htri, hB, hA⟩
  · rintro ⟨B, A, y, x, δ, htri, hB, hA⟩
    exact ⟨A.unop, B.unop, x.unop, y.unop, δ, (S.op_isETriangle _ _ _).mp htri, hA, hB⟩

/-- **Associativity of extension product**: `(X * Y) * Z = X * (Y * Z)`. -/
theorem extensionProduct_assoc (S : ExtriangulatedStructure.{w} C)
    (X Y Z : ObjectProperty C) :
    S.extensionProduct (S.extensionProduct X Y) Z =
      S.extensionProduct X (S.extensionProduct Y Z) := by
  ext W
  constructor
  · rintro ⟨M, C₀, g, g', δ', htri2, ⟨A, B, f, f', δ, htri1, hA, hB⟩, hC⟩
    obtain ⟨E, h', d, e, δ'', hcomp, hpush, _, _, _, _⟩ := S.et4 htri1 htri2
    exact ⟨A, E, f ≫ g, h', δ'', hcomp, hA, ⟨B, C₀, d, e, S.pushout f' δ', hpush, hB, hC⟩⟩
  · rintro ⟨A, M, g', g, δ', htri2, hA, ⟨B, C₀, f', f, δ, htri1, hB, hC⟩⟩
    obtain ⟨E, h', d, e, δ'', hcomp, hpull, _, _, _, _⟩ := S.et4op htri1 htri2
    exact ⟨E, C₀, h', g ≫ f, δ'', hcomp,
      ⟨A, B, e, d, S.pullback f' δ', hpull, hA, hB⟩, hC⟩

end ExtensionProduct

end ExtriangulatedStructure

section DirectSumClosure

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- Beligiannis' **direct sum closure** `X ⊕ Y`: objects `Z` that are retracts of `A ⊞ B`
for some `A ∈ X` and `B ∈ Y`. -/
@[expose] def directSumClosure (X Y : ObjectProperty C) : ObjectProperty C :=
  fun Z ↦ ∃ (A B : C), X A ∧ Y B ∧ Nonempty (Retract Z (A ⊞ B))

lemma directSumClosure_def (X Y : ObjectProperty C) :
    directSumClosure X Y = fun Z ↦ ∃ (A B : C), X A ∧ Y B ∧ Nonempty (Retract Z (A ⊞ B)) := rfl

@[grind =]
lemma directSumClosure_iff (X Y : ObjectProperty C) (Z : C) :
    directSumClosure X Y Z ↔ ∃ (A B : C), X A ∧ Y B ∧ Nonempty (Retract Z (A ⊞ B)) := Iff.rfl

/-- `directSumClosure` is monotone in both arguments. -/
theorem directSumClosure_mono {X₁ X₂ Y₁ Y₂ : ObjectProperty C}
    (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    directSumClosure X₁ Y₁ ≤ directSumClosure X₂ Y₂ :=
  fun _ ⟨A, B, hA, hB, hr⟩ ↦ ⟨A, B, hX _ hA, hY _ hB, hr⟩

/-- Binary biproducts `A ⊞ B` with `X A` and `Y B` belong to `directSumClosure X Y`. -/
theorem biprod_mem_directSumClosure {X Y : ObjectProperty C}
    {A B : C} (hA : X A) (hB : Y B) :
    directSumClosure X Y (A ⊞ B) :=
  ⟨A, B, hA, hB, ⟨Retract.refl _⟩⟩

/-- `directSumClosure X Y` is stable under retracts. -/
instance instIsStableUnderRetractsDirectSumClosure (X Y : ObjectProperty C) :
    (directSumClosure X Y).IsStableUnderRetracts where
  of_retract r := fun ⟨A, B, hA, hB, ⟨r'⟩⟩ ↦ ⟨A, B, hA, hB, ⟨r.trans r'⟩⟩

/-- If `Y 0`, then `X ≤ directSumClosure X Y`. -/
theorem le_directSumClosure_left [HasZeroObject C]
    {X Y : ObjectProperty C} (hY0 : Y 0) :
    X ≤ directSumClosure X Y :=
  fun A hA ↦ ⟨A, 0, hA, hY0, ⟨⟨biprod.inl, biprod.fst, by simp⟩⟩⟩

/-- If `X 0`, then `Y ≤ directSumClosure X Y`. -/
theorem le_directSumClosure_right [HasZeroObject C]
    {X Y : ObjectProperty C} (hX0 : X 0) :
    Y ≤ directSumClosure X Y :=
  fun B hB ↦ ⟨0, B, hX0, hB, ⟨⟨biprod.inr, biprod.snd, by simp⟩⟩⟩

/-- `directSumClosure` is symmetric: `directSumClosure X Y = directSumClosure Y X`. -/
theorem directSumClosure_comm (X Y : ObjectProperty C) :
    directSumClosure X Y = directSumClosure Y X := by
  ext Z
  constructor
  · rintro ⟨A, B, hA, hB, ⟨r⟩⟩
    exact ⟨B, A, hB, hA, ⟨r.trans (biprod.braiding A B).retract⟩⟩
  · rintro ⟨B, A, hB, hA, ⟨r⟩⟩
    exact ⟨A, B, hA, hB, ⟨r.trans (biprod.braiding B A).retract⟩⟩

/-- Opposite duality for `directSumClosure`. -/
@[simp]
theorem directSumClosure_op (X Y : ObjectProperty C) :
    (directSumClosure X Y).op = directSumClosure X.op Y.op := by
  ext Z
  constructor
  · rintro ⟨A, B, hA, hB, ⟨r⟩⟩
    exact ⟨Opposite.op A, Opposite.op B, hA, hB,
      ⟨r.op.trans (biprod.opIso A B).retract⟩⟩
  · rintro ⟨A, B, hA, hB, ⟨r⟩⟩
    refine ⟨A.unop, B.unop, hA, hB, ⟨⟨r.r.unop ≫ (biprod.opIso A.unop B.unop).hom.unop,
      (biprod.opIso A.unop B.unop).inv.unop ≫ r.i.unop, ?_⟩⟩⟩
    calc (r.r.unop ≫ (biprod.opIso A.unop B.unop).hom.unop) ≫
          ((biprod.opIso A.unop B.unop).inv.unop ≫ r.i.unop)
        = r.r.unop ≫ ((biprod.opIso A.unop B.unop).inv ≫
            (biprod.opIso A.unop B.unop).hom).unop ≫ r.i.unop := by
          simp only [Category.assoc, unop_comp]
      _ = r.r.unop ≫ r.i.unop := by rw [Iso.inv_hom_id, unop_id, Category.id_comp]
      _ = (r.i ≫ r.r).unop := unop_comp.symm
      _ = 𝟙 Z.unop := by rw [r.retract, unop_id]

/-- If a retract-stable property `P` contains `A ⊞ B` for all `X A` and `Y B`, then
`directSumClosure X Y ≤ P`. -/
theorem directSumClosure_le_of_isStableUnderRetracts {X Y P : ObjectProperty C}
    [P.IsStableUnderRetracts] (h : ∀ ⦃A B : C⦄, X A → Y B → P (A ⊞ B)) :
    directSumClosure X Y ≤ P :=
  fun _ ⟨_, _, hA, hB, ⟨r⟩⟩ ↦ P.prop_of_retract r (h hA hB)

end DirectSumClosure

section DirectSumClosureKrullSchmidt

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- If `S.extensionProduct X Y` is stable under retracts, then
`directSumClosure X Y ≤ S.extensionProduct X Y`. -/
theorem directSumClosure_le_extensionProduct_of_isStableUnderRetracts
    (S : ExtriangulatedStructure.{w} C) {X Y : ObjectProperty C}
    [(S.extensionProduct X Y).IsStableUnderRetracts] :
    directSumClosure X Y ≤ S.extensionProduct X Y :=
  directSumClosure_le_of_isStableUnderRetracts fun _ _ hA hB ↦
    S.biprod_mem_extensionProduct hA hB

omit [HasZeroObject C] [HasBinaryBiproducts C] in
private lemma prop_biproduct_of_isClosedUnderFiniteProducts {P : ObjectProperty C}
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderFiniteProducts] {J : Type} [Finite J]
    (f : J → C) [HasBiproduct f] (hf : ∀ j, P (f j)) : P (⨁ f) := by
  have : HasProduct f := inferInstance
  exact P.prop_of_iso (biproduct.isoProduct f).symm (P.prop_product hf)

omit [HasZeroObject C] in
/-- **Krull–Schmidt splitting of `directSumClosure`**: in a Krull–Schmidt category, when `X` and
`Y` are stable under retracts and closed under finite products, every retract of `A ⊞ B`
(`X A`, `Y B`) is isomorphic to `A' ⊞ B'` with `X A'` and `Y B'`. -/
theorem directSumClosure_eq_biprod_of_isKrullSchmidt
    [HasFiniteBiproducts C] [TauCeti.IsKrullSchmidt C] (X Y : ObjectProperty C)
    [X.IsStableUnderRetracts] [Y.IsStableUnderRetracts]
    [X.IsClosedUnderFiniteProducts] [Y.IsClosedUnderFiniteProducts] (Z : C) :
    directSumClosure X Y Z ↔ ∃ (A B : C), X A ∧ Y B ∧ Nonempty (Z ≅ A ⊞ B) := by
  classical
  refine ⟨?_, fun ⟨A, B, hA, hB, ⟨e⟩⟩ ↦ ⟨A, B, hA, hB, ⟨e.retract⟩⟩⟩
  rintro ⟨A, B, hA, hB, ⟨r⟩⟩
  have := TauCeti.isIdempotentComplete_of_isKrullSchmidt (C := C)
  let e : A ⊞ B ⟶ A ⊞ B := 𝟙 (A ⊞ B) - r.r ≫ r.i
  have he : e ≫ e = e := by
    dsimp [e]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc, reassoc_of% r.retract]
    abel
  obtain ⟨Z', j, s, hjs, hsj⟩ := IsIdempotentComplete.idempotents_split (A ⊞ B) e he
  have hris : r.i ≫ s = 0 := by
    have : IsSplitMono j := IsSplitMono.mk' ⟨s, hjs⟩
    rw [← cancel_mono j, Category.assoc, hsj, zero_comp]
    dsimp [e]
    simp [Preadditive.comp_sub, reassoc_of% r.retract]
  have hjrr : j ≫ r.r = 0 := by
    have : IsSplitEpi s := IsSplitEpi.mk' ⟨j, hjs⟩
    rw [← cancel_epi s, ← Category.assoc, hsj, comp_zero]
    dsimp [e]
    simp [Preadditive.sub_comp, Category.assoc, r.retract]
  let φ : Z ⊞ Z' ≅ A ⊞ B :=
    { hom := biprod.desc r.i j
      inv := biprod.lift r.r s
      hom_inv_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp [r.retract, hris]
        · apply biprod.hom_ext <;> simp [hjrr, hjs]
      inv_hom_id := by
        simp only [biprod.lift_desc]
        calc r.r ≫ r.i + s ≫ j = r.r ≫ r.i + (𝟙 (A ⊞ B) - r.r ≫ r.i) := by rw [hsj]
          _ = 𝟙 (A ⊞ B) := by abel }
  obtain ⟨nZ, PZ, hPZ, ⟨eZ⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct Z
  obtain ⟨nZ', PZ', hPZ', ⟨eZ'⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct Z'
  obtain ⟨nA, PA, hPA, ⟨eA⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct A
  obtain ⟨nB, PB, hPB, ⟨eB⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct B
  have := TauCeti.hasBiproduct_sum_elim PZ PZ'
  have := TauCeti.hasBiproduct_sum_elim PA PB
  have hiso : ⨁ Sum.elim PZ PZ' ≅ ⨁ Sum.elim PA PB :=
    TauCeti.biproductSumIso PZ PZ' ≪≫ biprod.mapIso eZ.symm eZ'.symm ≪≫ φ ≪≫
      biprod.mapIso eA eB ≪≫ (TauCeti.biproductSumIso PA PB).symm
  obtain ⟨σ, hσ⟩ := TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing
    (Sum.elim PZ PZ') (Sum.elim PA PB)
    (fun | .inl i => hPZ i | .inr i => hPZ' i)
    (fun | .inl i => hPA i | .inr i => hPB i) hiso
  have hPA_mem : ∀ i : Fin nA, X (PA i) := fun i ↦
    X.prop_of_retract
      ⟨biproduct.ι PA i ≫ eA.inv, eA.hom ≫ biproduct.π PA i, by simp⟩ hA
  have hPB_mem : ∀ j : Fin nB, Y (PB j) := fun j ↦
    Y.prop_of_retract
      ⟨biproduct.ι PB j ≫ eB.inv, eB.hom ≫ biproduct.π PB j, by simp⟩ hB
  let p : Fin nZ → Prop := fun i ↦ (σ (Sum.inl i)).isLeft
  let eqv : {i : Fin nZ // p i} ⊕ {i : Fin nZ // ¬ p i} ≃ Fin nZ := Equiv.sumCompl p
  let A' := ⨁ (fun i : {i : Fin nZ // p i} ↦ PZ i.val)
  let B' := ⨁ (fun i : {i : Fin nZ // ¬ p i} ↦ PZ i.val)
  have hA' : X A' := by
    refine prop_biproduct_of_isClosedUnderFiniteProducts _ fun i ↦ ?_
    obtain ⟨ψ⟩ := hσ (Sum.inl i.val)
    cases hσi : σ (Sum.inl i.val) with
    | inl j =>
      rw [hσi] at ψ
      exact X.prop_of_iso ψ.symm (hPA_mem j)
    | inr k =>
      have hp : p i.val := i.property
      simp [p, hσi] at hp
  have hB' : Y B' := by
    refine prop_biproduct_of_isClosedUnderFiniteProducts _ fun i ↦ ?_
    obtain ⟨ψ⟩ := hσ (Sum.inl i.val)
    cases hσi : σ (Sum.inl i.val) with
    | inl j =>
      have hnp : ¬ p i.val := i.property
      simp [p, hσi] at hnp
    | inr k =>
      rw [hσi] at ψ
      exact Y.prop_of_iso ψ.symm (hPB_mem k)
  have := TauCeti.hasBiproduct_sum_elim
    (fun i : {i : Fin nZ // p i} ↦ PZ i.val) (fun i : {i : Fin nZ // ¬ p i} ↦ PZ i.val)
  have hZiso : Z ≅ A' ⊞ B' :=
    eZ ≪≫ (biproduct.whiskerEquiv eqv (fun j ↦ eqToIso (by cases j <;> rfl))).symm ≪≫
      TauCeti.biproductSumIso (fun i : {i : Fin nZ // p i} ↦ PZ i.val)
        (fun i : {i : Fin nZ // ¬ p i} ↦ PZ i.val)
  exact ⟨A', B', hA', hB', ⟨hZiso⟩⟩

/-- In a Krull–Schmidt category, when `X` and `Y` are stable under retracts and closed under
finite products, `directSumClosure X Y ≤ S.extensionProduct X Y`. -/
theorem directSumClosure_le_extensionProduct_of_isKrullSchmidt
    (S : ExtriangulatedStructure.{w} C) [HasFiniteBiproducts C] [TauCeti.IsKrullSchmidt C]
    {X Y : ObjectProperty C} [X.IsStableUnderRetracts] [Y.IsStableUnderRetracts]
    [X.IsClosedUnderFiniteProducts] [Y.IsClosedUnderFiniteProducts] :
    directSumClosure X Y ≤ S.extensionProduct X Y := by
  intro Z hZ
  obtain ⟨A, B, hA, hB, ⟨e⟩⟩ :=
    (directSumClosure_eq_biprod_of_isKrullSchmidt X Y Z).mp hZ
  exact (S.extensionProduct X Y).prop_of_iso e.symm (S.biprod_mem_extensionProduct hA hB)

end DirectSumClosureKrullSchmidt

namespace ExtriangulatedStructure

section CotorsionPairs

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A pair `(U, V)` of object properties is a **cotorsion pair** on `(C, S)` if `U` and `V` are
stable under retracts, `S.IsEOrthogonal X Y` for all `X ∈ U`, `Y ∈ V`, and every `B : C` fits
into `E`-triangles `V_B ⟶ U_B ⟶ B` (`V V_B`, `U U_B`) and `B ⟶ V' ⟶ U'` (`V V'`, `U U'`). -/
@[expose] def IsCotorsionPair (S : ExtriangulatedStructure.{w} C) (U V : ObjectProperty C) : Prop :=
  U.IsStableUnderRetracts ∧ V.IsStableUnderRetracts ∧
    (∀ ⦃X Y : C⦄, U X → V Y → S.IsEOrthogonal X Y) ∧
    (∀ B : C, ∃ (V_B U_B : C) (x : V_B ⟶ U_B) (y : U_B ⟶ B) (δ : S.EObj B V_B),
      S.IsETriangle x y δ ∧ V V_B ∧ U U_B) ∧
    (∀ B : C, ∃ (V' U' : C) (x : B ⟶ V') (y : V' ⟶ U') (δ : S.EObj U' B),
      S.IsETriangle x y δ ∧ V V' ∧ U U')

lemma isCotorsionPair_def (S : ExtriangulatedStructure.{w} C) (U V : ObjectProperty C) :
    S.IsCotorsionPair U V =
      (U.IsStableUnderRetracts ∧ V.IsStableUnderRetracts ∧
        (∀ ⦃X Y : C⦄, U X → V Y → S.IsEOrthogonal X Y) ∧
        (∀ B : C, ∃ (V_B U_B : C) (x : V_B ⟶ U_B) (y : U_B ⟶ B) (δ : S.EObj B V_B),
          S.IsETriangle x y δ ∧ V V_B ∧ U U_B) ∧
        (∀ B : C, ∃ (V' U' : C) (x : B ⟶ V') (y : V' ⟶ U') (δ : S.EObj U' B),
          S.IsETriangle x y δ ∧ V V' ∧ U U')) := rfl

@[grind =]
lemma isCotorsionPair_iff (S : ExtriangulatedStructure.{w} C) (U V : ObjectProperty C) :
    S.IsCotorsionPair U V ↔
      U.IsStableUnderRetracts ∧ V.IsStableUnderRetracts ∧
        (∀ ⦃X Y : C⦄, U X → V Y → S.IsEOrthogonal X Y) ∧
        (∀ B : C, ∃ (V_B U_B : C) (x : V_B ⟶ U_B) (y : U_B ⟶ B) (δ : S.EObj B V_B),
          S.IsETriangle x y δ ∧ V V_B ∧ U U_B) ∧
        (∀ B : C, ∃ (V' U' : C) (x : B ⟶ V') (y : V' ⟶ U') (δ : S.EObj U' B),
          S.IsETriangle x y δ ∧ V V' ∧ U U') := Iff.rfl

namespace IsCotorsionPair

variable {S : ExtriangulatedStructure.{w} C} {U V : ObjectProperty C}
  (h : S.IsCotorsionPair U V)

include h

lemma isStableUnderRetracts_left : U.IsStableUnderRetracts := h.1

lemma isStableUnderRetracts_right : V.IsStableUnderRetracts := h.2.1

/-- Objects in `U` and `V` are mutually `E`-orthogonal. -/
theorem isEOrthogonal {X Y : C} (hX : U X) (hY : V Y) : S.IsEOrthogonal X Y :=
  h.2.2.1 hX hY

/-- Every object admits a left `E`-triangle `V_B ⟶ U_B ⟶ B` with `V V_B` and `U U_B`. -/
theorem exists_etriangle_precover (B : C) :
    ∃ (V_B U_B : C) (x : V_B ⟶ U_B) (y : U_B ⟶ B) (δ : S.EObj B V_B),
      S.IsETriangle x y δ ∧ V V_B ∧ U U_B :=
  h.2.2.2.1 B

/-- Every object admits a right `E`-triangle `B ⟶ V' ⟶ U'` with `V V'` and `U U'`. -/
theorem exists_etriangle_preenvelope (B : C) :
    ∃ (V' U' : C) (x : B ⟶ V') (y : V' ⟶ U') (δ : S.EObj U' B),
      S.IsETriangle x y δ ∧ V V' ∧ U U' :=
  h.2.2.2.2 B

/-- In a cotorsion pair `(U, V)`, `U = S.leftEOrthogonal V`. -/
theorem eq_leftEOrthogonal : U = S.leftEOrthogonal V := by
  have := h.isStableUnderRetracts_left
  refine le_antisymm (fun _ hX _ hY ↦ h.isEOrthogonal hX hY) fun X hX ↦ ?_
  obtain ⟨V_X, U_X, x, y, δ, htri, hV, hU⟩ := h.exists_etriangle_precover X
  obtain ⟨s, hs⟩ := (hX hV).exists_section htri
  exact U.prop_of_retract ⟨s, y, hs⟩ hU

/-- In a cotorsion pair `(U, V)`, `V = S.rightEOrthogonal U`. -/
theorem eq_rightEOrthogonal : V = S.rightEOrthogonal U := by
  have := h.isStableUnderRetracts_right
  refine le_antisymm (fun _ hY _ hX ↦ h.isEOrthogonal hX hY) fun Y hY ↦ ?_
  obtain ⟨V', U', x, y, δ, htri, hV, hU⟩ := h.exists_etriangle_preenvelope Y
  obtain ⟨r, hr⟩ := (hY hU).exists_retraction htri
  exact V.prop_of_retract ⟨x, r, hr⟩ hV

/-- `U` is extension-closed. -/
theorem isExtensionClosed_left : S.IsExtensionClosed U :=
  h.eq_leftEOrthogonal ▸ S.isExtensionClosed_leftEOrthogonal V

/-- `V` is extension-closed. -/
theorem isExtensionClosed_right : S.IsExtensionClosed V :=
  h.eq_rightEOrthogonal ▸ S.isExtensionClosed_rightEOrthogonal U

/-- `U` contains a zero object. -/
theorem containsZero_left : U.ContainsZero :=
  h.eq_leftEOrthogonal ▸ S.instContainsZeroLeftEOrthogonal V

/-- `V` contains a zero object. -/
theorem containsZero_right : V.ContainsZero :=
  h.eq_rightEOrthogonal ▸ S.instContainsZeroRightEOrthogonal U

/-- `U` is closed under binary products. -/
theorem isClosedUnderBinaryProducts_left : U.IsClosedUnderBinaryProducts :=
  h.eq_leftEOrthogonal ▸ S.instIsClosedUnderBinaryProductsLeftEOrthogonal V

/-- `V` is closed under binary products. -/
theorem isClosedUnderBinaryProducts_right : V.IsClosedUnderBinaryProducts :=
  h.eq_rightEOrthogonal ▸ S.instIsClosedUnderBinaryProductsRightEOrthogonal U

/-- `U` is closed under finite products. -/
theorem isClosedUnderFiniteProducts_left : U.IsClosedUnderFiniteProducts :=
  h.eq_leftEOrthogonal ▸ S.instIsClosedUnderFiniteProductsLeftEOrthogonal V

/-- `V` is closed under finite products. -/
theorem isClosedUnderFiniteProducts_right : V.IsClosedUnderFiniteProducts :=
  h.eq_rightEOrthogonal ▸ S.instIsClosedUnderFiniteProductsRightEOrthogonal U

/-- Opposite duality: `(V.op, U.op)` is a cotorsion pair in `S.op`. -/
theorem op : S.op.IsCotorsionPair V.op U.op := by
  refine ⟨⟨fun r hX ↦ h.isStableUnderRetracts_right.of_retract
      ⟨r.r.unop, r.i.unop, congrArg Quiver.Hom.unop r.retract⟩ hX⟩,
    ⟨fun r hY ↦ h.isStableUnderRetracts_left.of_retract
      ⟨r.r.unop, r.i.unop, congrArg Quiver.Hom.unop r.retract⟩ hY⟩,
    fun X Y hX hY ↦ h.isEOrthogonal hY hX, fun B ↦ ?_, fun B ↦ ?_⟩
  · obtain ⟨V', U', x, y, δ, htri, hV, hU⟩ := h.exists_etriangle_preenvelope B.unop
    exact ⟨Opposite.op U', Opposite.op V', y.op, x.op, δ,
      (S.op_isETriangle_op x y δ).mpr htri, hU, hV⟩
  · obtain ⟨V_B, U_B, x, y, δ, htri, hV, hU⟩ := h.exists_etriangle_precover B.unop
    exact ⟨Opposite.op U_B, Opposite.op V_B, y.op, x.op, δ,
      (S.op_isETriangle_op x y δ).mpr htri, hU, hV⟩

end IsCotorsionPair

/-- Equivalent characterization of `IsCotorsionPair` via orthogonal equations plus approximation
`E`-triangles. -/
theorem isCotorsionPair_iff_orthogonal_and_approx (S : ExtriangulatedStructure.{w} C)
    (U V : ObjectProperty C) :
    S.IsCotorsionPair U V ↔
      (S.rightEOrthogonal U = V ∧ S.leftEOrthogonal V = U) ∧
      (∀ B : C, ∃ (V_B U_B : C) (x : V_B ⟶ U_B) (y : U_B ⟶ B) (δ : S.EObj B V_B),
        S.IsETriangle x y δ ∧ V V_B ∧ U U_B) ∧
      (∀ B : C, ∃ (V' U' : C) (x : B ⟶ V') (y : V' ⟶ U') (δ : S.EObj U' B),
        S.IsETriangle x y δ ∧ V V' ∧ U U') := by
  refine ⟨fun h ↦ ⟨⟨h.eq_rightEOrthogonal.symm, h.eq_leftEOrthogonal.symm⟩,
      h.2.2.2.1, h.2.2.2.2⟩,
    fun ⟨⟨hR, hL⟩, hp1, hp2⟩ ↦ ⟨hL ▸ inferInstance, hR ▸ inferInstance,
      fun _ _ hX hY ↦ (hR ▸ hY) hX, hp1, hp2⟩⟩

/-- Opposite duality equivalence for `IsCotorsionPair`. -/
@[simp]
theorem isCotorsionPair_op_iff (S : ExtriangulatedStructure.{w} C) (U V : ObjectProperty C) :
    S.op.IsCotorsionPair V.op U.op ↔ S.IsCotorsionPair U V := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.op⟩
  have h1 := h.op
  refine ⟨?_, ?_, fun X Y hX hY ↦ ?_, fun B ↦ ?_, fun B ↦ ?_⟩
  · exact { of_retract := fun r hX ↦ h1.isStableUnderRetracts_left.of_retract r.op.op hX }
  · exact { of_retract := fun r hY ↦ h1.isStableUnderRetracts_right.of_retract r.op.op hY }
  · exact h1.isEOrthogonal (X := Opposite.op (Opposite.op X))
      (Y := Opposite.op (Opposite.op Y)) hX hY
  · obtain ⟨V_B, U_B, x, y, δ, htri, hV, hU⟩ :=
      h1.exists_etriangle_precover (Opposite.op (Opposite.op B))
    exact ⟨V_B.unop.unop, U_B.unop.unop, x.unop.unop, y.unop.unop, δ,
      (S.op_isETriangle _ _ _).mp ((S.op.op_isETriangle _ _ _).mp htri), hV, hU⟩
  · obtain ⟨V', U', x, y, δ, htri, hV, hU⟩ :=
      h1.exists_etriangle_preenvelope (Opposite.op (Opposite.op B))
    exact ⟨V'.unop.unop, U'.unop.unop, x.unop.unop, y.unop.unop, δ,
      (S.op_isETriangle _ _ _).mp ((S.op.op_isETriangle _ _ _).mp htri), hV, hU⟩

/-- A **twin cotorsion pair** on `(C, S)` is a pair of cotorsion pairs `(S₁, T)` and `(U, V)`
satisfying `S₁ ≤ U`. -/
@[expose] def IsTwinCotorsionPair (S : ExtriangulatedStructure.{w} C)
    (S₁ T U V : ObjectProperty C) : Prop :=
  S.IsCotorsionPair S₁ T ∧ S.IsCotorsionPair U V ∧ S₁ ≤ U

lemma isTwinCotorsionPair_def (S : ExtriangulatedStructure.{w} C)
    (S₁ T U V : ObjectProperty C) :
    S.IsTwinCotorsionPair S₁ T U V =
      (S.IsCotorsionPair S₁ T ∧ S.IsCotorsionPair U V ∧ S₁ ≤ U) := rfl

@[grind =]
lemma isTwinCotorsionPair_iff (S : ExtriangulatedStructure.{w} C)
    (S₁ T U V : ObjectProperty C) :
    S.IsTwinCotorsionPair S₁ T U V ↔
      S.IsCotorsionPair S₁ T ∧ S.IsCotorsionPair U V ∧ S₁ ≤ U := Iff.rfl

namespace IsTwinCotorsionPair

variable {S : ExtriangulatedStructure.{w} C} {S₁ T U V : ObjectProperty C}
  (h : S.IsTwinCotorsionPair S₁ T U V)

include h

lemma left_isCotorsionPair : S.IsCotorsionPair S₁ T := h.1

lemma right_isCotorsionPair : S.IsCotorsionPair U V := h.2.1

lemma left_le : S₁ ≤ U := h.2.2

/-- In every twin cotorsion pair `((S₁, T), (U, V))`, `V ≤ T`. -/
theorem right_le : V ≤ T := by
  rw [h.right_isCotorsionPair.eq_rightEOrthogonal, h.left_isCotorsionPair.eq_rightEOrthogonal]
  exact S.antitone_rightEOrthogonal h.left_le

/-- `S.IsEOrthogonal X Y` for all `X ∈ S₁` and `Y ∈ V`. -/
theorem isEOrthogonal_left_right {X Y : C} (hX : S₁ X) (hY : V Y) : S.IsEOrthogonal X Y :=
  h.left_isCotorsionPair.isEOrthogonal hX (h.right_le _ hY)

/-- `S₁` is extension-closed in a twin cotorsion pair. -/
theorem isExtensionClosed_S₁ : S.IsExtensionClosed S₁ :=
  h.left_isCotorsionPair.isExtensionClosed_left

/-- `T` is extension-closed in a twin cotorsion pair. -/
theorem isExtensionClosed_T : S.IsExtensionClosed T :=
  h.left_isCotorsionPair.isExtensionClosed_right

/-- `U` is extension-closed in a twin cotorsion pair. -/
theorem isExtensionClosed_U : S.IsExtensionClosed U :=
  h.right_isCotorsionPair.isExtensionClosed_left

/-- `V` is extension-closed in a twin cotorsion pair. -/
theorem isExtensionClosed_V : S.IsExtensionClosed V :=
  h.right_isCotorsionPair.isExtensionClosed_right

/-- The shared core `W = U ⊓ T` is extension-closed. -/
theorem isExtensionClosed_inter : S.IsExtensionClosed (U ⊓ T) :=
  have := h.isExtensionClosed_U
  have := h.isExtensionClosed_T
  inferInstance

/-- Opposite duality: `((V.op, U.op), (T.op, S₁.op))` is a twin cotorsion pair in `S.op`. -/
theorem op : S.op.IsTwinCotorsionPair V.op U.op T.op S₁.op :=
  ⟨h.right_isCotorsionPair.op, h.left_isCotorsionPair.op,
    fun X hX ↦ h.right_le X.unop hX⟩

end IsTwinCotorsionPair

/-- Opposite duality equivalence for `IsTwinCotorsionPair`. -/
@[simp]
theorem isTwinCotorsionPair_op_iff (S : ExtriangulatedStructure.{w} C)
    (S₁ T U V : ObjectProperty C) :
    S.op.IsTwinCotorsionPair V.op U.op T.op S₁.op ↔ S.IsTwinCotorsionPair S₁ T U V :=
  ⟨fun h ↦ ⟨(S.isCotorsionPair_op_iff S₁ T).mp h.2.1,
    (S.isCotorsionPair_op_iff U V).mp h.1,
    fun X hX ↦ h.op.left_le (Opposite.op (Opposite.op X)) hX⟩,
    fun h ↦ h.op⟩

/-- Every cotorsion pair `(U, V)` gives the self-twin cotorsion pair `((U, V), (U, V))`. -/
theorem IsCotorsionPair.toTwinCotorsionPair {S : ExtriangulatedStructure.{w} C}
    {U V : ObjectProperty C} (h : S.IsCotorsionPair U V) :
    S.IsTwinCotorsionPair U V U V :=
  ⟨h, h, le_rfl⟩

end CotorsionPairs

end ExtriangulatedStructure

end CategoryTheory.Extriangulated

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits CategoryTheory.Extriangulated
open PaperLib.CategoryTheory.Exact.ExactStructure
  (IsExtOneOrthogonal rightExtOneOrthogonal leftExtOneOrthogonal IsCotorsionPair)

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- `E`-orthogonality for `E.toExtriangulatedStructure` coincides with
`PaperLib.CategoryTheory.Exact.ExactStructure.IsExtOneOrthogonal`. -/
@[simp]
theorem toExtriangulatedStructure_isEOrthogonal_iff (E : ExactStructure C) (X Y : C) :
    E.toExtriangulatedStructure.IsEOrthogonal X Y ↔ IsExtOneOrthogonal E X Y :=
  Iff.rfl

/-- Right `E`-orthogonal for `E.toExtriangulatedStructure` coincides with
`rightExtOneOrthogonal E`. -/
@[simp]
theorem toExtriangulatedStructure_rightEOrthogonal (E : ExactStructure C)
    (D : ObjectProperty C) :
    E.toExtriangulatedStructure.rightEOrthogonal D = rightExtOneOrthogonal E D :=
  rfl

/-- Left `E`-orthogonal for `E.toExtriangulatedStructure` coincides with
`leftExtOneOrthogonal E`. -/
@[simp]
theorem toExtriangulatedStructure_leftEOrthogonal (E : ExactStructure C)
    (D : ObjectProperty C) :
    E.toExtriangulatedStructure.leftEOrthogonal D = leftExtOneOrthogonal E D :=
  rfl

/-- Extension closure for `E.toExtriangulatedStructure` coincides with `E.IsExtensionClosed`. -/
theorem toExtriangulatedStructure_isExtensionClosed_iff (E : ExactStructure C)
    (P : ObjectProperty C) :
    E.toExtriangulatedStructure.IsExtensionClosed P ↔ E.IsExtensionClosed P := by
  refine ⟨fun h ↦ ⟨fun hS h₁ h₃ ↦ ?_⟩, fun h ↦ ⟨fun {_ _ _ _} htri h₁ h₃ ↦ ?_⟩⟩
  · exact h.prop_mid (E.toExtriangulatedStructure_isETriangle_mk
      ⟨_, _, _, _, hS⟩) h₁ h₃
  · obtain ⟨_, hc, _⟩ := (E.toExtriangulatedStructure_isETriangle_iff _ _ _).mp htri
    exact h.prop_X₂ hc h₁ h₃

/-- Complete cotorsion pairs for `TauCeti.ExactStructure` coincide with extriangulated
cotorsion pairs for `E.toExtriangulatedStructure`. -/
@[simp]
theorem toExtriangulatedStructure_isCotorsionPair_iff (E : ExactStructure C)
    (U V : ObjectProperty C) :
    E.toExtriangulatedStructure.IsCotorsionPair U V ↔ IsCotorsionPair E U V := by
  rw [ExtriangulatedStructure.isCotorsionPair_iff,
    PaperLib.CategoryTheory.Exact.ExactStructure.isCotorsionPair_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr Iff.rfl (and_congr ?_ ?_)
  · refine forall_congr' fun B ↦ ⟨?_, ?_⟩
    · rintro ⟨V_B, U_B, x, y, δ, htri, hV, hU⟩
      obtain ⟨hzero, hc, _⟩ := (E.toExtriangulatedStructure_isETriangle_iff x y δ).mp htri
      exact ⟨ShortComplex.mk x y hzero, hc, rfl, hV, hU⟩
    · rintro ⟨S, hS, rfl, hV, hU⟩
      exact ⟨S.X₁, S.X₂, S.f, S.g, Ext1.mk ⟨S.X₂, S.f, S.g, S.zero, hS⟩,
        (E.toExtriangulatedStructure_isETriangle_iff S.f S.g _).mpr ⟨S.zero, hS, rfl⟩, hV, hU⟩
  · refine forall_congr' fun B ↦ ⟨?_, ?_⟩
    · rintro ⟨V', U', x, y, δ, htri, hV, hU⟩
      obtain ⟨hzero, hc, _⟩ := (E.toExtriangulatedStructure_isETriangle_iff x y δ).mp htri
      exact ⟨ShortComplex.mk x y hzero, hc, rfl, hV, hU⟩
    · rintro ⟨S, hS, rfl, hV, hU⟩
      exact ⟨S.X₂, S.X₃, S.f, S.g, Ext1.mk ⟨S.X₂, S.f, S.g, S.zero, hS⟩,
        (E.toExtriangulatedStructure_isETriangle_iff S.f S.g _).mpr ⟨S.zero, hS, rfl⟩, hV, hU⟩

end TauCeti.ExactStructure

namespace CategoryTheory.Extriangulated

section Witnesses

/-- Positive cotorsion-pair witness on `ModuleCat.{0} ℤ`: `(isProjective, ⊤)` is a cotorsion pair
for the canonical abelian extriangulated structure. -/
theorem isCotorsionPair_isProjective_top_ab :
    (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).IsCotorsionPair
      (CategoryTheory.isProjective (ModuleCat.{0} ℤ)) ⊤ := by
  have heq : (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).isProjective =
      CategoryTheory.isProjective (ModuleCat.{0} ℤ) := by
    ext M
    exact TauCeti.ExactStructure.abelian_isProjective_iff M
  rw [ExtriangulatedStructure.abelian_def,
    TauCeti.ExactStructure.toExtriangulatedStructure_isCotorsionPair_iff, ← heq]
  exact PaperLib.CategoryTheory.Exact.ExactStructure.isCotorsionPair_isProjective_top_ab

/-- Dual positive cotorsion-pair witness on `ModuleCat.{0} ℤ`: `(⊤, isInjective)` is a
cotorsion pair for the canonical abelian extriangulated structure. -/
theorem isCotorsionPair_top_isInjective_ab :
    (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).IsCotorsionPair
      ⊤ (CategoryTheory.isInjective (ModuleCat.{0} ℤ)) := by
  have heq : (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).isInjective =
      CategoryTheory.isInjective (ModuleCat.{0} ℤ) := by
    ext M
    exact TauCeti.ExactStructure.abelian_isInjective_iff M
  rw [ExtriangulatedStructure.abelian_def,
    TauCeti.ExactStructure.toExtriangulatedStructure_isCotorsionPair_iff, ← heq]
  exact PaperLib.CategoryTheory.Exact.ExactStructure.isCotorsionPair_top_isInjective_ab

/-- Positive twin cotorsion-pair witness on `ModuleCat.{0} ℤ`:
`((isProjective, ⊤), (⊤, isInjective))` is a twin cotorsion pair. -/
theorem isTwinCotorsionPair_isProjective_top_top_isInjective_ab :
    (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).IsTwinCotorsionPair
      (CategoryTheory.isProjective (ModuleCat.{0} ℤ)) ⊤
      ⊤ (CategoryTheory.isInjective (ModuleCat.{0} ℤ)) :=
  ⟨isCotorsionPair_isProjective_top_ab, isCotorsionPair_top_isInjective_ab, le_top⟩

/-- Negative cotorsion-pair witness on `ModuleCat.{0} ℤ`: `(⊤, ⊤)` is not a cotorsion pair. -/
theorem not_isCotorsionPair_top_top_ab :
    ¬ (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).IsCotorsionPair ⊤ ⊤ := by
  rw [ExtriangulatedStructure.abelian_def,
    TauCeti.ExactStructure.toExtriangulatedStructure_isCotorsionPair_iff]
  exact PaperLib.CategoryTheory.Exact.ExactStructure.not_isCotorsionPair_top_top_ab

/-- Negative twin cotorsion-pair witness on `ModuleCat.{0} ℤ`: `((⊤, ⊤), (⊤, ⊤))` is not a
twin cotorsion pair. -/
theorem not_isTwinCotorsionPair_top_top_ab :
    ¬ (ExtriangulatedStructure.abelian (ModuleCat.{0} ℤ)).IsTwinCotorsionPair ⊤ ⊤ ⊤ ⊤ :=
  fun h ↦ not_isCotorsionPair_top_top_ab h.left_isCotorsionPair

end Witnesses

end CategoryTheory.Extriangulated
