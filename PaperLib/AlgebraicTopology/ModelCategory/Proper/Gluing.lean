module

public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Basic

/-!
# Pushout Gluing and Pullback Cogluing Equivalences

This module establishes the pushout gluing and pullback cogluing theorems and equivalences for left
and right proper model categories:

- **Pushout gluing**: equivalence of `IsLeftProper C` with weak equivalence invariance of pushouts
  of spans `(B ←i— A —f→ X)` with cofibrant left legs, in both `pushout.map` and arbitrary
  `IsPushout` cocone forms, plus the symmetric right-leg variant.
- **Pullback cogluing**: dual equivalence of `IsRightProper C` with weak equivalence invariance of
  pullbacks of cospans `(X —f→ Z ←p— Y)` with fibrant right legs, in both `pullback.map` and
  arbitrary `IsPullback` cone forms, plus the symmetric left-leg variant.

## Main declarations

- `HomotopicalAlgebra.weakEquivalence_pushout_map_of_isLeftProper`,
  `HomotopicalAlgebra.weakEquivalence_pushout_map_of_isLeftProper'`,
  `HomotopicalAlgebra.weakEquivalence_of_isPushout_gluing`,
  `HomotopicalAlgebra.isLeftProper_iff_pushout_gluing`,
  `HomotopicalAlgebra.isLeftProper_iff_isPushout_gluing`.
- `HomotopicalAlgebra.weakEquivalence_of_isPullback_cogluing`,
  `HomotopicalAlgebra.weakEquivalence_pullback_map_of_isRightProper`,
  `HomotopicalAlgebra.weakEquivalence_pullback_map_of_isRightProper'`,
  `HomotopicalAlgebra.isRightProper_iff_pullback_cogluing`,
  `HomotopicalAlgebra.isRightProper_iff_isPullback_cogluing`.

## References

* Reid Barton, *A short proof of the Frobenius property for generic fibrations*,
  arXiv:2402.04227 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v u

open CategoryTheory Category Limits MorphismProperty

namespace HomotopicalAlgebra

/-! ### Pushout Gluing and Pullback Cogluing Equivalences -/

section GluingAndCogluing

variable {C : Type u} [Category.{v} C] [ModelCategory C]

private lemma weakEquivalence_pushout_map_right [IsLeftProper C]
    {U V W W' : C} (k : V ⟶ U) [Cofibration k] (g : V ⟶ W) (g' : V ⟶ W')
    (w : W ⟶ W') [WeakEquivalence w] (hg : g ≫ w = g') :
    WeakEquivalence (pushout.map k g k g' (𝟙 U) w (𝟙 V) (by simp) (by simp [hg])) := by
  subst hg
  let φ : pushout k g ⟶ pushout k (g ≫ w) :=
    pushout.map k g k (g ≫ w) (𝟙 U) w (𝟙 V) (by simp) (by simp)
  have h_inl : pushout.inl k g ≫ φ = pushout.inl k (g ≫ w) := by simp [φ]
  have h_inr : pushout.inr k g ≫ φ = w ≫ pushout.inr k (g ≫ w) := by simp [φ]
  have sq_tot : IsPushout k (g ≫ w) (pushout.inl k g ≫ φ) (pushout.inr k (g ≫ w)) := by
    rw [h_inl]; exact IsPushout.of_hasPushout k (g ≫ w)
  exact weakEquivalence_of_isPushout (IsPushout.of_top sq_tot h_inr (IsPushout.of_hasPushout k g))

private lemma weakEquivalence_pushout_map_left [IsLeftProper C]
    {U U' V W : C} (g : V ⟶ U) (g' : V ⟶ U') (k : V ⟶ W) [Cofibration k]
    (u : U ⟶ U') [WeakEquivalence u] (hg : g ≫ u = g') :
    WeakEquivalence (pushout.map g k g' k u (𝟙 W) (𝟙 V) (by simp [hg]) (by simp)) := by
  subst hg
  let ψ : pushout g k ⟶ pushout (g ≫ u) k :=
    pushout.map g k (g ≫ u) k u (𝟙 W) (𝟙 V) (by simp) (by simp)
  have h_inr : pushout.inr g k ≫ ψ = pushout.inr (g ≫ u) k := by simp [ψ]
  have h_inl : pushout.inl g k ≫ ψ = u ≫ pushout.inl (g ≫ u) k := by simp [ψ]
  have sq_tot : IsPushout k (g ≫ u) (pushout.inr g k ≫ ψ) (pushout.inl (g ≫ u) k) := by
    rw [h_inr]; exact (IsPushout.of_hasPushout (g ≫ u) k).flip
  exact weakEquivalence_of_isPushout
    (IsPushout.of_top sq_tot h_inl (IsPushout.of_hasPushout g k).flip)

/-- **Pushout Gluing Theorem**: in a left proper model category `C`, for any commutative diagram of
spans `(B ←i— A —f→ X) → (B' ←i'— A' —f'→ X')` with `[Cofibration i]`, `[Cofibration i']`, and weak
equivalences `w_A, w_B, w_X` (`f, f'` arbitrary), `pushout.map i f i' f' w_B w_X w_A hi hf` is a
weak equivalence. -/
theorem weakEquivalence_pushout_map_of_isLeftProper [IsLeftProper C]
    {A B X A' B' X' : C} (i : A ⟶ B) (f : A ⟶ X) [HasPushout i f]
    (i' : A' ⟶ B') (f' : A' ⟶ X') [HasPushout i' f']
    (w_B : B ⟶ B') (w_X : X ⟶ X') (w_A : A ⟶ A') [Cofibration i] [Cofibration i']
    [WeakEquivalence w_A] [WeakEquivalence w_B] [WeakEquivalence w_X]
    (hi : i ≫ w_B = w_A ≫ i') (hf : f ≫ w_X = w_A ≫ f') :
    WeakEquivalence (pushout.map i f i' f' w_B w_X w_A hi.symm hf.symm) := by
  let α₁ : pushout i f ⟶ pushout i (f ≫ w_X) :=
    pushout.map i f i (f ≫ w_X) (𝟙 B) w_X (𝟙 A) (by simp) (by simp)
  have : WeakEquivalence α₁ := weakEquivalence_pushout_map_right i f (f ≫ w_X) w_X rfl
  let u₀ : B ⟶ pushout i w_A := pushout.inl i w_A
  let j : A' ⟶ pushout i w_A := pushout.inr i w_A
  let u : pushout i w_A ⟶ B' := pushout.desc w_B i' hi
  have hu₀ : u₀ ≫ u = w_B := pushout.inl_desc _ _ _
  have hj : j ≫ u = i' := pushout.inr_desc _ _ _
  have : WeakEquivalence u := weakEquivalence_of_precomp_of_fac hu₀
  have sq_paste : IsPushout i (f ≫ w_X) (u₀ ≫ pushout.inl j f') (pushout.inr j f') := by
    rw [hf]
    exact ((IsPushout.of_hasPushout i w_A).flip.paste_horiz
      (IsPushout.of_hasPushout j f').flip).flip
  let α₂ : pushout i (f ≫ w_X) ⟶ pushout j f' := sq_paste.isoPushout.inv
  let α₃ : pushout j f' ⟶ pushout i' f' :=
    pushout.map j f' i' f' u (𝟙 X') (𝟙 A') (by simp [hj]) (by simp)
  let d := factorizationData (cofibrations C) (trivialFibrations C) f'
  let β_top : pushout j d.i ⟶ pushout j f' :=
    pushout.map j d.i j f' (𝟙 _) d.p (𝟙 A') (by simp) (by simp [d.fac])
  let β_bot : pushout i' d.i ⟶ pushout i' f' :=
    pushout.map i' d.i i' f' (𝟙 B') d.p (𝟙 A') (by simp) (by simp [d.fac])
  let β_left : pushout j d.i ⟶ pushout i' d.i :=
    pushout.map j d.i i' d.i u (𝟙 d.Z) (𝟙 A') (by simp [hj]) (by simp)
  have : WeakEquivalence β_top := weakEquivalence_pushout_map_right j d.i f' d.p d.fac
  have : WeakEquivalence β_bot := weakEquivalence_pushout_map_right i' d.i f' d.p d.fac
  have : WeakEquivalence β_left := weakEquivalence_pushout_map_left j i' d.i u hj
  have hsq : β_top ≫ α₃ = β_left ≫ β_bot := by ext <;> simp [β_top, α₃, β_left, β_bot]
  have : WeakEquivalence (β_top ≫ α₃) := by rw [hsq]; infer_instance
  have : WeakEquivalence α₃ := weakEquivalence_of_precomp β_top α₃
  have hcomp : α₁ ≫ α₂ ≫ α₃ = pushout.map i f i' f' w_B w_X w_A hi.symm hf.symm := by
    apply pushout.hom_ext <;> simp [α₁, α₂, α₃, u₀, u]
  rw [← hcomp]; infer_instance

/-- Symmetric-leg Pushout Gluing Theorem when the right legs `i, i'` are cofibrations. -/
theorem weakEquivalence_pushout_map_of_isLeftProper' [IsLeftProper C]
    {A B X A' B' X' : C} (f : A ⟶ B) (i : A ⟶ X) [HasPushout f i]
    (f' : A' ⟶ B') (i' : A' ⟶ X') [HasPushout f' i']
    (w_B : B ⟶ B') (w_X : X ⟶ X') (w_A : A ⟶ A') [Cofibration i] [Cofibration i']
    [WeakEquivalence w_A] [WeakEquivalence w_B] [WeakEquivalence w_X]
    (hf : f ≫ w_B = w_A ≫ f') (hi : i ≫ w_X = w_A ≫ i') :
    WeakEquivalence (pushout.map f i f' i' w_B w_X w_A hf.symm hi.symm) := by
  have hsymm :
      (pushoutSymmetry f i).hom ≫ pushout.map i f i' f' w_X w_B w_A hi.symm hf.symm ≫
          (pushoutSymmetry i' f').hom = pushout.map f i f' i' w_B w_X w_A hf.symm hi.symm := by
    ext <;> simp
  have : WeakEquivalence (pushout.map i f i' f' w_X w_B w_A hi.symm hf.symm) :=
    weakEquivalence_pushout_map_of_isLeftProper i f i' f' w_X w_B w_A hi hf
  rw [← hsymm]; infer_instance

/-- General `IsPushout` form of the Pushout Gluing Theorem on arbitrary pushout cocones. -/
theorem weakEquivalence_of_isPushout_gluing [IsLeftProper C]
    {A B X P A' B' X' P' : C} {i : A ⟶ B} {f : A ⟶ X} {inl : B ⟶ P} {inr : X ⟶ P}
    {i' : A' ⟶ B'} {f' : A' ⟶ X'} {inl' : B' ⟶ P'} {inr' : X' ⟶ P'}
    {w_A : A ⟶ A'} {w_B : B ⟶ B'} {w_X : X ⟶ X'} {w_P : P ⟶ P'}
    [Cofibration i] [Cofibration i']
    [WeakEquivalence w_A] [WeakEquivalence w_B] [WeakEquivalence w_X]
    (sq : IsPushout i f inl inr) (sq' : IsPushout i' f' inl' inr')
    (hi : i ≫ w_B = w_A ≫ i') (hf : f ≫ w_X = w_A ≫ f')
    (hinl : inl ≫ w_P = w_B ≫ inl') (hinr : inr ≫ w_P = w_X ≫ inr') :
    WeakEquivalence w_P := by
  have : WeakEquivalence (pushout.map i f i' f' w_B w_X w_A hi.symm hf.symm) :=
    weakEquivalence_pushout_map_of_isLeftProper i f i' f' w_B w_X w_A hi hf
  have hfac :
      sq.isoPushout.hom ≫ pushout.map i f i' f' w_B w_X w_A hi.symm hf.symm ≫ sq'.isoPushout.inv =
        w_P :=
    sq.hom_ext
      (by simp [reassoc_of% sq.inl_isoPushout_hom, hinl])
      (by simp [reassoc_of% sq.inr_isoPushout_hom, hinr])
  rw [← hfac]; infer_instance

variable (C)

/-- **Pushout Gluing Equivalence (`pushout.map` form)**: `C` is left proper iff `pushout.map`
preserves levelwise weak equivalences between spans with cofibrant left legs. -/
theorem isLeftProper_iff_pushout_gluing :
    IsLeftProper C ↔
      ∀ ⦃A B X A' B' X' : C⦄ (i : A ⟶ B) (f : A ⟶ X) (i' : A' ⟶ B') (f' : A' ⟶ X')
        (w_B : B ⟶ B') (w_X : X ⟶ X') (w_A : A ⟶ A') [Cofibration i] [Cofibration i']
        [WeakEquivalence w_A] [WeakEquivalence w_B] [WeakEquivalence w_X]
        (hi : i ≫ w_B = w_A ≫ i') (hf : f ≫ w_X = w_A ≫ f'),
        WeakEquivalence (pushout.map i f i' f' w_B w_X w_A hi.symm hf.symm) := by
  refine ⟨fun _ _ _ _ _ _ _ i f i' f' w_B w_X w_A _ _ _ _ _ hi hf ↦
      weakEquivalence_pushout_map_of_isLeftProper i f i' f' w_B w_X w_A hi hf,
    fun h ↦ (isLeftProper_iff_pushout C).mpr fun A B X i w _ _ ↦ ?_⟩
  let m : pushout i (𝟙 A) ⟶ pushout i w :=
    pushout.map i (𝟙 A) i w (𝟙 B) w (𝟙 A) (by simp) (by simp)
  have : WeakEquivalence m := h i (𝟙 A) i w (𝟙 B) w (𝟙 A) (by simp) (by simp)
  have : IsIso (pushout.inl i (𝟙 A)) := (IsPushout.of_hasPushout i (𝟙 A)).isIso_inl_of_isIso
  have hm : pushout.inl i (𝟙 A) ≫ m = pushout.inl i w := by simp [m]
  rw [← hm]; infer_instance

/-- **Pushout Gluing Equivalence (`IsPushout` form)**: `C` is left proper iff weak equivalences of
spans with cofibrant left legs induce weak equivalences on arbitrary pushout squares. -/
theorem isLeftProper_iff_isPushout_gluing :
    IsLeftProper C ↔
      ∀ ⦃A B X P A' B' X' P' : C⦄ {i : A ⟶ B} {f : A ⟶ X} {inl : B ⟶ P} {inr : X ⟶ P}
        {i' : A' ⟶ B'} {f' : A' ⟶ X'} {inl' : B' ⟶ P'} {inr' : X' ⟶ P'}
        {w_A : A ⟶ A'} {w_B : B ⟶ B'} {w_X : X ⟶ X'} {w_P : P ⟶ P'},
        Cofibration i → Cofibration i' →
        WeakEquivalence w_A → WeakEquivalence w_B → WeakEquivalence w_X →
        IsPushout i f inl inr → IsPushout i' f' inl' inr' →
        i ≫ w_B = w_A ≫ i' → f ≫ w_X = w_A ≫ f' →
        inl ≫ w_P = w_B ≫ inl' → inr ≫ w_P = w_X ≫ inr' → WeakEquivalence w_P :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hi' hwA hwB hwX sq sq' hc₁ hc₂ hinl hinr ↦ by
      have := hi; have := hi'; have := hwA; have := hwB; have := hwX
      exact weakEquivalence_of_isPushout_gluing sq sq' hc₁ hc₂ hinl hinr,
    fun h ↦ (isLeftProper_iff_pushout_gluing C).mpr
      fun _ _ _ _ _ _ i f i' f' w_B w_X w_A hi hi' hwA hwB hwX hc₁ hc₂ ↦
        h hi hi' hwA hwB hwX (IsPushout.of_hasPushout i f) (IsPushout.of_hasPushout i' f')
          hc₁ hc₂ (by simp) (by simp)⟩

variable {C}

/-- General `IsPullback` form of the Pullback Cogluing Theorem on arbitrary pullback cones. -/
theorem weakEquivalence_of_isPullback_cogluing [IsRightProper C]
    {P X Y Z P' X' Y' Z' : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {p : Y ⟶ Z}
    {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'} {f' : X' ⟶ Z'} {p' : Y' ⟶ Z'}
    {w_X : X ⟶ X'} {w_Y : Y ⟶ Y'} {w_Z : Z ⟶ Z'} {w_P : P ⟶ P'} [Fibration p] [Fibration p']
    [WeakEquivalence w_X] [WeakEquivalence w_Y] [WeakEquivalence w_Z]
    (sq : IsPullback fst snd f p) (sq' : IsPullback fst' snd' f' p')
    (hf : f ≫ w_Z = w_X ≫ f') (hp : p ≫ w_Z = w_Y ≫ p')
    (hfst : w_P ≫ fst' = fst ≫ w_X) (hsnd : w_P ≫ snd' = snd ≫ w_Y) :
    WeakEquivalence w_P :=
  (weakEquivalences_op_iff w_P).mp <|
    weakEquivalence_of_isPushout_gluing
      (w_A := Quiver.Hom.op w_Z) (w_B := Quiver.Hom.op w_Y) (w_X := Quiver.Hom.op w_X)
      (w_P := Quiver.Hom.op w_P) sq'.op sq.op
      (Quiver.Hom.unop_inj hp.symm) (Quiver.Hom.unop_inj hf.symm)
      (Quiver.Hom.unop_inj hsnd) (Quiver.Hom.unop_inj hfst)

/-- **Pullback Cogluing Theorem**: in a right proper model category `C`, for any commutative diagram
of cospans `(X —f→ Z ←p— Y) → (X' —f'→ Z' ←p'— Y')` with `[Fibration p]`, `[Fibration p']`, and weak
equivalences `w_X, w_Y, w_Z` (`f, f'` arbitrary), `pullback.map f p f' p' w_X w_Y w_Z hf hp` is a
weak equivalence. -/
theorem weakEquivalence_pullback_map_of_isRightProper [IsRightProper C]
    {X Y Z X' Y' Z' : C} (f : X ⟶ Z) (p : Y ⟶ Z) [HasPullback f p]
    (f' : X' ⟶ Z') (p' : Y' ⟶ Z') [HasPullback f' p']
    (w_X : X ⟶ X') (w_Y : Y ⟶ Y') (w_Z : Z ⟶ Z') [Fibration p] [Fibration p']
    [WeakEquivalence w_X] [WeakEquivalence w_Y] [WeakEquivalence w_Z]
    (hf : f ≫ w_Z = w_X ≫ f') (hp : p ≫ w_Z = w_Y ≫ p') :
    WeakEquivalence (pullback.map f p f' p' w_X w_Y w_Z hf hp) :=
  weakEquivalence_of_isPullback_cogluing (IsPullback.of_hasPullback f p)
    (IsPullback.of_hasPullback f' p') hf hp (pullback.lift_fst ..) (pullback.lift_snd ..)

/-- Symmetric-leg Pullback Cogluing Theorem when the left legs `p, p'` are fibrations. -/
theorem weakEquivalence_pullback_map_of_isRightProper' [IsRightProper C]
    {X Y Z X' Y' Z' : C} (p : Y ⟶ Z) (f : X ⟶ Z) [HasPullback p f]
    (p' : Y' ⟶ Z') (f' : X' ⟶ Z') [HasPullback p' f']
    (w_Y : Y ⟶ Y') (w_X : X ⟶ X') (w_Z : Z ⟶ Z') [Fibration p] [Fibration p']
    [WeakEquivalence w_X] [WeakEquivalence w_Y] [WeakEquivalence w_Z]
    (hp : p ≫ w_Z = w_Y ≫ p') (hf : f ≫ w_Z = w_X ≫ f') :
    WeakEquivalence (pullback.map p f p' f' w_Y w_X w_Z hp hf) :=
  weakEquivalence_of_isPullback_cogluing (IsPullback.of_hasPullback p f).flip
    (IsPullback.of_hasPullback p' f').flip hf hp (pullback.lift_snd ..) (pullback.lift_fst ..)

variable (C)

/-- **Pullback Cogluing Equivalence (`pullback.map` form)**: `C` is right proper iff `pullback.map`
preserves levelwise weak equivalences between cospans with fibrant right legs. -/
theorem isRightProper_iff_pullback_cogluing :
    IsRightProper C ↔
      ∀ ⦃X Y Z X' Y' Z' : C⦄ (f : X ⟶ Z) (p : Y ⟶ Z) (f' : X' ⟶ Z') (p' : Y' ⟶ Z')
        (w_X : X ⟶ X') (w_Y : Y ⟶ Y') (w_Z : Z ⟶ Z') [Fibration p] [Fibration p']
        [WeakEquivalence w_X] [WeakEquivalence w_Y] [WeakEquivalence w_Z]
        (hf : f ≫ w_Z = w_X ≫ f') (hp : p ≫ w_Z = w_Y ≫ p'),
        WeakEquivalence (pullback.map f p f' p' w_X w_Y w_Z hf hp) := by
  refine ⟨fun _ _ _ _ _ _ _ f p f' p' w_X w_Y w_Z _ _ _ _ _ hf hp ↦
      weakEquivalence_pullback_map_of_isRightProper f p f' p' w_X w_Y w_Z hf hp,
    fun h ↦ (isRightProper_iff_pullback C).mpr fun X Y Z p w _ _ ↦ ?_⟩
  let m : pullback w p ⟶ pullback (𝟙 Z) p :=
    pullback.map w p (𝟙 Z) p w (𝟙 Y) (𝟙 Z) (by simp) (by simp)
  have : WeakEquivalence m := h w p (𝟙 Z) p w (𝟙 Y) (𝟙 Z) (by simp) (by simp)
  have : IsIso (pullback.snd (𝟙 Z) p) := (IsPullback.of_hasPullback (𝟙 Z) p).isIso_snd_of_isIso
  have hm : m ≫ pullback.snd (𝟙 Z) p = (pullbackSymmetry p w).inv ≫ pullback.fst p w := by simp [m]
  have : WeakEquivalence ((pullbackSymmetry p w).inv ≫ pullback.fst p w) := by
    rw [← hm]; infer_instance
  exact weakEquivalence_of_precomp (pullbackSymmetry p w).inv (pullback.fst p w)

/-- **Pullback Cogluing Equivalence (`IsPullback` form)**: `C` is right proper iff weak equivalences
of cospans with fibrant right legs induce weak equivalences on arbitrary pullback squares. -/
theorem isRightProper_iff_isPullback_cogluing :
    IsRightProper C ↔
      ∀ ⦃P X Y Z P' X' Y' Z' : C⦄ {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {p : Y ⟶ Z}
        {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'} {f' : X' ⟶ Z'} {p' : Y' ⟶ Z'}
        {w_X : X ⟶ X'} {w_Y : Y ⟶ Y'} {w_Z : Z ⟶ Z'} {w_P : P ⟶ P'},
        Fibration p → Fibration p' →
        WeakEquivalence w_X → WeakEquivalence w_Y → WeakEquivalence w_Z →
        IsPullback fst snd f p → IsPullback fst' snd' f' p' →
        f ≫ w_Z = w_X ≫ f' → p ≫ w_Z = w_Y ≫ p' →
        w_P ≫ fst' = fst ≫ w_X → w_P ≫ snd' = snd ≫ w_Y → WeakEquivalence w_P :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp' hwX hwY hwZ sq sq' hf hp_c hfst hsnd ↦ by
      have := hp; have := hp'; have := hwX; have := hwY; have := hwZ
      exact weakEquivalence_of_isPullback_cogluing sq sq' hf hp_c hfst hsnd,
    fun h ↦ (isRightProper_iff_pullback_cogluing C).mpr
      fun _ _ _ _ _ _ f p f' p' w_X w_Y w_Z hp hp' hwX hwY hwZ hf hp_c ↦
        h hp hp' hwX hwY hwZ (IsPullback.of_hasPullback f p) (IsPullback.of_hasPullback f' p')
          hf hp_c (by simp) (by simp)⟩

end GluingAndCogluing

end HomotopicalAlgebra
