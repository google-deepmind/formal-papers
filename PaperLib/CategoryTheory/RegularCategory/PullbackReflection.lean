module

public import PaperLib.CategoryTheory.RegularCategory.Protomodular
public import Mathlib.CategoryTheory.RegularCategory.Basic

import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.Universal
import PaperLib.CategoryTheory.RegularCategory.SemiAbelian
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Pullback Reflection in Regular and Bourn-Protomodular Categories

This module develops pullback-reflection theorems in regular and Bourn-protomodular categories:

1. **Composition and right cancellation for regular epimorphisms**: in any regular category, regular
   epimorphisms are closed under composition (`CategoryTheory.isRegularEpi_comp`) and satisfy right
   cancellation (`CategoryTheory.isRegularEpi_of_comp`).
2. **Pullback reflection along regular epimorphisms**: in any regular category, if a horizontally
   (resp. vertically) pasted rectangle and its left (resp. top) square are pullbacks and the bottom-
   left (resp. top-right) morphism is a regular epimorphism, then the right (resp. bottom) square is
   also a pullback (`CategoryTheory.IsPullback.of_left_isRegularEpi` and
   `CategoryTheory.IsPullback.of_top_isRegularEpi`).
3. **Pullback reflection of monomorphisms and pullbacks under Bourn protomodularity**: in a
   Bourn-protomodular category, pullbacks reflect monomorphisms
   (`CategoryTheory.IsBournProtomodular.mono_of_isPullback` and
   `CategoryTheory.IsBournProtomodular.mono_of_isPullback_fst`) and reflect pullback squares along
   split epimorphisms (`CategoryTheory.IsBournProtomodular.isPullback_of_left_isSplitEpi` and
   `CategoryTheory.IsBournProtomodular.isPullback_of_top_isSplitEpi`), and in a regular
   Bourn-protomodular category they reflect pullback squares along regular epimorphisms
   (`CategoryTheory.IsBournProtomodular.isPullback_of_left_isRegularEpi` and
   `CategoryTheory.IsBournProtomodular.isPullback_of_top_isRegularEpi`).
4. **Intended-domain positive and sharpness witnesses**: non-degenerate instantiations on
   `GrpCat.{0}` and sharp counterexamples in `Type 0` demonstrating the necessity of regular
   epimorphy and Bourn protomodularity.

## Main declarations
- `CategoryTheory.isRegularEpi_comp`, `CategoryTheory.isRegularEpi_of_comp`: composition and right
  cancellation for regular epimorphisms in a regular category.
- `CategoryTheory.IsPullback.of_left_isRegularEpi`,
  `CategoryTheory.IsPullback.of_top_isRegularEpi`: pullback reflection along regular epimorphisms
  in a regular category.
- `CategoryTheory.IsBournProtomodular.mono_of_isPullback`,
  `CategoryTheory.IsBournProtomodular.mono_of_isPullback_fst`: pullback reflection of monomorphisms
  in a Bourn-protomodular category.
- `CategoryTheory.IsBournProtomodular.isPullback_of_left_isSplitEpi`,
  `CategoryTheory.IsBournProtomodular.isPullback_of_top_isSplitEpi`: pullback reflection along
  split epimorphisms in a Bourn-protomodular category.
- `CategoryTheory.IsBournProtomodular.isPullback_of_left_isRegularEpi`,
  `CategoryTheory.IsBournProtomodular.isPullback_of_top_isRegularEpi`: pullback reflection along
  regular epimorphisms in a regular Bourn-protomodular category.
- `CategoryTheory.exists_nontrivial_regular_pullback_reflection`,
  `CategoryTheory.exists_not_isPullback_of_left_without_isRegularEpi`,
  `CategoryTheory.exists_nontrivial_protomodular_pullback_reflection`,
  `CategoryTheory.exists_not_mono_of_isPullback_type`,
  `CategoryTheory.exists_not_isPullback_of_left_isSplitEpi_type`: non-degenerate positive witnesses
  in `GrpCat.{0}` and sharpness counterexamples in `Type 0`.

## References

* Andrea Cappelletti, Andrea Montoli, *Homological Lemmas in a Non-pointed Context*,
  arXiv:2405.11038 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace CategoryTheory

open PaperLib.CategoryTheory

section RegularPullbackReflection
universe v u
variable {C : Type u} [Category.{v} C]

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

/-- In a regular category, the composition of two regular epimorphisms is a regular epimorphism. -/
lemma isRegularEpi_comp [Regular C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsRegularEpi f] [IsRegularEpi g] : IsRegularEpi (f ≫ g) := by
  have : StrongEpi (f ≫ g) := strongEpi_comp f g
  exact isRegularEpi_of_strongEpi (f ≫ g)

/-- In a regular category, if `f ≫ g` is a regular epimorphism, then `g` is a regular epimorphism.
-/
lemma isRegularEpi_of_comp [Regular C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsRegularEpi (f ≫ g)] : IsRegularEpi g := by
  have : StrongEpi g := strongEpi_of_strongEpi f g
  exact isRegularEpi_of_strongEpi g

/-- In a regular category, if a horizontally pasted rectangle `(f ≫ g, a, c, f' ≫ g')` and its
left square `(f, a, b, f')` are pullbacks and `f'` is a regular epimorphism, then the right
commuting square `(g, b, c, g')` is a pullback. -/
theorem IsPullback.of_left_isRegularEpi [Regular C] {A B D A' B' D' : C}
    {f : A ⟶ B} {g : B ⟶ D} {a : A ⟶ A'} {b : B ⟶ B'} {c : D ⟶ D'}
    {f' : A' ⟶ B'} {g' : B' ⟶ D'}
    (h₁ : IsPullback f a b f') (h₂ : CommSq g b c g')
    (h₁₂ : IsPullback (f ≫ g) a c (f' ≫ g')) [IsRegularEpi f'] :
    IsPullback g b c g' := by
  let P := Limits.pullback c g'
  let p₁ : P ⟶ D := pullback.fst c g'
  let p₂ : P ⟶ B' := pullback.snd c g'
  let u : B ⟶ P := pullback.lift g b h₂.w
  have hp : IsPullback (f ≫ u) a p₂ f' := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback c g')
    · simpa [u, p₁] using h₁₂
    · simpa [u, p₂] using h₁.w
  have hu_f' : UniversalEffectiveEpi f' :=
    (universalEffectiveEpi_iff_isRegularEpi_of_regular f').mpr inferInstance
  have hu_fu : UniversalEffectiveEpi (f ≫ u) := IsPullback.universalEffectiveEpi_fst hp
  have hpb_u : IsPullback (𝟙 A) f (f ≫ u) u := by
    refine (IsPullback.of_bot ?_ (id_comp (f ≫ u)).symm hp).flip
    simpa [u, p₂] using h₁
  have : IsIso u := MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms C) (Q := MorphismProperty.universalEffectiveEpimorphisms C)
    hpb_u (MorphismProperty.universalEffectiveEpimorphisms.infer_property (f ≫ u)) inferInstance
  exact IsPullback.of_iso_pullback h₂ (asIso u) (by simp [u]) (by simp [u])

/-- In a regular category, if a vertically pasted rectangle `(a, f ≫ g, f' ≫ g', c)` and its top
square `(a, f, f', b)` are pullbacks and `f'` is a regular epimorphism, then the bottom commuting
square `(b, g, g', c)` is a pullback. -/
theorem IsPullback.of_top_isRegularEpi [Regular C] {A B D A' B' D' : C}
    {a : A ⟶ A'} {f : A ⟶ B} {g : B ⟶ D} {b : B ⟶ B'} {c : D ⟶ D'}
    {f' : A' ⟶ B'} {g' : B' ⟶ D'}
    (h₁ : IsPullback a f f' b) (h₂ : CommSq b g g' c)
    (h₁₂ : IsPullback a (f ≫ g) (f' ≫ g') c) [IsRegularEpi f'] :
    IsPullback b g g' c :=
  (IsPullback.of_left_isRegularEpi h₁.flip h₂.flip h₁₂.flip).flip

end RegularPullbackReflection

section ProtomodularPullbackReflection
universe v u
variable {C : Type u} [Category.{v} C]

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

/-- In a Bourn-protomodular category with pullbacks, if `h : IsPullback p₁ p₂ f g` and `p₂` is a
monomorphism, then `f` is a monomorphism. -/
theorem IsBournProtomodular.mono_of_isPullback [HasPullbacks C] (hB : IsBournProtomodular C)
    {P X Y Z : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p₁ p₂ f g) [Mono p₂] : Mono f := by
  let Δ_f : X ⟶ Limits.pullback f f := pullback.lift (𝟙 X) (𝟙 X) rfl
  let T_X : PtCat X := ⟨X, 𝟙 X, 𝟙 X, comp_id _⟩
  let K_f : PtCat X := ⟨Limits.pullback f f, pullback.fst f f, Δ_f, pullback.lift_fst _ _ _⟩
  let u : T_X ⟶ K_f := ⟨Δ_f, pullback.lift_fst _ _ _, id_comp _⟩
  let k₁ : Limits.pullback (pullback.fst f f) p₁ ⟶ Limits.pullback f f :=
    pullback.fst (pullback.fst f f) p₁
  let k₂ : Limits.pullback (pullback.fst f f) p₁ ⟶ P := pullback.snd (pullback.fst f f) p₁
  have hk_snd : k₁ ≫ pullback.snd f f = k₂ ≫ p₁ := by
    have hcond : (k₁ ≫ pullback.snd f f) ≫ f = (k₂ ≫ p₂) ≫ g := by
      rw [assoc, ← pullback.condition, ← assoc, pullback.condition (f := pullback.fst f f),
        assoc, h.w, assoc]
    have hl : h.lift (k₁ ≫ pullback.snd f f) (k₂ ≫ p₂) hcond = k₂ := by
      rw [← cancel_mono p₂, h.lift_snd]
    exact (h.lift_fst (k₁ ≫ pullback.snd f f) (k₂ ≫ p₂) hcond).symm.trans
      (congrArg (fun m ↦ m ≫ p₁) hl)
  let uPb : Limits.pullback (𝟙 X) p₁ ⟶ Limits.pullback (pullback.fst f f) p₁ :=
    ((PtCat.pullback p₁).map u).hom
  have huPb : uPb = pullback.lift (pullback.fst (𝟙 X) p₁ ≫ Δ_f) (pullback.snd (𝟙 X) p₁)
      (by dsimp only [Δ_f]; rw [assoc, pullback.lift_fst, comp_id]
          exact (comp_id _).symm.trans (pullback.condition (f := 𝟙 X) (g := p₁))) := by
    simp [uPb, T_X, K_f, u]
  let invPb : Limits.pullback (pullback.fst f f) p₁ ⟶ Limits.pullback (𝟙 X) p₁ :=
    pullback.lift (k₂ ≫ p₁) k₂ (comp_id _)
  have h_hom_inv : uPb ≫ invPb = 𝟙 _ := by
    rw [huPb]
    refine pullback.hom_ext ?_ (by simp [invPb, k₂])
    simpa [invPb, k₂] using (pullback.condition (f := 𝟙 X) (g := p₁)).symm.trans (comp_id _)
  have h_inv_hom : invPb ≫ uPb = 𝟙 _ := by
    rw [huPb]
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (by simp [invPb, k₂])
    · simpa [invPb, k₁, k₂, Δ_f] using
        (pullback.condition (f := pullback.fst f f) (g := p₁)).symm
    · simpa [invPb, k₁, k₂, Δ_f] using hk_snd.symm
  have : IsIso ((PtCat.pullback p₁).map u).hom :=
    show IsIso uPb from ⟨⟨invPb, h_hom_inv, h_inv_hom⟩⟩
  have : IsIso ((PtCat.pullback p₁).map u) := PtCat.isIso_of_isIso_hom _
  have : (PtCat.pullback p₁).ReflectsIsomorphisms := hB p₁
  have hu : IsIso u := isIso_of_reflects_iso u (PtCat.pullback p₁)
  have : IsIso Δ_f := inferInstanceAs (IsIso ((PtCat.forget X).map u))
  exact (IsKernelPair.of_hasPullback f).mono_of_eq_fst_snd
    ((cancel_epi Δ_f).mp (by simp [Δ_f]))

/-- In a Bourn-protomodular category with pullbacks, if `h : IsPullback p₁ p₂ f g` and `p₁` is a
monomorphism, then `g` is a monomorphism. -/
theorem IsBournProtomodular.mono_of_isPullback_fst [HasPullbacks C] (hB : IsBournProtomodular C)
    {P X Y Z : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p₁ p₂ f g) [Mono p₁] : Mono g :=
  hB.mono_of_isPullback h.flip

/-- In a Bourn-protomodular category with pullbacks, if a horizontally pasted rectangle
`(u ≫ v, p, r, u' ≫ v')` and its left square `(u, p, q, u')` are pullbacks and `q` is a split
epimorphism, then the right commuting square `(v, q, r, v')` is a pullback. -/
theorem IsBournProtomodular.isPullback_of_left_isSplitEpi [HasPullbacks C]
    (hB : IsBournProtomodular C) {X Y Z X' Y' Z' : C}
    {u : X ⟶ Y} {v : Y ⟶ Z} {p : X ⟶ X'} {q : Y ⟶ Y'} {r : Z ⟶ Z'}
    {u' : X' ⟶ Y'} {v' : Y' ⟶ Z'}
    (h₁ : IsPullback u p q u') (h₂ : CommSq v q r v')
    (h₁₂ : IsPullback (u ≫ v) p r (u' ≫ v')) [IsSplitEpi q] :
    IsPullback v q r v' := by
  let P := Limits.pullback v' r
  let p₁ : P ⟶ Y' := pullback.fst v' r
  let p₂ : P ⟶ Z := pullback.snd v' r
  let w : Y ⟶ P := pullback.lift q v h₂.w.symm
  let PY : PtCat Y' := ⟨Y, q, section_ q, IsSplitEpi.id q⟩
  let PP : PtCat Y' := ⟨P, p₁, section_ q ≫ w, by simp [w, p₁]⟩
  let wPt : PY ⟶ PP := ⟨w, by simp [PY, PP, w, p₁], rfl⟩
  let Q := Limits.pullback p₁ u'
  let q₁ : Q ⟶ P := pullback.fst p₁ u'
  let q₂ : Q ⟶ X' := pullback.snd p₁ u'
  have hPaste : IsPullback q₂ (q₁ ≫ p₂) (u' ≫ v') r :=
    (IsPullback.of_hasPullback p₁ u').flip.paste_vert (IsPullback.of_hasPullback v' r)
  let e₂ : X ≅ Q := h₁₂.flip.isoIsPullback _ _ hPaste
  have he₂_q₂ : e₂.hom ≫ q₂ = p := h₁₂.flip.isoIsPullback_hom_fst _ _ hPaste
  have he₂_q₁ : e₂.hom ≫ q₁ = u ≫ w := by
    refine pullback.hom_ext ?_ ?_
    · calc
        (e₂.hom ≫ q₁) ≫ p₁ = e₂.hom ≫ (q₂ ≫ u') := by rw [assoc, pullback.condition]
        _ = p ≫ u' := by rw [← assoc, he₂_q₂]
        _ = (u ≫ w) ≫ p₁ := by simp [w, p₁, h₁.w]
    · calc
        (e₂.hom ≫ q₁) ≫ p₂ = e₂.hom ≫ (q₁ ≫ p₂) := assoc _ _ _
        _ = u ≫ v := h₁₂.flip.isoIsPullback_hom_snd _ _ hPaste
        _ = (u ≫ w) ≫ p₂ := by simp [w, p₂]
  let wPb : Limits.pullback q u' ⟶ Limits.pullback p₁ u' :=
    ((PtCat.pullback u').map wPt).hom
  have hwPb : wPb = pullback.lift (pullback.fst q u' ≫ w) (pullback.snd q u')
      (by dsimp only [w, p₁]; rw [assoc, pullback.lift_fst, pullback.condition]) := by
    simp [wPb, PY, PP, wPt]
  have hfac : h₁.isoPullback.hom ≫ wPb = e₂.hom := by
    rw [hwPb]
    refine pullback.hom_ext ?_ ?_
    · simp only [assoc, pullback.lift_fst, h₁.isoPullback_hom_fst_assoc]
      exact he₂_q₁.symm
    · rw [assoc, pullback.lift_snd, h₁.isoPullback_hom_snd]
      exact he₂_q₂.symm
  have : IsIso ((PtCat.pullback u').map wPt).hom := by
    change IsIso wPb
    have hcomp : IsIso (h₁.isoPullback.hom ≫ wPb) := by rw [hfac]; exact e₂.isIso_hom
    exact IsIso.of_isIso_comp_left h₁.isoPullback.hom wPb
  have : IsIso ((PtCat.pullback u').map wPt) := PtCat.isIso_of_isIso_hom _
  have : (PtCat.pullback u').ReflectsIsomorphisms := hB u'
  have hwPt : IsIso wPt := isIso_of_reflects_iso wPt (PtCat.pullback u')
  have : IsIso w := inferInstanceAs (IsIso ((PtCat.forget Y').map wPt))
  exact (IsPullback.of_iso_pullback ⟨h₂.w.symm⟩ (asIso w) (by simp [w]) (by simp [w])).flip

/-- In a Bourn-protomodular category with pullbacks, if a vertically pasted rectangle
`(p, u ≫ v, u' ≫ v', r)` and its top square `(p, u, u', q)` are pullbacks and `q` is a split
epimorphism, then the bottom commuting square `(q, v, v', r)` is a pullback. -/
theorem IsBournProtomodular.isPullback_of_top_isSplitEpi [HasPullbacks C]
    (hB : IsBournProtomodular C) {X Y Z X' Y' Z' : C}
    {u : X ⟶ Y} {v : Y ⟶ Z} {p : X ⟶ X'} {q : Y ⟶ Y'} {r : Z ⟶ Z'}
    {u' : X' ⟶ Y'} {v' : Y' ⟶ Z'}
    (h₁ : IsPullback p u u' q) (h₂ : CommSq q v v' r)
    (h₁₂ : IsPullback p (u ≫ v) (u' ≫ v') r) [IsSplitEpi q] :
    IsPullback q v v' r :=
  (hB.isPullback_of_left_isSplitEpi h₁.flip h₂.flip h₁₂.flip).flip

/-- In a regular Bourn-protomodular category, if a horizontally pasted rectangle
`(u ≫ v, p, r, u' ≫ v')` and its left square `(u, p, q, u')` are pullbacks and `q` is a regular
epimorphism, then the right commuting square `(v, q, r, v')` is a pullback. -/
theorem IsBournProtomodular.isPullback_of_left_isRegularEpi [Regular C]
    (hB : IsBournProtomodular C) {X Y Z X' Y' Z' : C}
    {u : X ⟶ Y} {v : Y ⟶ Z} {p : X ⟶ X'} {q : Y ⟶ Y'} {r : Z ⟶ Z'}
    {u' : X' ⟶ Y'} {v' : Y' ⟶ Z'}
    (h₁ : IsPullback u p q u') (h₂ : CommSq v q r v')
    (h₁₂ : IsPullback (u ≫ v) p r (u' ≫ v')) [IsRegularEpi q] :
    IsPullback v q r v' := by
  let P := Limits.pullback v' r
  let p₁ : P ⟶ Y' := pullback.fst v' r
  let p₂ : P ⟶ Z := pullback.snd v' r
  let w : Y ⟶ P := pullback.lift q v h₂.w.symm
  let P' := Limits.pullback p₁ q
  let p₁' : P' ⟶ P := pullback.fst p₁ q
  let p₂' : P' ⟶ Y := pullback.snd p₁ q
  let w' : Limits.pullback q q ⟶ P' :=
    pullback.lift (pullback.snd q q ≫ w) (pullback.fst q q) (by simp [w, p₁, pullback.condition])
  let Δ_q : Y ⟶ Limits.pullback q q := pullback.lift (𝟙 Y) (𝟙 Y) rfl
  let sP : Y ⟶ P' := pullback.lift w (𝟙 Y) (by simp [w, p₁])
  let PQ : PtCat Y := ⟨Limits.pullback q q, pullback.fst q q, Δ_q, pullback.lift_fst _ _ _⟩
  let PP : PtCat Y := ⟨P', p₂', sP, pullback.lift_snd _ _ _⟩
  let w'Pt : PQ ⟶ PP := ⟨w', by simp [PQ, PP, w', p₂'],
    pullback.hom_ext (by simp [PQ, PP, w', Δ_q, sP]) (by simp [PQ, PP, w', Δ_q, sP])⟩
  let e₁ : Limits.pullback p p ≅ Limits.pullback (pullback.fst q q) u :=
    { hom := pullback.lift (pullback.lift (pullback.fst p p ≫ u) (pullback.snd p p ≫ u)
          (by rw [assoc, h₁.w, assoc, h₁.w, pullback.condition_assoc]))
        (pullback.fst p p) (by simp)
      inv := pullback.lift (pullback.snd (pullback.fst q q) u)
        (h₁.lift (pullback.fst (pullback.fst q q) u ≫ pullback.snd q q)
          (pullback.snd (pullback.fst q q) u ≫ p)
          (by rw [assoc, ← pullback.condition, ← assoc, pullback.condition, assoc, h₁.w, assoc]))
        (h₁.lift_snd _ _ _).symm
      hom_inv_id := pullback.hom_ext (by simp) (h₁.hom_ext (by simp) (by simp [pullback.condition]))
      inv_hom_id := pullback.hom_ext
        (pullback.hom_ext (by simp [pullback.condition]) (by simp)) (by simp) }
  have hQ_cond : (pullback.fst p₂' u ≫ p₁' ≫ p₂) ≫ r =
      (pullback.snd p₂' u ≫ p) ≫ (u' ≫ v') := by
    calc
      (pullback.fst p₂' u ≫ p₁' ≫ p₂) ≫ r
        = pullback.fst p₂' u ≫ p₁' ≫ p₁ ≫ v' := by
            simp only [assoc, p₁, p₂, pullback.condition (f := v') (g := r)]
      _ = pullback.fst p₂' u ≫ p₂' ≫ q ≫ v' := by
            simp only [p₁', p₂', pullback.condition_assoc (f := p₁) (g := q)]
      _ = (pullback.snd p₂' u ≫ p) ≫ (u' ≫ v') := by
            rw [← assoc, pullback.condition, assoc, h₁.w_assoc, assoc]
  let x₂ := h₁₂.lift (pullback.fst p₂' u ≫ p₁' ≫ p₂) (pullback.snd p₂' u ≫ p) hQ_cond
  have he₂_cond :
      (pullback.snd p p ≫ u ≫ w) ≫ p₁ = (pullback.fst p p ≫ u) ≫ q := by
    calc
      (pullback.snd p p ≫ u ≫ w) ≫ p₁ = pullback.snd p p ≫ u ≫ q := by simp [w, p₁]
      _ = (pullback.snd p p ≫ p) ≫ u' := by rw [assoc, h₁.w, ← assoc]
      _ = (pullback.fst p p ≫ p) ≫ u' := by rw [pullback.condition (f := p) (g := p)]
      _ = (pullback.fst p p ≫ u) ≫ q := by rw [assoc, ← h₁.w, ← assoc]
  let e₂Hom : Limits.pullback p p ⟶ Limits.pullback p₂' u :=
    pullback.lift
      (pullback.lift (pullback.snd p p ≫ u ≫ w) (pullback.fst p p ≫ u) he₂_cond)
      (pullback.fst p p) (by simp [p₂'])
  let e₂Inv : Limits.pullback p₂' u ⟶ Limits.pullback p p :=
    pullback.lift (pullback.snd p₂' u) x₂ (h₁₂.lift_snd _ _ _).symm
  let e₂ : Limits.pullback p p ≅ Limits.pullback p₂' u :=
    { hom := e₂Hom
      inv := e₂Inv
      hom_inv_id := pullback.hom_ext (by simp [e₂Hom, e₂Inv])
        (h₁₂.hom_ext (by simp [e₂Hom, e₂Inv, x₂, w, p₂, p₁'])
          (by simp [e₂Hom, e₂Inv, x₂, pullback.condition]))
      inv_hom_id := pullback.hom_ext
        (pullback.hom_ext
          (pullback.hom_ext
            (by
              simp only [e₂Inv, e₂Hom, assoc, pullback.lift_fst, pullback.lift_snd_assoc,
                w, p₁, id_comp]
              rw [h₁.w, ← assoc, h₁₂.lift_snd, assoc, ← h₁.w,
                ← assoc (pullback.snd p₂' u), ← pullback.condition (f := p₂') (g := u), assoc]
              dsimp only [p₂', p₁]
              rw [← pullback.condition (f := pullback.fst v' r) (g := q)])
            (by
              simp only [e₂Inv, e₂Hom, assoc, pullback.lift_fst, pullback.lift_snd,
                pullback.lift_snd_assoc, w, id_comp]
              exact h₁₂.lift_fst _ _ hQ_cond))
          (by
            simp only [e₂Inv, e₂Hom, assoc, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc, p₂', id_comp]
            exact (pullback.condition (f := p₂') (g := u)).symm))
        (by simp [e₂Inv, e₂Hom]) }
  let w'Pb : Limits.pullback (pullback.fst q q) u ⟶ Limits.pullback p₂' u :=
    ((PtCat.pullback u).map w'Pt).hom
  have hw'Pb : w'Pb = pullback.lift (pullback.fst (pullback.fst q q) u ≫ w')
      (pullback.snd (pullback.fst q q) u) (by
        dsimp only [w', p₂']; rw [assoc, pullback.lift_snd]; exact pullback.condition) := by
    simp [w'Pb, PQ, PP, w'Pt]
  have hfac : e₁.hom ≫ w'Pb = e₂.hom := by
    rw [hw'Pb]
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · dsimp only [e₁, e₂, e₂Hom, w', p₁']
      simp
    · dsimp only [e₁, e₂, e₂Hom, w', p₂']
      simp
    · dsimp only [e₁, e₂, e₂Hom]
      simp
  have : IsIso ((PtCat.pullback u).map w'Pt).hom := by
    change IsIso w'Pb
    have hcomp : IsIso (e₁.hom ≫ w'Pb) := by rw [hfac]; exact e₂.isIso_hom
    have : IsIso e₁.hom := e₁.isIso_hom
    exact IsIso.of_isIso_comp_left e₁.hom w'Pb
  have : IsIso ((PtCat.pullback u).map w'Pt) := PtCat.isIso_of_isIso_hom _
  have : (PtCat.pullback u).ReflectsIsomorphisms := hB u
  have hw'Pt : IsIso w'Pt := isIso_of_reflects_iso w'Pt (PtCat.pullback u)
  have : IsIso w' := inferInstanceAs (IsIso ((PtCat.forget Y).map w'Pt))
  have hw_pb : IsPullback w' (pullback.snd q q) p₁' w := by
    refine (IsPullback.of_bot ?_ (by simp [w']) (IsPullback.of_hasPullback p₁ q)).flip
    simpa [w', p₂', w, p₁] using (IsPullback.of_hasPullback q q).flip
  have : UniversalEffectiveEpi q :=
    (universalEffectiveEpi_iff_isRegularEpi_of_regular q).mpr inferInstance
  have : UniversalEffectiveEpi p₁' :=
    IsPullback.universalEffectiveEpi_fst (IsPullback.of_hasPullback p₁ q)
  have : IsIso w := MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms C) (Q := MorphismProperty.universalEffectiveEpimorphisms C)
    hw_pb (MorphismProperty.universalEffectiveEpimorphisms.infer_property p₁') inferInstance
  exact (IsPullback.of_iso_pullback ⟨h₂.w.symm⟩ (asIso w) (by simp [w]) (by simp [w])).flip

/-- In a regular Bourn-protomodular category, if a vertically pasted rectangle
`(p, u ≫ v, u' ≫ v', r)` and its top square `(p, u, u', q)` are pullbacks and `q` is a regular
epimorphism, then the bottom commuting square `(q, v, v', r)` is a pullback. -/
theorem IsBournProtomodular.isPullback_of_top_isRegularEpi [Regular C]
    (hB : IsBournProtomodular C) {X Y Z X' Y' Z' : C}
    {u : X ⟶ Y} {v : Y ⟶ Z} {p : X ⟶ X'} {q : Y ⟶ Y'} {r : Z ⟶ Z'}
    {u' : X' ⟶ Y'} {v' : Y' ⟶ Z'}
    (h₁ : IsPullback p u u' q) (h₂ : CommSq q v v' r)
    (h₁₂ : IsPullback p (u ≫ v) (u' ≫ v') r) [IsRegularEpi q] :
    IsPullback q v v' r :=
  (hB.isPullback_of_left_isRegularEpi h₁.flip h₂.flip h₁₂.flip).flip

end ProtomodularPullbackReflection

section PullbackReflectionWitnesses

/-- Positive non-vacuity witness on `GrpCat.{0}`: a non-degenerate diagram of nontrivial
non-abelian groups where every morphism is neither an isomorphism nor trivial, witnessing
`IsPullback.of_left_isRegularEpi`. -/
lemma exists_nontrivial_regular_pullback_reflection :
    ∃ (A B D A' B' D' : GrpCat.{0})
      (_ : Nontrivial A) (_ : Nontrivial B) (_ : Nontrivial D)
      (_ : Nontrivial A') (_ : Nontrivial B') (_ : Nontrivial D')
      (f : A ⟶ B) (g : B ⟶ D) (a : A ⟶ A') (b : B ⟶ B') (c : D ⟶ D')
      (f' : A' ⟶ B') (g' : B' ⟶ D'),
      IsRegularEpi f' ∧ ¬ IsIso f' ∧ ¬ IsIso c ∧
      IsPullback f a b f' ∧ CommSq g b c g' ∧ IsPullback (f ≫ g) a c (f' ≫ g') ∧
      IsPullback g b c g' := by
  let G := Equiv.Perm (Fin 3)
  have hswap : (Equiv.swap (0 : Fin 3) 1 : G) ≠ 1 := by decide
  have hntG : Nontrivial G := ⟨1, Equiv.swap 0 1, hswap.symm⟩
  let A : GrpCat.{0} := GrpCat.of (G × G × G)
  let B : GrpCat.{0} := GrpCat.of (G × G)
  let D : GrpCat.{0} := GrpCat.of G
  let A' : GrpCat.{0} := GrpCat.of (G × (G × G) × G)
  let B' : GrpCat.{0} := GrpCat.of ((G × G) × G)
  let D' : GrpCat.{0} := GrpCat.of (G × G)
  let f : A ⟶ B := GrpCat.ofHom (MonoidHom.snd G (G × G))
  let g : B ⟶ D := GrpCat.ofHom (MonoidHom.fst G G)
  let a : A ⟶ A' := GrpCat.ofHom
    { toFun x := (x.1, ((x.2.1, x.2.2), 1))
      map_one' := rfl
      map_mul' _ _ := rfl }
  let b : B ⟶ B' := GrpCat.ofHom (MonoidHom.inl (G × G) G)
  let c : D ⟶ D' := GrpCat.ofHom (MonoidHom.inl G G)
  let f' : A' ⟶ B' := GrpCat.ofHom (MonoidHom.snd G ((G × G) × G))
  let g' : B' ⟶ D' := GrpCat.ofHom
    { toFun y := (y.1.1, y.2)
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hf' : IsRegularEpi f' :=
    (GrpCat.isRegularEpi_iff_surjective f').mpr fun y ↦ ⟨(1, y), rfl⟩
  have hni_f' : ¬ IsIso f' := fun _ ↦ by
    have hinj : Function.Injective f' := (ConcreteCategory.bijective_of_isIso f').1
    have h : ((Equiv.swap (0 : Fin 3) 1, ((1, 1), 1)) : A') = (1, ((1, 1), 1)) := hinj rfl
    exact hswap (congr_arg _root_.Prod.fst h)
  have hni_c : ¬ IsIso c := fun _ ↦ by
    have hsurj : Function.Surjective c := (ConcreteCategory.bijective_of_isIso c).2
    obtain ⟨x, hx⟩ := hsurj (1, Equiv.swap 0 1)
    exact hswap (congr_arg _root_.Prod.snd hx).symm
  have hw₁ : f ≫ b = a ≫ f' := rfl
  have h₁ : IsPullback f a b f' := by
    refine ⟨⟨hw₁⟩, ⟨PullbackCone.IsLimit.mk hw₁ (fun s ↦ GrpCat.ofHom
      { toFun w := ((s.snd w).1, s.fst w)
        map_one' := _root_.Prod.ext
          (map_one ((MonoidHom.fst G ((G × G) × G)).comp s.snd.hom)) (map_one s.fst.hom)
        map_mul' w₁ w₂ := _root_.Prod.ext
          (map_mul ((MonoidHom.fst G ((G × G) × G)).comp s.snd.hom) w₁ w₂)
          (map_mul s.fst.hom w₁ w₂) })
      (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
      (fun s ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        have hw : (s.fst w, (1 : G)) = (s.snd w).2 := ConcreteCategory.congr_hom s.condition w
        exact _root_.Prod.ext rfl hw)
      (fun s m hm₁ hm₂ ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        have h1 : (m w).2 = s.fst w := ConcreteCategory.congr_hom hm₁ w
        have h2 : (m w).1 = (s.snd w).1 :=
          congr_arg _root_.Prod.fst (ConcreteCategory.congr_hom hm₂ w)
        exact _root_.Prod.ext h2 h1)⟩⟩
  have h₂ : CommSq g b c g' := ⟨rfl⟩
  have hw₁₂ : (f ≫ g) ≫ c = a ≫ (f' ≫ g') := rfl
  have h₁₂ : IsPullback (f ≫ g) a c (f' ≫ g') := by
    refine ⟨⟨hw₁₂⟩, ⟨PullbackCone.IsLimit.mk hw₁₂ (fun s ↦ GrpCat.ofHom
      { toFun w := ((s.snd w).1, (s.fst w, (s.snd w).2.1.2))
        map_one' := _root_.Prod.ext
          (map_one ((MonoidHom.fst G ((G × G) × G)).comp s.snd.hom))
          (_root_.Prod.ext (map_one s.fst.hom) (map_one
            ((MonoidHom.snd G G).comp ((MonoidHom.fst (G × G) G).comp
              ((MonoidHom.snd G ((G × G) × G)).comp s.snd.hom)))))
        map_mul' w₁ w₂ := _root_.Prod.ext
          (map_mul ((MonoidHom.fst G ((G × G) × G)).comp s.snd.hom) w₁ w₂)
          (_root_.Prod.ext (map_mul s.fst.hom w₁ w₂) (map_mul
            ((MonoidHom.snd G G).comp ((MonoidHom.fst (G × G) G).comp
              ((MonoidHom.snd G ((G × G) × G)).comp s.snd.hom))) w₁ w₂)) })
      (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
      (fun s ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        have hw := ConcreteCategory.congr_hom s.condition w
        have hfst : s.fst w = (s.snd w).2.1.1 := congr_arg _root_.Prod.fst hw
        have hsnd : (1 : G) = (s.snd w).2.2 := congr_arg _root_.Prod.snd hw
        exact _root_.Prod.ext rfl (_root_.Prod.ext (_root_.Prod.ext hfst rfl) hsnd))
      (fun s m hm₁ hm₂ ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        have h1 : (m w).2.1 = s.fst w := ConcreteCategory.congr_hom hm₁ w
        have h21 : (m w).1 = (s.snd w).1 :=
          congr_arg _root_.Prod.fst (ConcreteCategory.congr_hom hm₂ w)
        have h22 : (m w).2.2 = (s.snd w).2.1.2 :=
          congr_arg (fun z ↦ z.2.1.2) (ConcreteCategory.congr_hom hm₂ w)
        exact _root_.Prod.ext h21 (_root_.Prod.ext h1 h22))⟩⟩
  have hpb_right : IsPullback g b c g' := IsPullback.of_left_isRegularEpi h₁ h₂ h₁₂
  exact ⟨A, B, D, A', B', D', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, f, g, a, b, c, f', g', hf', hni_f', hni_c, h₁, h₂, h₁₂,
    hpb_right⟩

/-- Positive non-vacuity witness on `GrpCat.{0}`: nontrivial protomodular regular pullback
reflection of monomorphisms. -/
lemma exists_nontrivial_protomodular_pullback_reflection :
    ∃ (P X Y Z : GrpCat.{0})
      (_ : Nontrivial P) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : Nontrivial Z)
      (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z),
      IsBournProtomodular GrpCat.{0} ∧ IsPullback p₁ p₂ f g ∧ Mono p₂ ∧ ¬ IsIso f ∧
      Mono f := by
  let G := Equiv.Perm (Fin 3)
  have hswap : (Equiv.swap (0 : Fin 3) 1 : G) ≠ 1 := by decide
  have hntG : Nontrivial G := ⟨1, Equiv.swap 0 1, hswap.symm⟩
  let P : GrpCat.{0} := GrpCat.of G
  let X : GrpCat.{0} := GrpCat.of (G × G)
  let Y : GrpCat.{0} := GrpCat.of (G × G)
  let Z : GrpCat.{0} := GrpCat.of (G × G × G)
  let p₁ : P ⟶ X := GrpCat.ofHom (MonoidHom.inl G G)
  let p₂ : P ⟶ Y := GrpCat.ofHom (MonoidHom.inl G G)
  let f : X ⟶ Z := GrpCat.ofHom
    { toFun x := (x.1, x.2, 1)
      map_one' := rfl
      map_mul' _ _ := rfl }
  let g : Y ⟶ Z := GrpCat.ofHom
    { toFun y := (y.1, 1, y.2)
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hp₂ : Mono p₂ :=
    (GrpCat.mono_iff_injective p₂).mpr fun _ _ hx ↦ congr_arg _root_.Prod.fst hx
  have hni_f : ¬ IsIso f := fun _ ↦ by
    have hsurj : Function.Surjective f := (ConcreteCategory.bijective_of_isIso f).2
    obtain ⟨x, hx⟩ := hsurj (1, 1, Equiv.swap 0 1)
    exact hswap (congr_arg (fun z ↦ z.2.2) hx).symm
  have hw : p₁ ≫ f = p₂ ≫ g := rfl
  have hpb : IsPullback p₁ p₂ f g := by
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw (fun s ↦ GrpCat.ofHom
      { toFun w := (MonoidHom.fst G G) (s.fst w)
        map_one' := map_one ((MonoidHom.fst G G).comp s.fst.hom)
        map_mul' w₁ w₂ := map_mul ((MonoidHom.fst G G).comp s.fst.hom) w₁ w₂ })
      (fun s ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        have hw2 : (s.fst w).2 = (1 : G) :=
          congr_arg (fun z ↦ z.2.1) (ConcreteCategory.congr_hom s.condition w)
        exact _root_.Prod.ext rfl hw2.symm)
      (fun s ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        have hcond := ConcreteCategory.congr_hom s.condition w
        have hw1 : (s.fst w).1 = (s.snd w).1 :=
          congr_arg (fun z : G × G × G ↦ z.1) hcond
        have hw2 : (1 : G) = (s.snd w).2 :=
          congr_arg (fun z : G × G × G ↦ z.2.2) hcond
        exact _root_.Prod.ext hw1 hw2)
      (fun _ m hm₁ _ ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        congr_arg _root_.Prod.fst (ConcreteCategory.congr_hom hm₁ w))⟩⟩
  have hf_mono : Mono f := GrpCat.isBournProtomodular.mono_of_isPullback hpb
  exact ⟨P, X, Y, Z, inferInstance, inferInstance, inferInstance, inferInstance,
    p₁, p₂, f, g, GrpCat.isBournProtomodular, hpb, hp₂, hni_f, hf_mono⟩

/-- Sharpness witness: in the regular category `Type 0`, `IsPullback.of_left_isRegularEpi` fails
if the hypothesis `IsRegularEpi f'` is omitted. -/
lemma exists_not_isPullback_of_left_without_isRegularEpi :
    ∃ (_ : Regular (Type 0)) (A B D A' B' D' : Type 0)
      (f : A ⟶ B) (g : B ⟶ D) (a : A ⟶ A') (b : B ⟶ B') (c : D ⟶ D')
      (f' : A' ⟶ B') (g' : B' ⟶ D'),
      IsPullback f a b f' ∧ CommSq g b c g' ∧ IsPullback (f ≫ g) a c (f' ≫ g') ∧
      ¬ IsRegularEpi f' ∧ ¬ IsPullback g b c g' := by
  have regType : Regular (Type 0) :=
    { hasCoequalizer_of_isKernelPair := fun _ ↦ inferInstance
      regularEpiIsStableUnderBaseChange :=
        { of_isPullback := fun {_ _ _ _ _ g _ g'} sq hg ↦ by
            simp only [MorphismProperty.regularEpi_iff] at hg ⊢
            have : Epi g := hg.regularEpi.some.epi
            have : UniversalEffectiveEpi g :=
              (Types.universalEffectiveEpi_iff_surjective g).mpr ((epi_iff_surjective g).mp this)
            have : EffectiveEpi g' := IsPullback.effectiveEpi_snd sq
            have : IsSplitEpi g' := isSplitEpi_of_epi g'
            infer_instance } }
  let f : PEmpty ⟶ Bool := TypeCat.ofHom PEmpty.elim
  let g : Bool ⟶ PUnit := TypeCat.ofHom fun _ ↦ PUnit.unit
  let a : PEmpty ⟶ PEmpty := 𝟙 PEmpty
  let b : Bool ⟶ PUnit := TypeCat.ofHom fun _ ↦ PUnit.unit
  let c : PUnit ⟶ PUnit := 𝟙 PUnit
  let f' : PEmpty ⟶ PUnit := TypeCat.ofHom PEmpty.elim
  let g' : PUnit ⟶ PUnit := 𝟙 PUnit
  have h₁ : IsPullback f a b f' := by
    refine ⟨⟨rfl⟩, ⟨((PullbackCone.mk f a rfl).isLimitEquivBijective).symm
      ⟨fun x ↦ x.elim, fun ⟨⟨_, y⟩, _⟩ ↦ y.elim⟩⟩⟩
  have h₂ : CommSq g b c g' := ⟨rfl⟩
  have h₁₂ : IsPullback (f ≫ g) a c (f' ≫ g') := by
    refine ⟨⟨rfl⟩, ⟨((PullbackCone.mk (f ≫ g) a rfl).isLimitEquivBijective).symm
      ⟨fun x ↦ x.elim, fun ⟨⟨_, y⟩, _⟩ ↦ y.elim⟩⟩⟩
  have hnf' : ¬ IsRegularEpi f' := fun h ↦ by
    have : Epi f' := h.regularEpi.some.epi
    have hsurj : Function.Surjective f' := (epi_iff_surjective f').mp this
    obtain ⟨x, _⟩ := hsurj PUnit.unit
    exact x.elim
  have hnpb : ¬ IsPullback g b c g' := fun h ↦ by
    have heq : (TypeCat.ofHom fun _ : PUnit ↦ true) =
        (TypeCat.ofHom fun _ : PUnit ↦ false) := h.hom_ext rfl rfl
    exact Bool.false_ne_true (ConcreteCategory.congr_hom heq PUnit.unit).symm
  exact ⟨regType, PEmpty, Bool, PUnit, PEmpty, PUnit, PUnit,
    f, g, a, b, c, f', g', h₁, h₂, h₁₂, hnf', hnpb⟩

/-- Sharpness witness: `IsBournProtomodular.mono_of_isPullback` fails in the non-protomodular
category `Type 0` (even when all four objects are nontrivial). -/
lemma exists_not_mono_of_isPullback_type :
    ∃ (P X Y Z : Type 0)
      (_ : Nontrivial P) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : Nontrivial Z)
      (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z),
      IsPullback p₁ p₂ f g ∧ Mono p₂ ∧ ¬ Mono f := by
  let P : Type 0 := Bool
  let X : Type 0 := Bool ⊕ Bool
  let Y : Type 0 := Bool
  let Z : Type 0 := Option Bool
  let p₁ : P ⟶ X := TypeCat.ofHom Sum.inl
  let p₂ : P ⟶ Y := 𝟙 Bool
  let f : X ⟶ Z := TypeCat.ofHom fun x ↦ match x with
    | .inl b => some b
    | .inr _ => none
  let g : Y ⟶ Z := TypeCat.ofHom some
  have hw : p₁ ≫ f = p₂ ≫ g := rfl
  have hpb : IsPullback p₁ p₂ f g := by
    refine ⟨⟨hw⟩, ⟨((PullbackCone.mk p₁ p₂ hw).isLimitEquivBijective).symm ⟨?_, ?_⟩⟩⟩
    · intro b₁ b₂ heq
      exact congr_arg (fun z ↦ z.val.2) heq
    · rintro ⟨⟨x, y⟩, hxy⟩
      rcases x with b | _
      · have hby : b = y := Option.some.inj hxy
        subst hby
        exact ⟨b, rfl⟩
      · cases hxy
  have hnm : ¬ Mono f := fun _ ↦ by
    have heq : (TypeCat.ofHom fun _ : PUnit ↦ Sum.inr true : PUnit ⟶ X) =
        (TypeCat.ofHom fun _ : PUnit ↦ Sum.inr false) :=
      (cancel_mono f).mp rfl
    exact Bool.false_ne_true (Sum.inr.inj (ConcreteCategory.congr_hom heq PUnit.unit)).symm
  exact ⟨P, X, Y, Z, inferInstance, inferInstance, inferInstance, inferInstance,
    p₁, p₂, f, g, hpb, inferInstance, hnm⟩

/-- Sharpness witness: `IsBournProtomodular.isPullback_of_left_isSplitEpi` and
`IsBournProtomodular.isPullback_of_left_isRegularEpi` fail in the non-protomodular category
`Type 0`. -/
lemma exists_not_isPullback_of_left_isSplitEpi_type :
    ∃ (X Y Z X' Y' Z' : Type 0)
      (u : X ⟶ Y) (v : Y ⟶ Z) (p : X ⟶ X') (q : Y ⟶ Y') (r : Z ⟶ Z')
      (u' : X' ⟶ Y') (v' : Y' ⟶ Z'),
      IsPullback u p q u' ∧ CommSq v q r v' ∧ IsPullback (u ≫ v) p r (u' ≫ v') ∧
      IsSplitEpi q ∧ IsRegularEpi q ∧ ¬ IsPullback v q r v' := by
  let X : Type 0 := Bool
  let Y : Type 0 := Option Bool
  let Z : Type 0 := Bool
  let X' : Type 0 := PUnit
  let Y' : Type 0 := Bool
  let Z' : Type 0 := PUnit
  let u : X ⟶ Y := TypeCat.ofHom fun b ↦ if b then none else some true
  let v : Y ⟶ Z := TypeCat.ofHom fun y ↦ match y with
    | none => true
    | some true => false
    | some false => true
  let p : X ⟶ X' := TypeCat.ofHom fun _ ↦ PUnit.unit
  let q : Y ⟶ Y' := TypeCat.ofHom fun y ↦ match y with
    | none => true
    | some b => b
  let r : Z ⟶ Z' := TypeCat.ofHom fun _ ↦ PUnit.unit
  let u' : X' ⟶ Y' := TypeCat.ofHom fun _ ↦ true
  let v' : Y' ⟶ Z' := TypeCat.ofHom fun _ ↦ PUnit.unit
  have hw₁ : u ≫ q = p ≫ u' := ConcreteCategory.hom_ext _ _ fun b ↦ by cases b <;> rfl
  have h₁ : IsPullback u p q u' := by
    refine ⟨⟨hw₁⟩, ⟨((PullbackCone.mk u p hw₁).isLimitEquivBijective).symm ⟨?_, ?_⟩⟩⟩
    · intro b₁ b₂ heq
      have hf := congr_arg (fun z ↦ z.val.1) heq
      cases b₁ <;> cases b₂ <;> simp only [PullbackCone.toPullbackObj, PullbackCone.mk_fst,
        u] at hf <;> first | rfl | cases hf
    · rintro ⟨⟨y, _⟩, hy⟩
      rcases y with _ | b
      · exact ⟨true, rfl⟩
      · cases b
        · cases hy
        · exact ⟨false, rfl⟩
  have h₂ : CommSq v q r v' := ⟨rfl⟩
  have h₁₂ : IsPullback (u ≫ v) p r (u' ≫ v') := by
    refine ⟨⟨rfl⟩, ⟨((PullbackCone.mk (u ≫ v) p rfl).isLimitEquivBijective).symm ⟨?_, ?_⟩⟩⟩
    · intro b₁ b₂ heq
      have hf := congr_arg (fun z ↦ z.val.1) heq
      cases b₁ <;> cases b₂ <;> simp only [PullbackCone.toPullbackObj, PullbackCone.mk_fst,
        ConcreteCategory.comp_apply, u, v] at hf <;> first | rfl | cases hf
    · rintro ⟨⟨b, _⟩, _⟩
      cases b
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  have hsplit : IsSplitEpi q :=
    ⟨⟨{ section_ := TypeCat.ofHom some, id := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }⟩⟩
  have hreg : IsRegularEpi q := inferInstance
  have hnpb : ¬ IsPullback v q r v' := fun h ↦ by
    let k := h.lift (TypeCat.ofHom fun _ : PUnit ↦ false)
      (TypeCat.ofHom fun _ : PUnit ↦ false) rfl
    have hkv : v (k PUnit.unit) = false :=
      ConcreteCategory.congr_hom (h.lift_fst (TypeCat.ofHom fun _ : PUnit ↦ false)
        (TypeCat.ofHom fun _ : PUnit ↦ false) rfl) PUnit.unit
    have hkq : q (k PUnit.unit) = false :=
      ConcreteCategory.congr_hom (h.lift_snd (TypeCat.ofHom fun _ : PUnit ↦ false)
        (TypeCat.ofHom fun _ : PUnit ↦ false) rfl) PUnit.unit
    rcases hk : k PUnit.unit with _ | b
    · simp [hk, v] at hkv
    · cases b
      · simp [hk, v] at hkv
      · simp [hk, q] at hkq
  exact ⟨X, Y, Z, X', Y', Z', u, v, p, q, r, u', v', h₁, h₂, h₁₂, hsplit, hreg, hnpb⟩

end PullbackReflectionWitnesses

end CategoryTheory
