module

public import PaperLib.CategoryTheory.RegularCategory.Homological

import PaperLib.CategoryTheory.RegularCategory.Coslice

/-!
# Effective Descent Morphisms, Barr-Exact Descent, and Subcategory Descent

This module develops Janelidze--Tholen effective descent morphisms — morphisms `p : E ⟶ B` whose
slice pullback change-of-base functor `Over.pullback p : Over B ⥤ Over E` is monadic — across
general, regular, Barr-exact, coslice, and full-subcategory settings:

1. Definition of `CategoryTheory.IsEffectiveDescent` and monadic descent for isomorphisms
   (`CategoryTheory.IsEffectiveDescent.of_isIso`).
2. Equivalence between conservativity of `Over.pullback p` and regular epimorphy of `p` in any
   regular category (`CategoryTheory.over_pullback_reflectsIsomorphisms_iff_isRegularEpi`),
   implying that every effective descent morphism in a regular category is a regular epimorphism
   (`CategoryTheory.IsEffectiveDescent.isRegularEpi`).
3. Internal equivalence relation structure on the canonical Eilenberg--Moore resolution pair in
   `Over B` (`CategoryTheory.over_algebra_main_pair_isInternalEqRel`), the general regular-category
   effective descent criterion via effectiveness of algebra pairs
   (`CategoryTheory.isEffectiveDescent_of_isRegularEpi_of_forall_algebra_isKernelPair`), and the
   Barr-Exact Descent Theorem (`CategoryTheory.IsBarrExact.isEffectiveDescent_iff_isRegularEpi`),
   together with `[Nontrivial]` positive and negative witnesses.
4. Effective descent of the canonical initial-to-terminal morphism `terminal.from (⊥_ Under X₀)` in
   coslice categories `Under X₀` over pointed finitely complete Bourn-protomodular categories and
   homological categories with binary coproducts
   (`CategoryTheory.Under.isEffectiveDescent_terminal_from_initial`,
   `CategoryTheory.IsHomological.isEffectiveDescent_under_terminal_from_initial`).
5. The Janelidze--Tholen Subcategory Descent Criterion characterizing effective descent along a
   fully faithful pullback-preserving functor between categories with pullbacks via essential-image
   descent along pullbacks (`CategoryTheory.isEffectiveDescent_iff_essImage_of_fullyFaithful`).

## Main declarations
- `CategoryTheory.IsEffectiveDescent`, `CategoryTheory.isEffectiveDescent_iff`: Janelidze--Tholen
  effective descent morphisms via monadicity of `Over.pullback p`.
- `CategoryTheory.over_pullback_reflectsIsomorphisms_iff_isRegularEpi`,
  `CategoryTheory.IsEffectiveDescent.isRegularEpi`: conservativity of slice pullback and regular
  epimorphy of effective descent morphisms in regular categories.
- `CategoryTheory.over_algebra_main_pair_isInternalEqRel`,
  `CategoryTheory.isEffectiveDescent_of_isRegularEpi_of_forall_algebra_isKernelPair`,
  `CategoryTheory.IsBarrExact.isEffectiveDescent_of_isRegularEpi`,
  `CategoryTheory.IsBarrExact.isEffectiveDescent_iff_isRegularEpi`: canonical algebra equivalence
  relations and the Barr-Exact Descent Theorem.
- `CategoryTheory.Under.isEffectiveDescent_terminal_from_initial`,
  `CategoryTheory.IsHomological.isEffectiveDescent_under_terminal_from_initial`: effective descent
  of `terminal.from (⊥_ Under X₀)` in coslice categories.
- `CategoryTheory.IsEffectiveDescent.essImage_of_pullback_mem_essImage`,
  `CategoryTheory.isEffectiveDescent_of_essImage_of_fullyFaithful`,
  `CategoryTheory.isEffectiveDescent_iff_essImage_of_fullyFaithful`: the Janelidze--Tholen
  Subcategory Descent Criterion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor

namespace CategoryTheory

section EffectiveDescentBasic
universe v u
variable {C : Type u} [Category.{v} C]

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

/-- A morphism `p : E ⟶ B` with pullbacks along `p` is an effective descent morphism in `C` if the
pullback change-of-base functor `Over.pullback p : Over B ⥤ Over E` is monadic. -/
def IsEffectiveDescent {E B : C} (p : E ⟶ B) [HasPullbacksAlong p] : Prop :=
  Nonempty (MonadicRightAdjoint (Over.pullback p))

/-- Definitional characterization of `CategoryTheory.IsEffectiveDescent` as monadicity of
`Over.pullback p`. -/
@[simp, grind =]
lemma isEffectiveDescent_iff {E B : C} (p : E ⟶ B) [HasPullbacksAlong p] :
    IsEffectiveDescent p ↔ Nonempty (MonadicRightAdjoint (Over.pullback p)) :=
  Iff.rfl

/-- Every isomorphism `p : E ⟶ B` with pullbacks along `p` is an effective descent morphism. -/
lemma IsEffectiveDescent.of_isIso {E B : C} (p : E ⟶ B) [HasPullbacksAlong p] [IsIso p] :
    IsEffectiveDescent p := by
  have : (Over.map p).IsEquivalence := inferInstance
  have : (Over.pullback p).IsEquivalence :=
    (Over.mapPullbackAdj p).isEquivalence_right_of_isEquivalence_left
  have : Reflective (Over.pullback p) := { L := Over.map p, adj := Over.mapPullbackAdj p }
  exact ⟨inferInstance⟩

private lemma isIso_pullback_snd_of_mono_of_fac [HasPullbacks C] {E I B : C} (p : E ⟶ B)
    (e : E ⟶ I) (m : I ⟶ B) [Mono m] (hfac : e ≫ m = p) :
    IsIso (Limits.pullback.snd m p) := by
  let sq : IsPullback (Limits.pullback.fst m p) (Limits.pullback.snd m p) m p :=
    IsPullback.of_hasPullback m p
  have hp_eq : e ≫ m = 𝟙 E ≫ p := hfac.trans (id_comp p).symm
  have : IsSplitEpi (Limits.pullback.snd m p) :=
    ⟨⟨{ section_ := sq.lift e (𝟙 E) hp_eq, id := sq.lift_snd e (𝟙 E) hp_eq }⟩⟩
  have : Mono (Limits.pullback.snd m p) := pullback.snd_of_mono
  exact isIso_of_mono_of_isSplitEpi _

/-- In a regular category `C`, `Over.pullback p` reflects isomorphisms if and only if `p` is a
regular epimorphism. -/
theorem over_pullback_reflectsIsomorphisms_iff_isRegularEpi [Regular C] {E B : C} (p : E ⟶ B) :
    (Over.pullback p).ReflectsIsomorphisms ↔ IsRegularEpi p := by
  refine ⟨fun hR ↦ ?_, fun hp ↦ ⟨fun {X Y} u hu ↦ ?_⟩⟩
  · let fac := Regular.strongEpiMonoFactorisation p
    let v : Over.mk fac.m ⟶ Over.mk (𝟙 B) := Over.homMk fac.m (comp_id _)
    have : IsIso (Limits.pullback.snd fac.m p) :=
      isIso_pullback_snd_of_mono_of_fac p fac.e fac.m fac.fac
    have : IsIso (Limits.pullback.snd (𝟙 B) p) :=
      isIso_pullback_snd_of_mono_of_fac p p (𝟙 B) (comp_id p)
    have hv_left : ((Over.pullback p).map v).left ≫ Limits.pullback.snd (𝟙 B) p =
        Limits.pullback.snd fac.m p := Over.w ((Over.pullback p).map v)
    have : IsIso (((Over.pullback p).map v).left) := by
      have : IsIso (((Over.pullback p).map v).left ≫ Limits.pullback.snd (𝟙 B) p) := by
        rw [hv_left]; infer_instance
      exact IsIso.of_isIso_comp_right (((Over.pullback p).map v).left) (Limits.pullback.snd (𝟙 B) p)
    have : IsIso ((Over.pullback p).map v) :=
      (Over.isoMk (asIso (((Over.pullback p).map v).left)) (Over.w _)).isIso_hom
    have hv : IsIso v := isIso_of_reflects_iso v (Over.pullback p)
    have hfacm_iso : IsIso fac.m := inferInstanceAs (IsIso ((Over.forget B).map v))
    exact ⟨⟨RegularEpi.ofArrowIso
      (Arrow.isoMk (Iso.refl E) (@asIso _ _ _ _ fac.m hfacm_iso)
        (by
          change 𝟙 E ≫ p = fac.e ≫ (@asIso _ _ _ _ fac.m hfacm_iso).hom
          rw [id_comp, asIso_hom, fac.fac]))
      (IsRegularEpi.getStruct fac.e)⟩⟩
  · have hleft : IsPullback (Limits.pullback.fst X.hom p) (((Over.pullback p).map u).left)
        u.left (Limits.pullback.fst Y.hom p) := by
      refine IsPullback.of_bot ?_ (by simp [Over.pullback_map_left])
        (IsPullback.of_hasPullback Y.hom p)
      simpa [Over.pullback_map_left, Over.w u] using IsPullback.of_hasPullback X.hom p
    have hu_left : IsIso (((Over.pullback p).map u).left) :=
      inferInstanceAs (IsIso ((Over.forget E).map ((Over.pullback p).map u)))
    have hpY : IsRegularEpi (Limits.pullback.fst Y.hom p) :=
      Regular.regularEpiIsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback Y.hom p).flip hp
    have hu_reg : IsRegularEpi u.left := by
      have hcomp_reg : IsRegularEpi (Limits.pullback.fst X.hom p ≫ u.left) := by
        rw [hleft.w]
        exact ⟨⟨RegularEpi.ofArrowIso
          (Arrow.isoMk (asIso (((Over.pullback p).map u).left)).symm (Iso.refl Y.left) (by simp))
          hpY.regularEpi.some⟩⟩
      have : StrongEpi (Limits.pullback.fst X.hom p ≫ u.left) := inferInstance
      have : StrongEpi u.left := strongEpi_of_strongEpi (Limits.pullback.fst X.hom p) u.left
      exact isRegularEpi_of_strongEpi u.left
    have hu_mono : Mono u.left := ⟨fun {W} g₁ g₂ hg ↦ by
      let hW : W ⟶ B := g₁ ≫ X.hom
      let sqW := IsPullback.of_hasPullback hW p
      have hfstW_reg : IsRegularEpi (Limits.pullback.fst hW p) :=
        Regular.regularEpiIsStableUnderBaseChange.of_isPullback sqW.flip hp
      have : Epi (Limits.pullback.fst hW p) := hfstW_reg.regularEpi.some.epi
      refine (cancel_epi (Limits.pullback.fst hW p)).mp ?_
      have hgX : g₂ ≫ X.hom = hW := by dsimp only [hW]; rw [← Over.w u, ← assoc, ← hg, assoc]
      let l₁ : Limits.pullback hW p ⟶ Limits.pullback X.hom p :=
        Limits.pullback.lift (Limits.pullback.fst hW p ≫ g₁) (Limits.pullback.snd hW p)
          (by rw [assoc]; exact sqW.w)
      let l₂ : Limits.pullback hW p ⟶ Limits.pullback X.hom p :=
        Limits.pullback.lift (Limits.pullback.fst hW p ≫ g₂) (Limits.pullback.snd hW p)
          (by rw [assoc, hgX]; exact sqW.w)
      have hl : l₁ ≫ ((Over.pullback p).map u).left = l₂ ≫ ((Over.pullback p).map u).left := by
        refine (IsPullback.of_hasPullback Y.hom p).hom_ext ?_ ?_
        · rw [assoc, ← hleft.w, assoc, ← hleft.w]
          simp [l₁, l₂, hg]
        · have hu_snd : ((Over.pullback p).map u).left ≫ Limits.pullback.snd Y.hom p =
              Limits.pullback.snd X.hom p := Over.w ((Over.pullback p).map u)
          rw [assoc, hu_snd, assoc, hu_snd]
          simp [l₁, l₂]
      simpa only [l₁, l₂, pullback.lift_fst] using
        ((cancel_mono (((Over.pullback p).map u).left)).mp hl) =≫ Limits.pullback.fst X.hom p⟩
    have : StrongEpi u.left := inferInstance
    have : IsIso u.left := isIso_of_mono_of_strongEpi u.left
    exact (Over.isoMk (asIso u.left) (Over.w u)).isIso_hom

/-- In a regular category `C`, every effective descent morphism is a regular epimorphism. -/
theorem IsEffectiveDescent.isRegularEpi [Regular C] {E B : C} {p : E ⟶ B}
    (hp : IsEffectiveDescent p) : IsRegularEpi p := by
  obtain ⟨_⟩ := hp
  have : (Over.pullback p).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso (Monad.comparisonForget (monadicAdjunction (Over.pullback p)))
  exact (over_pullback_reflectsIsomorphisms_iff_isRegularEpi p).mp this

end EffectiveDescentBasic

section BarrExactEffectiveDescent
universe v u
variable {C : Type u} [Category.{v} C]

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

/-- For any algebra `A` over the monad on `Over E` induced by `Over.mapPullbackAdj p`, the
pushed-forward canonical pair `(Over.map p).map A.a` and
`(Over.mapPullbackAdj p).counit.app ((Over.map p).obj A.A)` is an internal equivalence relation in
`Over B`. -/
lemma over_algebra_main_pair_isInternalEqRel [HasPullbacks C] {E B : C} (p : E ⟶ B)
    (A : (Over.mapPullbackAdj p).toMonad.Algebra) :
    IsInternalEqRel ((Over.map p).map A.a)
      ((Over.mapPullbackAdj p).counit.app ((Over.map p).obj A.A)) := by
  let T := (Over.mapPullbackAdj p).toMonad
  let f : (Over.map p).obj (T.obj A.A) ⟶ (Over.map p).obj A.A := (Over.map p).map A.a
  let g : (Over.map p).obj (T.obj A.A) ⟶ (Over.map p).obj A.A :=
    (Over.mapPullbackAdj p).counit.app ((Over.map p).obj A.A)
  let X₀ : C := A.A.left
  let X₁ : C := (T.obj A.A).left
  let X₂ : C := (T.obj (T.obj A.A)).left
  let h₁ : X₀ ⟶ B := ((Over.map p).obj A.A).hom
  let h₂ : X₁ ⟶ B := ((Over.map p).obj (T.obj A.A)).hom
  let fst₁ : X₁ ⟶ X₀ := g.left
  let snd₁ : X₁ ⟶ E := (T.obj A.A).hom
  let fst₂ : X₂ ⟶ X₁ := ((Over.mapPullbackAdj p).counit.app ((Over.map p).obj (T.obj A.A))).left
  let snd₂ : X₂ ⟶ E := (T.obj (T.obj A.A)).hom
  have hfst₁ : fst₁ = Limits.pullback.fst h₁ p :=
    congrArg Over.Hom.left (Over.mapPullbackAdj_counit_app p ((Over.map p).obj A.A))
  have hfst₂ : fst₂ = Limits.pullback.fst h₂ p :=
    congrArg Over.Hom.left (Over.mapPullbackAdj_counit_app p ((Over.map p).obj (T.obj A.A)))
  let sq₁ : IsPullback fst₁ snd₁ h₁ p := by rw [hfst₁]; exact IsPullback.of_hasPullback h₁ p
  let sq₂ : IsPullback fst₂ snd₂ h₂ p := by rw [hfst₂]; exact IsPullback.of_hasPullback h₂ p
  have hh₁ : h₁ = A.A.hom ≫ p := rfl
  have hh₂ : h₂ = snd₁ ≫ p := rfl
  have ha_snd : (A.a.left : X₁ ⟶ X₀) ≫ A.A.hom = snd₁ := Over.w A.a
  have hunit_left : ((T.η.app A.A).left : X₀ ⟶ X₁) ≫ A.a.left = 𝟙 X₀ :=
    congr_arg Over.Hom.left A.unit
  have hη_fst : ((T.η.app A.A).left : X₀ ⟶ X₁) ≫ fst₁ = 𝟙 X₀ :=
    congr_arg Over.Hom.left ((Over.mapPullbackAdj p).left_triangle_components A.A)
  have hη_snd : ((T.η.app A.A).left : X₀ ⟶ X₁) ≫ snd₁ = A.A.hom := Over.w (T.η.app A.A)
  have hassoc_left : ((T.μ.app A.A).left : X₂ ⟶ X₁) ≫ A.a.left =
      ((T.map A.a).left : X₂ ⟶ X₁) ≫ A.a.left := congr_arg Over.Hom.left A.assoc
  have hμ_fst : ((T.μ.app A.A).left : X₂ ⟶ X₁) ≫ fst₁ = fst₂ ≫ fst₁ :=
    congr_arg Over.Hom.left ((Over.mapPullbackAdj p).counit.naturality g)
  have hμ_snd : ((T.μ.app A.A).left : X₂ ⟶ X₁) ≫ snd₁ = snd₂ := Over.w (T.μ.app A.A)
  have hmap_fst : ((T.map A.a).left : X₂ ⟶ X₁) ≫ fst₁ = fst₂ ≫ A.a.left :=
    congr_arg Over.Hom.left ((Over.mapPullbackAdj p).counit.naturality f)
  have hmap_snd : ((T.map A.a).left : X₂ ⟶ X₁) ≫ snd₁ = snd₂ := Over.w (T.map A.a)
  have hσ_cond : (𝟙 X₁ : X₁ ⟶ X₁) ≫ h₂ = (fst₁ ≫ A.A.hom) ≫ p := by
    rw [id_comp, hh₂, assoc, ← hh₁, ← sq₁.w]
  let tσ : X₁ ⟶ X₂ := sq₂.lift (𝟙 X₁) (fst₁ ≫ A.A.hom) hσ_cond
  let σ_left : X₁ ⟶ X₁ := tσ ≫ (T.map A.a).left
  have htμ : tσ ≫ (T.μ.app A.A).left = fst₁ ≫ (T.η.app A.A).left :=
    sq₁.hom_ext
      (by rw [assoc, hμ_fst, ← assoc, sq₂.lift_fst, id_comp, assoc, hη_fst, comp_id])
      (by rw [assoc, hμ_snd, sq₂.lift_snd, assoc, hη_snd])
  have hσ_f : σ_left ≫ A.a.left = fst₁ := by
    rw [assoc, ← hassoc_left, ← assoc, htμ, assoc, hunit_left, comp_id]
  have hσ_g : σ_left ≫ fst₁ = A.a.left := by
    rw [assoc, hmap_fst, ← assoc, sq₂.lift_fst, id_comp]
  have hσ_hom : σ_left ≫ h₂ = h₂ := by
    rw [hh₂, ← assoc, assoc tσ, hmap_snd, sq₂.lift_snd, assoc, ← hh₁, sq₁.w]
  refine (isInternalEqRel_iff f g).mpr ⟨?_,
    ⟨(Over.map p).map (T.η.app A.A),
      Over.OverMorphism.ext hunit_left, Over.OverMorphism.ext hη_fst⟩,
    ⟨Over.homMk σ_left hσ_hom, Over.OverMorphism.ext hσ_f, Over.OverMorphism.ext hσ_g⟩, ?_⟩
  · intro W u v hu₁ hu₂
    have hu_f : u.left ≫ A.a.left = v.left ≫ A.a.left := congr_arg Over.Hom.left hu₁
    refine Over.OverMorphism.ext (sq₁.hom_ext (congr_arg Over.Hom.left hu₂) ?_)
    rw [← ha_snd, ← assoc, ← assoc, hu_f]
  · intro W a b hab
    have hab_left : (a.left : W.left ⟶ X₁) ≫ fst₁ = (b.left : W.left ⟶ X₁) ≫ A.a.left :=
      congr_arg Over.Hom.left hab
    have ha_hom : (a.left : W.left ⟶ X₁) ≫ h₂ = W.hom := Over.w a
    have ht_cond : (b.left ≫ σ_left) ≫ h₂ = (a.left ≫ snd₁) ≫ p := by
      rw [assoc, hσ_hom, Over.w b, ← ha_hom, hh₂, assoc]
    let tτ : W.left ⟶ X₂ := sq₂.lift (b.left ≫ σ_left) (a.left ≫ snd₁) ht_cond
    let c_left : W.left ⟶ X₁ := tτ ≫ (T.map A.a).left
    have htτ_μ : tτ ≫ (T.μ.app A.A).left = a.left :=
      sq₁.hom_ext
        (by rw [assoc, hμ_fst, ← assoc, sq₂.lift_fst, assoc, hσ_g, hab_left])
        (by rw [assoc, hμ_snd, sq₂.lift_snd])
    have hc_f : c_left ≫ A.a.left = a.left ≫ A.a.left := by
      rw [assoc, ← hassoc_left, ← assoc, htτ_μ]
    have hc_g : c_left ≫ fst₁ = b.left ≫ fst₁ := by
      rw [assoc, hmap_fst, ← assoc, sq₂.lift_fst, assoc, hσ_f]
    have hc_hom : c_left ≫ h₂ = W.hom := by
      rw [hh₂, ← assoc, assoc tτ, hmap_snd, sq₂.lift_snd, assoc, ← hh₂, ha_hom]
    exact ⟨Over.homMk c_left hc_hom, Over.OverMorphism.ext hc_f, Over.OverMorphism.ext hc_g⟩

@[instance_reducible]
private noncomputable def monadicRightAdjointOfAlgebraCoequalizers
    {D₁ : Type*} [Category.{v} D₁] {D₂ : Type*} [Category.{v} D₂]
    {F : D₁ ⥤ D₂} {G : D₂ ⥤ D₁} (adj : F ⊣ G) [G.ReflectsIsomorphisms]
    (hHas : ∀ A : adj.toMonad.Algebra, HasCoequalizer (F.map A.a) (adj.counit.app (F.obj A.A)))
    (hPres : ∀ A : adj.toMonad.Algebra,
      PreservesColimit (parallelPair (F.map A.a) (adj.counit.app (F.obj A.A))) G) :
    MonadicRightAdjoint G where
  L := F
  adj := adj
  eqv := by
    have : ∀ X : adj.toMonad.Algebra,
        IsIso ((Monad.MonadicityInternal.comparisonAdjunction adj).unit.app X) := fun X ↦ by
      apply @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget adj.toMonad) ?_ _
      change IsIso ((Monad.MonadicityInternal.comparisonAdjunction adj).unit.app X).f
      rw [Monad.MonadicityInternal.comparisonAdjunction_unit_f]
      exact (IsColimit.coconePointUniqueUpToIso (Monad.beckCoequalizer X)
        (Monad.MonadicityInternal.unitColimitOfPreservesCoequalizer X)).isIso_hom
    have : ∀ Y : D₂, IsIso ((Monad.MonadicityInternal.comparisonAdjunction adj).counit.app Y) :=
        fun Y ↦ by
      rw [Monad.MonadicityInternal.comparisonAdjunction_counit_app]
      let K := parallelPair (F.map (G.map (adj.counit.app Y))) (adj.counit.app (F.obj (G.obj Y)))
      have : HasColimit K := hHas ((Monad.comparison adj).obj Y)
      have : PreservesColimit K G := hPres ((Monad.comparison adj).obj Y)
      have : ReflectsColimit K G := reflectsColimit_of_reflectsIsomorphisms _ _
      exact (IsColimit.coconePointUniqueUpToIso (colimit.isColimit K)
        (Monad.MonadicityInternal.counitCoequalizerOfReflectsCoequalizer adj Y)).isIso_hom
    exact (Monad.MonadicityInternal.comparisonAdjunction adj).toEquivalence.isEquivalence_inverse

/-- In a regular category `C`, a regular epimorphism `p : E ⟶ B` is an effective descent morphism
whenever for every `(Over.mapPullbackAdj p).toMonad`-algebra `A`, the canonical parallel pair
`((Over.map p).map A.a, (Over.mapPullbackAdj p).counit.app ((Over.map p).obj A.A))` in `Over B` is
the kernel pair of some morphism in `Over B`. -/
theorem isEffectiveDescent_of_isRegularEpi_of_forall_algebra_isKernelPair
    [Regular C] {E B : C} (p : E ⟶ B) [IsRegularEpi p]
    (hEff : ∀ A : (Over.mapPullbackAdj p).toMonad.Algebra,
      ∃ (Q : Over B) (q : (Over.map p).obj A.A ⟶ Q),
        IsKernelPair q ((Over.map p).map A.a)
          ((Over.mapPullbackAdj p).counit.app ((Over.map p).obj A.A))) :
    IsEffectiveDescent p := by
  have : Regular (Over B) := Over.regular B
  have : (Over.pullback p).ReflectsIsomorphisms :=
    (over_pullback_reflectsIsomorphisms_iff_isRegularEpi p).mpr inferInstance
  let adj := Over.mapPullbackAdj p
  have hAlg (A : adj.toMonad.Algebra) :
      ∃ (_ : HasCoequalizer ((Over.map p).map A.a) (adj.counit.app ((Over.map p).obj A.A))),
        @PreservesColimit _ _ _ _ _ _
          (parallelPair ((Over.map p).map A.a) (adj.counit.app ((Over.map p).obj A.A)))
          (Over.pullback p) := by
    let f := (Over.map p).map A.a
    let g := adj.counit.app ((Over.map p).obj A.A)
    obtain ⟨Q, q, hkp⟩ := hEff A
    have hHas : HasCoequalizer f g := Regular.hasCoequalizer_of_isKernelPair hkp
    let π := coequalizer.π f g
    have : IsRegularEpi π := ⟨⟨coequalizerRegular f g⟩⟩
    have hq : π ≫ coequalizer.desc q hkp.w = q := coequalizer.π_desc q hkp.w
    have hkp_π : IsKernelPair π f g := by
      rw [← hq] at hkp; exact hkp.cancel_right (coequalizer.condition f g)
    have hkp_map : IsKernelPair ((Over.pullback p).map π) ((Over.pullback p).map f)
        ((Over.pullback p).map g) := hkp_π.map (Over.pullback p)
    have hreg_map : IsRegularEpi ((Over.pullback p).map π) :=
      Over.pullback_preserves_isRegularEpi p π
    let hc_map : IsColimit (Cofork.ofπ ((Over.pullback p).map π) hkp_map.w) :=
      (effectiveEpiStructOfRegularEpi hreg_map.regularEpi.some).isColimitCoforkOfIsPullback hkp_map
    exact ⟨hHas, preservesColimit_of_preserves_colimit_cocone (coequalizerIsCoequalizer f g)
      ((isColimitMapCoconeCoforkEquiv (Over.pullback p) (coequalizer.condition f g)).symm hc_map)⟩
  exact ⟨monadicRightAdjointOfAlgebraCoequalizers adj (fun A ↦ (hAlg A).1) (fun A ↦ (hAlg A).2)⟩

/-- In a Barr-exact category `C`, every regular epimorphism is an effective descent morphism. -/
theorem IsBarrExact.isEffectiveDescent_of_isRegularEpi (hC : IsBarrExact C) {E B : C}
    (p : E ⟶ B) [HasPullbacksAlong p] [IsRegularEpi p] :
    IsEffectiveDescent p := by
  have : Regular C := hC.regular
  have hB_exact : IsBarrExact (Over B) := Over.isBarrExact hC B
  exact isEffectiveDescent_of_isRegularEpi_of_forall_algebra_isKernelPair p
    fun A ↦ hB_exact.exists_isKernelPair (over_algebra_main_pair_isInternalEqRel p A)

/-- **Barr-Exact Descent Theorem**: in a Barr-exact category `C`, a morphism with pullbacks along
it is an effective descent morphism if and only if it is a regular epimorphism. -/
theorem IsBarrExact.isEffectiveDescent_iff_isRegularEpi (hC : IsBarrExact C) {E B : C}
    (p : E ⟶ B) [HasPullbacksAlong p] :
    IsEffectiveDescent p ↔ IsRegularEpi p := by
  have : Regular C := hC.regular
  exact ⟨fun hp ↦ hp.isRegularEpi, fun _ ↦ hC.isEffectiveDescent_of_isRegularEpi p⟩

/-- Positive non-vacuity witness: the non-isomorphism projection $S_3 \times S_3 \to S_3$ in
`GrpCat.{0}` is an effective descent morphism between nontrivial non-abelian groups. -/
lemma exists_nontrivial_isEffectiveDescent :
    ∃ (E B : GrpCat.{0}) (_ : Nontrivial E) (_ : Nontrivial B) (p : E ⟶ B) (_ : ¬ IsIso p),
      IsEffectiveDescent p := by
  obtain ⟨_, X, B₀, _, hX, hB, _, _, f₀, hne, _, hkp⟩ := GrpCat.exists_nontrivial_isKernelPair
  exact ⟨X, B₀, hX, hB, f₀, fun _ ↦ hne ((cancel_mono f₀).mp hkp.w),
    GrpCat.isBarrExact.isEffectiveDescent_of_isRegularEpi f₀⟩

/-- Negative non-tautology witness: in the abelian (hence regular) category `ModuleCat.{0} ℤ`, the
zero morphism `0 : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ ℤ` is not an effective descent
morphism. -/
lemma exists_not_isEffectiveDescent :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Regular C) (E B : C) (p : E ⟶ B),
      ¬ IsEffectiveDescent p := by
  refine ⟨ModuleCat.{0} ℤ, inferInstance, (isSemiAbelian_of_abelian (ModuleCat.{0} ℤ)).regular,
    ModuleCat.of ℤ PUnit, ModuleCat.of ℤ ℤ, 0, fun h ↦ ?_⟩
  have : Epi (0 : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ ℤ) := h.isRegularEpi.regularEpi.some.epi
  have h01 : (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) = 𝟙 (ModuleCat.of ℤ ℤ) :=
    (cancel_epi (0 : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ ℤ)).mp (by simp)
  exact Int.zero_ne_one (congr_arg (fun φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ φ.hom 1) h01)

end BarrExactEffectiveDescent

section CosliceEffectiveDescent
universe v u
variable {X : Type u} [Category.{v} X]

/-- In a category `X` with a zero object, finite limits, and binary coproducts satisfying
`IsBournProtomodular X`, the canonical morphism `terminal.from (⊥_ Under X₀)` in `Under X₀` is an
effective descent morphism for every `X₀ : X`. -/
theorem Under.isEffectiveDescent_terminal_from_initial
    [HasZeroObject X] [HasFiniteLimits X] [HasBinaryCoproducts X]
    (hX : IsBournProtomodular X) (X₀ : X) :
    IsEffectiveDescent (terminal.from (⊥_ Under X₀)) :=
  (isEffectiveDescent_iff (terminal.from (⊥_ Under X₀))).mpr
    (Under.nonempty_monadicRightAdjoint_overPullback_terminal_from_initial hX X₀)

/-- In a homological category `X` with binary coproducts, the canonical morphism
`terminal.from (⊥_ Under X₀)` in `Under X₀` is an effective descent morphism for every `X₀ : X`. -/
theorem IsHomological.isEffectiveDescent_under_terminal_from_initial
    [HasFiniteLimits X] [HasBinaryCoproducts X] (hX : IsHomological X) (X₀ : X) :
    IsEffectiveDescent (terminal.from (⊥_ Under X₀)) := by
  have : HasZeroObject X := hX.hasZeroObject
  exact Under.isEffectiveDescent_terminal_from_initial hX.isBournProtomodular X₀

end CosliceEffectiveDescent

section SubcategoryDescentHelpers
universe v u₁ u₂
variable {D : Type u₁} [Category.{v} D] {C : Type u₂} [Category.{v} C]

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

private noncomputable def overPullbackPostIso (J : D ⥤ C)
    [PreservesLimitsOfShape WalkingCospan J] [HasPullbacks D] [HasPullbacks C]
    {E B : D} (p : E ⟶ B) :
    Over.pullback p ⋙ Over.post J ≅ Over.post J ⋙ Over.pullback (J.map p) := by
  have sq₁ (X : Over B) :
      IsPullback (J.map (Limits.pullback.fst X.hom p)) (J.map (Limits.pullback.snd X.hom p))
        (J.map X.hom) (J.map p) := (IsPullback.of_hasPullback X.hom p).map J
  have sq₂ (X : Over B) :
      IsPullback (Limits.pullback.fst (J.map X.hom) (J.map p))
        (Limits.pullback.snd (J.map X.hom) (J.map p)) (J.map X.hom) (J.map p) :=
    IsPullback.of_hasPullback (J.map X.hom) (J.map p)
  let eLeft (X : Over B) :
      ((Over.pullback p ⋙ Over.post J).obj X).left ≅
        ((Over.post J ⋙ Over.pullback (J.map p)).obj X).left :=
    { hom := (sq₂ X).lift _ _ (sq₁ X).w
      inv := (sq₁ X).lift _ _ (sq₂ X).w
      hom_inv_id := (sq₁ X).hom_ext (by simp) (by simp)
      inv_hom_id := (sq₂ X).hom_ext (by simp) (by simp) }
  refine NatIso.ofComponents
    (fun X ↦ Over.isoMk (eLeft X) ((sq₂ X).lift_snd _ _ (sq₁ X).w))
    (fun {X Y} u ↦ Over.OverMorphism.ext ((sq₂ Y).hom_ext ?_ ?_))
  · have h₁ : (eLeft Y).hom ≫ Limits.pullback.fst (J.map Y.hom) (J.map p) =
        J.map (Limits.pullback.fst Y.hom p) := (sq₂ Y).lift_fst _ _ (sq₁ Y).w
    have h₂ : (eLeft X).hom ≫ Limits.pullback.fst (J.map X.hom) (J.map p) =
        J.map (Limits.pullback.fst X.hom p) := (sq₂ X).lift_fst _ _ (sq₁ X).w
    have hu : (((Over.post J ⋙ Over.pullback (J.map p)).map u).left) ≫
        Limits.pullback.fst (J.map Y.hom) (J.map p) =
        Limits.pullback.fst (J.map X.hom) (J.map p) ≫ J.map u.left := pullback.lift_fst _ _ _
    change (J.map (((Over.pullback p).map u).left) ≫ (eLeft Y).hom) ≫ _ =
      ((eLeft X).hom ≫ ((Over.post J ⋙ Over.pullback (J.map p)).map u).left) ≫ _
    rw [assoc, h₁, ← J.map_comp, show ((Over.pullback p).map u).left ≫ _ = _ from
      pullback.lift_fst _ _ _, J.map_comp, assoc, hu, ← assoc, h₂]
  · have h₁ : (eLeft Y).hom ≫ Limits.pullback.snd (J.map Y.hom) (J.map p) =
        J.map (Limits.pullback.snd Y.hom p) := (sq₂ Y).lift_snd _ _ (sq₁ Y).w
    have h₂ : (eLeft X).hom ≫ Limits.pullback.snd (J.map X.hom) (J.map p) =
        J.map (Limits.pullback.snd X.hom p) := (sq₂ X).lift_snd _ _ (sq₁ X).w
    have hu : (((Over.post J ⋙ Over.pullback (J.map p)).map u).left) ≫
        Limits.pullback.snd (J.map Y.hom) (J.map p) =
        Limits.pullback.snd (J.map X.hom) (J.map p) := pullback.lift_snd _ _ _
    change (J.map (((Over.pullback p).map u).left) ≫ (eLeft Y).hom) ≫ _ =
      ((eLeft X).hom ≫ ((Over.post J ⋙ Over.pullback (J.map p)).map u).left) ≫ _
    rw [assoc, h₁, ← J.map_comp, show ((Over.pullback p).map u).left ≫ _ = _ from
      pullback.lift_snd _ _ _, assoc, hu, h₂]

private def isSplitCoequalizerOfNatIso {A₁ : Type*} [Category.{v} A₁]
    {A₂ : Type*} [Category.{v} A₂] {G₁ G₂ : A₁ ⥤ A₂} (α : G₁ ≅ G₂) {Y₁ Y₂ : A₁}
    (f₁ f₂ : Y₁ ⟶ Y₂) {Z₀ : A₂} {q₀ : G₁.obj Y₂ ⟶ Z₀}
    (sq₀ : IsSplitCoequalizer (G₁.map f₁) (G₁.map f₂) q₀) :
    IsSplitCoequalizer (G₂.map f₁) (G₂.map f₂) (α.inv.app Y₂ ≫ q₀) where
  rightSection := sq₀.rightSection ≫ α.hom.app Y₂
  leftSection := α.inv.app Y₂ ≫ sq₀.leftSection ≫ α.hom.app Y₁
  condition := by
    rw [← cancel_epi (α.hom.app Y₁), ← assoc, ← α.hom.naturality f₁,
      ← assoc (α.hom.app Y₁), ← α.hom.naturality f₂,
      assoc (G₁.map f₁) (α.hom.app Y₂), ← assoc (α.hom.app Y₂), α.hom_inv_id_app, id_comp,
      assoc (G₁.map f₂) (α.hom.app Y₂), ← assoc (α.hom.app Y₂), α.hom_inv_id_app, id_comp,
      sq₀.condition]
  rightSection_π := by
    rw [assoc, ← assoc (α.hom.app Y₂), α.hom_inv_id_app, id_comp, sq₀.rightSection_π]
  leftSection_bottom := by
    rw [assoc, assoc, ← α.hom.naturality f₂, ← assoc sq₀.leftSection,
      sq₀.leftSection_bottom, id_comp, α.inv_hom_id_app]
  leftSection_top := by
    rw [assoc, assoc, ← α.hom.naturality f₁, ← assoc sq₀.leftSection,
      sq₀.leftSection_top, assoc, assoc]

private lemma isSplitPair_of_natIso {A₁ : Type*} [Category.{v} A₁] {A₂ : Type*} [Category.{v} A₂]
    {G₁ G₂ : A₁ ⥤ A₂} (α : G₁ ≅ G₂) {Y₁ Y₂ : A₁} (f₁ f₂ : Y₁ ⟶ Y₂) [G₁.IsSplitPair f₁ f₂] :
    G₂.IsSplitPair f₁ f₂ := by
  obtain ⟨Z₀, q₀, ⟨sq₀⟩⟩ :=
    (inferInstance : HasSplitCoequalizer (G₁.map f₁) (G₁.map f₂)).splittable
  exact ⟨⟨Z₀, α.inv.app Y₂ ≫ q₀, ⟨isSplitCoequalizerOfNatIso α f₁ f₂ sq₀⟩⟩⟩

private noncomputable def isSplitCoequalizerOfFullyFaithful {A₁ : Type*} [Category.{v} A₁]
    {A₂ : Type*} [Category.{v} A₂] (F : A₁ ⥤ A₂) [F.Full] [F.Faithful] {Y₁ Y₂ Z : A₁}
    (f₁ f₂ : Y₁ ⟶ Y₂) {Z₀ : A₂} (eZ : F.obj Z ≅ Z₀) {q₀ : F.obj Y₂ ⟶ Z₀}
    (sq₀ : IsSplitCoequalizer (F.map f₁) (F.map f₂) q₀) :
    IsSplitCoequalizer f₁ f₂ (F.preimage (q₀ ≫ eZ.inv)) where
  rightSection := F.preimage (eZ.hom ≫ sq₀.rightSection)
  leftSection := F.preimage sq₀.leftSection
  condition := F.map_injective (by
    rw [F.map_comp, F.map_comp, F.map_preimage, ← assoc, ← assoc, sq₀.condition])
  rightSection_π := F.map_injective (by
    rw [F.map_comp, F.map_id, F.map_preimage, F.map_preimage, assoc, ← assoc sq₀.rightSection,
      sq₀.rightSection_π, id_comp, eZ.hom_inv_id])
  leftSection_bottom := F.map_injective (by
    rw [F.map_comp, F.map_id, F.map_preimage, sq₀.leftSection_bottom])
  leftSection_top := F.map_injective (by
    rw [F.map_comp, F.map_comp, F.map_preimage, F.map_preimage, F.map_preimage,
      sq₀.leftSection_top, assoc, ← assoc eZ.inv, eZ.inv_hom_id, id_comp])

private def isSplitCoequalizerConjIso {A₁ : Type*} [Category.{v} A₁]
    {A₂ : Type*} [Category.{v} A₂] {A₃ : Type*} [Category.{v} A₃]
    (F : A₁ ⥤ A₂) (G : A₂ ⥤ A₃) {Q₁ P₁ : A₁} {Q₂ P₂ : A₂} {Z₀ : A₃}
    (eQ : F.obj Q₁ ≅ Q₂) (eP : F.obj P₁ ≅ P₂)
    {u₁ u₂ : Q₂ ⟶ P₂} {v₁ v₂ : Q₁ ⟶ P₁}
    (hv₁ : F.map v₁ = eQ.hom ≫ u₁ ≫ eP.inv)
    (hv₂ : F.map v₂ = eQ.hom ≫ u₂ ≫ eP.inv)
    {πU : G.obj P₂ ⟶ Z₀} (scU : IsSplitCoequalizer (G.map u₁) (G.map u₂) πU) :
    IsSplitCoequalizer ((F ⋙ G).map v₁) ((F ⋙ G).map v₂) (G.map eP.hom ≫ πU) where
  rightSection := scU.rightSection ≫ G.map eP.inv
  leftSection := G.map eP.hom ≫ scU.leftSection ≫ G.map eQ.inv
  condition := by
    change G.map (F.map v₁) ≫ _ = G.map (F.map v₂) ≫ _
    rw [hv₁, hv₂, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    have hc1 : G.map eP.inv ≫ G.map eP.hom ≫ πU = πU := by
      rw [← assoc, ← G.map_comp, eP.inv_hom_id, Functor.map_id, id_comp]
    simp only [assoc, hc1]
    exact G.map eQ.hom ≫= scU.condition
  rightSection_π := by
    have hc1 : G.map eP.inv ≫ G.map eP.hom ≫ πU = πU := by
      rw [← assoc, ← G.map_comp, eP.inv_hom_id, Functor.map_id, id_comp]
    rw [assoc, hc1, scU.rightSection_π]
  leftSection_bottom := by
    change _ ≫ G.map (F.map v₂) = 𝟙 _
    rw [hv₂, Functor.map_comp, Functor.map_comp]
    simp only [assoc]
    have hcancel : G.map eQ.inv ≫ G.map eQ.hom ≫ G.map u₂ ≫ G.map eP.inv =
        G.map u₂ ≫ G.map eP.inv := by
      rw [← assoc (G.map eQ.inv), ← G.map_comp, eQ.inv_hom_id, Functor.map_id, id_comp]
    rw [hcancel, ← assoc scU.leftSection, scU.leftSection_bottom, id_comp,
      ← G.map_comp, eP.hom_inv_id, Functor.map_id]
  leftSection_top := by
    change _ ≫ G.map (F.map v₁) = _
    rw [hv₁, Functor.map_comp, Functor.map_comp]
    simp only [assoc]
    have hcancel : G.map eQ.inv ≫ G.map eQ.hom ≫ G.map u₁ ≫ G.map eP.inv =
        G.map u₁ ≫ G.map eP.inv := by
      rw [← assoc (G.map eQ.inv), ← G.map_comp, eQ.inv_hom_id, Functor.map_id, id_comp]
    rw [hcancel, ← assoc scU.leftSection, scU.leftSection_top, assoc]

end SubcategoryDescentHelpers

section JanelidzeTholenSubcategoryDescent
universe v u₁ u₂
variable {D : Type u₁} [Category.{v} D] {C : Type u₂} [Category.{v} C]

/-- **Janelidze--Tholen Subcategory Descent Criterion (necessity)**: let `J : D ⥤ C` be a fully
faithful pullback-preserving functor between categories with pullbacks, and let `p : E ⟶ B` be an
effective descent morphism in `D` such that `J.map p` is an effective descent morphism in `C`. Then
for every morphism `g : X ⟶ J.obj B` in `C`, `J.essImage (Limits.pullback g (J.map p))` implies
`J.essImage X`. -/
theorem IsEffectiveDescent.essImage_of_pullback_mem_essImage
    [HasPullbacks D] [HasPullbacks C] (J : D ⥤ C) [J.Full] [J.Faithful]
    [PreservesLimitsOfShape WalkingCospan J]
    {E B : D} {p : E ⟶ B} (hpD : IsEffectiveDescent p) (hpC : IsEffectiveDescent (J.map p))
    {X : C} (g : X ⟶ J.obj B) (hg : J.essImage (Limits.pullback g (J.map p))) :
    J.essImage X := by
  obtain ⟨_⟩ := hpD
  obtain ⟨_⟩ := hpC
  let JB : Over B ⥤ Over (J.obj B) := Over.post J
  let JE : Over E ⥤ Over (J.obj E) := Over.post J
  let α : Over.pullback p ⋙ JE ≅ JB ⋙ Over.pullback (J.map p) := overPullbackPostIso J p
  have : (Over.pullback (J.map p)).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso
      (Monad.comparisonForget (monadicAdjunction (Over.pullback (J.map p))))
  let adjC := Over.mapPullbackAdj (J.map p)
  let G_C : Over (J.obj B) := Over.mk g
  let AC : adjC.toMonad.Algebra := (Monad.comparison adjC).obj G_C
  let P_C : Over (J.obj E) := (Over.pullback (J.map p)).obj G_C
  let Q_C : Over (J.obj E) := (Over.pullback (J.map p)).obj ((Over.map (J.map p)).obj P_C)
  let u₁ : (Over.map (J.map p)).obj Q_C ⟶ (Over.map (J.map p)).obj P_C :=
    (Over.map (J.map p)).map ((Over.pullback (J.map p)).map (adjC.counit.app G_C))
  let u₂ : (Over.map (J.map p)).obj Q_C ⟶ (Over.map (J.map p)).obj P_C :=
    adjC.counit.app ((Over.map (J.map p)).obj P_C)
  have hEssPC : JE.essImage P_C := Functor.essImage_overPost.mpr hg
  have hEssQC : JE.essImage Q_C := Functor.essImage_overPost.mpr <|
    J.essImage.prop_limit (cospan (P_C.hom ≫ J.map p) (J.map p)) <| by
      rintro (_ | _ | _)
      · exact ⟨B, ⟨Iso.refl (J.obj B)⟩⟩
      · exact hg
      · exact ⟨E, ⟨Iso.refl (J.obj E)⟩⟩
  let P_D : Over E := hEssPC.witness
  let eP : JE.obj P_D ≅ P_C := hEssPC.getIso
  let Q_D : Over E := hEssQC.witness
  let eQ : JE.obj Q_D ≅ Q_C := hEssQC.getIso
  let eMP : JB.obj ((Over.map p).obj P_D) ≅ (Over.map (J.map p)).obj P_C :=
    Over.isoMk ((Over.forget (J.obj E)).mapIso eP) (by
      have hw : eP.hom.left ≫ P_C.hom = J.map P_D.hom := Over.w eP.hom
      change eP.hom.left ≫ P_C.hom ≫ J.map p = J.map (P_D.hom ≫ p)
      rw [← assoc, hw, J.map_comp])
  let eMQ : JB.obj ((Over.map p).obj Q_D) ≅ (Over.map (J.map p)).obj Q_C :=
    Over.isoMk ((Over.forget (J.obj E)).mapIso eQ) (by
      have hw : eQ.hom.left ≫ Q_C.hom = J.map Q_D.hom := Over.w eQ.hom
      change eQ.hom.left ≫ Q_C.hom ≫ J.map p = J.map (Q_D.hom ≫ p)
      rw [← assoc, hw, J.map_comp])
  let v₁ : (Over.map p).obj Q_D ⟶ (Over.map p).obj P_D := JB.preimage (eMQ.hom ≫ u₁ ≫ eMP.inv)
  let v₂ : (Over.map p).obj Q_D ⟶ (Over.map p).obj P_D := JB.preimage (eMQ.hom ≫ u₂ ≫ eMP.inv)
  let πU : (Over.pullback (J.map p)).obj ((Over.map (J.map p)).obj P_C) ⟶ P_C :=
    (Over.pullback (J.map p)).map (adjC.counit.app G_C)
  let scU : IsSplitCoequalizer ((Over.pullback (J.map p)).map u₁)
      ((Over.pullback (J.map p)).map u₂) πU := Monad.beckSplitCoequalizer AC
  let scJB := isSplitCoequalizerConjIso JB (Over.pullback (J.map p)) eMQ eMP
    (JB.map_preimage _) (JB.map_preimage _) scU
  let scD := isSplitCoequalizerOfFullyFaithful JE ((Over.pullback p).map v₁)
    ((Over.pullback p).map v₂) eP (isSplitCoequalizerOfNatIso α.symm v₁ v₂ scJB)
  have : (Over.pullback p).IsSplitPair v₁ v₂ := ⟨⟨P_D, _, ⟨scD⟩⟩⟩
  have : CreatesColimit (parallelPair v₁ v₂) (Over.pullback p) :=
    Monad.createsGSplitCoequalizersOfMonadic (Over.pullback p) v₁ v₂
  have hHasMapD : HasColimit (parallelPair ((Over.pullback p).map v₁)
      ((Over.pullback p).map v₂)) := inferInstance
  have : HasColimit (parallelPair v₁ v₂ ⋙ Over.pullback p) :=
    @hasColimit_of_iso _ _ _ _ _ _ hHasMapD (diagramIsoParallelPair _)
  have : HasColimit (parallelPair v₁ v₂) :=
    hasColimit_of_created (parallelPair v₁ v₂) (Over.pullback p)
  have : PreservesColimit (parallelPair v₁ v₂) (Over.pullback p) :=
    preservesColimit_of_createsColimit_and_hasColimit (parallelPair v₁ v₂) (Over.pullback p)
  have : (Over.pullback (J.map p)).IsSplitPair u₁ u₂ := ⟨⟨P_C, πU, ⟨scU⟩⟩⟩
  have : CreatesColimit (parallelPair u₁ u₂) (Over.pullback (J.map p)) :=
    Monad.createsGSplitCoequalizersOfMonadic (Over.pullback (J.map p)) u₁ u₂
  let εG : (Over.map (J.map p)).obj P_C ⟶ G_C := adjC.counit.app G_C
  have hεG : u₁ ≫ εG = u₂ ≫ εG := (Monad.MonadicityInternal.counitCofork adjC G_C).condition
  let hcG : IsColimit (Cofork.ofπ εG hεG) :=
    Monad.MonadicityInternal.counitCoequalizerOfReflectsCoequalizer adjC G_C
  have hcfG_cond : JB.map v₁ ≫ (eMP.hom ≫ εG) = JB.map v₂ ≫ (eMP.hom ≫ εG) := by
    rw [JB.map_preimage, JB.map_preimage]
    have hc1 : eMP.inv ≫ eMP.hom ≫ εG = εG := by rw [← assoc, eMP.inv_hom_id, id_comp]
    simp only [assoc, hc1]
    exact eMQ.hom ≫= hεG
  let cfG : Cofork (JB.map v₁) (JB.map v₂) := Cofork.ofπ (eMP.hom ≫ εG) hcfG_cond
  let liftCofork (s : Cofork (JB.map v₁) (JB.map v₂)) : Cofork u₁ u₂ :=
    Cofork.ofπ (eMP.inv ≫ s.π) (by
      have hs : (eMQ.hom ≫ u₁ ≫ eMP.inv) ≫ s.π = (eMQ.hom ≫ u₂ ≫ eMP.inv) ≫ s.π := by
        rw [← JB.map_preimage (eMQ.hom ≫ u₁ ≫ eMP.inv),
          ← JB.map_preimage (eMQ.hom ≫ u₂ ≫ eMP.inv)]
        exact s.condition
      simpa only [assoc, Iso.inv_hom_id_assoc] using (eMQ.inv ≫= hs))
  let hcfG : IsColimit cfG :=
    Cofork.IsColimit.mk cfG (fun s ↦ hcG.desc (liftCofork s))
      (fun s ↦ (assoc eMP.hom εG (hcG.desc (liftCofork s))).trans
        ((eMP.hom ≫= (hcG.fac (liftCofork s) WalkingParallelPair.one)).trans
          (Iso.hom_inv_id_assoc eMP s.π)))
      (fun s m hm ↦ Cofork.IsColimit.hom_ext hcG (by
        have h1 : εG ≫ m = eMP.inv ≫ s.π :=
          (Iso.inv_hom_id_assoc eMP (εG ≫ m)).symm.trans
            ((eMP.inv ≫= (assoc eMP.hom εG m).symm).trans (eMP.inv ≫= hm))
        exact h1.trans (hcG.fac (liftCofork s) WalkingParallelPair.one).symm))
  have : (Over.pullback (J.map p)).IsSplitPair (JB.map v₁) (JB.map v₂) := ⟨⟨P_C, _, ⟨scJB⟩⟩⟩
  have hCrJBV : CreatesColimit (parallelPair (JB.map v₁) (JB.map v₂))
      (Over.pullback (J.map p)) :=
    Monad.createsGSplitCoequalizersOfMonadic (Over.pullback (J.map p)) (JB.map v₁) (JB.map v₂)
  have : CreatesColimit
      (parallelPair ((parallelPair v₁ v₂ ⋙ JB).map WalkingParallelPairHom.left)
        ((parallelPair v₁ v₂ ⋙ JB).map WalkingParallelPairHom.right))
      (Over.pullback (J.map p)) := hCrJBV
  have : CreatesColimit (parallelPair v₁ v₂ ⋙ JB) (Over.pullback (J.map p)) :=
    createsColimitOfIsoDiagram (Over.pullback (J.map p))
      (diagramIsoParallelPair (parallelPair v₁ v₂ ⋙ JB)).symm
  have : PreservesColimit
      (parallelPair ((parallelPair v₁ v₂ ⋙ Over.pullback p).map WalkingParallelPairHom.left)
        ((parallelPair v₁ v₂ ⋙ Over.pullback p).map WalkingParallelPairHom.right)) JE :=
    inferInstanceAs (PreservesColimit
      (parallelPair ((Over.pullback p).map v₁) ((Over.pullback p).map v₂)) JE)
  have : PreservesColimit (parallelPair v₁ v₂ ⋙ Over.pullback p) JE :=
    preservesColimit_of_iso_diagram JE
      (diagramIsoParallelPair (parallelPair v₁ v₂ ⋙ Over.pullback p)).symm
  have : PreservesColimit (parallelPair v₁ v₂) (Over.pullback p ⋙ JE) := comp_preservesColimit _ _
  have : PreservesColimit (parallelPair v₁ v₂) (JB ⋙ Over.pullback (J.map p)) :=
    preservesColimit_of_natIso _ α
  have : PreservesColimit (parallelPair v₁ v₂) JB :=
    preservesColimit_of_reflects_of_preserves JB (Over.pullback (J.map p))
  let hcJB := isColimitOfPreserves JB (colimit.isColimit (parallelPair v₁ v₂))
  let hcJB_cf := (IsColimit.precomposeInvEquiv
    (diagramIsoParallelPair (parallelPair v₁ v₂ ⋙ JB)) _).symm hcJB
  exact ⟨(colimit (parallelPair v₁ v₂)).left,
    ⟨(Over.forget (J.obj B)).mapIso (hcJB_cf.coconePointUniqueUpToIso hcfG)⟩⟩

/-- **Janelidze--Tholen Subcategory Descent Criterion (sufficiency)**: let `J : D ⥤ C` be a fully
faithful pullback-preserving functor between categories with pullbacks, and let `p : E ⟶ B` in `D`
be such that `J.map p` is an effective descent morphism in `C`. If for every morphism
`g : X ⟶ J.obj B` in `C`, `J.essImage (Limits.pullback g (J.map p))` implies `J.essImage X`, then
`p` is an effective descent morphism in `D`. -/
theorem isEffectiveDescent_of_essImage_of_fullyFaithful
    [HasPullbacks D] [HasPullbacks C] (J : D ⥤ C) [J.Full] [J.Faithful]
    [PreservesLimitsOfShape WalkingCospan J]
    {E B : D} (p : E ⟶ B) (hpC : IsEffectiveDescent (J.map p))
    (hCond : ∀ (X : C) (g : X ⟶ J.obj B),
      J.essImage (Limits.pullback g (J.map p)) → J.essImage X) :
    IsEffectiveDescent p := by
  obtain ⟨_⟩ := hpC
  let JB : Over B ⥤ Over (J.obj B) := Over.post J
  let JE : Over E ⥤ Over (J.obj E) := Over.post J
  let α : Over.pullback p ⋙ JE ≅ JB ⋙ Over.pullback (J.map p) := overPullbackPostIso J p
  have : (Over.pullback (J.map p)).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso
      (Monad.comparisonForget (monadicAdjunction (Over.pullback (J.map p))))
  have : (JB ⋙ Over.pullback (J.map p)).ReflectsIsomorphisms := inferInstance
  have : (Over.pullback p ⋙ JE).ReflectsIsomorphisms := reflectsIsomorphisms_of_iso α.symm
  have : (Over.pullback p).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_comp (Over.pullback p) JE
  have hCreates : Monad.CreatesColimitOfIsSplitPair (Over.pullback p) := ⟨fun {Y₁ Y₂} f₁ f₂ _ ↦ by
    have : (Over.pullback p ⋙ JE).IsSplitPair f₁ f₂ :=
      inferInstanceAs (HasSplitCoequalizer (JE.map ((Over.pullback p).map f₁))
        (JE.map ((Over.pullback p).map f₂)))
    have : (Over.pullback (J.map p)).IsSplitPair (JB.map f₁) (JB.map f₂) :=
      isSplitPair_of_natIso α f₁ f₂
    have hCrC : CreatesColimit (parallelPair (JB.map f₁) (JB.map f₂))
        (Over.pullback (J.map p)) :=
      Monad.createsGSplitCoequalizersOfMonadic (Over.pullback (J.map p)) _ _
    let K := parallelPair f₁ f₂
    let eDiag : K ⋙ JB ≅ parallelPair (JB.map f₁) (JB.map f₂) := diagramIsoParallelPair (K ⋙ JB)
    have hHasMapC : HasColimit (parallelPair ((Over.pullback (J.map p)).map (JB.map f₁))
        ((Over.pullback (J.map p)).map (JB.map f₂))) := inferInstance
    have hHasComp1 : HasColimit (parallelPair (JB.map f₁) (JB.map f₂) ⋙
        Over.pullback (J.map p)) :=
      @hasColimit_of_iso _ _ _ _ _ _ hHasMapC (diagramIsoParallelPair _)
    have hHasComp2 : HasColimit ((K ⋙ JB) ⋙ Over.pullback (J.map p)) :=
      @hasColimit_of_iso _ _ _ _ _ _ hHasComp1 (isoWhiskerRight eDiag _)
    have : CreatesColimit
        (parallelPair ((K ⋙ JB).map WalkingParallelPairHom.left)
          ((K ⋙ JB).map WalkingParallelPairHom.right))
        (Over.pullback (J.map p)) := hCrC
    have : CreatesColimit (K ⋙ JB) (Over.pullback (J.map p)) :=
      createsColimitOfIsoDiagram (Over.pullback (J.map p)) eDiag.symm
    have : HasColimit (K ⋙ JB) := hasColimit_of_created (K ⋙ JB) (Over.pullback (J.map p))
    have : PreservesColimit (K ⋙ JB) (Over.pullback (J.map p)) :=
      preservesColimit_of_createsColimit_and_hasColimit (K ⋙ JB) (Over.pullback (J.map p))
    let Q_C : Over (J.obj B) := colimit (K ⋙ JB)
    let hc_PB : IsColimit ((Over.pullback (J.map p)).mapCocone (colimit.cocone (K ⋙ JB))) :=
      isColimitOfPreserves (Over.pullback (J.map p)) (colimit.isColimit (K ⋙ JB))
    let sc_D := HasSplitCoequalizer.isSplitCoequalizer ((Over.pullback p).map f₁)
      ((Over.pullback p).map f₂)
    let hc_D_cofork : IsColimit (JE.mapCocone sc_D.asCofork) :=
      isColimitOfPreserves JE sc_D.isCoequalizer
    let eK_JE : K ⋙ Over.pullback p ⋙ JE ≅
        parallelPair ((Over.pullback p).map f₁) ((Over.pullback p).map f₂) ⋙ JE :=
      isoWhiskerRight (diagramIsoParallelPair (K ⋙ Over.pullback p)) JE
    let hc_K_JE := (IsColimit.precomposeHomEquiv eK_JE _).symm hc_D_cofork
    let hc_K_PB2 := (IsColimit.precomposeInvEquiv (isoWhiskerLeft K α) _).symm hc_K_JE
    let eIsoE : ((Over.pullback (J.map p)).obj Q_C) ≅ JE.obj sc_D.asCofork.pt :=
      hc_PB.coconePointUniqueUpToIso hc_K_PB2
    have hEssPB : J.essImage (Limits.pullback Q_C.hom (J.map p)) :=
      ⟨sc_D.asCofork.pt.left, ⟨((Over.forget (J.obj E)).mapIso eIsoE).symm⟩⟩
    have hEssJB : JB.essImage (colimit (K ⋙ JB)) :=
      Functor.essImage_overPost.mpr (hCond Q_C.left Q_C.hom hEssPB)
    have : CreatesColimit K JB := createsColimitOfFullyFaithfulOfIso hEssJB.witness hEssJB.getIso
    have : CreatesColimit K (JB ⋙ Over.pullback (J.map p)) := inferInstance
    have : CreatesColimit K (Over.pullback p ⋙ JE) := createsColimitOfNatIso α.symm
    have : HasColimit K := hasColimit_of_created K JB
    have hHasKD_map : HasColimit (parallelPair ((Over.pullback p).map f₁)
        ((Over.pullback p).map f₂)) := inferInstance
    have : HasColimit (K ⋙ Over.pullback p) :=
      @hasColimit_of_iso _ _ _ _ _ _ hHasKD_map (diagramIsoParallelPair _)
    have : HasColimit (K ⋙ Over.pullback p ⋙ JE) :=
      @hasColimit_of_iso _ _ _ _ _ _ hHasComp2 (isoWhiskerLeft K α)
    have : PreservesColimit K (Over.pullback p ⋙ JE) :=
      preservesColimit_of_createsColimit_and_hasColimit K (Over.pullback p ⋙ JE)
    have : PreservesColimit K (Over.pullback p) :=
      preservesColimit_of_reflects_of_preserves (Over.pullback p) JE
    exact createsColimitOfReflectsIsomorphismsOfPreserves⟩
  exact ⟨Monad.monadicOfCreatesGSplitCoequalizers (Over.mapPullbackAdj p)⟩

/-- **Janelidze--Tholen Subcategory Descent Criterion**: let `J : D ⥤ C` be a fully faithful
pullback-preserving functor between categories with pullbacks, and let `p : E ⟶ B` in `D` be such
that `J.map p` is an effective descent morphism in `C`. Then `p` is an effective descent morphism
in `D` if and only if for every morphism `g : X ⟶ J.obj B` in `C`,
`J.essImage (Limits.pullback g (J.map p))` implies `J.essImage X`. -/
theorem isEffectiveDescent_iff_essImage_of_fullyFaithful
    [HasPullbacks D] [HasPullbacks C] (J : D ⥤ C) [J.Full] [J.Faithful]
    [PreservesLimitsOfShape WalkingCospan J]
    {E B : D} (p : E ⟶ B) (hpC : IsEffectiveDescent (J.map p)) :
    IsEffectiveDescent p ↔
      ∀ (X : C) (g : X ⟶ J.obj B), J.essImage (Limits.pullback g (J.map p)) → J.essImage X :=
  ⟨fun hpD _ g hg ↦ hpD.essImage_of_pullback_mem_essImage J hpC g hg,
    isEffectiveDescent_of_essImage_of_fullyFaithful J p hpC⟩

end JanelidzeTholenSubcategoryDescent

end CategoryTheory
