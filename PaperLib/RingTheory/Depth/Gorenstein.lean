module

public import PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters
public import PaperLib.RingTheory.Depth.Bass
public import PaperLib.RingTheory.Depth.ExtLocalization
public import PaperLib.RingTheory.Depth.HomModule
public import PaperLib.RingTheory.RegularLocalRing.SingularLocus
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.RingTheory.IwanagaGorenstein

import Mathlib.RingTheory.LocalProperties.InjectiveDimension
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.ZMod.Injective
import TauCeti.RingTheory.CohenMacaulay.Quotient
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.MatlisDuality.FiniteLength
import TauCeti.RingTheory.Regular.ProjectiveDimension

/-!
# Rees Change-of-Rings for `Ext` and Bass's Characterization of Gorenstein Local Rings

Proves Rees's change-of-rings isomorphism (`ModuleCat.reesExtLinearEquiv`), Bass's four-way
characterization of Iwanaga–Gorenstein local rings (`IsLocalRing.isIwanagaGorenstein_tfae`), and
concrete witnesses (`ZMod 4` and `TrivSqZeroExt ℚ (Fin 2 → ℚ)`).

## Main declarations
- `ModuleCat.reesExtRestrictLinearEquiv`, `ModuleCat.reesExtLinearEquiv`,
  `QuotSMulTop.selfQuotientLinearEquiv`, `ModuleCat.reesExtQuotientRingLinearEquiv`,
  `IsLocalRing.bassNumber_quotSMulTop_quotient`,
  `IsLocalRing.injectiveDimension_quotSMulTop_quotient_add_one`.
- `CommRing.isIwanagaGorenstein_iff_injectiveDimension_ne_top`,
  `IsLocalRing.injectiveDimension_localization_add_one_le`,
  `IsLocalRing.ringKrullDim_le_injectiveDimension_self`, `IsLocalRing.isIwanagaGorenstein_tfae`.
- `ZMod.isIwanagaGorenstein_four`, `ZMod.ringKrullDim_four`, `ZMod.depth_four`,
  `ZMod.moduleType_four`, `TrivSqZeroExt.moduleType_self_rat_fin_two`,
  `TrivSqZeroExt.not_isIwanagaGorenstein_rat_fin_two`.

## References

* C. Bakkari, S. Kabbaj, N. Mahdou, *Trivial extensions defined by Prufer conditions*,
  arXiv:0808.0275 (2008) (source licensed under CC BY 3.0).
-/

public section
universe v u
open CategoryTheory Abelian IsLocalRing RingTheory.Sequence Pointwise
namespace ModuleCat
section ReesChangeOfRings
variable {R : Type u} [CommRing R]
private lemma mem_annihilator_restrictScalars_span_singleton (x : R)
    (X : ModuleCat.{v} (R ⧸ Ideal.span {x})) : x ∈ Module.annihilator R
      ((ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).obj X) := by
  rw [Module.mem_annihilator]; intro m; rw [ModuleCat.restrictScalars.smul_def,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x), zero_smul]; rfl

private noncomputable def homQuotientEquiv {x : R} {M : Type v} [AddCommGroup M] [Module R M]
    (X : ModuleCat.{v} (R ⧸ Ideal.span {x})) :
    (X ⟶ ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) ≃+
      (((ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).obj X) ⟶
        ModuleCat.of R (QuotSMulTop x M)) :=
  let F := ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))
  let isoQ := ModuleCat.restrictScalarsAlgebraMapIso
    (R := R) (S := R ⧸ Ideal.span {x}) (QuotSMulTop x M)
  let inv (v : F.obj X ⟶ ModuleCat.of R (QuotSMulTop x M)) :
      X ⟶ ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
    ConcreteCategory.ofHom (C := ModuleCat (R ⧸ Ideal.span {x}))
      (Y := ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
      { toFun m := v.hom (show F.obj X from m), map_add' := v.hom.map_add,
        map_smul' s m := by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
          have hr := v.hom.map_smul r (show F.obj X from m)
          rw [ModuleCat.restrictScalars.smul_def] at hr
          exact hr.trans (algebraMap_smul (R ⧸ Ideal.span {x}) r (v.hom m)).symm }
  { toFun u := F.map u ≫ isoQ.hom, invFun := inv,
    left_inv u := hom_ext (LinearMap.ext fun m ↦ (restrictScalarsAlgebraMapIso_hom_apply
      (R := R) (S := R ⧸ Ideal.span {x}) (QuotSMulTop x M) _).trans
      (restrictScalars.map_apply _ u (show F.obj X from m))),
    right_inv v := hom_ext (LinearMap.ext fun m ↦ (restrictScalarsAlgebraMapIso_hom_apply
      (R := R) (S := R ⧸ Ideal.span {x}) (QuotSMulTop x M) _).trans
      (restrictScalars.map_apply _ (inv v) m)),
    map_add' _ _ := by rw [Functor.map_add, Preadditive.add_comp] }

private lemma homQuotientEquiv_apply {x : R} {M : Type v} [AddCommGroup M] [Module R M]
    (X : ModuleCat.{v} (R ⧸ Ideal.span {x}))
    (u : X ⟶ ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) : homQuotientEquiv X u =
      (ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).map u ≫
        (ModuleCat.restrictScalarsAlgebraMapIso
          (R := R) (S := R ⧸ Ideal.span {x}) (QuotSMulTop x M)).hom := rfl

private lemma homQuotientEquiv_smul {x : R} {M : Type v} [AddCommGroup M] [Module R M]
    (X : ModuleCat.{v} (R ⧸ Ideal.span {x})) (r : R)
    (u : X ⟶ ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    homQuotientEquiv X (Ideal.Quotient.mk (Ideal.span {x}) r • u) = r • homQuotientEquiv X u :=
  hom_ext <| LinearMap.ext fun m ↦ by
    let u' := Ideal.Quotient.mk (Ideal.span {x}) r • u; let mX : X := m
    have h1 : (homQuotientEquiv X u').hom m = u'.hom mX :=
      (restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := R ⧸ Ideal.span {x})
        (QuotSMulTop x M) _).trans (restrictScalars.map_apply _ u' m)
    have h2 : (r • homQuotientEquiv X u).hom m = r • u.hom mX :=
      (LinearMap.smul_apply _ _ _).trans (congrArg (r • ·)
        ((restrictScalarsAlgebraMapIso_hom_apply (R := R) (S := R ⧸ Ideal.span {x})
          (QuotSMulTop x M) _).trans (restrictScalars.map_apply _ u m)))
    exact h1.trans ((algebraMap_smul (R ⧸ Ideal.span {x}) r (u.hom mX)).symm.trans h2.symm)
variable [Small.{v} R]
/-- Canonical `R`-module structure on `Ext X Y i` for `(R ⧸ I)`-modules `X, Y`. -/
noncomputable instance instModuleQuotientExt {I : Ideal R} (X Y : ModuleCat.{v} (R ⧸ I)) (i : ℕ) :
    Module R (Ext X Y i) := Module.compHom (Ext X Y i) (algebraMap R (R ⧸ I))

/-- Scalar tower `R → R ⧸ I → Ext X Y i` for `(R ⧸ I)`-modules `X, Y`. -/
instance instIsScalarTowerQuotientExt {I : Ideal R} (X Y : ModuleCat.{v} (R ⧸ I)) (i : ℕ) :
    IsScalarTower R (R ⧸ I) (Ext X Y i) := ⟨fun r s z ↦ mul_smul (algebraMap R (R ⧸ I) r) s z⟩

private lemma extZeroQuotientAddEquiv_smul {x : R} {M : Type v} [AddCommGroup M] [Module R M]
    (X : ModuleCat.{v} (R ⧸ Ideal.span {x})) (r : R)
    (α : Ext X (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) 0) :
    (Ext.addEquiv₀.trans ((homQuotientEquiv X).trans Ext.addEquiv₀.symm)) (r • α) =
      r • (Ext.addEquiv₀.trans ((homQuotientEquiv X).trans Ext.addEquiv₀.symm)) α := by
  have hr : r • α = Ideal.Quotient.mk (Ideal.span {x}) r • α := rfl
  obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective X _).2 α
  have hlin : ∀ w : X ⟶ ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M),
      Ext.addEquiv₀ (Ext.mk₀ w) = w := fun w ↦
    (Ext.mk₀_bijective X _).1 (Ext.mk₀_addEquiv₀_apply (Ext.mk₀ w))
  dsimp only [AddEquiv.trans_apply]
  rw [hr, ← Ext.mk₀_smul, hlin, hlin, homQuotientEquiv_smul]
  exact Ext.mk₀_smul r (homQuotientEquiv X u)

private noncomputable def extZeroQuotientEquiv {x : R} {M : Type v} [AddCommGroup M] [Module R M]
    (X : ModuleCat.{v} (R ⧸ Ideal.span {x})) :
    Ext X (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) 0 ≃ₗ[R]
      Ext ((ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).obj X)
        (ModuleCat.of R (QuotSMulTop x M)) 0 :=
  { Ext.addEquiv₀.trans ((homQuotientEquiv X).trans Ext.addEquiv₀.symm) with
    map_smul' := extZeroQuotientAddEquiv_smul X }

private lemma extZeroQuotientEquiv_mk₀ {x : R} {M : Type v} [AddCommGroup M] [Module R M]
    (X : ModuleCat.{v} (R ⧸ Ideal.span {x}))
    (u : X ⟶ ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    extZeroQuotientEquiv X (Ext.mk₀ u) = Ext.mk₀ (homQuotientEquiv X u) :=
  congrArg (fun w ↦ Ext.mk₀ (homQuotientEquiv X w))
    ((Ext.mk₀_bijective X _).1 (Ext.mk₀_addEquiv₀_apply (Ext.mk₀ u)))

private noncomputable def reesPhiZero {x : R} {M : Type v} [AddCommGroup M] [Module R M]
    (hxM : IsSMulRegular M x) (X : ModuleCat.{v} (R ⧸ Ideal.span {x})) :
    Ext X (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) 0 →ₗ[R]
      Ext ((ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).obj X)
        (ModuleCat.of R M) 1 :=
  (Ext.postcompOfLinear (hxM.smulShortComplex_shortExact (M := ModuleCat.of R M)).extClass R
    ((ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).obj X)
    (zero_add 1)).comp (extZeroQuotientEquiv X).toLinearMap

private lemma reesPhiZero_bijective {x : R} {M : Type v} [AddCommGroup M] [Module R M]
    (hxM : IsSMulRegular M x) (X : ModuleCat.{v} (R ⧸ Ideal.span {x})) :
    Function.Bijective (reesPhiZero hxM X) := by
  let F := ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))
  let M₀ := ModuleCat.of R M; let hSE := hxM.smulShortComplex_shortExact (M := M₀)
  have hann := mem_annihilator_restrictScalars_span_singleton x X
  have hHom_sub : Subsingleton (Ext (F.obj X) (M₀.smulShortComplex x).X₂ 0) :=
    (Ext.linearEquiv₀ (R := R)).toEquiv.subsingleton_congr.mpr <|
      subsingleton_of_forall_eq 0 fun f ↦ by
        ext m; refine hxM ?_; have hm := f.hom.map_smul x m
        rw [Module.mem_annihilator.mp hann m, map_zero] at hm
        exact hm.symm.trans (smul_zero x).symm
  suffices hδ : Function.Bijective (Ext.postcompOfLinear hSE.extClass R (F.obj X) (zero_add 1)) from
    hδ.comp (extZeroQuotientEquiv X).bijective
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
    rw [LinearMap.mem_ker, LinearMap.flip_apply, Ext.bilinearCompOfLinear_apply_apply] at hz
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ (F.obj X) hSE z (zero_add 1) hz
    rw [hHom_sub.elim y 0, Ext.zero_comp]
  · have hS : M₀.smulShortComplex x = ShortComplex.mk (x • 𝟙 M₀)
        (ModuleCat.ofHom (x • (⊤ : Submodule R M)).mkQ) (M₀.smulShortComplex x).zero := rfl
    have hkill : Ext.postcompOfLinear (Ext.mk₀ (M₀.smulShortComplex x).f) R (F.obj X)
        (add_zero 1) = 0 := by
      rw [hS]; ext z; dsimp only
      simp only [LinearMap.flip_apply, Ext.bilinearCompOfLinear_apply_apply, LinearMap.zero_apply]
      rw [Ext.mk₀_smul, Ext.comp_smul]; exact Ext.smul_eq_zero_of_mem_annihilator_left hann _
    exact Ext.covariant_sequence_exact₁ (F.obj X) hSE w (by
      simpa only [LinearMap.flip_apply, Ext.bilinearCompOfLinear_apply_apply, LinearMap.zero_apply]
        using LinearMap.congr_fun hkill w) (zero_add 1)

private lemma reesPhiZero_naturality {x : R} {M : Type v} [AddCommGroup M] [Module R M]
    (hxM : IsSMulRegular M x) {X Y : ModuleCat.{v} (R ⧸ Ideal.span {x})} (u : X ⟶ Y)
    (α : Ext Y (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) 0) :
    reesPhiZero hxM X ((Ext.mk₀ u).comp α (zero_add 0)) =
      (Ext.mk₀ ((ModuleCat.restrictScalars.{v, u, u}
        (Ideal.Quotient.mk (Ideal.span {x}))).map u)).comp (reesPhiZero hxM Y α) (zero_add 1) := by
  let hSE := hxM.smulShortComplex_shortExact (M := ModuleCat.of R M)
  obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective Y _).2 α
  have hmap : homQuotientEquiv X (u ≫ v) = (ModuleCat.restrictScalars.{v, u, u}
      (Ideal.Quotient.mk (Ideal.span {x}))).map u ≫ homQuotientEquiv Y v := by
    rw [homQuotientEquiv_apply, homQuotientEquiv_apply, Functor.map_comp, Category.assoc]
  have h0 : ∀ {Z : ModuleCat.{v} (R ⧸ Ideal.span {x})} (w : Z ⟶ _), reesPhiZero hxM Z (Ext.mk₀ w) =
      (Ext.mk₀ (homQuotientEquiv Z w)).comp hSE.extClass (zero_add 1) := fun w ↦ by
    change Ext.postcompOfLinear hSE.extClass R _ (zero_add 1)
      (extZeroQuotientEquiv _ (Ext.mk₀ w)) = _; rw [extZeroQuotientEquiv_mk₀]; rfl
  rw [Ext.mk₀_comp_mk₀, h0, h0, hmap]
  exact (Ext.mk₀_comp_mk₀_assoc
    ((ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).map u)
    (homQuotientEquiv Y v : _ ⟶ ((ModuleCat.of R M).smulShortComplex x).X₃) hSE.extClass).symm

private lemma subsingleton_ext_restrictScalars_of_projective {x : R} (hxR : IsSMulRegular R x)
    (M : ModuleCat.{v} R) (P : ModuleCat.{v} (R ⧸ Ideal.span {x})) [Projective P] (j : ℕ) :
    Subsingleton (Ext ((ModuleCat.restrictScalars.{v, u, u}
      (Ideal.Quotient.mk (Ideal.span {x}))).obj P) M (j + 2)) := by
  have hx_nzd : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_left.mpr fun z hz ↦
    hxR (by change x * z = x * 0; rw [hz, mul_zero])
  have := ModuleCat.hasProjectiveDimensionLT_restrictScalars_of_projective hx_nzd P
  exact HasProjectiveDimensionLT.subsingleton _ 2 (j + 2) (by omega) M

private noncomputable def reesEquivOne {x : R} (hxR : IsSMulRegular R x)
    {M : Type v} [AddCommGroup M] [Module R M] (hxM : IsSMulRegular M x)
    (X : ModuleCat.{v} (R ⧸ Ideal.span {x})) :
    Ext X (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) 1 ≃ₗ[R]
      Ext ((ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).obj X)
        (ModuleCat.of R M) 2 := by
  let I := Ideal.span {x}; let F := ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk I)
  let Qbar := ModuleCat.of (R ⧸ I) (QuotSMulTop x M); let M₀ := ModuleCat.of R M
  let T := X.projectiveShortComplex; have hT : T.ShortExact := X.shortExact_projectiveShortComplex
  have _ : Projective T.X₂ := ModuleCat.projective_of_categoryTheory_projective T.X₂
  let TR := T.map F; have hTR : TR.ShortExact := hT.map_of_exact F
  let α₁ := (Ext.precompOfLinear (Ext.mk₀ T.f) (R ⧸ I) Qbar (zero_add 0)).restrictScalars R
  let β₁ := (Ext.precompOfLinear hT.extClass (R ⧸ I) Qbar (add_comm 1 0)).restrictScalars R
  have hex₁ : Function.Exact α₁ β₁ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.contravariant_sequence_exact₁' hT Qbar 0 1 (add_comm 1 0))
  let α₂ := Ext.precompOfLinear (Ext.mk₀ TR.f) R M₀ (zero_add 1)
  let β₂ := Ext.precompOfLinear hTR.extClass R M₀ (add_comm 1 1)
  have hex₂ : Function.Exact α₂ β₂ := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.contravariant_sequence_exact₁' hTR M₀ 1 2 (add_comm 1 1))
  have hP₂_sub := subsingleton_ext_restrictScalars_of_projective hxR M₀ T.X₂ 0
  let eP := LinearEquiv.ofBijective (reesPhiZero hxM T.X₂) (reesPhiZero_bijective hxM T.X₂)
  let eK := LinearEquiv.ofBijective (reesPhiZero hxM T.X₁) (reesPhiZero_bijective hxM T.X₁)
  have hmap_ker : Submodule.map eK.toLinearMap (LinearMap.ker β₁) = LinearMap.ker β₂ := by
    rw [hex₁.linearMap_ker_eq, hex₂.linearMap_ker_eq]; ext z
    simp only [Submodule.mem_map, LinearMap.mem_range]
    refine ⟨?_, fun ⟨w, hw⟩ ↦ ⟨α₁ (eP.symm w), ⟨eP.symm w, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨eP p, (reesPhiZero_naturality hxM T.f p).symm⟩
    · change reesPhiZero hxM T.X₁ ((Ext.mk₀ T.f).comp (eP.symm w) (zero_add 0)) = _
      rw [reesPhiZero_naturality hxM T.f, show reesPhiZero hxM T.X₂ (eP.symm w) = w from
        eP.apply_symm_apply w, ← hw]; rfl
  exact (β₁.quotKerEquivOfSurjective (precomp_extClass_surjective_of_projective_X₂ Qbar hT 0)).symm
    |>.trans ((Submodule.Quotient.equiv _ _ eK hmap_ker).trans <| β₂.quotKerEquivOfSurjective
      fun y ↦ Ext.contravariant_sequence_exact₃ hTR M₀ y (hP₂_sub.elim _ _) (add_comm 1 1))

/-- **Rees's change-of-rings isomorphism** on `ModuleCat.restrictScalars`:
`Ext_{R/(x)}^i(X, M / x M) ≃ₗ[R] Ext_R^{i+1}(X, M)` for `x` regular on `R` and `M`. -/
noncomputable def reesExtRestrictLinearEquiv {x : R} (hxR : IsSMulRegular R x)
    {M : Type v} [AddCommGroup M] [Module R M] (hxM : IsSMulRegular M x)
    (X : ModuleCat.{v} (R ⧸ Ideal.span {x})) :
    (i : ℕ) → Ext X (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) i ≃ₗ[R]
      Ext ((ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).obj X)
        (ModuleCat.of R M) (i + 1)
  | 0 => LinearEquiv.ofBijective (reesPhiZero hxM X) (reesPhiZero_bijective hxM X)
  | 1 => reesEquivOne hxR hxM X
  | m + 2 =>
    let I := Ideal.span {x}; let F := ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk I)
    let Qbar := ModuleCat.of (R ⧸ I) (QuotSMulTop x M); let M₀ := ModuleCat.of R M
    let T := X.projectiveShortComplex; have hT : T.ShortExact := X.shortExact_projectiveShortComplex
    have _ : Projective T.X₂ := ModuleCat.projective_of_categoryTheory_projective T.X₂
    let TR := T.map F; have hTR : TR.ShortExact := hT.map_of_exact F
    let δ₁ := (Ext.precompOfLinear hT.extClass (R ⧸ I) Qbar (add_comm 1 (m + 1))).restrictScalars R
    have hδ₁_bij : Function.Bijective δ₁ := ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro a ha
      obtain ⟨b, rfl⟩ := Ext.contravariant_sequence_exact₁ hT Qbar a (add_comm 1 (m + 1)) ha
      rw [b.eq_zero_of_projective, Ext.comp_zero],
      precomp_extClass_surjective_of_projective_X₂ Qbar hT (m + 1)⟩
    let δ₂ := Ext.precompOfLinear hTR.extClass R M₀ (add_comm 1 (m + 2))
    have hP_m2 := subsingleton_ext_restrictScalars_of_projective hxR M₀ T.X₂ m
    have hP_m3 := subsingleton_ext_restrictScalars_of_projective hxR M₀ T.X₂ (m + 1)
    have hδ₂_bij : Function.Bijective δ₂ := ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro a ha
      obtain ⟨b, rfl⟩ := Ext.contravariant_sequence_exact₁ hTR M₀ a (add_comm 1 (m + 2)) ha
      rw [hP_m2.elim b 0, Ext.comp_zero],
      fun y ↦ Ext.contravariant_sequence_exact₃ hTR M₀ y (hP_m3.elim _ _) (add_comm 1 (m + 2))⟩
    (LinearEquiv.ofBijective δ₁ hδ₁_bij).symm.trans
      ((reesExtRestrictLinearEquiv hxR hxM T.X₁ (m + 1)).trans (LinearEquiv.ofBijective δ₂ hδ₂_bij))

/-- Action of `reesExtRestrictLinearEquiv` in degree `0` on `Ext.mk₀ u`. -/
@[simp] theorem reesExtRestrictLinearEquiv_zero_mk₀ {x : R} (hxR : IsSMulRegular R x)
    {M : Type v} [AddCommGroup M] [Module R M] (hxM : IsSMulRegular M x)
    (X : ModuleCat.{v} (R ⧸ Ideal.span {x}))
    (u : X ⟶ ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    reesExtRestrictLinearEquiv hxR hxM X 0 (Ext.mk₀ u) =
      (Ext.mk₀ ((ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).map u ≫
        (ModuleCat.restrictScalarsAlgebraMapIso
          (R := R) (S := R ⧸ Ideal.span {x}) (QuotSMulTop x M)).hom)).comp
        (hxM.smulShortComplex_shortExact (M := ModuleCat.of R M)).extClass (zero_add 1) := by
  change Ext.postcompOfLinear _ R _ (zero_add 1) (extZeroQuotientEquiv X (Ext.mk₀ u)) = _
  rw [extZeroQuotientEquiv_mk₀]; rfl

/-- **Rees's change-of-rings isomorphism for `Ext`.** Over any commutative ring `R`, for `x : R`
regular on `R` and `M` and any `(R ⧸ Ideal.span {x})`-module `L`,
`Ext_{R/(x)}^i(L, QuotSMulTop x M) ≃ₗ[R] Ext_R^{i+1}(L, M)`. -/
noncomputable def reesExtLinearEquiv {x : R} (hxR : IsSMulRegular R x)
    {M : Type v} [AddCommGroup M] [Module R M] (hxM : IsSMulRegular M x)
    (L : Type v) [AddCommGroup L] [Module R L] [Module (R ⧸ Ideal.span {x}) L]
    [IsScalarTower R (R ⧸ Ideal.span {x}) L] (i : ℕ) :
    Ext (ModuleCat.of (R ⧸ Ideal.span {x}) L)
        (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) i ≃ₗ[R]
      Ext (ModuleCat.of R L) (ModuleCat.of R M) (i + 1) :=
  (reesExtRestrictLinearEquiv hxR hxM (ModuleCat.of (R ⧸ Ideal.span {x}) L) i).trans
    (((linearExtFunctor R (ModuleCat.{v} R) (i + 1)).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso
        (R := R) (S := R ⧸ Ideal.span {x}) L).symm.op).app (ModuleCat.of R M)).toLinearEquiv

/-- Definitional unfolding of `ModuleCat.reesExtLinearEquiv` via `reesExtRestrictLinearEquiv` and
`ModuleCat.restrictScalarsAlgebraMapIso`. -/
theorem reesExtLinearEquiv_def {x : R} (hxR : IsSMulRegular R x)
    {M : Type v} [AddCommGroup M] [Module R M] (hxM : IsSMulRegular M x)
    (L : Type v) [AddCommGroup L] [Module R L] [Module (R ⧸ Ideal.span {x}) L]
    [IsScalarTower R (R ⧸ Ideal.span {x}) L] (i : ℕ) :
    reesExtLinearEquiv hxR hxM L i =
      (reesExtRestrictLinearEquiv hxR hxM (ModuleCat.of (R ⧸ Ideal.span {x}) L) i).trans
        (((linearExtFunctor R (ModuleCat.{v} R) (i + 1)).mapIso
          (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := R ⧸ Ideal.span {x}) L).symm.op).app
          (ModuleCat.of R M)).toLinearEquiv := by ext; rfl

/-- Action of `reesExtLinearEquiv` in degree `0` on `Ext.mk₀ u`. -/
@[simp] theorem reesExtLinearEquiv_zero_mk₀ {x : R} (hxR : IsSMulRegular R x)
    {M : Type v} [AddCommGroup M] [Module R M] (hxM : IsSMulRegular M x)
    (L : Type v) [AddCommGroup L] [Module R L] [Module (R ⧸ Ideal.span {x}) L]
    [IsScalarTower R (R ⧸ Ideal.span {x}) L]
    (u : ModuleCat.of (R ⧸ Ideal.span {x}) L ⟶
      ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    reesExtLinearEquiv hxR hxM L 0 (Ext.mk₀ u) =
      (Ext.mk₀ ((ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := R ⧸ Ideal.span {x}) L).inv ≫
        (ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).map u ≫
        (ModuleCat.restrictScalarsAlgebraMapIso
          (R := R) (S := R ⧸ Ideal.span {x}) (QuotSMulTop x M)).hom)).comp
        (hxM.smulShortComplex_shortExact (M := ModuleCat.of R M)).extClass (zero_add 1) := by
  let M₀ := ModuleCat.of R M; let hSE := hxM.smulShortComplex_shortExact (M := M₀)
  let f₁ : ModuleCat.of R L ⟶ (ModuleCat.restrictScalars.{v, u, u}
      (Ideal.Quotient.mk (Ideal.span {x}))).obj (ModuleCat.of (R ⧸ Ideal.span {x}) L) :=
    (ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := R ⧸ Ideal.span {x}) L).inv
  let f₂ : (ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).obj
        (ModuleCat.of (R ⧸ Ideal.span {x}) L) ⟶ (M₀.smulShortComplex x).X₃ :=
    (ModuleCat.restrictScalars.{v, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).map u ≫
      (ModuleCat.restrictScalarsAlgebraMapIso
        (R := R) (S := R ⧸ Ideal.span {x}) (QuotSMulTop x M)).hom
  rw [reesExtLinearEquiv_def, LinearEquiv.trans_apply, reesExtRestrictLinearEquiv_zero_mk₀]
  exact Ext.mk₀_comp_mk₀_assoc f₁ f₂ hSE.extClass

/-- Over a commutative ring `R`, for `R`-regular and `M`-regular `x` and an
`(R ⧸ Ideal.span {x})`-module `L`, `Ext_{R/(x)}^i(L, M ⧸ x M)` vanishes if and only if
`Ext_R^{i+1}(L, M)` vanishes. -/
theorem subsingleton_ext_quotSMulTop_quotient_iff {x : R} (hxR : IsSMulRegular R x)
    {M : Type v} [AddCommGroup M] [Module R M] (hxM : IsSMulRegular M x)
    (L : Type v) [AddCommGroup L] [Module R L] [Module (R ⧸ Ideal.span {x}) L]
    [IsScalarTower R (R ⧸ Ideal.span {x}) L] (i : ℕ) :
    Subsingleton (Ext (ModuleCat.of (R ⧸ Ideal.span {x}) L)
      (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) i) ↔
      Subsingleton (Ext (ModuleCat.of R L) (ModuleCat.of R M) (i + 1)) :=
  (reesExtLinearEquiv hxR hxM L i).toEquiv.subsingleton_congr
end ReesChangeOfRings
end ModuleCat
namespace QuotSMulTop
/-- Over any commutative ring `R` and `x : R`, `QuotSMulTop x R` (`R ⧸ x • ⊤`) is canonically
`(R ⧸ Ideal.span {x})`-linearly equivalent to `R ⧸ Ideal.span {x}`. -/
def selfQuotientLinearEquiv {R : Type u} [CommRing R] (x : R) :
    QuotSMulTop x R ≃ₗ[R ⧸ Ideal.span {x}] (R ⧸ Ideal.span {x}) :=
  let hsmul : x • (⊤ : Submodule R R) = Ideal.span {x} := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  { Submodule.quotEquivOfEq _ _ hsmul with
    map_smul' s q := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
      induction q using Submodule.Quotient.induction_on with | H a => ?_
      rw [RingHom.id_apply, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, algebraMap_smul]
      exact (Submodule.quotEquivOfEq _ _ hsmul).map_smul r (Submodule.Quotient.mk a) }

/-- Underlying `R`-linear equivalence of `QuotSMulTop.selfQuotientLinearEquiv`. -/
theorem selfQuotientLinearEquiv_def {R : Type u} [CommRing R] (x : R) :
    (selfQuotientLinearEquiv x).restrictScalars R =
      Submodule.quotEquivOfEq (x • (⊤ : Submodule R R)) (Ideal.span {x}) (by
        rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]) := by
  ext; rfl

/-- `selfQuotientLinearEquiv x` sends the class of `r` in `R ⧸ x • ⊤` to its class in
`R ⧸ Ideal.span {x}`. -/
@[simp, grind =] theorem selfQuotientLinearEquiv_apply_mk {R : Type u} [CommRing R] (x r : R) :
    selfQuotientLinearEquiv x (Ideal.Quotient.mk (x • ⊤) r) =
      Ideal.Quotient.mk (Ideal.span {x}) r := by rw [selfQuotientLinearEquiv]; rfl

/-- `(selfQuotientLinearEquiv x).symm` sends the class of `r` in `R ⧸ Ideal.span {x}` to its
class in `R ⧸ x • ⊤`. -/
@[simp, grind =] theorem selfQuotientLinearEquiv_symm_apply_mk {R : Type u} [CommRing R] (x r : R) :
    (selfQuotientLinearEquiv x).symm (Ideal.Quotient.mk (Ideal.span {x}) r) =
      Ideal.Quotient.mk (x • ⊤) r := by rw [selfQuotientLinearEquiv]; rfl
end QuotSMulTop
namespace ModuleCat
section ReesChangeOfRingsSelf
variable {R : Type u} [CommRing R]
/-- Specialization of `ModuleCat.reesExtLinearEquiv` to `M = R`:
`Ext_{R/(x)}^i(L, R ⧸ (x)) ≃ₗ[R] Ext_R^{i+1}(L, R)` for `R`-regular `x` and an
`(R ⧸ Ideal.span {x})`-module `L`. -/
noncomputable def reesExtQuotientRingLinearEquiv {x : R} (hxR : IsSMulRegular R x)
    (L : Type u) [AddCommGroup L] [Module R L] [Module (R ⧸ Ideal.span {x}) L]
    [IsScalarTower R (R ⧸ Ideal.span {x}) L] (i : ℕ) :
    Ext (ModuleCat.of (R ⧸ Ideal.span {x}) L)
        (ModuleCat.of (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})) i ≃ₗ[R]
      Ext (ModuleCat.of R L) (ModuleCat.of R R) (i + 1) :=
  (LinearEquiv.restrictScalars R (M := Ext _ _ i) (M₂ := Ext _ _ i)
    (((linearExtFunctorObj (R ⧸ Ideal.span {x}) (ModuleCat.of (R ⧸ Ideal.span {x}) L) i).mapIso
      (QuotSMulTop.selfQuotientLinearEquiv x).symm.toModuleIso).toLinearEquiv)).trans
    (reesExtLinearEquiv hxR hxR L i)

/-- Definitional unfolding of `ModuleCat.reesExtQuotientRingLinearEquiv` via
`QuotSMulTop.selfQuotientLinearEquiv` and `ModuleCat.reesExtLinearEquiv`. -/
theorem reesExtQuotientRingLinearEquiv_def {x : R} (hxR : IsSMulRegular R x)
    (L : Type u) [AddCommGroup L] [Module R L] [Module (R ⧸ Ideal.span {x}) L]
    [IsScalarTower R (R ⧸ Ideal.span {x}) L] (i : ℕ) :
    reesExtQuotientRingLinearEquiv hxR L i =
      (LinearEquiv.restrictScalars R (M := Ext _ _ i) (M₂ := Ext _ _ i)
        (((linearExtFunctorObj (R ⧸ Ideal.span {x}) (ModuleCat.of (R ⧸ Ideal.span {x}) L) i).mapIso
          (QuotSMulTop.selfQuotientLinearEquiv x).symm.toModuleIso).toLinearEquiv)).trans
        (reesExtLinearEquiv hxR hxR L i) := by ext; rfl

/-- Action of `reesExtQuotientRingLinearEquiv` in degree `0` on `Ext.mk₀ u`. -/
@[simp] theorem reesExtQuotientRingLinearEquiv_zero_mk₀ {x : R} (hxR : IsSMulRegular R x)
    (L : Type u) [AddCommGroup L] [Module R L] [Module (R ⧸ Ideal.span {x}) L]
    [IsScalarTower R (R ⧸ Ideal.span {x}) L]
    (u : ModuleCat.of (R ⧸ Ideal.span {x}) L ⟶
      ModuleCat.of (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})) :
    reesExtQuotientRingLinearEquiv hxR L 0 (Ext.mk₀ u) =
      (Ext.mk₀ ((ModuleCat.restrictScalarsAlgebraMapIso (R := R) (S := R ⧸ Ideal.span {x}) L).inv ≫
        (ModuleCat.restrictScalars.{u, u, u} (Ideal.Quotient.mk (Ideal.span {x}))).map
          (u ≫ (QuotSMulTop.selfQuotientLinearEquiv x).symm.toModuleIso.hom) ≫
        (ModuleCat.restrictScalarsAlgebraMapIso
          (R := R) (S := R ⧸ Ideal.span {x}) (QuotSMulTop x R)).hom)).comp
        (hxR.smulShortComplex_shortExact (M := ModuleCat.of R R)).extClass (zero_add 1) := by
  rw [reesExtQuotientRingLinearEquiv_def, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply]
  have h0 : (((linearExtFunctorObj (R ⧸ Ideal.span {x}) (ModuleCat.of (R ⧸ Ideal.span {x}) L)
      0).mapIso (QuotSMulTop.selfQuotientLinearEquiv x).symm.toModuleIso).toLinearEquiv)
      (Ext.mk₀ u) = Ext.mk₀ (u ≫ (QuotSMulTop.selfQuotientLinearEquiv x).symm.toModuleIso.hom) :=
    Ext.mk₀_comp_mk₀ u (QuotSMulTop.selfQuotientLinearEquiv x).symm.toModuleIso.hom
  rw [h0, reesExtLinearEquiv_zero_mk₀]
end ReesChangeOfRingsSelf
end ModuleCat
namespace IsLocalRing
section LocalReesShift
variable {R : Type u} [CommRing R] [IsLocalRing R]
/-- Quotienting a local ring `(R, 𝔪)` by `(x)` for `x ∈ 𝔪` yields a local ring. -/
theorem isLocalRing_quotient_span_singleton {x : R} (hx : x ∈ maximalIdeal R) :
    IsLocalRing (R ⧸ Ideal.span {x}) := by
  have : Nontrivial (R ⧸ Ideal.span {x}) := Submodule.Quotient.nontrivial_iff.mpr fun htop ↦
    notMem_maximalIdeal.mpr (Ideal.span_singleton_eq_top.mp htop) hx
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
section ModuleShift
variable [Small.{v} R] [IsNoetherianRing R]
/-- **Rees shift for local Bass numbers**: over Noetherian local `(R, 𝔪)` with `x : R` regular on
`R` and finite `M` and `[IsLocalRing (R ⧸ Ideal.span {x})]`,
`bassNumber i (QuotSMulTop x M) = bassNumber (i + 1) M`. -/
theorem bassNumber_quotSMulTop_quotient {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (hxR : IsSMulRegular R x) {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hxM : IsSMulRegular M x) (i : ℕ) :
    bassNumber i (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) =
      bassNumber (i + 1) (ModuleCat.of R M) := by
  have _ := isNoetherianRing_of_surjective R (R ⧸ Ideal.span {x}) _ Ideal.Quotient.mk_surjective
  have _ := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x M)
  have _ : Module.Finite (R ⧸ Ideal.span {x})
      (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) := ‹_›
  have hcomap : (maximalIdeal (R ⧸ Ideal.span {x})).comap (Ideal.Quotient.mk (Ideal.span {x})) =
      maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  let φ := (residue (R ⧸ Ideal.span {x})).comp (Ideal.Quotient.mk (Ideal.span {x}))
  have hφ_surj : Function.Surjective φ := residue_surjective.comp Ideal.Quotient.mk_surjective
  have hφ_ker : RingHom.ker φ = maximalIdeal R := by rw [← RingHom.comap_ker, ker_residue, hcomap]
  let eRes : ResidueField R ≃+* ResidueField (R ⧸ Ideal.span {x}) :=
    (Ideal.quotientEquivAlgOfEq R hφ_ker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hφ_surj)
  have _ : IsScalarTower R (R ⧸ Ideal.span {x})
      (Shrink.{v} ((R ⧸ Ideal.span {x}) ⧸ maximalIdeal (R ⧸ Ideal.span {x}))) :=
    (equivShrink _).symm.isScalarTower R (R ⧸ Ideal.span {x})
  let qR := TauCeti.quotientEquivResidueField (maximalIdeal.isMaximal R)
  let qBar := TauCeti.quotientEquivResidueField (maximalIdeal.isMaximal (R ⧸ Ideal.span {x}))
  let eMid : ((R ⧸ Ideal.span {x}) ⧸ maximalIdeal (R ⧸ Ideal.span {x})) ≃ₗ[R]
      (R ⧸ maximalIdeal R) :=
    { toFun y := qR.symm (eRes.symm (qBar y)), invFun z := qBar.symm (eRes (qR z)),
      left_inv _ := by simp [qR, qBar], right_inv _ := by simp [qR, qBar], map_add' _ _ := by simp,
      map_smul' r y := by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        have hr_bar : r • Ideal.Quotient.mk (maximalIdeal (R ⧸ Ideal.span {x}))
            (Ideal.Quotient.mk (Ideal.span {x}) a) =
            Ideal.Quotient.mk (maximalIdeal (R ⧸ Ideal.span {x}))
              (Ideal.Quotient.mk (Ideal.span {x}) (r * a)) := by
          change Ideal.Quotient.mk (Ideal.span {x}) r •
              Ideal.Quotient.mk (maximalIdeal (R ⧸ Ideal.span {x}))
                (Ideal.Quotient.mk (Ideal.span {x}) a) = _
          rw [← Ideal.Quotient.algebraMap_eq, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
            ← map_mul, ← map_mul]
        have hsymm : ∀ c : R, eRes.symm (φ c) = residue R c := fun c ↦
          eRes.injective (by rw [eRes.apply_symm_apply]; rfl)
        rw [RingHom.id_apply, hr_bar]
        simp only [qBar, TauCeti.quotientEquivResidueField_mk]
        change qR.symm (eRes.symm (φ (r * a))) = r • qR.symm (eRes.symm (φ a))
        rw [hsymm (r * a), hsymm a, ← map_smul, map_mul, Algebra.smul_def,
          ResidueField.algebraMap_eq] }
  let eL_R := ((Shrink.linearEquiv.{v, u} (R ⧸ Ideal.span {x})
      ((R ⧸ Ideal.span {x}) ⧸ maximalIdeal (R ⧸ Ideal.span {x}))).restrictScalars R).trans
      (eMid.trans (Shrink.linearEquiv.{v, u} R (R ⧸ maximalIdeal R)).symm)
  let eExtR : Ext (ModuleCat.of (R ⧸ Ideal.span {x})
        (Shrink.{v} ((R ⧸ Ideal.span {x}) ⧸ maximalIdeal (R ⧸ Ideal.span {x}))))
        (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) i ≃ₗ[R]
      Ext (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) (ModuleCat.of R M) (i + 1) :=
    (ModuleCat.reesExtLinearEquiv hxR hxM
      (Shrink.{v} ((R ⧸ Ideal.span {x}) ⧸ maximalIdeal (R ⧸ Ideal.span {x}))) i).trans
      (((linearExtFunctor R (ModuleCat.{v} R) (i + 1)).mapIso eL_R.symm.toModuleIso.op).app
        (ModuleCat.of R M)).toLinearEquiv
  have hrank := lift_rank_eq_of_equiv_equiv eRes eExtR.symm.toAddEquiv eRes.bijective fun c v ↦ by
    obtain ⟨r, rfl⟩ := residue_surjective c; exact eExtR.symm.map_smul r v
  simpa [bassNumber_def, Module.finrank] using (congrArg Cardinal.toNat hrank).symm

/-- **Rees shift for injective dimension**: over Noetherian local `(R, 𝔪)` with `x ∈ 𝔪` regular on
`R` and finite `M`, `injectiveDimension (QuotSMulTop x M) + 1 = injectiveDimension M`. -/
theorem injectiveDimension_quotSMulTop_quotient_add_one {x : R} (hx : x ∈ maximalIdeal R)
    (hxR : IsSMulRegular R x)
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] (hxM : IsSMulRegular M x) :
    injectiveDimension (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) + 1 =
      injectiveDimension (ModuleCat.of R M) := by
  let Rbar := R ⧸ Ideal.span {x}; let _ : IsLocalRing Rbar := isLocalRing_quotient_span_singleton hx
  let Q := ModuleCat.of Rbar (QuotSMulTop x M)
  let M₀ := ModuleCat.of R M
  have _ := isNoetherianRing_of_surjective R Rbar _ Ideal.Quotient.mk_surjective
  have _ := Module.Finite.of_restrictScalars_finite R Rbar (QuotSMulTop x M)
  have _ : Module.Finite Rbar Q := ‹_›
  have hsub_iff : Subsingleton (QuotSMulTop x M) ↔ Subsingleton M :=
    ⟨fun h ↦ not_nontrivial_iff_subsingleton.mp fun _ ↦
      Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
        (((Ideal.span_singleton_le_iff_mem _).mpr hx).trans (maximalIdeal_le_jacobson _))
        ((Submodule.ideal_span_singleton_smul x (⊤ : Submodule R M)).trans
          (Submodule.Quotient.subsingleton_iff.mp h)).symm,
      fun _ ↦ Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)⟩
  refine eq_of_forall_ge_iff fun d ↦ ?_
  cases d with
  | bot =>
    have hadd_bot : injectiveDimension Q + 1 ≤ ⊥ ↔ injectiveDimension Q ≤ ⊥ := by
      cases injectiveDimension Q <;> simp [← WithBot.coe_one, ← WithBot.coe_add]
    rw [hadd_bot, le_bot_iff, le_bot_iff, injectiveDimension_eq_bot_iff,
      injectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton,
      ModuleCat.isZero_iff_subsingleton]; exact hsub_iff
  | coe e =>
    cases e with
    | top => change injectiveDimension Q + 1 ≤ ⊤ ↔ injectiveDimension M₀ ≤ ⊤; simp
    | coe n =>
      cases n with
      | zero =>
        change injectiveDimension Q + 1 ≤ 0 ↔ injectiveDimension M₀ ≤ (0 : ℕ)
        rw [ENat.WithBot.add_one_le_zero_iff, injectiveDimension_eq_bot_iff,
          ModuleCat.isZero_iff_subsingleton, hsub_iff,
          injectiveDimension_le_natCast_iff_forall_bassNumber_eq_zero]
        refine ⟨fun hsub _ _ ↦ @bassNumber_of_subsingleton _ _ _ _ _ M₀ hsub, fun hvan ↦ ?_⟩
        refine hsub_iff.mp ((IsLocalRing.depth_eq_top_iff Q).mp ?_)
        rw [depth_eq_sSup_bassNumber_eq_zero]; refine csSup_eq_top_of_top_mem fun i _ ↦ ?_
        rw [bassNumber_quotSMulTop_quotient hxR hxM i]; exact hvan (i + 1) (Nat.succ_pos i)
      | succ k =>
        change injectiveDimension Q + 1 ≤ (k : WithBot ℕ∞) + 1 ↔
          injectiveDimension M₀ ≤ ((k + 1 : ℕ) : WithBot ℕ∞)
        rw [ENat.WithBot.add_le_add_one_right_iff,
          injectiveDimension_le_natCast_iff_forall_bassNumber_eq_zero,
          injectiveDimension_le_natCast_iff_forall_bassNumber_eq_zero]
        refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          rw [← bassNumber_quotSMulTop_quotient hxR hxM i]; exact h i (by omega)
        · rw [bassNumber_quotSMulTop_quotient hxR hxM i]; exact h (i + 1) (by omega)
end ModuleShift
section RingShift
variable [IsNoetherianRing R]
/-- Ring specialization of `IsLocalRing.bassNumber_quotSMulTop_quotient` (`M = R`). -/
theorem bassNumber_quotient_span_singleton {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (hxR : IsSMulRegular R x) (i : ℕ) :
    bassNumber i (ModuleCat.of (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})) =
      bassNumber (i + 1) (ModuleCat.of R R) := by
  rw [← bassNumber_eq_of_linearEquiv i (QuotSMulTop.selfQuotientLinearEquiv x),
    bassNumber_quotSMulTop_quotient hxR hxR i]

/-- Ring specialization of `IsLocalRing.injectiveDimension_quotSMulTop_quotient_add_one`. -/
theorem injectiveDimension_quotient_span_singleton_add_one {x : R} (hx : x ∈ maximalIdeal R)
    (hxR : IsSMulRegular R x) :
    injectiveDimension (ModuleCat.of (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})) + 1 =
      injectiveDimension (ModuleCat.of R R) := by
  rw [← ModuleCat.injectiveDimension_eq_of_linearEquiv
    (M := ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x R))
    (N := ModuleCat.of (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x}))
    (QuotSMulTop.selfQuotientLinearEquiv x),
    injectiveDimension_quotSMulTop_quotient_add_one hx hxR hxR]
end RingShift
end LocalReesShift
end IsLocalRing
/-- Over a Noetherian commutative ring `R`, `TauCeti.IsIwanagaGorenstein R` holds if and only if
`injectiveDimension (ModuleCat.of R R) ≠ ⊤`. -/
theorem CommRing.isIwanagaGorenstein_iff_injectiveDimension_ne_top {R : Type u} [CommRing R]
    [IsNoetherianRing R] :
    TauCeti.IsIwanagaGorenstein R ↔ injectiveDimension (ModuleCat.of R R) ≠ ⊤ := by
  rw [injectiveDimension_ne_top_iff]
  let eR : Rᵐᵒᵖ ≃+* R := { MulOpposite.opAddEquiv.symm with
    map_mul' x y := mul_comm (MulOpposite.unop y) (MulOpposite.unop x) }
  have _ := RingHomInvPair.of_ringEquiv eR; have _ := RingHomInvPair.of_ringEquiv_symm eR
  let eMod : (ModuleCat.of Rᵐᵒᵖ R) ≃ₛₗ[RingHomClass.toRingHom eR] (ModuleCat.of R R) :=
    { toFun r := r, invFun r := r, left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl,
      map_smul' c r := by change (r * MulOpposite.unop c : R) = _; exact mul_comm r _ }
  refine ⟨fun h ↦ h.exists_hasInjectiveDimensionLE, fun ⟨n, hn⟩ ↦
    { isNoetherianRing := inferInstance,
      isNoetherianRing_op := isNoetherianRing_of_ringEquiv R eR.symm,
      exists_hasInjectiveDimensionLE := ⟨n, hn⟩, exists_hasInjectiveDimensionLE_op :=
        ⟨n, (ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv eR eMod n).mpr hn⟩ }⟩
namespace IsLocalRing
section BassGorenstein
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
/-- Every Noetherian local ring `R` has natural Krull dimension `ringKrullDim R = (d : ℕ)`. -/
theorem exists_ringKrullDim_eq_natCast : ∃ d : ℕ, ringKrullDim R = d := by
  obtain ⟨d, hd⟩ := Module.exists_supportDim_eq_natCast (R := R) (M := R)
  exact ⟨d, (Module.supportDim_self_eq_ringKrullDim R).symm.trans hd⟩

private noncomputable def localizedQuotientMaximalEquiv {A : Type u} [CommRing A] (p : Ideal A)
    [p.IsPrime] : LocalizedModule p.primeCompl (A ⧸ p) ≃ₗ[Localization.AtPrime p]
      (Localization.AtPrime p ⧸ maximalIdeal (Localization.AtPrime p)) := by
  let eR : LocalizedModule p.primeCompl A ≃ₗ[Localization.AtPrime p] Localization.AtPrime p :=
    LocalizedModule.equivLocalization p.primeCompl
  have hmap : Submodule.map eR.toLinearMap (p.localized p.primeCompl) =
      maximalIdeal (Localization.AtPrime p) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; ext z
    simp only [Submodule.mem_map, Submodule.localized, Submodule.mem_localized',
      LinearEquiv.coe_toLinearMap]
    refine ⟨by rintro ⟨_, ⟨a, ha, s, rfl⟩, rfl⟩
               rw [(IsLocalizedModule.mk_eq_mk' s a).symm, LocalizedModule.equivLocalization_mk,
                 Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
               exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha), fun hz ↦ ?_⟩
    obtain ⟨⟨a, s⟩, hz_eq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff p.primeCompl (Localization.AtPrime p)).mp hz
    refine ⟨LocalizedModule.mk (a : A) s, ⟨a, a.property, s,
        (IsLocalizedModule.mk_eq_mk' s _).symm⟩, ?_⟩
    rw [LocalizedModule.equivLocalization_mk, Localization.mk_eq_mk',
      IsLocalization.mk'_eq_iff_eq_mul]; exact hz_eq.symm
  exact (localizedQuotientEquiv p.primeCompl p).symm.trans (Submodule.Quotient.equiv _ _ eR hmap)

/-- Over a Noetherian local ring `(R, 𝔪)` of finite self-injective dimension, every `p < 𝔪`
satisfies `injectiveDimension (Localization.AtPrime p) + 1 ≤ injectiveDimension R`. -/
theorem injectiveDimension_localization_add_one_le
    (hfin : injectiveDimension (ModuleCat.of R R) ≠ ⊤) {p : Ideal R} [hp : p.IsPrime]
    (hlt : p < maximalIdeal R) :
    injectiveDimension (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) + 1 ≤
      injectiveDimension (ModuleCat.of R R) := by
  let R₀ := ModuleCat.of R R; let Rp := Localization.AtPrime p; let Rp₀ := ModuleCat.of Rp Rp
  obtain ⟨r, ⟨hr, _, _⟩, _⟩ := existsUnique_injectiveDimension_eq_natCast R₀ hfin
  let eRp : R₀.localizedModule p.primeCompl ≃ₗ[Rp] Rp :=
    (Shrink.linearEquiv Rp (LocalizedModule p.primeCompl R)).trans
      (LocalizedModule.equivLocalization p.primeCompl)
  have hid_le : injectiveDimension Rp₀ ≤ (r : ℕ) := by
    rw [← ModuleCat.injectiveDimension_eq_of_linearEquiv eRp, ← hr]
    exact ModuleCat.injectiveDimension_le_injectiveDimension_of_isLocalizedModule p.primeCompl R₀
  have hRp_fin : injectiveDimension Rp₀ ≠ ⊤ := fun htop ↦
    ENat.natCast_ne_top r (WithBot.coe_eq_coe.mp (top_le_iff.mp (htop ▸ hid_le)))
  obtain ⟨s, ⟨hs, hbs_ne, _⟩, _⟩ := existsUnique_injectiveDimension_eq_natCast Rp₀ hRp_fin
  let N := ModuleCat.of R (R ⧸ p)
  let eNp : N.localizedModule p.primeCompl ≃ₗ[Rp] Shrink.{u} (Rp ⧸ maximalIdeal Rp) :=
    ((Shrink.linearEquiv Rp (LocalizedModule p.primeCompl (R ⧸ p))).trans
      (localizedQuotientMaximalEquiv p)).trans (Shrink.linearEquiv Rp (Rp ⧸ maximalIdeal Rp)).symm
  have _ : Nontrivial (Ext (N.localizedModule p.primeCompl) (R₀.localizedModule p.primeCompl) s) :=
    ((((linearExtFunctor Rp (ModuleCat.{u} Rp) s).mapIso eNp.toModuleIso.op).app Rp₀).toLinearEquiv
      |>.trans (((linearExtFunctorObj Rp (N.localizedModule p.primeCompl) s).mapIso
        eRp.toModuleIso).toLinearEquiv).symm).toEquiv.nontrivial_congr.mp
      ((bassNumber_ne_zero_iff s Rp₀).mp hbs_ne)
  have _ : Nontrivial (Ext N R₀ s) := not_subsingleton_iff_nontrivial.mp fun hsub ↦ by
    have := ModuleCat.subsingleton_ext_localizedModule_of_subsingleton p.primeCompl hsub
    exact false_of_nontrivial_of_subsingleton
      (Ext (N.localizedModule p.primeCompl) (R₀.localizedModule p.primeCompl) s)
  obtain ⟨y, hy_max, hy_notp⟩ := exists_mem_notMem_of_lt hlt
  have hreg_y : IsSMulRegular (R ⧸ p) y := fun a b hab ↦ by
    obtain ⟨ra, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨rb, rfl⟩ := Ideal.Quotient.mk_surjective b; dsimp only at hab
    rw [← Ideal.Quotient.algebraMap_eq, Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq, ← mul_sub] at hab
    exact Ideal.Quotient.eq.mpr ((hp.mem_or_mem hab).resolve_left hy_notp)
  have h1_depth : 1 ≤ depth N :=
    ((maximalIdeal R).one_le_depth_iff_exists_isSMulRegular N).mpr ⟨y, hy_max, hreg_y⟩
  have hN_ntr : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp
    (mt (IsLocalRing.depth_eq_top_iff N).mp (not_subsingleton_iff_nontrivial.mpr hN_ntr))
  have ht1 : 1 ≤ t := by rw [ht.symm] at h1_depth; exact_mod_cast h1_depth
  obtain ⟨_, hvan, _⟩ := ischebeck R₀ N hr ht.symm
  have hs_le : s ≤ r - t := le_of_not_gt fun hgt ↦ by
    have := hvan s hgt; exact false_of_nontrivial_of_subsingleton (Ext N R₀ s)
  rw [hs, hr]; change ((s + 1 : ℕ) : WithBot ℕ∞) ≤ ((r : ℕ) : WithBot ℕ∞); norm_cast; omega

/-- Over any Noetherian local ring `R`, `ringKrullDim R ≤ injectiveDimension (ModuleCat.of R R)`. -/
theorem ringKrullDim_le_injectiveDimension_self :
    ringKrullDim R ≤ injectiveDimension (ModuleCat.of R R) := by
  by_cases hfin : injectiveDimension (ModuleCat.of R R) = ⊤
  · rw [hfin]; exact le_top
  suffices hchain : ∀ (m : ℕ) {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      injectiveDimension (ModuleCat.of A A) ≠ ⊤ → ∀ c : LTSeries (PrimeSpectrum A),
        c.length = m → (m : WithBot ℕ∞) ≤ injectiveDimension (ModuleCat.of A A) by
    rw [ringKrullDim, Order.krullDim]; exact iSup_le fun c ↦ hchain c.length hfin c rfl
  intro m; induction m with
  | zero =>
    intro A _ _ _ _ _ _; rw [Nat.cast_zero, injectiveDimension_ge_zero_iff,
      ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]; infer_instance
  | succ m ih =>
    intro A _ _ _ hfinA c hlen
    let idx_m : Fin c.length := ⟨m, by omega⟩; let p : PrimeSpectrum A := c (Fin.castSucc idx_m)
    have hsucc_eq_last : idx_m.succ = Fin.last c.length := by ext; simp [idx_m, hlen]
    have hp_lt_max : p.asIdeal < maximalIdeal A := lt_of_lt_of_le
      (by change p < c (Fin.last c.length); rw [← hsucc_eq_last]; exact c.step idx_m)
      (le_maximalIdeal c.last.isPrime.ne_top)
    have hdrop := injectiveDimension_localization_add_one_le (R := A) hfinA hp_lt_max
    let Ap := Localization.AtPrime p.asIdeal
    have hfinAp : injectiveDimension (ModuleCat.of Ap Ap) ≠ ⊤ := fun htop ↦ by
      have htop1 : injectiveDimension (ModuleCat.of Ap Ap) + 1 = ⊤ := by rw [htop]; rfl
      exact hfinA (top_le_iff.mp (htop1 ▸ hdrop))
    let oiso := IsLocalization.orderIsoOfPrime p.asIdeal.primeCompl Ap
    let idx_of (j : Fin (m + 1)) : Fin (c.length + 1) := ⟨j.val, by omega⟩
    let qA (j : Fin (m + 1)) :
        {q : Ideal A // q.IsPrime ∧ Disjoint (p.asIdeal.primeCompl : Set A) q} :=
      ⟨(c (idx_of j)).asIdeal, (c (idx_of j)).isPrime, Set.disjoint_left.mpr fun _ ha_compl ha_j ↦
        ha_compl (c.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp j.isLt)) ha_j)⟩
    let cAp : LTSeries (PrimeSpectrum Ap) :=
      { length := m, toFun j := ⟨(oiso.symm (qA j)).val, (oiso.symm (qA j)).property⟩,
        step j := oiso.symm.lt_iff_lt.mpr
          (c.step ⟨j.val, by omega⟩ : qA (Fin.castSucc j) < qA j.succ) }
    exact (ENat.WithBot.add_le_add_one_right_iff.mpr (ih hfinAp cAp rfl)).trans hdrop

private lemma bassNumber_self_eq_one_of_injectiveDimension_eq_zero {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] (h0 : injectiveDimension (ModuleCat.of A A) = (0 : ℕ)) :
    bassNumber 0 (ModuleCat.of A A) = 1 := by
  have h1_le : 1 ≤ Module.finrank (ResidueField A) (TauCeti.socle A A) := by
    rw [← bassNumber_zero_eq_finrank_socle (ModuleCat.of A A)]
    exact Nat.pos_of_ne_zero (bassNumber_ne_zero_of_injectiveDimension_eq_natCast _ h0)
  have hBaer : Module.Baer A A := Module.Baer.iff_injective.mpr
    ((Module.injective_iff_injective_object A A).mpr
      ((injective_iff_hasInjectiveDimensionLE_zero (ModuleCat.of A A)).mpr
        ((injectiveDimension_le_iff _ 0).mp h0.le)))
  have _ : Nontrivial (TauCeti.socle A A) :=
    (Module.finrank_pos_iff (R := ResidueField A)).mp h1_le
  obtain ⟨⟨x, hx_soc⟩, hx_ne⟩ := exists_ne (0 : TauCeti.socle A A)
  have hx0 : x ≠ 0 := fun h ↦ hx_ne (Subtype.ext h)
  have hspan : Submodule.span (ResidueField A) {(⟨x, hx_soc⟩ : TauCeti.socle A A)} = ⊤ := by
    rw [eq_top_iff]; rintro ⟨y, hy_soc⟩ _
    let φx := LinearMap.toSpanSingleton A A x; let φy := LinearMap.toSpanSingleton A A y
    have hker : LinearMap.ker φx ≤ LinearMap.ker φy := fun r hr ↦ by
      simp only [LinearMap.mem_ker, φx, φy, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hr ⊢
      by_contra hny
      have hrm : r ∈ maximalIdeal A := by_contra fun hnot ↦ by
        obtain ⟨u, hu⟩ := notMem_maximalIdeal.mp hnot
        exact hx0 (by calc x = ↑u⁻¹ * (r * x) := by rw [← hu]; simp
          _ = 0 := by rw [hr, mul_zero])
      have hy0 : r • (⟨y, hy_soc⟩ : TauCeti.socle A A) = 0 := by
        rw [← TauCeti.residue_smul_socle, (residue_eq_zero_iff r).mpr hrm, zero_smul]
      exact hny (congrArg Subtype.val hy0)
    let ψ := (Submodule.liftQ (LinearMap.ker φx) φy hker).comp φx.quotKerEquivRange.symm.toLinearMap
    obtain ⟨g', hg'⟩ := hBaer (LinearMap.range φx) ψ
    have hx_mem : x ∈ LinearMap.range φx := ⟨1, one_smul A x⟩
    have hψx : ψ ⟨x, hx_mem⟩ = y := by
      have h1 : φx.quotKerEquivRange (Submodule.Quotient.mk 1) = ⟨x, hx_mem⟩ :=
        Subtype.ext ((LinearMap.quotKerEquivRange_apply_mk φx 1).trans (one_smul A x))
      rw [← h1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      exact (Submodule.liftQ_apply _ _ 1).trans (one_smul A y)
    refine Submodule.mem_span_singleton.mpr ⟨residue A (g' 1), Subtype.ext ?_⟩
    rw [TauCeti.residue_smul_socle]; change g' 1 * x = y
    calc g' 1 * x = g' (x • 1) := by rw [mul_comm, g'.map_smul, smul_eq_mul]
      _ = y := by rw [smul_eq_mul, mul_one, hg' x hx_mem, hψx]
  rw [bassNumber_zero_eq_finrank_socle]; change Module.finrank (ResidueField A) _ = 1
  rw [← (Submodule.topEquiv (R := ResidueField A) (M := TauCeti.socle A A)).finrank_eq, ← hspan,
    finrank_span_singleton hx_ne]

private lemma bassNumber_self_eq_one_of_injectiveDimension_eq_natCast :
    ∀ (k : ℕ) {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      injectiveDimension (ModuleCat.of A A) = k → bassNumber k (ModuleCat.of A A) = 1
  | 0, _, _, _, _, h0 => bassNumber_self_eq_one_of_injectiveDimension_eq_zero h0
  | k + 1, A, _, _, _, hk1 => by
    have hfin : injectiveDimension (ModuleCat.of A A) ≠ ⊤ := fun htop ↦
      ENat.natCast_ne_top (k + 1) (WithBot.coe_eq_coe.mp (hk1.symm.trans htop))
    have hdepth := (injectiveDimension_eq_depth_self (ModuleCat.of A A) hfin).symm.trans hk1
    have h1_le : 1 ≤ (maximalIdeal A).depth (ModuleCat.of A A) := by
      change 1 ≤ depth (ModuleCat.of A A); rw [WithBot.coe_eq_coe.mp hdepth]
      exact_mod_cast k.succ_pos
    obtain ⟨x, hx, hxA⟩ :=
      ((maximalIdeal A).one_le_depth_iff_exists_isSMulRegular (ModuleCat.of A A)).mp h1_le
    let _ := isLocalRing_quotient_span_singleton hx
    have _ := isNoetherianRing_of_surjective A (A ⧸ Ideal.span {x}) _ Ideal.Quotient.mk_surjective
    have hshift : injectiveDimension (ModuleCat.of (A ⧸ Ideal.span {x}) (A ⧸ Ideal.span {x})) + 1 =
        (k : WithBot ℕ∞) + 1 :=
      (injectiveDimension_quotient_span_singleton_add_one hx hxA).trans hk1
    rw [← bassNumber_quotient_span_singleton hxA k]
    exact bassNumber_self_eq_one_of_injectiveDimension_eq_natCast k
      (ENat.WithBot.add_one_cancel.mp hshift)

private lemma isIwanagaGorenstein_of_krullDim_zero_of_type_one {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] (hd0 : ringKrullDim A = (0 : ℕ))
    (htype : moduleType (ModuleCat.of A A) = 1) : TauCeti.IsIwanagaGorenstein A := by
  have _ : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr hd0.le
  have _ : IsArtinianRing A := _root_.isArtinianRing_iff_krullDimLE_zero.mpr ‹_›
  have hdepth0 : depth (ModuleCat.of A A) = (0 : ℕ) := le_antisymm (WithBot.coe_le_coe.mp
    ((depth_le_supportDim (R := A) (M := A)).trans_eq
      ((Module.supportDim_self_eq_ringKrullDim A).trans hd0))) zero_le
  have hdim_soc : Module.finrank (ResidueField A) (TauCeti.socle A A) = 1 := by
    rw [← bassNumber_zero_eq_finrank_socle (ModuleCat.of A A),
      ← moduleType_eq_bassNumber_of_depth_eq hdepth0, htype]
  let eSoc : TauCeti.socle A A ≃ₗ[A] ResidueField A :=
    (LinearEquiv.ofFinrankEq (TauCeti.socle A A) (ResidueField A)
      (hdim_soc.trans (Module.finrank_self (ResidueField A)).symm)).restrictScalars A
  obtain ⟨E, _, _, ι, hEnv⟩ := TauCeti.exists_isInjectiveEnvelope A (ResidueField A)
  have _ : Module.Injective A E := hEnv.moduleInjective
  have hlen_E : Module.length A A = Module.length A E := by
    rw [← (LinearMap.ringLmapEquivSelf A A E).length_eq]; exact (hEnv.length_linearMap A).symm
  have hEss : TauCeti.IsEssential (LinearMap.range (TauCeti.socle A A).subtype) := by
    rw [Submodule.range_subtype]; exact TauCeti.isEssential_of_forall_atom_le fun _ hA ↦
      TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hA)
  obtain ⟨ψ, hψ_ext⟩ := Module.Injective.out (TauCeti.socle A A).subtype
    (TauCeti.socle A A).injective_subtype (ι.comp eSoc.toLinearMap)
  have hψ_inj : Function.Injective ψ := hEss.injective_of_injective_comp <| by
    rw [show ⇑(ψ ∘ₗ (TauCeti.socle A A).subtype) = ⇑(ι.comp eSoc.toLinearMap) from funext hψ_ext]
    exact hEnv.injective.comp eSoc.injective
  let eAE := LinearEquiv.ofBijective ψ
    ⟨hψ_inj, TauCeti.surjective_of_injective_of_length_eq hψ_inj Module.length_ne_top hlen_E⟩
  have _ : Injective (ModuleCat.of A A) := (Module.injective_iff_injective_object A A).mp
    (Module.Baer.iff_injective.mp
      (Module.Baer.of_equiv eAE.symm (Module.Baer.iff_injective.mpr ‹_›)))
  rw [CommRing.isIwanagaGorenstein_iff_injectiveDimension_ne_top]
  exact ne_of_lt (lt_of_le_of_lt (Injective.injectiveDimension_le_zero (ModuleCat.of A A))
    (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 0)))

private lemma isIwanagaGorenstein_of_cm_and_type_one :
    ∀ (d : ℕ) {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      ringKrullDim A = d → Module.IsCohenMacaulay A A →
      moduleType (ModuleCat.of A A) = 1 → TauCeti.IsIwanagaGorenstein A
  | 0, _, _, _, _, hd0, _, htype => isIwanagaGorenstein_of_krullDim_zero_of_type_one hd0 htype
  | k + 1, A, _, _, _, hdk1, hcm, htype => by
    have hdepthA : depth (ModuleCat.of A A) = (k + 1 : ℕ) :=
      WithBot.coe_eq_coe.mp ((Module.isCohenMacaulay_iff_depth_eq.mp hcm).trans
        ((Module.supportDim_self_eq_ringKrullDim A).trans hdk1))
    have h1_le : 1 ≤ (maximalIdeal A).depth (ModuleCat.of A A) := by
      change 1 ≤ depth (ModuleCat.of A A); rw [hdepthA]; exact_mod_cast k.succ_pos
    obtain ⟨x, hx, hxA⟩ :=
      ((maximalIdeal A).one_le_depth_iff_exists_isSMulRegular (ModuleCat.of A A)).mp h1_le
    let Abar := A ⧸ Ideal.span {x}
    let _ : IsLocalRing Abar := isLocalRing_quotient_span_singleton hx
    have _ := isNoetherianRing_of_surjective A Abar _ Ideal.Quotient.mk_surjective
    have hreg_seq : IsRegular A [x] := (isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
      (fun r hr ↦ (List.mem_singleton.mp hr) ▸ hx)).mpr
        ((isWeaklyRegular_singleton_iff A x).mpr hxA)
    have hdim_drop : ringKrullDim Abar + ([x] : List A).length = ringKrullDim A := by
      have hsupp := Module.supportDim_add_length_eq_supportDim_of_isRegular [x] hreg_seq
      have hsmul : Ideal.ofList [x] • (⊤ : Submodule A A) = Ideal.span {x} := by
        rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top]
      rwa [Module.supportDim_self_eq_ringKrullDim, Module.supportDim_eq_of_equiv
        (Submodule.quotEquivOfEq _ _ hsmul), Module.supportDim_quotient_eq_ringKrullDim] at hsupp
    have hcm_bar : Module.IsCohenMacaulay Abar Abar :=
      hcm.of_surjective_of_ringKrullDim_add_length_eq Ideal.Quotient.mk_surjective [x]
        ((Ideal.mk_ker (I := Ideal.span {x})).trans (Ideal.ofList_singleton x).symm) hdim_drop
    have hdim_bar : ringKrullDim Abar = (k : ℕ) := ENat.WithBot.add_one_cancel.mp <| by
      simpa [List.length_singleton, hdk1] using hdim_drop
    have hdepth_bar : depth (ModuleCat.of Abar Abar) = (k : ℕ) :=
      WithBot.coe_eq_coe.mp ((Module.isCohenMacaulay_iff_depth_eq.mp hcm_bar).trans
        ((Module.supportDim_self_eq_ringKrullDim Abar).trans hdim_bar))
    have htype_bar : moduleType (ModuleCat.of Abar Abar) = 1 := by
      rw [moduleType_eq_bassNumber_of_depth_eq hdepth_bar, bassNumber_quotient_span_singleton hxA k,
        ← moduleType_eq_bassNumber_of_depth_eq hdepthA, htype]
    have hfin_bar := CommRing.isIwanagaGorenstein_iff_injectiveDimension_ne_top.mp
      (isIwanagaGorenstein_of_cm_and_type_one k hdim_bar hcm_bar htype_bar)
    rw [CommRing.isIwanagaGorenstein_iff_injectiveDimension_ne_top,
      ← injectiveDimension_quotient_span_singleton_add_one hx hxA]
    intro htop; cases hid : injectiveDimension (ModuleCat.of Abar Abar) with
    | bot => rw [hid] at htop; simp at htop
    | coe e =>
      cases e with
      | top => exact hfin_bar hid
      | coe m => rw [hid] at htop; exact ENat.natCast_ne_top (m + 1) (WithBot.coe_eq_coe.mp htop)

/-- **Bass's characterization of Iwanaga–Gorenstein local rings.** Over a Noetherian local ring `R`
of Krull dimension `ringKrullDim R = (d : ℕ)`, the following four conditions are equivalent:
1. `TauCeti.IsIwanagaGorenstein R`; 2. `injectiveDimension (ModuleCat.of R R) = d`;
3. `Module.IsCohenMacaulay R R ∧ moduleType (ModuleCat.of R R) = 1`;
4. `(∀ i ≠ d, bassNumber i (ModuleCat.of R R) = 0) ∧ bassNumber d (ModuleCat.of R R) = 1`. -/
theorem isIwanagaGorenstein_tfae {d : ℕ} (hd : ringKrullDim R = d) :
    [TauCeti.IsIwanagaGorenstein R, injectiveDimension (ModuleCat.of R R) = d,
     Module.IsCohenMacaulay R R ∧ moduleType (ModuleCat.of R R) = 1,
     (∀ i ≠ d, bassNumber i (ModuleCat.of R R) = 0) ∧
       bassNumber d (ModuleCat.of R R) = 1].TFAE := by
  tfae_have 1 → 2 := fun hIG ↦ by
    have hfin := CommRing.isIwanagaGorenstein_iff_injectiveDimension_ne_top.mp hIG
    refine le_antisymm ?_ (hd ▸ ringKrullDim_le_injectiveDimension_self)
    rw [injectiveDimension_eq_depth_self (ModuleCat.of R R) hfin, ← hd,
      ← Module.supportDim_self_eq_ringKrullDim R]; exact depth_le_supportDim
  tfae_have 2 → 4 := fun hid ↦ by
    have hfin : injectiveDimension (ModuleCat.of R R) ≠ ⊤ := fun htop ↦
      ENat.natCast_ne_top d (WithBot.coe_eq_coe.mp (hid.symm.trans htop))
    have hdepth : depth (ModuleCat.of R R) = d := WithBot.coe_eq_coe.mp
      ((injectiveDimension_eq_depth_self (ModuleCat.of R R) hfin).symm.trans hid)
    refine ⟨fun i hi ↦ ?_, bassNumber_self_eq_one_of_injectiveDimension_eq_natCast d hid⟩
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · refine (bassNumber_eq_zero_iff i (ModuleCat.of R R)).mpr
        (ModuleCat.subsingleton_ext_of_lt_depth ?_)
      change (i : ℕ∞) < depth (ModuleCat.of R R); rw [hdepth]; exact_mod_cast hlt
    · exact (injectiveDimension_le_natCast_iff_forall_bassNumber_eq_zero _ d).mp hid.le i hgt
  tfae_have 4 → 3 := fun ⟨hvan, hbd⟩ ↦ by
    have hdepth : depth (ModuleCat.of R R) = d :=
      (ModuleCat.depth_eq_iff _ (ModuleCat.of R R) d).mpr
      ⟨(bassNumber_ne_zero_iff d _).mp (hbd ▸ one_ne_zero),
        fun i hi ↦ (bassNumber_eq_zero_iff i _).mp (hvan i (ne_of_lt hi))⟩
    refine ⟨Module.isCohenMacaulay_iff_depth_eq.mpr ?_,
      (moduleType_eq_bassNumber_of_depth_eq hdepth).trans hbd⟩
    rw [hdepth, Module.supportDim_self_eq_ringKrullDim, hd]; rfl
  tfae_have 3 → 1 := fun ⟨hcm, htype⟩ ↦ isIwanagaGorenstein_of_cm_and_type_one d hd hcm htype
  tfae_finish

/-- A Noetherian local ring `R` is Iwanaga–Gorenstein iff
`injectiveDimension (ModuleCat.of R R) = ringKrullDim R`. -/
theorem isIwanagaGorenstein_iff_injectiveDimension_eq_ringKrullDim :
    TauCeti.IsIwanagaGorenstein R ↔ injectiveDimension (ModuleCat.of R R) = ringKrullDim R := by
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast (R := R)
  rw [hd]; exact (isIwanagaGorenstein_tfae hd).out 1 2

/-- A Noetherian local ring `R` is Iwanaga–Gorenstein iff it is Cohen–Macaulay of type `1`. -/
theorem isIwanagaGorenstein_iff_isCohenMacaulay_and_moduleType_eq_one :
    TauCeti.IsIwanagaGorenstein R ↔
      Module.IsCohenMacaulay R R ∧ moduleType (ModuleCat.of R R) = 1 := by
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast (R := R)
  exact (isIwanagaGorenstein_tfae hd).out 1 3
end BassGorenstein
end IsLocalRing
namespace ZMod
/-- For any prime power `n`, `ZMod n` is a commutative local ring. -/
theorem isLocalRing_of_isPrimePow {n : ℕ} (hn : IsPrimePow n) : IsLocalRing (ZMod n) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hn
  have : Fact p.Prime := ⟨hp.nat_prime⟩; have : NeZero k := ⟨hk.ne'⟩; infer_instance

/-- `ZMod 4` is an Artinian ring. -/
theorem isArtinianRing_four : IsArtinianRing (ZMod 4) := inferInstance

/-- `ZMod 4` is an Iwanaga–Gorenstein ring. -/
theorem isIwanagaGorenstein_four : TauCeti.IsIwanagaGorenstein (ZMod 4) := by
  have _ : Injective (ModuleCat.of (ZMod 4) (ZMod 4)) :=
    (Module.injective_iff_injective_object (ZMod 4) (ZMod 4)).mp
      (Module.Baer.iff_injective.mp (Module.Baer.zmod_self 4))
  rw [CommRing.isIwanagaGorenstein_iff_injectiveDimension_ne_top]
  exact ne_of_lt (lt_of_le_of_lt (Injective.injectiveDimension_le_zero
    (ModuleCat.of (ZMod 4) (ZMod 4))) (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 0)))

/-- `ZMod 4` is an Iwanaga–Gorenstein local ring that is not reduced (`2 ≠ 0` and `2 ^ 2 = 0`). -/
theorem isIwanagaGorenstein_and_not_isReduced_four :
    TauCeti.IsIwanagaGorenstein (ZMod 4) ∧ ¬ IsReduced (ZMod 4) :=
  ⟨isIwanagaGorenstein_four, fun h ↦ absurd (h.eq_zero 2 ⟨2, by decide⟩) (by decide)⟩

/-- `ZMod 4` has Krull dimension `0`. -/
theorem ringKrullDim_four : ringKrullDim (ZMod 4) = 0 :=
  ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance

/-- `ZMod 4` has local depth `0`. -/
theorem depth_four : IsLocalRing.depth (ModuleCat.of (ZMod 4) (ZMod 4)) = 0 :=
  le_antisymm (WithBot.coe_le_coe.mp ((IsLocalRing.depth_le_supportDim (R := ZMod 4)
    (M := ZMod 4)).trans_eq ((Module.supportDim_self_eq_ringKrullDim (ZMod 4)).trans
      ringKrullDim_four))) zero_le

/-- `ZMod 4` has local module type `1`. -/
theorem moduleType_four : IsLocalRing.moduleType (ModuleCat.of (ZMod 4) (ZMod 4)) = 1 :=
  (IsLocalRing.isIwanagaGorenstein_iff_isCohenMacaulay_and_moduleType_eq_one.mp
    isIwanagaGorenstein_four).2
end ZMod
namespace TrivSqZeroExt
/-- Over `S = TrivSqZeroExt ℚ (Fin 2 → ℚ)`, the module type `r(S)` equals `2`. -/
theorem moduleType_self_rat_fin_two : IsLocalRing.moduleType
      (ModuleCat.of (TrivSqZeroExt ℚ (Fin 2 → ℚ)) (TrivSqZeroExt ℚ (Fin 2 → ℚ))) = 2 := by
  let S := TrivSqZeroExt ℚ (Fin 2 → ℚ)
  have hd0 : ringKrullDim S = (0 : ℕ) := by
    rw [TrivSqZeroExt.ringKrullDim_eq, ringKrullDim_eq_zero_of_field ℚ]; rfl
  have hdepth0 : IsLocalRing.depth (ModuleCat.of S S) = (0 : ℕ) := le_antisymm
    (WithBot.coe_le_coe.mp ((IsLocalRing.depth_le_supportDim (R := S) (M := S)).trans_eq
      ((Module.supportDim_self_eq_ringKrullDim S).trans hd0))) zero_le
  rw [IsLocalRing.moduleType_eq_bassNumber_of_depth_eq hdepth0,
    IsLocalRing.bassNumber_zero_eq_finrank_socle]
  have hmem_soc : ∀ z : S, z ∈ TauCeti.socle S S ↔ z.fst = 0 := fun z ↦ by
    rw [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff]
    refine ⟨fun hz ↦ by_contra fun hq ↦ ?_, fun hz m ↦ ?_⟩
    · have hm0 : (inr (fun _ : Fin 2 ↦ (1 : ℚ)) : S) • z = 0 := hz ⟨inr fun _ ↦ 1,
        TrivSqZeroExt.mem_maximalIdeal_iff.mpr (by rw [fst_inr]; exact zero_mem _)⟩
      have hsnd := congrArg (fun u : S ↦ u.snd 0) hm0; simp [smul_eq_mul, snd_mul, hq] at hsnd
    · have hm0 : m.val.fst = 0 := by
        simpa [IsLocalRing.maximalIdeal_eq_bot] using TrivSqZeroExt.mem_maximalIdeal_iff.mp
            m.property
      change m.val * z = 0; refine TrivSqZeroExt.ext (by rw [fst_mul, hm0, zero_mul, fst_zero]) ?_
      rw [snd_mul, hm0, hz, zero_smul, zero_add, op_smul_eq_smul, zero_smul, snd_zero]
  let eSocQ : TauCeti.socle S S ≃+ (Fin 2 → ℚ) :=
    { toFun v := v.val.snd, invFun w := ⟨inr w, (hmem_soc (inr w)).mpr rfl⟩,
      left_inv v := Subtype.ext (TrivSqZeroExt.ext ((hmem_soc v.val).mp v.property).symm rfl),
      right_inv _ := rfl, map_add' _ _ := rfl }
  have hker_fst : RingHom.ker (fstHom ℚ ℚ (Fin 2 → ℚ)).toRingHom = maximalIdeal S := by
    ext z; rw [RingHom.mem_ker, TrivSqZeroExt.mem_maximalIdeal_iff,
      IsLocalRing.maximalIdeal_eq_bot, Submodule.mem_bot]; rfl
  let eK : ResidueField S ≃+* ℚ := (Ideal.quotientEquivAlgOfEq ℚ hker_fst.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective fun q ↦ ⟨(inl q : S), rfl⟩)
  have hsmul : ∀ (c : ResidueField S) (v : TauCeti.socle S S),
      eSocQ (c • v) = eK c • eSocQ v := fun c v ↦ by
    obtain ⟨s, rfl⟩ := residue_surjective c; change (s * v.val).snd = s.fst • v.val.snd
    rw [snd_mul, (hmem_soc v.val).mp v.property, op_smul_eq_smul, zero_smul, add_zero]
  have hfin :
      Module.finrank (ResidueField S) (TauCeti.socle S S) = Module.finrank ℚ (Fin 2 → ℚ) := by
    simpa [Module.finrank] using
      congrArg Cardinal.toNat (lift_rank_eq_of_equiv_equiv eK eSocQ eK.bijective hsmul)
  exact hfin.trans (Module.finrank_fin_fun ℚ)

/-- `TrivSqZeroExt ℚ (Fin 2 → ℚ)` is Cohen–Macaulay local yet **not** Iwanaga–Gorenstein. -/
theorem not_isIwanagaGorenstein_rat_fin_two :
    ¬ TauCeti.IsIwanagaGorenstein (TrivSqZeroExt ℚ (Fin 2 → ℚ)) := fun h ↦ by
  have h1 := (IsLocalRing.isIwanagaGorenstein_iff_isCohenMacaulay_and_moduleType_eq_one.mp h).2
  rw [moduleType_self_rat_fin_two] at h1; exact absurd h1 (by decide)

/-- The self-injective dimension of `TrivSqZeroExt ℚ (Fin 2 → ℚ)` equals `⊤`. -/
theorem injectiveDimension_self_rat_fin_two : injectiveDimension
      (ModuleCat.of (TrivSqZeroExt ℚ (Fin 2 → ℚ)) (TrivSqZeroExt ℚ (Fin 2 → ℚ))) = ⊤ :=
  not_not.mp (mt CommRing.isIwanagaGorenstein_iff_injectiveDimension_ne_top.mpr
    not_isIwanagaGorenstein_rat_fin_two)
end TrivSqZeroExt
