module

public import PaperLib.RepresentationTheory.TauTilting.Bongartz
public import Mathlib.Basic.Real.Basic

import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Semistable Torsion Classes and Asai's $\delta$-Vector Identity

Given a finite-dimensional $k$-algebra $\Lambda$ over an arbitrary field $k$ and a family
$S = (S_1, \dots, S_n)$ of finite-length left $\Lambda$-modules, this module defines the
unweighted and weighted semistable subcategories `ModuleCat.semistableTorsionClass`
($\overline{\mathcal{T}}_\delta$) and `ModuleCat.weightedSemistableTorsionClass`
($\overline{\mathcal{T}}_{\delta, w}$), and establishes:

1. **Baumann–Kamnitzer–Tingley Torsion Class Theorem**: for every
   stability vector $\delta \in \mathbb{R}^n$ and weight vector $w \in \mathbb{R}^n$,
   $\overline{\mathcal{T}}_\delta$ and $\overline{\mathcal{T}}_{\delta, w}$ are torsion classes
   in $\mathrm{mod}\,\Lambda$.
2. **Asai's $\delta$-Vector Semistability Identity**: for any basic
   $\tau$-tilting pair $(M, P)$ with $\delta = \delta_{(M,P)}$ and simple endomorphism dimensions
   $d_i = \dim_k \mathrm{End}_\Lambda(S_i)$,
   $\mathrm{Fac}\,M = \overline{\mathcal{T}}_{\delta, d}$. When $d_1 = \cdots = d_n$ (in particular
   when $k$ is algebraically closed), $\mathrm{Fac}\,M = \overline{\mathcal{T}}_\delta$.

## Main declarations

* `ModuleCat.semistableTorsionClass`, `ModuleCat.weightedSemistableTorsionClass`: semistable
  subcategories $\overline{\mathcal{T}}_\delta$ and $\overline{\mathcal{T}}_{\delta, w}$, with
  `_def` and `@[simp, grind =] _iff` lemmas.
* `ModuleCat.isFinDimTorsionClass_weightedSemistableTorsionClass`,
  `ModuleCat.isFinDimTorsionClass_semistableTorsionClass`: Baumann–Kamnitzer–Tingley torsion class
  property.
* `ModuleCat.facClass_eq_weightedSemistableTorsionClass`: Asai's weighted $\delta$-vector
  semistability identity over an arbitrary field $k$.
* `ModuleCat.facClass_eq_semistableTorsionClass_of_equal_endSimpleDim`,
  `ModuleCat.facClass_eq_semistableTorsionClass_of_isAlgClosed`: unweighted equality when simple
  endomorphism dimensions agree or when $k$ is algebraically closed.

## References

* Peigen Cao, *Modules determined by their Newton polytopes*, arXiv:2501.07310 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib.ModuleCat
open scoped ModuleCat ZeroObject

universe u

section SemistableDefs

variable (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

/-- The **weighted semistable torsion class** `T̄_{δ, w}` of finite-dimensional left `Λ`-modules
`N` such that every finite-dimensional quotient `X` of `N` satisfies
`0 ≤ ∑ i, δ i * w i * dimVector S X i`. -/
def weightedSemistableTorsionClass {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (δ w : Fin n → ℝ) : ObjectProperty (ModuleCat.{u} Λ) :=
  fun N ↦ FiniteDimensional k N ∧
    ∀ (X : ModuleCat.{u} Λ) (p : N ⟶ X) [Epi p] [FiniteDimensional k X],
      let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
      let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
      0 ≤ ∑ i : Fin n, δ i * w i * (dimVector S X i : ℝ)

lemma weightedSemistableTorsionClass_def {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (δ w : Fin n → ℝ) :
    weightedSemistableTorsionClass k S δ w = fun (N : ModuleCat.{u} Λ) ↦
      FiniteDimensional k N ∧
        ∀ (X : ModuleCat.{u} Λ) (p : N ⟶ X) [Epi p] [FiniteDimensional k X],
          let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
          let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
          0 ≤ ∑ i : Fin n, δ i * w i * (dimVector S X i : ℝ) :=
  rfl

@[simp, grind =]
lemma weightedSemistableTorsionClass_iff {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (δ w : Fin n → ℝ) (N : ModuleCat.{u} Λ) :
    weightedSemistableTorsionClass k S δ w N ↔
      FiniteDimensional k N ∧
        ∀ (X : ModuleCat.{u} Λ) (p : N ⟶ X) [Epi p] [FiniteDimensional k X],
          let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
          let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
          0 ≤ ∑ i : Fin n, δ i * w i * (dimVector S X i : ℝ) :=
  Iff.rfl

/-- The **unweighted semistable torsion class** `T̄_δ` of finite-dimensional left `Λ`-modules `N`
such that every finite-dimensional quotient `X` of `N` satisfies
`0 ≤ ∑ i, δ i * dimVector S X i`. -/
def semistableTorsionClass {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (δ : Fin n → ℝ) : ObjectProperty (ModuleCat.{u} Λ) :=
  weightedSemistableTorsionClass k S δ (fun _ ↦ 1)

lemma semistableTorsionClass_def {n : ℕ} (S : Fin n → ModuleCat.{u} Λ) (δ : Fin n → ℝ) :
    semistableTorsionClass k S δ = weightedSemistableTorsionClass k S δ (fun _ ↦ 1) :=
  rfl

@[simp, grind =]
lemma semistableTorsionClass_iff {n : ℕ} (S : Fin n → ModuleCat.{u} Λ)
    (δ : Fin n → ℝ) (N : ModuleCat.{u} Λ) :
    semistableTorsionClass k S δ N ↔
      FiniteDimensional k N ∧
        ∀ (X : ModuleCat.{u} Λ) (p : N ⟶ X) [Epi p] [FiniteDimensional k X],
          let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
          let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
          0 ≤ ∑ i : Fin n, δ i * (dimVector S X i : ℝ) := by
  simp [semistableTorsionClass_def, weightedSemistableTorsionClass_iff]

end SemistableDefs

section BKTTorsionClass

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

/-- **Baumann–Kamnitzer–Tingley Proposition 3.1 (Weighted Form)**:
for every `δ w: Fin n → ℝ`, `weightedSemistableTorsionClass k S δ w` is a finite-dimensional
torsion class in `mod(Λ)`. -/
theorem isFinDimTorsionClass_weightedSemistableTorsionClass {n : ℕ}
    (S : Fin n → ModuleCat.{u} Λ) (δ w : Fin n → ℝ) :
    IsFinDimTorsionClass k Λ (weightedSemistableTorsionClass k S δ w) := by
  let W := weightedSemistableTorsionClass k S δ w
  have hWle : W ≤ finDimProp k Λ := fun N hN ↦ (finDimProp_iff k Λ N).mpr hN.1
  have : W.IsClosedUnderIsomorphisms :=
    { of_iso := fun {N₁ N₂} e hN₁ ↦ by
        have : FiniteDimensional k N₁ := hN₁.1
        refine ⟨(e.toLinearEquiv.restrictScalars k).finiteDimensional, fun X p _ _ ↦ ?_⟩
        exact hN₁.2 X (e.hom ≫ p) }
  have hExt : ∀ C : ShortComplex (ModuleCat.{u} Λ), C.ShortExact → W C.X₁ → W C.X₃ → W C.X₂ := by
    intro C hC h1 h3
    have : FiniteDimensional k C.X₁ := h1.1
    have : FiniteDimensional k C.X₃ := h3.1
    have hX₂fin : FiniteDimensional k C.X₂ :=
      (finDimProp_iff k Λ C.X₂).mp ((finDimProp k Λ).prop_X₂_of_shortExact hC
        ((finDimProp_iff k Λ C.X₁).mpr inferInstance)
        ((finDimProp_iff k Λ C.X₃).mpr inferInstance))
    refine ⟨hX₂fin, fun X p _ _ ↦ ?_⟩
    dsimp only
    let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
    let X₁ : ModuleCat.{u} Λ := ModuleCat.of Λ (LinearMap.range (C.f ≫ p).hom)
    let ι₁ : X₁ ⟶ X := ModuleCat.ofHom (LinearMap.range (C.f ≫ p).hom).subtype
    let p₁ : C.X₁ ⟶ X₁ := ModuleCat.ofHom (LinearMap.rangeRestrict (C.f ≫ p).hom)
    have hι₁_mono : Mono ι₁ := (ModuleCat.mono_iff_injective ι₁).mpr Subtype.val_injective
    have hp₁_epi : Epi p₁ :=
      (ModuleCat.epi_iff_surjective p₁).mpr fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    have hp₁ι₁ : p₁ ≫ ι₁ = C.f ≫ p := by ext x; rfl
    let X₃ : ModuleCat.{u} Λ := cokernel ι₁
    let π₃ : X ⟶ X₃ := cokernel.π ι₁
    have hfp₃ : C.f ≫ (p ≫ π₃) = 0 := by
      rw [← Category.assoc, ← hp₁ι₁, Category.assoc, cokernel.condition, comp_zero]
    have : Epi C.g := hC.epi_g
    obtain ⟨p₃, hp₃⟩ := hC.exact.desc' (p ≫ π₃) hfp₃
    have hp₃_epi : Epi p₃ := by
      have : Epi (C.g ≫ p₃) := by rw [hp₃]; exact epi_comp p π₃
      exact epi_of_epi C.g p₃
    let Squot : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk ι₁ π₃ (cokernel.condition ι₁)
    have hSquot_ex : Squot.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel ι₁) hι₁_mono inferInstance
    have hX₁fin : FiniteDimensional k X₁ :=
      LinearMap.finiteDimensional_of_surjective (p₁.hom.restrictScalars k)
        (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective p₁).mp hp₁_epi))
    have hX₃fin : FiniteDimensional k X₃ :=
      LinearMap.finiteDimensional_of_surjective (p₃.hom.restrictScalars k)
        (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective p₃).mp hp₃_epi))
    let : IsNoetherian Λ X₁ := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ X₁ := isArtinian_of_tower k inferInstance
    let : IsNoetherian Λ X₃ := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ X₃ := isArtinian_of_tower k inferInstance
    have hadd := dimVector_add_of_shortExact S hSquot_ex
    have h1_nonneg := h1.2 X₁ p₁
    have h3_nonneg := h3.2 X₃ p₃
    dsimp only at h1_nonneg h3_nonneg
    have hsum : ∑ i : Fin n, δ i * w i * (dimVector S X i : ℝ) =
        (∑ i : Fin n, δ i * w i * (dimVector S X₁ i : ℝ)) +
          (∑ i : Fin n, δ i * w i * (dimVector S X₃ i : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : dimVector S X i = dimVector S X₁ i + dimVector S X₃ i := congrFun hadd i
      rw [hi, Nat.cast_add]; ring
    linarith
  refine (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) W hWle).mpr
    ⟨⟨0, isZero_zero _, ?_⟩, ⟨?_⟩, ⟨fun {C} hC h1 h3 ↦ hExt C hC h1 h3⟩,
      ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod W fun X Y hX hY ↦ ?_⟩
  · have : Subsingleton (0 : ModuleCat.{u} Λ) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
    refine ⟨inferInstance, fun X p _ _ ↦ ?_⟩
    dsimp only
    let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
    have hX0 : IsZero X := by
      rw [IsZero.iff_id_eq_zero]
      exact (cancel_epi p).mp (Subsingleton.elim _ _)
    have hdim0 : ∀ i : Fin n, dimVector S X i = 0 := fun i ↦ by
      rw [dimVector_of_iso S (hX0.iso (isZero_zero _)), dimVector_zero S]; rfl
    simp only [hdim0, Nat.cast_zero, mul_zero, Finset.sum_const_zero, le_refl]
  · intro N₁ N₂ q _ hN₁
    have : FiniteDimensional k N₁ := hN₁.1
    have hN₂fin : FiniteDimensional k N₂ :=
      LinearMap.finiteDimensional_of_surjective (q.hom.restrictScalars k)
        (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective q).mp inferInstance))
    exact ⟨hN₂fin, fun X p _ _ ↦ hN₁.2 X (q ≫ p)⟩
  · let Sbp : ShortComplex (ModuleCat.{u} Λ) :=
      ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y) (biprod.inl_snd)
    have hSbp : Sbp.ShortExact :=
      ShortComplex.ShortExact.mk'
        ((ShortComplex.moduleCat_exact_iff Sbp).mpr fun z hz ↦ by
          refine ⟨(biprod.fst : X ⊞ Y ⟶ X).hom z, ?_⟩
          have htot : (biprod.inl : X ⟶ X ⊞ Y).hom ((biprod.fst : X ⊞ Y ⟶ X).hom z) +
              (biprod.inr : Y ⟶ X ⊞ Y).hom ((biprod.snd : X ⊞ Y ⟶ Y).hom z) = z :=
            ConcreteCategory.congr_hom (biprod.total (X := X) (Y := Y)) z
          change (biprod.snd : X ⊞ Y ⟶ Y).hom z = 0 at hz
          rw [hz, map_zero, add_zero] at htot
          exact htot)
        inferInstance inferInstance
    exact hExt Sbp hSbp hX hY

/-- **Baumann–Kamnitzer–Tingley Proposition 3.1 (Unweighted Form)**:
for every `δ: Fin n → ℝ`, `semistableTorsionClass k S δ` is a finite-dimensional torsion class in
`mod(Λ)`. -/
theorem isFinDimTorsionClass_semistableTorsionClass {n : ℕ}
    (S : Fin n → ModuleCat.{u} Λ) (δ : Fin n → ℝ) :
    IsFinDimTorsionClass k Λ (semistableTorsionClass k S δ) :=
  isFinDimTorsionClass_weightedSemistableTorsionClass S δ (fun _ ↦ 1)

end BKTTorsionClass

section AsaiIdentity

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

/-- **Asai's $\delta$-Vector Semistability Identity (General Weighted Form)**
:
for any finite-dimensional `k`-algebra `Λ`, exhaustive projective family `Pfam` with simple
quotients `Sfam`, and basic $\tau$-tilting pair `(M, P)` with `δ = pairDeltaVector Pfam M P`,
`facClass k M` equals `weightedSemistableTorsionClass k Sfam δ w` where
`w i = endSimpleDim k Sfam i`. -/
theorem facClass_eq_weightedSemistableTorsionClass
    {n : ℕ} (Pfam Sfam : Fin n → ModuleCat.{u} Λ)
    (πfam : ∀ i, (Pfam i : Type u) →ₗ[Λ] (Sfam i : Type u))
    (hPfin : ∀ i, FiniteDimensional k (Pfam i))
    (hPneq : ∀ i j, i ≠ j → ¬ Nonempty (Pfam i ≅ Pfam j))
    (hPexh : ∀ Q : ModuleCat.{u} Λ, FiniteDimensional k Q → Projective Q → Indecomposable Q →
      ∃ i, Nonempty (Q ≅ Pfam i))
    (hSsimp : ∀ i, IsSimpleModule Λ (Sfam i)) (hπcov : ∀ i, TauCeti.IsProjectiveCover (πfam i))
    {M P : ModuleCat.{u} Λ} [FiniteDimensional k M] [FiniteDimensional k P]
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
      IsBasicTauTiltingPair k M P) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    let : Module.Finite Λ P := Module.Finite.of_restrictScalars_finite k Λ P
    facClass k M =
      weightedSemistableTorsionClass k Sfam
        (fun i ↦ (pairDeltaVector Pfam M P i : ℝ))
        (fun i ↦ (endSimpleDim k Sfam i : ℝ)) := by
  dsimp only
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  let : Module.Finite Λ P := Module.Finite.of_restrictScalars_finite k Λ P
  let : IsNoetherian Λ M := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  let : IsNoetherian Λ P := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
  have hMP_tilt := ((isBasicTauTiltingPair_iff k M P).mp hMP).1
  have hFac_eq_orth := facClass_eq_leftArOrthogonal_inf_rightProjOrthogonal (k := k) hMP
  ext N; constructor
  · intro hNM
    have hNfin : FiniteDimensional k N := (finDimProp_iff k Λ N).mp hNM.2
    rw [weightedSemistableTorsionClass_iff]
    refine ⟨hNfin, fun X p _ _ ↦ ?_⟩
    dsimp only
    let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
    have hWclass := isFinDimTorsionClass_fac_of_isTauRigid (k := k) M hMP_tilt.1.2.1
    obtain ⟨VW, hWVW⟩ := hWclass
    have hWcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) _ hWVW.1).mp ⟨VW, hWVW⟩
    have : (facClass k M).IsClosedUnderQuotients := hWcl.2.1
    have hXM : facClass k M X := (facClass k M).prop_of_epi p hNM
    have hXfin : FiniteDimensional k X := (finDimProp_iff k Λ X).mp hXM.2
    have hXorth : (leftArOrthogonal k M ⊓ rightProjOrthogonal k P) X := hFac_eq_orth ▸ hXM
    have hSub_ar : Subsingleton (X ⟶ arTranslate k k M) := hXorth.1.2
    have hSub_P : Subsingleton (P ⟶ X) := hXorth.2.2
    have hfin_ar : Module.finrank k (X ⟶ arTranslate k k M) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hfin_P : Module.finrank k (P ⟶ X) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hpair := pairDeltaVector_weighted_pairing_eq k Pfam Sfam πfam hPfin hPneq hPexh
      hSsimp hπcov M P X hMP_tilt.1.1
    dsimp only at hpair
    have hint : (0 : ℤ) ≤ ∑ i : Fin n,
        pairDeltaVector Pfam M P i * (endSimpleDim k Sfam i : ℤ) * (dimVector Sfam X i : ℤ) := by
      rw [hpair, hfin_ar, hfin_P]; omega
    have hreal : (0 : ℝ) ≤ ((∑ i : Fin n,
        pairDeltaVector Pfam M P i * (endSimpleDim k Sfam i : ℤ) *
          (dimVector Sfam X i : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hint
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hreal
  · intro hNsem
    rw [weightedSemistableTorsionClass_iff] at hNsem
    have hNfin : FiniteDimensional k N := hNsem.1
    have hWclass : IsFinDimTorsionClass k Λ (facClass k M) :=
      isFinDimTorsionClass_fac_of_isTauRigid (k := k) M hMP_tilt.1.2.1
    have hPair :=
      (isFinDimTorsionClass_iff_rightOrthogonal (k := k) (Λ := Λ) (facClass k M)).mp hWclass
    obtain ⟨C, hCX2, hC, hWX1, hX3orth, hX3finProp⟩ :=
      hPair.2.2.2.2.2 N ((finDimProp_iff k Λ N).mpr hNfin)
    have hX3fin : FiniteDimensional k C.X₃ := (finDimProp_iff k Λ C.X₃).mp hX3finProp
    let : IsNoetherian Λ C.X₃ := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ C.X₃ := isArtinian_of_tower k inferInstance
    let p₃ : N ⟶ C.X₃ := eqToHom hCX2.symm ≫ C.g
    have : Epi C.g := hC.epi_g
    have : Epi p₃ := epi_comp _ _
    have hsem3 := hNsem.2 C.X₃ p₃
    dsimp only at hsem3
    have hint3 : (0 : ℤ) ≤ ∑ i : Fin n,
        pairDeltaVector Pfam M P i * (endSimpleDim k Sfam i : ℤ) * (dimVector Sfam C.X₃ i : ℤ) := by
      have hreal3 : (0 : ℝ) ≤ ((∑ i : Fin n,
          pairDeltaVector Pfam M P i * (endSimpleDim k Sfam i : ℤ) *
            (dimVector Sfam C.X₃ i : ℤ) : ℤ) : ℝ) := by
        simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hsem3
      exact_mod_cast hreal3
    have hpair3 := pairDeltaVector_weighted_pairing_eq k Pfam Sfam πfam hPfin hPneq hPexh
      hSsimp hπcov M P C.X₃ hMP_tilt.1.1
    dsimp only at hpair3
    have hfin_M : Module.finrank k (M ⟶ C.X₃) = 0 := by
      have hSubM : Subsingleton (M ⟶ C.X₃) := ⟨fun a b ↦ by
        rw [hX3orth a (facClass_self k M), hX3orth b (facClass_self k M)]⟩
      exact Module.finrank_zero_of_subsingleton
    have hfin_ar : Module.finrank k (C.X₃ ⟶ arTranslate k k M) = 0 := by omega
    have hfin_P : Module.finrank k (P ⟶ C.X₃) = 0 := by omega
    have hfinDimHom : ∀ (A B : ModuleCat.{u} Λ) [FiniteDimensional k A] [FiniteDimensional k B],
        FiniteDimensional k (A ⟶ B) := fun A B _ _ ↦
      FiniteDimensional.of_injective
        ({ toFun := fun f ↦ f.hom.restrictScalars k
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : (A ⟶ B) →ₗ[k] (A →ₗ[k] B))
        (fun f g h ↦ by ext x; exact LinearMap.congr_fun h x)
    have : FiniteDimensional k (arTranslate k k M) := Module.Finite.trans Λ (arTranslate k k M)
    have : FiniteDimensional k (C.X₃ ⟶ arTranslate k k M) := hfinDimHom C.X₃ (arTranslate k k M)
    have : FiniteDimensional k (P ⟶ C.X₃) := hfinDimHom P C.X₃
    have hSub_ar : Subsingleton (C.X₃ ⟶ arTranslate k k M) :=
      Module.finrank_zero_iff.mp hfin_ar
    have hSub_P : Subsingleton (P ⟶ C.X₃) :=
      Module.finrank_zero_iff.mp hfin_P
    have hX3_in : facClass k M C.X₃ := hFac_eq_orth.symm ▸ ⟨⟨hX3fin, hSub_ar⟩, ⟨hX3fin, hSub_P⟩⟩
    have hX3_sub : Subsingleton (C.X₃ ⟶ C.X₃) := ⟨fun a b ↦ by
      rw [hX3orth a hX3_in, hX3orth b hX3_in]⟩
    have hX3_zero : IsZero C.X₃ := (IsZero.iff_id_eq_zero _).mpr (hX3_sub.elim _ _)
    have : IsIso C.f := hC.isIso_f_iff.mpr hX3_zero
    exact (facClass k M).prop_of_iso (asIso C.f ≪≫ eqToIso hCX2) hWX1

/-- **Asai's $\delta$-Vector Semistability Identity (Equal Endomorphism Dimensions)**
: if every simple module `Sfam i` has the same `k`-endomorphism dimension
`d`, then `facClass k M = semistableTorsionClass k Sfam δ`. -/
theorem facClass_eq_semistableTorsionClass_of_equal_endSimpleDim
    {n : ℕ} (Pfam Sfam : Fin n → ModuleCat.{u} Λ)
    (πfam : ∀ i, (Pfam i : Type u) →ₗ[Λ] (Sfam i : Type u))
    (hPfin : ∀ i, FiniteDimensional k (Pfam i))
    (hPneq : ∀ i j, i ≠ j → ¬ Nonempty (Pfam i ≅ Pfam j))
    (hPexh : ∀ Q : ModuleCat.{u} Λ, FiniteDimensional k Q → Projective Q → Indecomposable Q →
      ∃ i, Nonempty (Q ≅ Pfam i))
    (hSsimp : ∀ i, IsSimpleModule Λ (Sfam i)) (hπcov : ∀ i, TauCeti.IsProjectiveCover (πfam i))
    (d : ℕ) (hd : ∀ i : Fin n, endSimpleDim k Sfam i = d)
    {M P : ModuleCat.{u} Λ} [FiniteDimensional k M] [FiniteDimensional k P]
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
      IsBasicTauTiltingPair k M P) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    let : Module.Finite Λ P := Module.Finite.of_restrictScalars_finite k Λ P
    facClass k M =
      semistableTorsionClass k Sfam (fun i ↦ (pairDeltaVector Pfam M P i : ℝ)) := by
  dsimp only
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  let : Module.Finite Λ P := Module.Finite.of_restrictScalars_finite k Λ P
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
  rw [facClass_eq_weightedSemistableTorsionClass Pfam Sfam πfam hPfin hPneq hPexh
    hSsimp hπcov hMP]
  ext N
  simp only [weightedSemistableTorsionClass_iff, semistableTorsionClass_iff, hd]
  refine and_congr Iff.rfl (forall₂_congr fun X p ↦ forall₂_congr fun hp hXfin ↦ ?_)
  let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
  have hfactor :
      ∑ i : Fin n, (pairDeltaVector Pfam M P i : ℝ) * (d : ℝ) * (dimVector Sfam X i : ℝ) =
        (d : ℝ) * ∑ i : Fin n, (pairDeltaVector Pfam M P i : ℝ) * (dimVector Sfam X i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfactor]
  constructor
  · intro h
    by_cases hd0 : d = 0
    · by_cases hn : n = 0
      · subst hn; simp
      · exfalso
        let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        have hSsimp0 : IsSimpleModule Λ (Sfam i₀) := hSsimp i₀
        have : FiniteDimensional k (Pfam i₀) := hPfin i₀
        have hSfin0 : FiniteDimensional k (Sfam i₀) :=
          LinearMap.finiteDimensional_of_surjective ((πfam i₀).restrictScalars k)
            (LinearMap.range_eq_top.mpr (hπcov i₀).surjective)
        have hEndFin0 : FiniteDimensional k (Module.End Λ (Sfam i₀)) :=
          FiniteDimensional.of_injective
            ({ toFun := fun f ↦ f.restrictScalars k
               map_add' := fun _ _ ↦ rfl
               map_smul' := fun _ _ ↦ rfl } :
              Module.End Λ (Sfam i₀) →ₗ[k] ((Sfam i₀ : Type u) →ₗ[k] (Sfam i₀ : Type u)))
            (fun f g h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun h x)
        have hnt0 : Nontrivial (Sfam i₀) := hSsimp0.nontrivial
        have hntEnd0 : Nontrivial (Module.End Λ (Sfam i₀)) :=
          ⟨⟨1, 0, fun h10 ↦ let ⟨x, y, hxy⟩ := hnt0.exists_pair_ne
            hxy (by
              have hx : x = 0 := LinearMap.congr_fun h10 x
              have hy : y = 0 := LinearMap.congr_fun h10 y
              exact hx.trans hy.symm)⟩⟩
        have hpos0 : 0 < endSimpleDim k Sfam i₀ := by
          rw [endSimpleDim_apply]; exact Module.finrank_pos
        have heq0 : endSimpleDim k Sfam i₀ = 0 := (hd i₀).trans hd0
        omega
    · have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      exact nonneg_of_mul_nonneg_right h hdpos
  · exact mul_nonneg (Nat.cast_nonneg d)

/-- **Asai's $\delta$-Vector Semistability Identity (Algebraically Closed Base Field)**
: over an algebraically closed field `k`, `endSimpleDim k Sfam i = 1`
for every simple module `Sfam i` by Schur's lemma, so
`facClass k M = semistableTorsionClass k Sfam δ`. -/
theorem facClass_eq_semistableTorsionClass_of_isAlgClosed
    {n : ℕ} (Pfam Sfam : Fin n → ModuleCat.{u} Λ)
    (πfam : ∀ i, (Pfam i : Type u) →ₗ[Λ] (Sfam i : Type u))
    (hPfin : ∀ i, FiniteDimensional k (Pfam i))
    (hPneq : ∀ i j, i ≠ j → ¬ Nonempty (Pfam i ≅ Pfam j))
    (hPexh : ∀ Q : ModuleCat.{u} Λ, FiniteDimensional k Q → Projective Q → Indecomposable Q →
      ∃ i, Nonempty (Q ≅ Pfam i))
    (hSsimp : ∀ i, IsSimpleModule Λ (Sfam i)) (hπcov : ∀ i, TauCeti.IsProjectiveCover (πfam i))
    {M P : ModuleCat.{u} Λ} [FiniteDimensional k M] [FiniteDimensional k P] [IsAlgClosed k]
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
      IsBasicTauTiltingPair k M P) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    let : Module.Finite Λ P := Module.Finite.of_restrictScalars_finite k Λ P
    facClass k M =
      semistableTorsionClass k Sfam (fun i ↦ (pairDeltaVector Pfam M P i : ℝ)) := by
  refine facClass_eq_semistableTorsionClass_of_equal_endSimpleDim Pfam Sfam πfam hPfin hPneq
    hPexh hSsimp hπcov 1 (fun i ↦ ?_) hMP
  have : IsSimpleModule Λ (Sfam i) := hSsimp i
  have : FiniteDimensional k (Pfam i) := hPfin i
  have hSfin : FiniteDimensional k (Sfam i) :=
    LinearMap.finiteDimensional_of_surjective ((πfam i).restrictScalars k)
      (LinearMap.range_eq_top.mpr (hπcov i).surjective)
  rw [endSimpleDim_apply,
    (TauCeti.endAlgEquivSelfOfIsSimpleModule (k := k) (A := Λ)
      (S := Sfam i)).toLinearEquiv.finrank_eq,
    Module.finrank_self]

end AsaiIdentity

end ModuleCat
