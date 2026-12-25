module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over

import PaperLib.AlgebraicGeometry.Blowup.CenterAlgebra
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Strong Resolution Exceptional Loci, Density Obstructions, and SNC Boundary Structure

This module establishes (under standard Lean axioms) structural results on strong resolutions of
singularities,
principalizations, effective Cartier divisor pullbacks and factorizations, and algebraic simple
normal crossings (SNC) boundaries over a field `K`.

First, when `X.regularLocus` is open, any strong resolution `f : Y ⟶ X` satisfies
`(f.maxIsoOpen : Set X) = X.regularLocus` and `f.exceptionalLocus = f ⁻¹' X.regularLocusᶜ`, and
composing `f₁` with any desingularization `f₂ : Y ⟶ X₁` satisfies the exact exceptional-locus
union law `(f₂ ≫ f₁).exceptionalLocus = f₂ ⁻¹' f₁.exceptionalLocus ∪ f₂.exceptionalLocus`.

Second, we establish topological density obstructions: any scheme admitting a desingularization has
dense regular locus (so no nonempty scheme with empty regular locus admits a desingularization or
strong resolution), and any principalized ideal sheaf has dense open support complement (so the zero
ideal sheaf `⊥` on a nonempty scheme admits neither a principalization nor a log resolution).

Third, we show that effective Cartier divisors pull back to effective Cartier divisors along any
birational morphism out of a reduced scheme, and that on any scheme any factor of a product
`I * J` that is effective Cartier is itself effective Cartier.

Fourth, we prove isomorphism invariance of `Scheme.IdealSheafData.IsNormalCrossings`, stability of
SNC divisors under passing to the radical of any effective Cartier subdivisor `B` with
`D ≤ B.radical`, and smoothness over `Spec (.of K)` of every irreducible component of `D.subscheme`
equipped with its reduced induced closed subscheme structure.

## Main declarations

* `AlgebraicGeometry.IsStrongResolution.maxIsoOpen_eq_of_isOpen_regularLocus`,
  `AlgebraicGeometry.IsStrongResolution.exceptionalLocus_eq_preimage_compl_regularLocus`,
  `AlgebraicGeometry.IsStrongResolution.exceptionalLocus_comp`: exact maximal isomorphism open,
  exceptional locus, and composition union law for strong resolutions.
* `AlgebraicGeometry.IsDesingularization.dense_regularLocus`,
  `AlgebraicGeometry.AdmitsDesingularization.dense_regularLocus`,
  `AlgebraicGeometry.not_admitsDesingularization_of_regularLocus_eq_empty`,
  `AlgebraicGeometry.not_admitsStrongResolution_of_regularLocus_eq_empty`,
  `AlgebraicGeometry.IsPrincipalization.dense_support_compl`,
  `AlgebraicGeometry.not_isPrincipalization_bot`,
  `AlgebraicGeometry.not_isLogResolution_bot`: density obstructions for desingularizations,
  principalizations, and log resolutions.
* `AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_comap_of_isBirational`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_of_mul_left`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_of_mul_right`: birational pullback
  and factor splitting of effective Cartier divisors.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsNormalCrossings.of_isIso`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isNormalCrossings_comap_iff_of_isIso`,
  `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings`:
  `radical_of_isEffectiveCartier_of_le_radical`, `smooth_irreducibleComponent`:
  isomorphism invariance, subdivisor radical stability, and component smoothness for algebraic
  normal crossings divisors.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair

namespace AlgebraicGeometry

/-! ### 1. Exactness and Composition Laws for Strong Resolution Exceptional Loci -/

section ExceptionalLocus

private lemma maxIsoOpen_subset_regularLocus_of_isRegular {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsRegular Y] : (f.maxIsoOpen : Set X) ⊆ X.regularLocus := fun x hx ↦ by
  have : IsRegular (f ⁻¹ᵁ f.maxIsoOpen : Scheme.{u}) :=
    IsRegular.of_isOpenImmersion (f ⁻¹ᵁ f.maxIsoOpen).ι
  have hreg : IsRegular (f.maxIsoOpen : Scheme.{u}) :=
    IsRegular.of_isOpenImmersion (inv (f ∣_ f.maxIsoOpen))
  have hst := (isRegularLocalRing_stalk_iff_of_isOpenImmersion f.maxIsoOpen.ι ⟨x, hx⟩).mpr
    (hreg.isRegularLocalRing_stalk ⟨x, hx⟩)
  rw [Scheme.Opens.ι_apply] at hst
  exact Scheme.mem_regularLocus.mpr hst

/-- When `X.regularLocus` is open, the maximal isomorphism open of any strong resolution
`f : Y ⟶ X` coincides exactly with `X.regularLocus`. -/
theorem IsStrongResolution.maxIsoOpen_eq_of_isOpen_regularLocus {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsStrongResolution f] (hopen : IsOpen X.regularLocus) :
    (f.maxIsoOpen : Set X) = X.regularLocus :=
  Set.Subset.antisymm (maxIsoOpen_subset_regularLocus_of_isRegular f)
    (IsStrongResolution.le_maxIsoOpen_of_subset_regularLocus f
      (U := ⟨X.regularLocus, hopen⟩) Set.Subset.rfl)

/-- When `X.regularLocus` is open, the exceptional locus of any strong resolution `f : Y ⟶ X`
equals the preimage of the singular locus `X.regularLocusᶜ`. -/
theorem IsStrongResolution.exceptionalLocus_eq_preimage_compl_regularLocus {Y X : Scheme.{u}}
    (f : Y ⟶ X) [IsStrongResolution f] (hopen : IsOpen X.regularLocus) :
    f.exceptionalLocus = f ⁻¹' X.regularLocusᶜ := by
  rw [f.exceptionalLocus_eq_preimage_compl,
    IsStrongResolution.maxIsoOpen_eq_of_isOpen_regularLocus f hopen]

/-- **Exact composition law for strong resolution exceptional loci**: if `f₁ : X₁ ⟶ X` is a strong
resolution of a scheme `X` with open regular locus and `f₂ : Y ⟶ X₁` is any desingularization, then
`(f₂ ≫ f₁).exceptionalLocus = f₂ ⁻¹' f₁.exceptionalLocus ∪ f₂.exceptionalLocus`. -/
theorem IsStrongResolution.exceptionalLocus_comp {Y X₁ X : Scheme.{u}} (f₁ : X₁ ⟶ X)
    (f₂ : Y ⟶ X₁) [IsStrongResolution f₁] (hopen : IsOpen X.regularLocus)
    [IsDesingularization f₂] :
    (f₂ ≫ f₁).exceptionalLocus = f₂ ⁻¹' f₁.exceptionalLocus ∪ f₂.exceptionalLocus := by
  refine Set.Subset.antisymm (Scheme.Hom.exceptionalLocus_comp_subset f₂ f₁) ?_
  have hmax_sub : ((f₂ ≫ f₁).maxIsoOpen : Set X) ⊆ X.regularLocus :=
    maxIsoOpen_subset_regularLocus_of_isRegular (f₂ ≫ f₁)
  rintro y (hy₁ | hy₂)
  · rw [Set.mem_preimage,
      IsStrongResolution.exceptionalLocus_eq_preimage_compl_regularLocus f₁ hopen] at hy₁
    rw [Scheme.Hom.mem_exceptionalLocus_iff]
    exact fun hmem ↦ hy₁ (hmax_sub hmem)
  · rw [Scheme.Hom.mem_exceptionalLocus_iff] at hy₂ ⊢
    intro hmem
    let W : X.Opens := (f₂ ≫ f₁).maxIsoOpen
    have hWle : W ≤ f₁.maxIsoOpen :=
      IsStrongResolution.le_maxIsoOpen_of_subset_regularLocus f₁ hmax_sub
    have : IsIso (f₁ ∣_ W) := f₁.le_maxIsoOpen_iff.mp hWle
    have hcompW : IsIso ((f₂ ≫ f₁) ∣_ W) := (f₂ ≫ f₁).isIso_morphismRestrict_maxIsoOpen
    have : IsIso (f₂ ∣_ f₁ ⁻¹ᵁ W ≫ f₁ ∣_ W) := by rwa [morphismRestrict_comp] at hcompW
    have hf₂W : IsIso (f₂ ∣_ f₁ ⁻¹ᵁ W) := IsIso.of_isIso_comp_right (f₂ ∣_ f₁ ⁻¹ᵁ W) (f₁ ∣_ W)
    exact hy₂ (f₂.le_maxIsoOpen_iff.mpr hf₂W hmem)

end ExceptionalLocus

/-! ### 2. Density Obstructions for Desingularizations and Principalizations -/

section DensityObstructions

/-- If `f : Y ⟶ X` is a desingularization of `X`, then `X.regularLocus` is dense in `X`. -/
theorem IsDesingularization.dense_regularLocus {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsDesingularization f] : Dense X.regularLocus :=
  (IsBirational.dense_maxIsoOpen f).mono (maxIsoOpen_subset_regularLocus_of_isRegular f)

/-- Any scheme admitting a desingularization has topologically dense regular locus. -/
theorem AdmitsDesingularization.dense_regularLocus {X : Scheme.{u}}
    (h : AdmitsDesingularization X) : Dense X.regularLocus :=
  let ⟨_, f, _⟩ := h; IsDesingularization.dense_regularLocus f

/-- No nonempty scheme with empty regular locus admits a desingularization. -/
theorem not_admitsDesingularization_of_regularLocus_eq_empty {X : Scheme.{u}} [Nonempty X]
    (h : X.regularLocus = ∅) : ¬ AdmitsDesingularization X := fun had ↦
  Set.not_nonempty_empty (h ▸ had.dense_regularLocus.nonempty)

/-- No nonempty scheme with empty regular locus admits a strong resolution of singularities. -/
theorem not_admitsStrongResolution_of_regularLocus_eq_empty {X : Scheme.{u}} [Nonempty X]
    (h : X.regularLocus = ∅) : ¬ AdmitsStrongResolution X := fun hs ↦
  not_admitsDesingularization_of_regularLocus_eq_empty h hs.admitsDesingularization

/-- Any ideal sheaf `I` admitting a principalization `f : Y ⟶ X` has dense open support complement
`I.support.compl` in `X`. -/
theorem IsPrincipalization.dense_support_compl {X Y : Scheme.{u}} (I : X.IdealSheafData)
    (f : Y ⟶ X) [IsPrincipalization I f] : Dense (I.support.compl : Set X) := by
  have hdY : Dense ((I.comap f).support.compl : Set Y) :=
    (IsPrincipalization.isEffectiveCartier_comap (I := I) (f := f)).dense_support_compl
  refine dense_iff_inter_open.mpr fun U hU hUne ↦ ?_
  obtain ⟨_, hxU, y, rfl⟩ := (IsDominant.denseRange (f := f)).inter_open_nonempty U hU hUne
  obtain ⟨y', hy'U, hy'c⟩ := hdY.inter_open_nonempty (f ⁻¹' U) (hU.preimage f.continuous) ⟨y, hxU⟩
  exact ⟨f y', hy'U, fun hmem ↦ hy'c (by rwa [Scheme.IdealSheafData.support_comap])⟩

/-- On a nonempty scheme `X`, the zero ideal sheaf `⊥` admits no principalization. -/
theorem not_isPrincipalization_bot {X Y : Scheme.{u}} [Nonempty X] (f : Y ⟶ X) :
    ¬ IsPrincipalization (⊥ : X.IdealSheafData) f := fun _ ↦ by
  have hd := IsPrincipalization.dense_support_compl (⊥ : X.IdealSheafData) f
  rw [Scheme.IdealSheafData.support_bot] at hd
  obtain ⟨x, hx⟩ := hd.nonempty
  exact hx trivial

/-- On a nonempty `K`-scheme `X`, the zero ideal sheaf `⊥` admits no log resolution over `K`. -/
theorem not_isLogResolution_bot (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [Nonempty X] (f : Y ⟶ X)
    [f.IsOver (Spec (.of K))] : ¬ IsLogResolution K (⊥ : X.IdealSheafData) f := fun h ↦
  not_isPrincipalization_bot f h.toIsPrincipalization

end DensityObstructions

/-! ### 3. Birational Pullback and Factor Splitting of Effective Cartier Divisors -/

section EffectiveCartier

/-- **Birational pullback of effective Cartier divisors**: pulling back an effective Cartier divisor
`D` on `X` along any birational morphism `f : Y ⟶ X` from a reduced scheme `Y` yields an effective
Cartier divisor on `Y`. -/
theorem Scheme.IdealSheafData.isEffectiveCartier_comap_of_isBirational {Y X : Scheme.{u}}
    [IsReduced Y] {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) (f : Y ⟶ X)
    [hf : IsBirational f] : (D.comap f).IsEffectiveCartier := by
  have hdY : Dense (f ⁻¹ᵁ D.support.compl : Set Y) :=
    hf.dense_preimage hD.dense_support_compl
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
  intro y
  obtain ⟨U, hfyU, a, -, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff D).mp hD (f y)
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hfyU (f ⁻¹ᵁ U.val).isOpen
  let V' : Y.affineOpens := ⟨V, hV⟩
  let b : Γ(Y, V') := f.appLE U.val V'.val hVU a
  refine ⟨V', hyV, b, fun r₁ r₂ hr ↦ ?_,
    by rw [D.ideal_comap_of_le f U V' hVU, hUa, Ideal.map_span, Set.image_singleton]⟩
  have hbr : b * (r₁ - r₂) = 0 := by dsimp only [smul_eq_mul] at hr; linear_combination hr
  apply sub_eq_zero.mp
  refine eq_zero_of_basicOpen_eq_bot (r₁ - r₂) (eq_bot_iff.mpr fun z hz ↦ ?_)
  obtain ⟨z', hz'r, hz'c⟩ :=
    hdY.inter_open_nonempty (Y.basicOpen (r₁ - r₂) : Set Y) (Y.basicOpen (r₁ - r₂)).isOpen ⟨z, hz⟩
  have hz'V : z' ∈ V'.val := Y.basicOpen_le (r₁ - r₂) hz'r
  have hfz'a : f z' ∈ X.basicOpen a := by
    by_contra hna
    apply hz'c
    change f z' ∈ D.support
    rw [D.mem_support_iff_of_mem (hVU hz'V), hUa, Scheme.mem_zeroLocus_iff]
    intro s hs hqs
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hs
    exact hna ((Scheme.basicOpen_mul X a q ▸ hqs).1)
  have hz'b : z' ∈ Y.basicOpen b := by
    change z' ∈ Y.basicOpen (Y.presheaf.map (homOfLE hVU).op (f.app U.val a))
    rw [Scheme.basicOpen_res Y (f.app U.val a) (homOfLE hVU).op, ← Scheme.preimage_basicOpen]
    exact ⟨hz'V, hfz'a⟩
  have hmem0 : z' ∈ Y.basicOpen (0 : Γ(Y, V')) := hbr ▸ (Scheme.basicOpen_mul Y b (r₁ - r₂)).symm ▸
    ⟨hz'b, hz'r⟩
  exact (Scheme.basicOpen_zero Y V'.val ▸ hmem0).elim

/-- **Factor splitting of effective Cartier divisors (left)**: on any scheme `X`, if a product
`I * J` of ideal sheaves is an effective Cartier divisor, then `I` is an effective Cartier divisor.
-/
theorem Scheme.IdealSheafData.isEffectiveCartier_of_mul_left {X : Scheme.{u}}
    {I J : X.IdealSheafData} (hIJ : (I * J).IsEffectiveCartier) : I.IsEffectiveCartier :=
  hIJ.of_mul_left

/-- **Factor splitting of effective Cartier divisors (right)**: on any scheme `X`, if a
product `I * J` of ideal sheaves is an effective Cartier divisor, then `J` is an effective Cartier
divisor. -/
theorem Scheme.IdealSheafData.isEffectiveCartier_of_mul_right {X : Scheme.{u}}
    {I J : X.IdealSheafData} (hIJ : (I * J).IsEffectiveCartier) : J.IsEffectiveCartier :=
  hIJ.of_mul_right

end EffectiveCartier

/-! ### 4. SNC Isomorphism Invariance, Subdivisor Stability, and Component Smoothness -/

section NormalCrossingsBoundary

section AlgebraHelpers

private lemma exists_pow_mul_of_dvd_prime_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    {p g b : R} (hp : Prime p) :
    ∀ n : ℕ, g ∣ p ^ n * b → ∃ k : ℕ, ∃ g' : R, g = p ^ k * g' ∧ g' ∣ b
  | 0, h => ⟨0, g, by simp, by simpa using h⟩
  | n + 1, h => by
    rw [pow_succ', mul_assoc] at h
    by_cases hpg : p ∣ g
    · obtain ⟨g₁, rfl⟩ := hpg
      obtain ⟨q, hq⟩ := h
      have hg₁ : g₁ ∣ p ^ n * b := ⟨q, mul_left_cancel₀ hp.ne_zero (by linear_combination hq)⟩
      obtain ⟨k, g', rfl, hg'⟩ := exists_pow_mul_of_dvd_prime_pow_mul hp n hg₁
      exact ⟨k + 1, g', by rw [pow_succ', mul_assoc], hg'⟩
    · obtain ⟨q, hq⟩ := h
      obtain ⟨q', rfl⟩ := (hp.dvd_or_dvd ⟨p ^ n * b, hq.symm⟩).resolve_left hpg
      have hg : g ∣ p ^ n * b := ⟨q', mul_left_cancel₀ hp.ne_zero (by linear_combination hq)⟩
      exact exists_pow_mul_of_dvd_prime_pow_mul hp n hg

private lemma exists_associated_prod_pow_of_dvd_prod_pow {R ι : Type*} [CommRing R] [IsDomain R]
    (f : ι → R) :
    ∀ (s : Finset ι), (∀ i ∈ s, IsUnit (f i) ∨ Prime (f i)) →
      ∀ (m : ℕ) (g : R), g ∣ (∏ i ∈ s, f i) ^ m →
        ∃ e : ι → ℕ, Associated g (∏ i ∈ s, f i ^ e i) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ g hg
    rw [Finset.prod_empty, one_pow] at hg
    exact ⟨fun _ ↦ 0, associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hg)⟩
  | insert a s has ih =>
    intro hfa m g hg
    rw [Finset.prod_insert has, mul_pow] at hg
    have hfa' : ∀ i ∈ s, IsUnit (f i) ∨ Prime (f i) := fun i hi ↦
      hfa i (Finset.mem_insert_of_mem hi)
    rcases hfa a (Finset.mem_insert_self a s) with hu | hp
    · obtain ⟨q, hq⟩ := hg; obtain ⟨u, hu'⟩ := hu.pow m
      have hg' : g ∣ (∏ i ∈ s, f i) ^ m := ⟨(↑u⁻¹ : R) * q, by
        calc (∏ i ∈ s, f i) ^ m = (↑u⁻¹ : R) * (↑u * (∏ i ∈ s, f i) ^ m) := by simp [← mul_assoc]
          _ = g * ((↑u⁻¹ : R) * q) := by rw [hu', hq]; ring⟩
      obtain ⟨e, he⟩ := ih hfa' m g hg'
      refine ⟨Function.update e a 0, ?_⟩
      rw [Finset.prod_insert has, Function.update_self, pow_zero, one_mul]
      exact he.trans (Associated.of_eq (Finset.prod_congr rfl fun i hi ↦
        by rw [Function.update_of_ne (by rintro rfl; exact has hi)]))
    · obtain ⟨k, g', rfl, hg'⟩ := exists_pow_mul_of_dvd_prime_pow_mul hp m hg
      obtain ⟨e, he⟩ := ih hfa' m g' hg'
      refine ⟨Function.update e a k, ?_⟩
      rw [Finset.prod_insert has, Function.update_self]
      exact (Associated.mul_left (f a ^ k) he).trans (Associated.of_eq (congrArg (f a ^ k * ·)
        (Finset.prod_congr rfl fun i hi ↦
          by rw [Function.update_of_ne (by rintro rfl; exact has hi)])))

private lemma smooth_quotient_coord {K R : Type u} [Field K] [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : AlgebraicChart K σ I) (k : Fin c.n) :
    ((Ideal.Quotient.mk (Ideal.span {c.coord (MvPolynomial.X k)})).comp σ).Smooth := by
  let J : Ideal (MvPolynomial (Fin c.n) K) :=
    Ideal.span ((MvPolynomial.X : Fin c.n → MvPolynomial (Fin c.n) K) '' {k})
  let t : R := c.coord (MvPolynomial.X k)
  let eA := MvPolynomial.quotientSpanXImageEquiv K ({k} : Set (Fin c.n))
  let eR : (R ⧸ J.map c.coord) ≃+* (R ⧸ Ideal.span {t}) :=
    (Ideal.quotientEquivAlgOfEq R
      (by simp only [J, Ideal.map_span, Set.image_singleton, t])).toRingEquiv
  let ψ : MvPolynomial {j : Fin c.n // j ∉ ({k} : Set (Fin c.n))} K →+* (R ⧸ Ideal.span {t}) :=
    (eR.toRingHom.comp (Ideal.quotientMap (J.map c.coord) c.coord Ideal.le_comap_map)).comp
      eA.symm.toRingEquiv.toRingHom
  have hψ_et : ψ.Etale :=
    RingHom.Etale.respectsIso.2 _ eA.symm.toRingEquiv <|
      RingHom.Etale.respectsIso.1 _ eR <|
        RingHom.Etale.isStableUnderBaseChange.quotientMap c.coord J c.etale
  have hC_sm :
      (MvPolynomial.C :
        K →+* MvPolynomial {j : Fin c.n // j ∉ ({k} : Set (Fin c.n))} K).Smooth :=
    RingHom.smooth_algebraMap.mpr inferInstance
  have hcomp : ψ.comp MvPolynomial.C = (Ideal.Quotient.mk (Ideal.span {t})).comp σ := by
    ext a
    change eR (Ideal.quotientMap (J.map c.coord) c.coord Ideal.le_comap_map
      (eA.symm (MvPolynomial.C a))) = Ideal.Quotient.mk (Ideal.span {t}) (σ a)
    rw [MvPolynomial.quotientSpanXImageEquiv_symm_apply, MvPolynomial.rename_C,
      Ideal.quotientMap_mk, c.coord_C]
    rfl
  rw [← hcomp]
  exact RingHom.Smooth.comp hC_sm
    (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.mp hψ_et).isStandardSmooth.smooth

private lemma coord_X_mem_nonZeroDivisors {K R : Type*} [Field K] [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : AlgebraicChart K σ I) (k : Fin c.n) :
    c.coord (MvPolynomial.X k) ∈ nonZeroDivisors R := by
  let _ := c.coord.toAlgebra
  let _ : Algebra.Etale (MvPolynomial (Fin c.n) K) R := c.etale
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R)
    (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero (R := K) k))
  exact mem_nonZeroDivisors_iff_left.mpr fun x hmul ↦
    h (by simpa only [Algebra.smul_def, c.coord.algebraMap_toAlgebra, mul_zero] using hmul)

private lemma prime_algebraMap_coord_atPrime {K R : Type u} [Field K] [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : AlgebraicChart K σ I) (k : Fin c.n) (P : Ideal R) [P.IsPrime]
    (hkP : c.coord (MvPolynomial.X k) ∈ P) :
    Prime (algebraMap R (Localization.AtPrime P) (c.coord (MvPolynomial.X k))) := by
  let t : R := c.coord (MvPolynomial.X k)
  obtain ⟨Q, hQprime, rfl⟩ : ∃ Q : Ideal (R ⧸ Ideal.span {t}), Q.IsPrime ∧
      Q.comap (Ideal.Quotient.mk (Ideal.span {t})) = P :=
    ⟨P.map (Ideal.Quotient.mk (Ideal.span {t})),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]),
      by rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hkP)]⟩
  set P' := Q.comap (Ideal.Quotient.mk (Ideal.span {t}))
  set RP := Localization.AtPrime P'
  have ht_loc_nzd : algebraMap R RP t ∈ nonZeroDivisors RP :=
    IsLocalization.map_nonZeroDivisors_le P'.primeCompl RP ⟨t, coord_X_mem_nonZeroDivisors c k, rfl⟩
  have ht_ne : algebraMap R RP t ≠ 0 := fun h0 ↦
    one_ne_zero ((mem_nonZeroDivisors_iff_left.mp ht_loc_nzd) 1 (by simp [h0]))
  let _ : Algebra K (R ⧸ Ideal.span {t}) :=
    ((Ideal.Quotient.mk (Ideal.span {t})).comp σ).toAlgebra
  have : Algebra.Smooth K (R ⧸ Ideal.span {t}) :=
    RingHom.smooth_algebraMap.mp (smooth_quotient_coord c k)
  have : IsRegularRing (R ⧸ Ideal.span {t}) := TauCeti.IsRegularRing.of_smooth (R := K)
  have hspan : (Ideal.span {t}).map (algebraMap R RP) = Ideal.span {algebraMap R RP t} := by
    rw [Ideal.map_span, Set.image_singleton]
  have : IsLocalization Q.primeCompl (RP ⧸ (Ideal.span {t}).map (algebraMap R RP)) := by
    rw [← Q.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact (inferInstance : IsLocalization
      (Algebra.algebraMapSubmonoid (R ⧸ Ideal.span {t}) P'.primeCompl)
      (RP ⧸ (Ideal.span {t}).map (algebraMap R RP)))
  have : IsRegularLocalRing (RP ⧸ Ideal.span {algebraMap R RP t}) :=
    .of_ringEquiv ((IsLocalization.algEquiv Q.primeCompl _
      (Localization.AtPrime Q)).toRingEquiv.symm.trans
        (Ideal.quotientEquivAlgOfEq R hspan).toRingEquiv)
  exact (Ideal.span_singleton_prime ht_ne).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance)

private lemma exists_perm_image_castLE {n : ℕ} (S : Finset (Fin n)) :
    ∃ τ : Equiv.Perm (Fin n),
      ∏ j : Fin S.card,
          MvPolynomial.X (R := ℤ)
            (τ (Fin.castLE (S.card_le_univ.trans_eq (Fintype.card_fin n)) j)) =
        ∏ a ∈ S, MvPolynomial.X a := by
  classical
  let hle : S.card ≤ n := S.card_le_univ.trans_eq (Fintype.card_fin n)
  let T : Finset (Fin n) := Finset.univ.image (Fin.castLE hle)
  have hTcard : T.card = S.card := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hle), Finset.card_univ,
      Fintype.card_fin]
  let e₁ : {x : Fin n // x ∈ T} ≃ {x : Fin n // x ∈ S} := Fintype.equivOfCardEq (by simp [hTcard])
  let e₂ : {x : Fin n // x ∉ T} ≃ {x : Fin n // x ∉ S} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]; simp [hTcard])
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ T)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨τ, Finset.prod_bij (fun j _ ↦ τ (Fin.castLE hle j)) (fun j _ ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hle (τ.injective h)) (fun a ha ↦ ?_) (fun _ _ ↦ rfl)⟩
  · have hjT : Fin.castLE hle j ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    simp [τ, hjT]
  · obtain ⟨⟨b, hbT⟩, hb⟩ := e₁.surjective ⟨a, ha⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hbT
    exact ⟨j, Finset.mem_univ j, by simpa [τ, hbT] using congrArg Subtype.val hb⟩

end AlgebraHelpers

variable {K : Type u} [Field K]

/-- **Isomorphism descent of normal crossings**: if `f : X ⟶ Y` is an isomorphism of `K`-schemes
and `D.comap f` is an algebraic normal crossings divisor over `K`, then `D` is an algebraic normal
crossings divisor over `K`. -/
theorem Scheme.IdealSheafData.IsNormalCrossings.of_isIso {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] {D : Y.IdealSheafData}
    {f :
      X ⟶
      Y} [f.IsOver
      (Spec
      (.of
      K))] [IsIso f] (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K
        (D.comap f))) :
    (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D) := by
  have : (inv f).IsOver (Spec (.of K)) := ⟨by rw [IsIso.inv_comp_eq, CategoryTheory.comp_over]⟩
  have
    h :=
      _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings.comap_of_etale
      hD (inv f)
  rwa [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id] at h

/-- **Isomorphism invariance of normal crossings**: for an isomorphism `f : X ⟶ Y` of `K`-schemes,
`D.comap f` is an algebraic normal crossings divisor over `K` iff `D` is. -/
theorem Scheme.IdealSheafData.isNormalCrossings_comap_iff_of_isIso {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] {D : Y.IdealSheafData}
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [IsIso f] :
    (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K (D.comap f)) ↔
      (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D) :=
  ⟨Scheme.IdealSheafData.IsNormalCrossings.of_isIso, fun h ↦
    _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings.comap_of_etale
      h f⟩

private lemma mem_basicOpen_of_notMem_primeIdealOf {X : Scheme.{u}} {U : X.affineOpens}
    {x : X} (hxU : x ∈ U.val) {s : Γ(X, U)} (hs : s ∉ (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal) :
    x ∈ X.basicOpen s := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  have := U.property.isLocalization_stalk ⟨x, hxU⟩
  exact (X.mem_basicOpen s x hxU).mpr
    ((IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x)
      (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal s).mpr hs)

private lemma res_comp_baseRing_appLE {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {U : X.affineOpens} (s : Γ(X, U)) :
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.comp
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U.val le_top).hom) =
    (((Scheme.ΓSpecIso (.of K)).inv ≫
      (X ↘ Spec (.of K)).appLE ⊤ (X.basicOpen s) le_top).hom) := by
  rw [← X.baseRingToStructurePresheaf_app_eq_appLE K,
    ← X.baseRingToStructurePresheaf_app_eq_appLE K, ← CommRingCat.hom_comp,
    ← (X.baseRingToStructurePresheaf K).naturality]
  rfl

private lemma exists_subprod_radical_map_atPrime {R : Type u} [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : AlgebraicChart K σ I) (P : Ideal R) [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime P)] {g : R}
    (hle : I ≤ (Ideal.span {g}).radical) :
    ∃ S : Finset (Fin c.r),
      ((Ideal.span {g}).radical).map (algebraMap R (Localization.AtPrime P)) =
        Ideal.span {(algebraMap R (Localization.AtPrime P)
          (∏ i ∈ S, c.coord (MvPolynomial.X (Fin.castLE c.le i))))} := by
  classical
  let RP := Localization.AtPrime P
  let loc : R →+* RP := algebraMap R RP
  let xf : Fin c.r → RP := fun i ↦ loc (c.coord (MvPolynomial.X (Fin.castLE c.le i)))
  have hxf : ∀ i ∈ (Finset.univ : Finset (Fin c.r)), IsUnit (xf i) ∨ Prime (xf i) := fun i _ ↦ by
    by_cases hiP : c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ P
    · exact Or.inr (prime_algebraMap_coord_atPrime c (Fin.castLE c.le i) P hiP)
    · exact Or.inl (IsLocalization.map_units RP (⟨_, hiP⟩ : P.primeCompl))
  obtain ⟨m, hm⟩ := hle (c.mem_ideal_iff.mpr dvd_rfl)
  rw [Ideal.mem_span_singleton] at hm
  have hgen : c.generator = ∏ i : Fin c.r, c.coord (MvPolynomial.X (Fin.castLE c.le i)) := by
    simp only [c.generator_eq_prod, c.boundaryCoord_def]
  have hdvd : loc g ∣ (∏ i : Fin c.r, xf i) ^ m := by
    rw [← map_prod, ← hgen, ← map_pow]
    exact map_dvd loc hm
  obtain ⟨e, he⟩ := exists_associated_prod_pow_of_dvd_prod_pow xf Finset.univ hxf m (loc g) hdvd
  let S : Finset (Fin c.r) := Finset.univ.filter fun i ↦ 0 < e i
  let pS : R := ∏ i ∈ S, c.coord (MvPolynomial.X (Fin.castLE c.le i))
  refine ⟨S, ?_⟩
  have hgen_ne : loc c.generator ≠ 0 := fun h0 ↦ by
    have hnzd : loc c.generator ∈ nonZeroDivisors RP :=
      IsLocalization.map_nonZeroDivisors_le P.primeCompl RP
        ⟨_, c.generator_mem_nonZeroDivisors, rfl⟩
    exact one_ne_zero ((mem_nonZeroDivisors_iff_left.mp hnzd) 1 (by simp [h0]))
  have hgen_rad_loc : (Ideal.span {loc c.generator}).IsRadical := by
    rw [← Set.image_singleton, ← Ideal.map_span, ← c.ideal_eq_span_generator,
      ← Ideal.radical_eq_iff, ← IsLocalization.map_radical P.primeCompl RP I,
      Ideal.radical_eq_iff.mpr c.isRadical]
  have hpS_dvd_gen : loc pS ∣ loc c.generator := by
    rw [hgen, map_prod, map_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ S)
  have hpS_rad : (Ideal.span {loc pS}).IsRadical :=
    isRadical_iff_span_singleton.mp ((isRadical_iff_span_singleton.mpr hgen_rad_loc).of_dvd hgen_ne
      hpS_dvd_gen)
  have hprod_eq : (∏ i : Fin c.r, xf i ^ e i) = ∏ i ∈ S, xf i ^ e i := by
    symm
    refine Finset.prod_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
    have he0 : e i = 0 := Nat.eq_zero_of_not_pos (by simpa [S] using hiS)
    rw [he0, pow_zero]
  have hpS_dvd_g : loc pS ∣ loc g := by
    rw [map_prod]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun i hi ↦ ?_).trans (hprod_eq ▸ he.symm.dvd)
    exact dvd_pow_self (xf i) (Nat.ne_of_gt (Finset.mem_filter.mp hi).2)
  have hg_dvd_pow : loc g ∣ loc pS ^ (S.sup e) := by
    refine he.dvd.trans (hprod_eq.symm ▸ ?_)
    rw [map_prod, ← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi ↦ pow_dvd_pow (xf i) (Finset.le_sup hi)
  rw [IsLocalization.map_radical P.primeCompl RP (Ideal.span {g}), Ideal.map_span,
    Set.image_singleton]
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr
    ⟨S.sup e, Ideal.mem_span_singleton.mpr hg_dvd_pow⟩)
  rw [← Ideal.radical_eq_iff.mpr hpS_rad]
  exact Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton.mpr hpS_dvd_g))

/-- **Subdivisor radical stability of normal crossings**: if `D` is an algebraic normal crossings
divisor over `K`, `B` is an effective Cartier divisor, and `D ≤ B.radical` (meaning
`Supp(B) ⊆ Supp(D)`), then `B.radical` is an algebraic normal crossings divisor over `K`. -/
theorem Scheme.IdealSheafData.IsNormalCrossings.radical_of_isEffectiveCartier_of_le_radical
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {D B : X.IdealSheafData}
    (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D))
      (hB : B.IsEffectiveCartier) (hle : D ≤ B.radical) :
    (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K B.radical) := by
  classical
  have : IsRegular X := hD.isRegular
  rw [PaperLib.AlgebraicGeometry.ResolutionOfSingularities.isNormalCrossings_iff]
  intro x
  obtain ⟨U₀, hxU₀, g₀, -, hBg₀⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff B).mp hB x
  obtain ⟨U, hUU₀, hxU, ⟨c⟩⟩ := hD.exists_algebraicChart_le U₀.val hxU₀
  have hU : IsAffineOpen U.val := U.property
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  let g : Γ(X, U) := X.presheaf.map (homOfLE hUU₀).op g₀
  have hBg : B.ideal U = Ideal.span {g} := by
    rw [← B.map_ideal (U := U) (V := U₀) hUU₀, hBg₀, Ideal.map_span, Set.image_singleton]; rfl
  let P : Ideal Γ(X, U) := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  have hPprime : P.IsPrime := (hU.primeIdealOf ⟨x, hxU⟩).isPrime
  let RP := Localization.AtPrime P
  let loc : Γ(X, U) →+* RP := algebraMap Γ(X, U) RP
  have : IsRegularLocalRing RP := TauCeti.Excellence.mem_regularLocus.mp
    ((Scheme.mem_regularLocus_iff_primeIdealOf_mem hU hxU).mp
      (Scheme.mem_regularLocus.mpr inferInstance))
  have hleU : D.ideal U ≤ (Ideal.span {g}).radical := by
    rw [← hBg, ← Scheme.IdealSheafData.radical_ideal]; exact hle U
  obtain ⟨S, hrad_loc⟩ := exists_subprod_radical_map_atPrime c P hleU
  rw [← hBg] at hrad_loc
  let pS : Γ(X, U) := ∏ i ∈ S, c.coord (MvPolynomial.X (Fin.castLE c.le i))
  obtain ⟨s₁, hs₁P, hs₁_mem⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl RP _ pS).mp
      (hrad_loc ▸ Ideal.mem_span_singleton_self (loc pS))
  obtain ⟨s₂, hs₂P, hs₂_le⟩ := Ideal.exists_notMem_smul_le_span_singleton_of_map_le (P := P) RP
    (IsNoetherian.noetherian (B.ideal U).radical) hrad_loc.le
  let s : Γ(X, U) := s₁ * s₂
  have hsP : s ∉ P := fun h ↦ (hPprime.mem_or_mem h).elim hs₁P hs₂P
  let U' : X.affineOpens := X.affineBasicOpen s
  have hxU' : x ∈ U'.val := mem_basicOpen_of_notMem_primeIdealOf hxU hsP
  let res := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
  have : IsLocalization.Away s Γ(X, X.basicOpen s) := hU.isLocalization_basicOpen s
  have hres_s : IsUnit (res s) := IsLocalization.Away.algebraMap_isUnit (S := Γ(X, X.basicOpen s)) s
  have hres_s₁ : IsUnit (res s₁) := isUnit_of_mul_isUnit_left (by simpa [s, map_mul] using hres_s)
  have hres_s₂ : IsUnit (res s₂) := isUnit_of_mul_isUnit_right (by simpa [s, map_mul] using hres_s)
  have hB'_eq : B.radical.ideal U' = Ideal.span {res pS} := by
    rw [Scheme.IdealSheafData.radical_ideal, ← B.map_ideal_basicOpen U s]
    change ((B.ideal U).map (algebraMap Γ(X, U) Γ(X, X.basicOpen s))).radical = Ideal.span {res pS}
    rw [← IsLocalization.map_radical (.powers s) Γ(X, X.basicOpen s) (B.ideal U)]
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro y hy
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp
        (hs₂_le (Submodule.smul_mem_pointwise_smul y s₂ _ hy))
      obtain ⟨u, hu⟩ := hres_s₂
      refine Ideal.mem_span_singleton'.mpr ⟨(↑u⁻¹ : Γ(X, X.basicOpen s)) * res q, ?_⟩
      have hq' : res s₂ * res y = res q * res pS := by
        rw [← map_mul, ← smul_eq_mul, ← hq, map_mul]
      calc ((↑u⁻¹ : Γ(X, X.basicOpen s)) * res q) * res pS
          = (↑u⁻¹ : Γ(X, X.basicOpen s)) * (↑u * res y) := by rw [mul_assoc, ← hq', hu]
        _ = res y := by simp [← mul_assoc]
    · rw [Ideal.span_singleton_le_iff_mem]
      obtain ⟨u, hu⟩ := hres_s₁
      have h1 : res s₁ * res pS ∈ ((B.ideal U).radical).map res := by
        rw [← map_mul]; exact Ideal.mem_map_of_mem res hs₁_mem
      have h2 : res pS ∈ ((B.ideal U).radical).map res := by
        simpa [← mul_assoc, ← hu] using
          ((B.ideal U).radical.map res).mul_mem_left (↑u⁻¹ : Γ(X, X.basicOpen s)) h1
      exact h2
  have het : res.Etale :=
    (RingHom.etale_algebraMap (R := Γ(X, U)) (S := Γ(X, X.basicOpen s))).mpr
      (Algebra.Etale.of_isLocalizationAway s)
  let S' : Finset (Fin c.n) := S.image (Fin.castLE c.le)
  obtain ⟨τ, hτ_int⟩ := exists_perm_image_castLE S'
  let hleS' : S'.card ≤ c.n := S'.card_le_univ.trans_eq (Fintype.card_fin c.n)
  have hτ_K : MvPolynomial.renameEquiv K τ
      (∏ j : Fin S'.card, MvPolynomial.X (Fin.castLE hleS' j)) =
      ∏ i ∈ S, MvPolynomial.X (Fin.castLE c.le i) := by
    have hmap := congrArg (MvPolynomial.map (Int.castRingHom K)) hτ_int
    simp only [map_prod, MvPolynomial.map_X] at hmap
    rw [MvPolynomial.renameEquiv_apply, map_prod]
    simp only [MvPolynomial.rename_X]
    rw [hmap, Finset.prod_image (fun a _ b _ h ↦ Fin.castLE_injective c.le h)]
  refine ⟨U', hxU', ⟨{
    n := c.n
    r := S'.card
    le := hleS'
    coord := (res.comp c.coord).comp (MvPolynomial.renameEquiv K τ).toRingHom
    coord_comp_C := by
      ext a
      change res (c.coord (MvPolynomial.renameEquiv K τ (MvPolynomial.C a))) = _
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, c.coord_C]
      exact RingHom.congr_fun (res_comp_baseRing_appLE s) a
    etale := (het.comp c.etale).comp
      (RingHom.Etale.of_bijective (MvPolynomial.renameEquiv K τ).bijective)
    ideal_eq := by
      rw [hB'_eq]
      congr 1
      change ({res pS} : Set Γ(X, U')) =
        {res (c.coord (MvPolynomial.renameEquiv K τ
          (∏ j : Fin S'.card, MvPolynomial.X (Fin.castLE hleS' j))))}
      simp only [pS, hτ_K, map_prod]
  }⟩⟩

private lemma ker_subschemeι_vanishingIdeal_comp {X : Scheme.{u}} {D : X.IdealSheafData}
    (Zc : Closeds D.subscheme) (ZX : Closeds X) (hZX : (ZX : Set X) = D.subschemeι '' Zc) :
    let j := (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι ≫ D.subschemeι
    Set.range j = (ZX : Set X) ∧ j.ker = Scheme.IdealSheafData.vanishingIdeal ZX := by
  intro j
  have hrange : Set.range j = (ZX : Set X) := by
    change Set.range (D.subschemeι ∘ (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι) = _
    rw [Set.range_comp, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, hZX]
  refine ⟨hrange, le_antisymm ?_
    (Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset j (by rw [hrange]))⟩
  have hsupp_eq : j.ker.support = ZX := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ j.range_subset_ker_support (hrange.symm ▸ hx))
    by_contra hnx
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUZ⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hnx ZX.isClosed'.isOpen_compl
    have hemp : j ⁻¹ᵁ U = ⊥ := eq_bot_iff.mpr fun w hw ↦
      hUZ hw (show j w ∈ (ZX : Set X) from hrange ▸ ⟨w, rfl⟩)
    have h1 : (1 : Γ(X, U)) ∈ j.ker.ideal ⟨U, hU⟩ := by
      rw [j.ker_apply, RingHom.mem_ker]
      have : Subsingleton Γ((Scheme.IdealSheafData.vanishingIdeal Zc).subscheme, j ⁻¹ᵁ U) :=
        hemp ▸ inferInstance
      exact Subsingleton.elim _ _
    have hx' := (j.ker.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU).mp hx
    rw [Scheme.mem_zeroLocus_iff] at hx'
    exact hx' 1 h1 (by simpa using hxU)
  rw [← hsupp_eq, Scheme.IdealSheafData.vanishingIdeal_support]
  exact j.ker.le_radical

private lemma isPrime_and_minimal_vanishingIdeal_of_irreducibleComponent {X : Scheme.{u}}
    {D : X.IdealSheafData} {Z : Set D.subscheme} (hZ : Z ∈ irreducibleComponents D.subscheme)
    (ZX : Closeds X) (hZX : (ZX : Set X) = D.subschemeι '' Z)
    (U : X.affineOpens) {x : X} (hxZ : x ∈ (ZX : Set X)) (hxU : x ∈ U.val) :
    let q : Ideal Γ(X, U) := (Scheme.IdealSheafData.vanishingIdeal ZX).ideal U
    q.IsPrime ∧ q ≤ (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal ∧ D.ideal U ≤ q ∧
      ∀ q' : Ideal Γ(X, U), q'.IsPrime → D.ideal U ≤ q' → q' ≤ q → q' = q := by
  intro q
  have hU : IsAffineOpen U.val := U.property
  have hZX_irred : IsIrreducible (ZX : Set X) :=
    hZX ▸ hZ.1.image _ D.subschemeι.continuous.continuousOn
  have hZX_sub_D : (ZX : Set X) ⊆ (D.support : Set X) := by
    rw [hZX]; rintro _ ⟨w, -, rfl⟩; exact D.range_subschemeι ▸ ⟨w, rfl⟩
  have hZX_max : ∀ W : Set X, IsIrreducible W → (ZX : Set X) ⊆ W → W ⊆ (D.support : Set X) →
      W = (ZX : Set X) := fun W hWirr hZXW hWD ↦ by
    have hrange : W ⊆ Set.range D.subschemeι := D.range_subschemeι.symm ▸ hWD
    have hpre_irr : IsIrreducible (D.subschemeι ⁻¹' W) := by
      refine ⟨?_, fun U₁ U₂ hU₁ hU₂ ⟨w₁, hw₁W, hw₁⟩ ⟨w₂, hw₂W, hw₂⟩ ↦ ?_⟩
      · obtain ⟨y, hyW⟩ := hWirr.1
        obtain ⟨w, rfl⟩ := hrange hyW
        exact ⟨w, hyW⟩
      · obtain ⟨V₁, hV₁, rfl⟩ := D.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp hU₁
        obtain ⟨V₂, hV₂, rfl⟩ := D.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp hU₂
        obtain ⟨y, hyW, hy1, hy2⟩ :=
          hWirr.2 V₁ V₂ hV₁ hV₂ ⟨D.subschemeι w₁, hw₁W, hw₁⟩ ⟨D.subschemeι w₂, hw₂W, hw₂⟩
        obtain ⟨w, rfl⟩ := hrange hyW
        exact ⟨w, hyW, hy1, hy2⟩
    have heq : D.subschemeι ⁻¹' W = Z :=
      (hZ.eq_of_le hpre_irr fun w hw ↦ hZXW (hZX ▸ ⟨w, hw, rfl⟩)).symm
    refine Set.Subset.antisymm (fun y hyW ↦ ?_) hZXW
    obtain ⟨w, rfl⟩ := hrange hyW
    exact hZX ▸ ⟨w, heq ▸ hyW, rfl⟩
  let S : Set (PrimeSpectrum Γ(X, U)) := hU.fromSpec ⁻¹' (ZX : Set X)
  have hq_eq : q = PrimeSpectrum.vanishingIdeal S := Scheme.IdealSheafData.vanishingIdeal_ideal _ _
  have hpS : hU.primeIdealOf ⟨x, hxU⟩ ∈ S := by
    change hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) ∈ (ZX : Set X)
    rwa [hU.fromSpec_primeIdealOf]
  have hS_irred : IsIrreducible S := by
    refine ⟨⟨hU.primeIdealOf ⟨x, hxU⟩, hpS⟩, fun U₁ U₂ hU₁ hU₂ ⟨p₁, hp₁S, hp₁⟩ ⟨p₂, hp₂S, hp₂⟩ ↦ ?_⟩
    obtain ⟨y, hyZ, ⟨q₁, hq₁, rfl⟩, ⟨q₂, hq₂, h12⟩⟩ :=
      hZX_irred.2 _ _ (hU.fromSpec.isOpenEmbedding.isOpenMap U₁ hU₁)
        (hU.fromSpec.isOpenEmbedding.isOpenMap U₂ hU₂)
        ⟨hU.fromSpec p₁, hp₁S, p₁, hp₁, rfl⟩ ⟨hU.fromSpec p₂, hp₂S, p₂, hp₂, rfl⟩
    exact ⟨q₁, hyZ, hq₁, hU.fromSpec.isOpenEmbedding.injective h12 ▸ hq₂⟩
  refine ⟨hq_eq ▸ PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hS_irred,
    hq_eq ▸ fun a ha ↦ (PrimeSpectrum.mem_vanishingIdeal S a).mp ha _ hpS,
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp hZX_sub_D) U,
    fun q' hq' hDq' hq'q ↦ ?_⟩
  let p' : PrimeSpectrum Γ(X, U) := ⟨q', hq'⟩
  let η' : X := hU.fromSpec p'
  have hη'_mem_D : η' ∈ (D.support : Set X) :=
    (Set.ext_iff.mp (D.fromSpec_preimage_support hU) p').mpr
      ((PrimeSpectrum.mem_zeroLocus p' (D.ideal U : Set Γ(X, U))).mpr hDq')
  have hZU_sub : (ZX : Set X) ∩ U.val ⊆ closure {η'} := by
    rintro y ⟨hyZ, hyU⟩
    let p := hU.primeIdealOf ⟨y, hyU⟩
    have hpS' : p ∈ S := by change hU.fromSpec p ∈ (ZX : Set X); rwa [hU.fromSpec_primeIdealOf]
    have hq'p : p' ≤ p :=
      hq'q.trans (hq_eq ▸ fun a ha ↦ (PrimeSpectrum.mem_vanishingIdeal S a).mp ha p hpS')
    have hspecX : η' ⤳ y := by
      have h := ((PrimeSpectrum.le_iff_specializes p' p).mp hq'p).map hU.fromSpec.continuous
      rwa [hU.fromSpec_primeIdealOf] at h
    exact hspecX.mem_closure
  have hdense : (ZX : Set X) ⊆ closure ((ZX : Set X) ∩ U.val) := fun y hyZ ↦
    mem_closure_iff.mpr fun V hV hyV ↦
      let ⟨w, hwZ, hwV, hwU⟩ := hZX_irred.2 V U.val hV U.val.isOpen ⟨y, hyZ, hyV⟩ ⟨x, hxZ, hxU⟩
      ⟨w, hwV, hwZ, hwU⟩
  have hWeq : closure {η'} = (ZX : Set X) :=
    hZX_max (closure {η'}) isIrreducible_singleton.closure
      (hdense.trans (closure_minimal hZU_sub isClosed_closure))
      (D.support.isClosed'.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη'_mem_D))
  have hη'_Z : η' ∈ (ZX : Set X) := hWeq ▸ subset_closure (Set.mem_singleton η')
  exact le_antisymm hq'q (hq_eq ▸ fun a ha ↦ (PrimeSpectrum.mem_vanishingIdeal S a).mp ha _ hη'_Z)

/-- **Smoothness of irreducible components of an SNC divisor**: every irreducible component `Z` of
`D.subscheme`, endowed with its reduced induced closed subscheme structure, is smooth over
`Spec (.of K)`. -/
theorem Scheme.IdealSheafData.IsNormalCrossings.smooth_irreducibleComponent
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {D : X.IdealSheafData}
    (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D))
      (Z : Set D.subscheme)
    (hZ : Z ∈ irreducibleComponents D.subscheme) :
    Smooth ((Scheme.IdealSheafData.vanishingIdeal
      ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme ↘ Spec (.of K)) := by
  have : IsRegular X := hD.isRegular
  let Zc : Closeds D.subscheme := ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
  let IZ : D.subscheme.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Zc
  let j : IZ.subscheme ⟶ X := IZ.subschemeι ≫ D.subschemeι
  have hj_over : j ≫ X ↘ Spec (.of K) = IZ.subscheme ↘ Spec (.of K) := rfl
  let ZX : Closeds X :=
      ⟨D.subschemeι '' Z, D.subschemeι.isClosedEmbedding.isClosedMap Z Zc.isClosed'⟩
  obtain ⟨hrange_j, hj_ker⟩ := ker_subschemeι_vanishingIdeal_comp Zc ZX rfl
  have hloc : ∀ z : IZ.subscheme, ∃ W : IZ.subscheme.affineOpens, z ∈ W.val ∧
      ((IZ.subscheme ↘ Spec (.of K)).appLE ⊤ W.val le_top).hom.Smooth := fun z ↦ by
    let x : X := j z
    obtain
      ⟨U,
      hxU,
      ⟨c⟩⟩
      := (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.isNormalCrossings_iff K D).mp hD x
    have hU : IsAffineOpen U.val := U.property
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    let P : Ideal Γ(X, U) := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
    let RP := Localization.AtPrime P
    let loc : Γ(X, U) →+* RP := algebraMap Γ(X, U) RP
    let q : Ideal Γ(X, U) := (Scheme.IdealSheafData.vanishingIdeal ZX).ideal U
    have hxZ : x ∈ (ZX : Set X) := hrange_j ▸ ⟨z, rfl⟩
    obtain ⟨hq_prime, hq_le_P, hD_le_q, hq_min⟩ :=
      isPrime_and_minimal_vanishingIdeal_of_irreducibleComponent hZ ZX rfl U hxZ hxU
    have hgen : c.generator = ∏ i : Fin c.r, c.coord (MvPolynomial.X (Fin.castLE c.le i)) := by
      simp only [c.generator_eq_prod, c.boundaryCoord_def]
    have hgen_q : ∏ i : Fin c.r, c.coord (MvPolynomial.X (Fin.castLE c.le i)) ∈ q := by
      rw [← hgen]; exact hD_le_q (c.mem_ideal_iff.mpr dvd_rfl)
    obtain ⟨i₀, _, hi₀q⟩ := hq_prime.prod_mem_iff.mp hgen_q
    let t₀ : Γ(X, U) := c.coord (MvPolynomial.X (Fin.castLE c.le i₀))
    have hprime_t₀ : (Ideal.span {loc t₀}).IsPrime :=
      (Ideal.span_singleton_prime (prime_algebraMap_coord_atPrime c _ P (hq_le_P hi₀q)).ne_zero).mpr
        (prime_algebraMap_coord_atPrime c _ P (hq_le_P hi₀q))
    let q' : Ideal Γ(X, U) := (Ideal.span {loc t₀}).comap loc
    have hDq' : D.ideal U ≤ q' := by
      rw [c.ideal_eq_span_generator, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
        Ideal.mem_span_singleton, hgen, map_prod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
    have hq'_le_q : q' ≤ q := fun a ha ↦ by
      have ha' : loc a ∈ q.map loc :=
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem loc hi₀q)) ha
      obtain ⟨u, huP, hua⟩ :=
        (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl RP q a).mp ha'
      exact (hq_prime.mem_or_mem hua).resolve_left fun huq ↦ huP (hq_le_P huq)
    have hq'_eq : q' = q := hq_min q' (hprime_t₀.comap loc) hDq' hq'_le_q
    have hq_loc : q.map loc = Ideal.span {loc t₀} := by
      rw [← hq'_eq]
      refine le_antisymm Ideal.map_comap_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      exact Ideal.mem_map_of_mem loc (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _))
    obtain ⟨s, hsP, hs_le⟩ := Ideal.exists_notMem_smul_le_span_singleton_of_map_le (P := P) RP
      (IsNoetherian.noetherian q) hq_loc.le
    let U' : X.affineOpens := X.affineBasicOpen s
    have hxU' : x ∈ U'.val := mem_basicOpen_of_notMem_primeIdealOf hxU hsP
    let res := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom
    have : IsLocalization.Away s Γ(X, X.basicOpen s) := hU.isLocalization_basicOpen s
    have hq'_ideal : j.ker.ideal U' = Ideal.span {res t₀} := by
      rw [hj_ker, ← (Scheme.IdealSheafData.vanishingIdeal ZX).map_ideal_basicOpen U s]
      exact Ideal.map_algebraMap_away_eq_span_singleton hi₀q hs_le
    have het : res.Etale :=
      (RingHom.etale_algebraMap (R := Γ(X, U)) (S := Γ(X, X.basicOpen s))).mpr
        (Algebra.Etale.of_isLocalizationAway s)
    have hsm_quot : ((Ideal.Quotient.mk (Ideal.span {res t₀})).comp
        (((Scheme.ΓSpecIso (.of K)).inv ≫
          (X ↘ Spec (.of K)).appLE ⊤ (X.basicOpen s) le_top).hom)).Smooth := by
      rw [← res_comp_baseRing_appLE s, ← RingHom.comp_assoc]
      exact smooth_quotient_coord (c.map res het (D.map_ideal_basicOpen U s)) (Fin.castLE c.le i₀)
    let W : IZ.subscheme.affineOpens := ⟨j ⁻¹ᵁ X.basicOpen s, U'.property.preimage j⟩
    have hsurj_j : Function.Surjective (j.app (X.basicOpen s)).hom :=
      j.app_surjective (X.basicOpen s) U'.property
    have hker_j : RingHom.ker (j.app (X.basicOpen s)).hom = Ideal.span {res t₀} :=
      (j.ker_apply U').symm.trans hq'_ideal
    let eW : (Γ(X, X.basicOpen s) ⧸ Ideal.span {res t₀}) ≃+* Γ(IZ.subscheme, W) :=
      (Ideal.quotientEquivAlgOfEq Γ(X, X.basicOpen s) hker_j.symm).toRingEquiv.trans
        (RingHom.quotientKerEquivOfSurjective hsurj_j)
    let eK := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    have happ_eq : ((IZ.subscheme ↘ Spec (.of K)).appLE ⊤ W.val le_top).hom =
        eW.toRingHom.comp (((Ideal.Quotient.mk (Ideal.span {res t₀})).comp
          (((Scheme.ΓSpecIso (.of K)).inv ≫
            (X ↘ Spec (.of K)).appLE ⊤ (X.basicOpen s) le_top).hom)).comp
          eK.toRingHom) := by
      ext a
      have h1 : (IZ.subscheme ↘ Spec (.of K)).appLE ⊤ W.val le_top =
          (X ↘ Spec (.of K)).appLE ⊤ (X.basicOpen s) le_top ≫ j.app (X.basicOpen s) := by
        rw [← hj_over]
        dsimp only [Scheme.Hom.appLE, W]
        rw [Scheme.Hom.comp_app, Category.assoc, Category.assoc]
        exact congrArg ((X ↘ Spec (.of K)).app ⊤ ≫ ·) (j.naturality (homOfLE le_top).op).symm
      rw [h1, CommRingCat.hom_comp, RingHom.comp_apply]
      change (j.app (X.basicOpen s)).hom
          (((X ↘ Spec (.of K)).appLE ⊤ (X.basicOpen s) le_top).hom a) =
        RingHom.quotientKerEquivOfSurjective hsurj_j
          (Ideal.quotientEquivAlgOfEq Γ(X, X.basicOpen s) hker_j.symm
            (Ideal.Quotient.mk (Ideal.span {res t₀})
              (((X ↘ Spec (.of K)).appLE ⊤ (X.basicOpen s) le_top).hom
                ((Scheme.ΓSpecIso (.of K)).inv ((Scheme.ΓSpecIso (.of K)).hom a)))))
      rw [Iso.hom_inv_id_apply, Ideal.quotientEquivAlgOfEq_mk,
        RingHom.quotientKerEquivOfSurjective_apply_mk]
    refine ⟨W, hxU', ?_⟩
    rw [happ_eq]
    exact RingHom.Smooth.respectsIso.1 _ eW (RingHom.Smooth.respectsIso.2 _ eK hsm_quot)
  choose W hzW hWsm using hloc
  exact HasRingHomProperty.of_iSup_eq_top (P := @Smooth) W
    (eq_top_iff.mpr fun z _ ↦ Opens.mem_iSup.mpr ⟨z, hzW z⟩) hWsm

end NormalCrossingsBoundary

end AlgebraicGeometry
