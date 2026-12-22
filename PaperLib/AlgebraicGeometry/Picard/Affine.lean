module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard

/-!
# The Affine Picard Isomorphism $\mathrm{Pic}(R) \cong \mathrm{Pic}(\mathrm{Spec}\,R)$

Building on `TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard` (which establishes the
invertibility correspondence between invertible $R$-modules and invertible
$\mathcal{O}_{\mathrm{Spec}\,R}$-modules and the canonical equivalences
`LineBundleClass.specEquivPic` and `LineBundleClass.equivPicOfIsAffine`), this module provides:

* the integral-domain comparison $\mathrm{Cl}(R) \simeq^* \mathrm{Pic}(\mathrm{Spec}\,R)$
  (`TauCeti.AlgebraicGeometry.classGroupMulEquivSpecPic`),
* domain-authentic non-vacuity witnesses showing that $\mathrm{Pic}(\mathbb{Z}[\sqrt{-5}])$ and
  $\mathrm{Pic}(\mathrm{Spec}\,\mathbb{Z}[\sqrt{-5}])$ are nontrivial, and
* compatibility interfaces (`TauCeti.AlgebraicGeometry.InvertibleSheaf.tilde`,
  `TauCeti.AlgebraicGeometry.specPicMulEquiv`, and specialized vanishing instances) retained for
  existing downstream `PaperLib` callers pending migration to `LineBundleClass.specEquivPic` and
  `LineBundleClass.subsingleton_spec`.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.tilde`: the invertible sheaf $\widetilde{M}$ on
  $\mathrm{Spec}\,R$ attached to an invertible $R$-module $M$.
* `TauCeti.AlgebraicGeometry.specPicHom`, `TauCeti.AlgebraicGeometry.specPicMulEquiv`, and
  `TauCeti.AlgebraicGeometry.pullback_specPicMulEquiv`: the affine Picard comparison homomorphism,
  group isomorphism $\mathrm{Pic}(R) \simeq^* \mathrm{Pic}(\mathrm{Spec}\,R)$, and base-change
  naturality.
* `TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_of_isAffine_of_isLocalRing`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_of_finite_maximalSpectrum`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_of_isGCDMonoid`, and
  `TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_spec_int`: vanishing of $\mathrm{Pic}(X)$
  over local, semilocal, and GCD affine coordinate rings, including $\mathrm{Spec}\,\mathbb{Z}$.
* `TauCeti.AlgebraicGeometry.classGroupMulEquivSpecPic`: the canonical isomorphism
  $\mathrm{Cl}(R) \simeq^* \mathrm{Pic}(\mathrm{Spec}\,R)$ for an integral domain $R$.
* `CommRing.Pic.nontrivial_zsqrtd_neg_five` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.nontrivial_spec_zsqrtd_neg_five`: nontriviality of
  $\mathrm{Pic}(\mathbb{Z}[\sqrt{-5}])$ and $\mathrm{Pic}(\mathrm{Spec}\,\mathbb{Z}[\sqrt{-5}])$.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace CommRing.Pic

-- Kept global: synthesized downstream by `AffineSpace.PolynomialPicard.Picard`.
/-- Domain-authentic non-vacuity witness: the Picard group `Pic(ℤ[√-5])` is nontrivial, witnessed
by the non-principal invertible ideal `(2, 1 + √-5)` in `ℤ[√-5]`. -/
noncomputable instance nontrivial_zsqrtd_neg_five :
    Nontrivial (CommRing.Pic (Zsqrtd (-5))) := by
  have hdom : NoZeroDivisors (Zsqrtd (-5)) :=
    ⟨fun {a b} hab ↦ by
      have h := congr_arg Zsqrtd.norm hab
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero,
        Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0),
        Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0)] at h
      exact h⟩
  have : IsDomain (Zsqrtd (-5)) := NoZeroDivisors.to_isDomain (Zsqrtd (-5))
  let K := FractionRing (Zsqrtd (-5))
  let α : Zsqrtd (-5) := ⟨1, 1⟩
  let β : Zsqrtd (-5) := ⟨1, -1⟩
  have hαβ : α * β = (2 : Zsqrtd (-5)) * 3 := by decide
  have h2_ne : (2 : Zsqrtd (-5)) ≠ 0 := by decide
  have ha2_ne : algebraMap (Zsqrtd (-5)) K 2 ≠ 0 :=
    fun h ↦ h2_ne (IsFractionRing.injective (Zsqrtd (-5)) K (h.trans (map_zero _).symm))
  let a2 : K := algebraMap (Zsqrtd (-5)) K 2
  let aα : K := algebraMap (Zsqrtd (-5)) K α
  let aβ : K := algebraMap (Zsqrtd (-5)) K β
  let I : Submodule (Zsqrtd (-5)) K := Submodule.span (Zsqrtd (-5)) {a2, aα}
  let J : Submodule (Zsqrtd (-5)) K := Submodule.span (Zsqrtd (-5)) {1, a2⁻¹ * aβ}
  have hmul3 : aα * (a2⁻¹ * aβ) = algebraMap (Zsqrtd (-5)) K 3 := by
    have h1 : aα * aβ = a2 * algebraMap (Zsqrtd (-5)) K 3 := by
      change algebraMap (Zsqrtd (-5)) K α * algebraMap (Zsqrtd (-5)) K β = _
      rw [← map_mul, hαβ, map_mul]
    calc aα * (a2⁻¹ * aβ) = a2⁻¹ * (aα * aβ) := by ring
      _ = a2⁻¹ * (a2 * algebraMap (Zsqrtd (-5)) K 3) := by rw [h1]
      _ = algebraMap (Zsqrtd (-5)) K 3 := by rw [← mul_assoc, inv_mul_cancel₀ ha2_ne, one_mul]
  have hIJ : I * J = 1 := by
    apply le_antisymm
    · rw [Submodule.span_mul_span, Submodule.span_le, Submodule.one_eq_range]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact ⟨2, (mul_one a2).symm⟩
        · rw [Set.mem_singleton_iff.mp hy']
          refine ⟨β, ?_⟩
          change algebraMap (Zsqrtd (-5)) K β = a2 * (a2⁻¹ * aβ)
          rw [← mul_assoc, mul_inv_cancel₀ ha2_ne, one_mul]
      · rw [Set.mem_singleton_iff.mp hx']
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact ⟨α, (mul_one aα).symm⟩
        · rw [Set.mem_singleton_iff.mp hy']
          exact ⟨3, hmul3.symm⟩
    · rw [Submodule.one_le]
      have h3 : algebraMap (Zsqrtd (-5)) K 3 ∈ I * J := by
        rw [← hmul3]
        exact Submodule.mul_mem_mul (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      have h2 : algebraMap (Zsqrtd (-5)) K 2 ∈ I * J := by
        simpa using Submodule.mul_mem_mul
          (Submodule.subset_span (Set.mem_insert a2 {aα}))
          (Submodule.subset_span (Set.mem_insert (1 : K) {a2⁻¹ * aβ}))
      have h1 : (1 : K) = algebraMap (Zsqrtd (-5)) K 3 - algebraMap (Zsqrtd (-5)) K 2 := by
        rw [← map_sub]
        norm_num
      rw [h1]
      exact (I * J).sub_mem h3 h2
  let u : (Submodule (Zsqrtd (-5)) K)ˣ := Units.mkOfMulEqOne I J hIJ
  refine ⟨⟨Submodule.unitsToPic (Zsqrtd (-5)) K u, 1, ?_⟩⟩
  intro hu
  have hker : u ∈ (Submodule.unitsToPic (Zsqrtd (-5)) K).ker := hu
  rw [Submodule.ker_unitsToPic] at hker
  obtain ⟨x, hx⟩ := hker
  have hspan : Submodule.span (Zsqrtd (-5)) {(x : K)} = I := congr_arg Units.val hx
  have hxI : (x : K) ∈ I := by
    rw [← hspan]
    exact Submodule.subset_span rfl
  obtain ⟨u1, u2, hγ⟩ := Submodule.mem_span_pair.mp hxI
  let γ : Zsqrtd (-5) := u1 * 2 + u2 * α
  have hxγ : (x : K) = algebraMap (Zsqrtd (-5)) K γ := by
    simpa [γ, a2, aα, Algebra.smul_def, mul_comm] using hγ.symm
  have ha2_mem : a2 ∈ Submodule.span (Zsqrtd (-5)) {(x : K)} := by
    rw [hspan]
    exact Submodule.subset_span (by simp)
  have haα_mem : aα ∈ Submodule.span (Zsqrtd (-5)) {(x : K)} := by
    rw [hspan]
    exact Submodule.subset_span (by simp)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ha2_mem
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp haα_mem
  have hr' : r * γ = 2 := IsFractionRing.injective (Zsqrtd (-5)) K <| by
    simpa [hxγ, a2, Algebra.smul_def] using hr
  have hs' : s * γ = α := IsFractionRing.injective (Zsqrtd (-5)) K <| by
    simpa [hxγ, aα, Algebra.smul_def] using hs
  have hnr_nonneg : 0 ≤ r.norm := Zsqrtd.norm_nonneg (by decide) r
  have hnγ : γ.norm = γ.re * γ.re + 5 * (γ.im * γ.im) := by
    simp only [Zsqrtd.norm_def]
    ring
  have h4 : r.norm * (γ.re * γ.re + 5 * (γ.im * γ.im)) = 4 := by
    have h := congr_arg Zsqrtd.norm hr'
    rw [Zsqrtd.norm_mul, hnγ, show (2 : Zsqrtd (-5)).norm = 4 by decide] at h
    exact h
  have h6 : s.norm * (γ.re * γ.re + 5 * (γ.im * γ.im)) = 6 := by
    have h := congr_arg Zsqrtd.norm hs'
    rw [Zsqrtd.norm_mul, hnγ, show α.norm = 6 by decide] at h
    exact h
  have him0 : γ.im = 0 := by
    by_contra him
    have him2 : 1 ≤ γ.im * γ.im := by
      rcases lt_or_gt_of_ne him with hlt | hgt <;> nlinarith
    have hre2 : 0 ≤ γ.re * γ.re := mul_self_nonneg γ.re
    rcases eq_or_lt_of_le hnr_nonneg with hnr0 | hnr_pos
    · linarith [show r.norm * (γ.re * γ.re + 5 * (γ.im * γ.im)) = 0 by rw [← hnr0, zero_mul]]
    · nlinarith
  have hsub : (s.norm - r.norm) * (γ.re * γ.re) = 2 := by
    rw [him0] at h4 h6
    linarith
  have hre1 : γ.re = 1 ∨ γ.re = -1 := by
    by_contra hne
    push Not at hne
    have hge2 : 2 ≤ γ.re ∨ γ.re ≤ -2 ∨ γ.re = 0 := by omega
    rcases hge2 with h2' | h2' | h0'
    · have hsq : 4 ≤ γ.re * γ.re := by nlinarith
      have hpos : 0 < s.norm - r.norm := by nlinarith
      nlinarith
    · have hsq : 4 ≤ γ.re * γ.re := by nlinarith
      have hpos : 0 < s.norm - r.norm := by nlinarith
      nlinarith
    · rw [h0'] at hsub
      norm_num at hsub
  have hγ_re : γ.re = 2 * u1.re + u2.re - 5 * u2.im := by
    change (u1 * ⟨2, 0⟩ + u2 * ⟨1, 1⟩ : Zsqrtd (-5)).re = _
    simp only [Zsqrtd.re_add, Zsqrtd.re_mul]
    ring
  have hγ_im : γ.im = 2 * u1.im + u2.re + u2.im := by
    change (u1 * ⟨2, 0⟩ + u2 * ⟨1, 1⟩ : Zsqrtd (-5)).im = _
    simp only [Zsqrtd.im_add, Zsqrtd.im_mul]
    ring
  omega

end CommRing.Pic

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

section TildeInvertible

namespace InvertibleSheaf

-- Exposed so that `(tilde R M).obj` reduces definitionally to `AlgebraicGeometry.tilde` in
-- morphism types of the full subcategory `InvertibleSheaf (Spec R)`.
/-- The invertible sheaf `M~` on `Spec R` associated with an invertible `R`-module `M`. -/
@[expose]
def tilde (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] : InvertibleSheaf (Spec R) :=
  ⟨_root_.AlgebraicGeometry.tilde (ModuleCat.of R M), isInvertible_tilde (ModuleCat.of R M)⟩

/-- Unfolding lemma for `InvertibleSheaf.tilde`. -/
lemma tilde_def (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    tilde R M = ⟨_root_.AlgebraicGeometry.tilde (ModuleCat.of R M),
      isInvertible_tilde (ModuleCat.of R M)⟩ := rfl

/-- The underlying `𝒪_{Spec R}`-module of `InvertibleSheaf.tilde R M` is the associated
quasi-coherent sheaf of `M`. -/
@[simp, grind =]
lemma tilde_obj (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    (tilde R M).obj = _root_.AlgebraicGeometry.tilde (ModuleCat.of R M) := rfl

end InvertibleSheaf

end TildeInvertible

section SpecPic

private lemma tilde_mk_eq (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    LineBundleClass.mk (InvertibleSheaf.tilde R (CommRing.Pic.mk R M)) =
      LineBundleClass.mk (InvertibleSheaf.tilde R M) :=
  LineBundleClass.mk_eq_mk_iff.mpr
    ⟨(_root_.AlgebraicGeometry.tilde.functor R).mapIso
      (CommRing.Pic.mk.linearEquiv R M).toModuleIso⟩

/-- The affine Picard comparison homomorphism `Pic(R) →* Pic(Spec R)` sending the isomorphism class
of an invertible `R`-module `M` to the isomorphism class of its associated invertible sheaf `M~`. -/
def specPicHom (R : CommRingCat.{u}) : CommRing.Pic R →* LineBundleClass (Spec R) where
  toFun c := LineBundleClass.mk (InvertibleSheaf.tilde R c)
  map_one' := by
    rw [← CommRing.Pic.mk_self, tilde_mk_eq, LineBundleClass.mk_eq_one_iff]
    exact ⟨(Functor.Monoidal.εIso (_root_.AlgebraicGeometry.tilde.functor R)).symm⟩
  map_mul' c₁ c₂ := by
    rw [CommRing.Pic.mul_eq_tensor, tilde_mk_eq, ← LineBundleClass.mk_tensorProduct,
      LineBundleClass.mk_eq_mk_iff]
    exact ⟨(Functor.Monoidal.μIso (_root_.AlgebraicGeometry.tilde.functor R)
      (ModuleCat.of R c₁) (ModuleCat.of R c₂)).symm ≪≫
        (InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.tilde R c₁)
          (InvertibleSheaf.tilde R c₂)).symm⟩

/-- Unfolding lemma for `specPicHom` evaluated on a class `c : CommRing.Pic R`. -/
lemma specPicHom_def (R : CommRingCat.{u}) (c : CommRing.Pic R) :
    specPicHom R c = LineBundleClass.mk (InvertibleSheaf.tilde R c) := by rfl

/-- Evaluating `specPicHom R` on the class `[M]` of an invertible `R`-module `M` yields `[M~]`. -/
@[simp, grind =]
lemma specPicHom_mk (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    specPicHom R (CommRing.Pic.mk R M) = LineBundleClass.mk (InvertibleSheaf.tilde R M) :=
  tilde_mk_eq R M

/-- The canonical group isomorphism `Pic(R) ≃* Pic(Spec R)` sending `[M]` to `[M~]`, with inverse
sending `[L]` to `[Γ(Spec R, L)]`. -/
def specPicMulEquiv (R : CommRingCat.{u}) : CommRing.Pic R ≃* LineBundleClass (Spec R) where
  toFun := specPicHom R
  invFun := LineBundleClass.lift (fun L ↦ CommRing.Pic.mk R (moduleSpecΓFunctor.obj L.obj))
    fun L K ⟨e⟩ ↦ CommRing.Pic.mk_eq_mk_iff.mpr
      ⟨((moduleSpecΓFunctor (R := R)).mapIso e).toLinearEquiv⟩
  left_inv c := by
    rw [specPicHom_def, LineBundleClass.lift_mk, CommRing.Pic.mk_eq_iff]
    exact ⟨(_root_.AlgebraicGeometry.tilde.toTildeΓNatIso.app
      (ModuleCat.of R c)).symm.toLinearEquiv⟩
  right_inv a := by
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
    rw [LineBundleClass.lift_mk, specPicHom_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨(SheafOfModules.isInvertible (Spec R)).ι.mapIso
      ((InvertibleSheaf.invertibleModuleEquiv R).counitIso.app L)⟩
  map_mul' := map_mul (specPicHom R)

/-- Unfolding lemma for `specPicMulEquiv` evaluated on a class `c : CommRing.Pic R`. -/
lemma specPicMulEquiv_def (R : CommRingCat.{u}) (c : CommRing.Pic R) :
    specPicMulEquiv R c = LineBundleClass.mk (InvertibleSheaf.tilde R c) := by rfl

-- Intentionally `@[grind =]` rather than `@[simp]`: `simpNF` rejects `@[simp]` because
-- `MulEquiv.toMonoidHom_eq_coe` rewrites the LHS to `↑(specPicMulEquiv R)`, and tagging the
-- coerced form `@[simp]` would compete with `MulEquiv.coe_toMonoidHom` on applied terms.
/-- The underlying monoid homomorphism of `specPicMulEquiv` is the affine Picard comparison map
`specPicHom`. -/
@[grind =]
lemma toMonoidHom_specPicMulEquiv (R : CommRingCat.{u}) :
    (specPicMulEquiv R).toMonoidHom = specPicHom R := by
  ext c
  rfl

/-- Evaluating `specPicMulEquiv R` on `[M]` yields the line bundle class `[M~]`. -/
@[simp, grind =]
lemma specPicMulEquiv_mk (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    specPicMulEquiv R (CommRing.Pic.mk R M) = LineBundleClass.mk (InvertibleSheaf.tilde R M) :=
  tilde_mk_eq R M

/-- Evaluating `(specPicMulEquiv R).symm` on `[L]` yields `[Γ(Spec R, L)]`. -/
@[simp, grind =]
lemma specPicMulEquiv_symm_mk (R : CommRingCat.{u}) (L : InvertibleSheaf (Spec R)) :
    (specPicMulEquiv R).symm (LineBundleClass.mk L) =
      CommRing.Pic.mk R (moduleSpecΓFunctor.obj L.obj) :=
  LineBundleClass.lift_mk L

-- Harmless overlap with `specPicMulEquiv_mk`: under default bottom-up `simp`, an explicit
-- `CommRing.Pic.mk` inside `specPicMulEquiv R _` reduces first via `specPicMulEquiv_mk`, while
-- this lemma handles general `c : CommRing.Pic R` and pushes `Spec.map φ` pullback inside.
/-- Base-change naturality of the affine Picard isomorphism: pulling back along `Spec.map φ`
corresponds to extension of scalars `S ⊗_R -` on `CommRing.Pic`. -/
@[simp, grind =]
theorem pullback_specPicMulEquiv {R S : CommRingCat.{u}} (φ : R ⟶ S) (c : CommRing.Pic R) :
    LineBundleClass.pullback (Spec.map φ) (specPicMulEquiv R c) =
      specPicMulEquiv S (CommRing.Pic.mapRingHom φ.hom c) := by
  let _ : Algebra R S := φ.hom.toAlgebra
  have hmap : CommRing.Pic.mapRingHom φ.hom c = CommRing.Pic.mk S (S ⊗[R] c) := by
    rw [show φ.hom = algebraMap R S from rfl, CommRing.Pic.mapRingHom_algebraMap,
      CommRing.Pic.mapAlgebra_apply]
  rw [hmap, specPicMulEquiv_mk, specPicMulEquiv_def, LineBundleClass.pullback_mk,
    LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj (Spec.map φ) (InvertibleSheaf.tilde R c)) ≪≫
    (tildeFunctorCompPullbackIso φ).app (ModuleCat.of R c) ≪≫
    (_root_.AlgebraicGeometry.tilde.functor S).mapIso
      (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of R c))⟩

end SpecPic

section AffineScheme

namespace LineBundleClass

-- Scoped because it is subsumed globally by `LineBundleClass.subsingleton_of_isAffine`.
/-- The Picard group of an affine scheme whose ring of global sections is a local ring is
trivial. -/
scoped instance subsingleton_of_isAffine_of_isLocalRing (X : Scheme.{u}) [IsAffine X]
    [IsLocalRing Γ(X, ⊤)] : Subsingleton (LineBundleClass X) :=
  inferInstance

/-- The Picard group of the spectrum of a semilocal ring is trivial. -/
instance subsingleton_spec_of_finite_maximalSpectrum (R : Type u) [CommRing R]
    [Finite (MaximalSpectrum R)] : Subsingleton (LineBundleClass (Spec (.of R))) :=
  inferInstance

/-- The Picard group of the spectrum of an integral domain with normalizable greatest common
divisors is trivial. -/
instance subsingleton_spec_of_isGCDMonoid (R : Type u) [CommRing R] [IsDomain R]
    [IsGCDMonoid R] : Subsingleton (LineBundleClass (Spec (.of R))) :=
  inferInstance

-- Scoped because it is subsumed globally by `LineBundleClass.subsingleton_spec`.
/-- Concrete triviality witness: the Picard group of `Spec ℤ` is trivial. -/
scoped instance subsingleton_spec_int : Subsingleton (LineBundleClass (Spec (.of ℤ))) :=
  inferInstance

-- Scoped as a concrete witness to keep global typeclass search clean.
/-- Domain-authentic non-vacuity witness: the Picard group `Pic(Spec ℤ[√-5])` is nontrivial,
witnessed by the non-principal invertible ideal `(2, 1 + √-5)` in `ℤ[√-5]`. -/
scoped instance nontrivial_spec_zsqrtd_neg_five :
    Nontrivial (LineBundleClass (Spec (.of (Zsqrtd (-5))))) :=
  (specEquivPic (Zsqrtd (-5))).toEquiv.nontrivial

end LineBundleClass

/-- For any integral domain `R`, composing `ClassGroup.equivPic R` with
`(LineBundleClass.specEquivPic R).symm` yields a canonical group isomorphism
`Cl(R) ≃* Pic(Spec R)`. -/
def classGroupMulEquivSpecPic (R : Type u) [CommRing R] [IsDomain R] :
    ClassGroup R ≃* LineBundleClass (Spec (.of R)) :=
  (ClassGroup.equivPic R).trans (LineBundleClass.specEquivPic R).symm

/-- Unfolding lemma for `classGroupMulEquivSpecPic`. -/
lemma classGroupMulEquivSpecPic_def (R : Type u) [CommRing R] [IsDomain R] :
    classGroupMulEquivSpecPic R =
      (ClassGroup.equivPic R).trans (LineBundleClass.specEquivPic R).symm := by rfl

/-- Evaluating `classGroupMulEquivSpecPic R` maps `ClassGroup R` through `ClassGroup.equivPic R`
and `(LineBundleClass.specEquivPic R).symm`. -/
@[simp, grind =]
lemma classGroupMulEquivSpecPic_apply (R : Type u) [CommRing R] [IsDomain R] (c : ClassGroup R) :
    classGroupMulEquivSpecPic R c =
      (LineBundleClass.specEquivPic R).symm (ClassGroup.equivPic R c) := by rfl

/-- Evaluating `(classGroupMulEquivSpecPic R).symm` maps through `LineBundleClass.specEquivPic R`
and `(ClassGroup.equivPic R).symm`. -/
@[simp, grind =]
lemma classGroupMulEquivSpecPic_symm_apply (R : Type u) [CommRing R] [IsDomain R]
    (a : LineBundleClass (Spec (.of R))) :
    (classGroupMulEquivSpecPic R).symm a =
      (ClassGroup.equivPic R).symm (LineBundleClass.specEquivPic R a) := by rfl

end AffineScheme

end

end TauCeti.AlgebraicGeometry
