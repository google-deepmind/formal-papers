module

public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.CubeIdentity
public import PaperLib.AlgebraicGeometry.Picard.Ample

import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ConstantExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PicZero
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.RationalPoint.PointSeparation

/-!
# Ample Line Bundles, Segre Products, Torsion Quasi-Affineness, and Elliptic Witnesses

Building on the Mumford commutator and cube-identity calculus, this module establishes Segre
box-product ampleness over affine bases, positive-dimension non-quasi-affineness and non-torsion
properties of ample classes on abelian varieties, the affine `n`-torsion quasi-affineness bridge,
and concrete elliptic-curve separation witnesses over arbitrary fields `K` and over `ℚ`:

* **Segre box-product ampleness** (`LineBundleClass.IsAmple.pullback_fst_mul_pullback_snd` and
  `isAmple_prod_pullback_mul`): if `a ∈ Pic(X)` and `b ∈ Pic(Y)` are ample over an affine base `S`,
  then `p₁^* a * p₂^* b` is ample on `X ×_S Y`, and Segre box products on `prod A B` preserve
  ampleness, symmetry, and the cube identity;
* **dimension-zero characterization** (`isQuasiAffine_toScheme_iff_dim_eq_zero`,
  `isAmple_one_iff_dim_eq_zero`): an abelian variety `A` is quasi-affine, equivalently `1 ∈ Pic(A)`
  is ample, if and only if `A.dim = 0`; hence in positive dimension every ample class is
  non-torsion (`zpow_ne_one_of_isAmple`) and non-primitive (`not_isPrimitiveLineBundle_of_isAmple`);
* **affine `n`-torsion quasi-affineness bridge**
  (`isQuasiAffine_of_isAffineHom_of_comp_mulBy_eq_zeroSection`): under an ample cube-satisfying
  class on `A` and `n ≠ 0`, any scheme `Z` admitting an affine morphism `Z ⟶ A` killed by `[n]_A`
  is quasi-affine;
* **elliptic Weierstrass curve witnesses** over arbitrary `K` (`ellipticHyperplaneClass`,
  `instNontrivialLineBundleClassToAbelianVariety`) and over `ℚ` (`ratCongruentCurve`,
  `ratMordellCurve`, `exists_ample_and_primitive_separation_rat`,
  `exists_not_isSymmetric_and_not_isAntisymmetric_rat`), cleanly separating `IsPrimitiveLineBundle`,
  `IsSymmetricLineBundle`, `IsAntisymmetricLineBundle`, and `LineBundleClass.IsAmple`.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.pullback_fst_mul_pullback_snd`: Segre
  box-product ampleness over an affine base.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isQuasiAffine_toScheme_iff_dim_eq_zero`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.isAmple_one_iff_dim_eq_zero`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.zpow_ne_one_of_isAmple`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.isAmple_pullback_mulBy_neg_one`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.not_isPrimitiveLineBundle_of_isAmple`:
  ampleness of `1` iff `A.dim = 0` and obstructions to torsion/primitivity of ample classes.
* `AbelianVariety.isAmple_one_of_isAffineHom_of_pullback_mulBy_eq_zpow_sq`,
  `AbelianVariety.isQuasiAffine_of_isAffineHom_of_pullback_mulBy_eq_zpow_sq`,
  `AbelianVariety.isAmple_one_of_isAffineHom_of_comp_mulBy_eq_zeroSection`, and
  `AbelianVariety.isQuasiAffine_of_isAffineHom_of_comp_mulBy_eq_zeroSection`:
  affine `n`-torsion quasi-affineness criteria under quadratic-pullback or cube-ample bundles.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isAmple_prod_pullback_mul`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.isSymmetricLineBundle_prod_pullback_mul`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.satisfiesCubeIdentity_prod_pullback_mul`: product
  stability on `prod A B`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.ellipticHyperplaneClass`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.exists_isAmple_toAbelianVariety`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.instNontrivialLineBundleClassToAbelianVariety`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.exists_ample_and_primitive_separation_rat`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.exists_not_isSymmetric_and_not_isAntisymmetric_rat`:
  elliptic-curve witnesses over `K` and `ℚ`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### Segre box-product ampleness over an affine base -/

namespace LineBundleClass

universe u

/-- **Segre box-product ampleness over an affine base.** If `f : X ⟶ S` and `g : Y ⟶ S` are
morphisms of schemes over an affine base `S` carrying ample line-bundle classes `a ∈ Pic(X)` and
`b ∈ Pic(Y)`, then `p₁^* a * p₂^* b ∈ Pic(X ×_S Y)` is ample. -/
theorem IsAmple.pullback_fst_mul_pullback_snd {S X Y : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) {a : LineBundleClass X} {b : LineBundleClass Y}
    (ha : a.IsAmple) (hb : b.IsAmple) :
    (LineBundleClass.pullback (Limits.pullback.fst f g) a *
      LineBundleClass.pullback (Limits.pullback.snd f g) b).IsAmple := by
  have _ : CompactSpace X := ha.compactSpace
  have _ : CompactSpace Y := hb.compactSpace
  have _ : QuasiCompact f := QuasiCompact.of_comp (g := S.toSpecΓ) f
  have _ : QuasiCompact (Limits.pullback.snd f g) := inferInstance
  have _ : CompactSpace (Limits.pullback f g : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd f g)
  refine ⟨inferInstance, fun z ↦ ?_⟩
  obtain ⟨m, hm, L, hL, s, hzs, hsaff⟩ :=
    ha.exists_isAffineOpen_nonvanishingLocus ((Limits.pullback.fst f g).base z)
  obtain ⟨n, hn, M, hM, t, hzt, htaff⟩ :=
    hb.exists_isAffineOpen_nonvanishingLocus ((Limits.pullback.snd f g).base z)
  let Lm := InvertibleSheaf.npow L n
  let Mn := InvertibleSheaf.npow M m
  let sm := InvertibleSheaf.npowSection L n ⊤ s
  let tn := InvertibleSheaf.npowSection M m ⊤ t
  let p₁ := Limits.pullback.fst f g
  let p₂ := Limits.pullback.snd f g
  let P₁ := (InvertibleSheaf.pullback p₁).obj Lm
  let P₂ := (InvertibleSheaf.pullback p₂).obj Mn
  let s₁ : Γ(P₁.obj, ⊤) := p₁.pullbackSections Lm.obj ⊤ sm
  let t₂ : Γ(P₂.obj, ⊤) := p₂.pullbackSections Mn.obj ⊤ tn
  let E := InvertibleSheaf.tensorProduct P₁ P₂
  let u : Γ(E.obj, ⊤) := InvertibleSheaf.tmulSection P₁ P₂ ⊤ s₁ t₂
  have hE : LineBundleClass.mk E =
      (LineBundleClass.pullback p₁ a * LineBundleClass.pullback p₂ b) ^ (m * n) := by
    rw [mk_tensorProduct, ← pullback_mk, ← pullback_mk, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_npow, hL, hM, ← pow_mul, ← pow_mul, mul_comm n m, ← pullbackHom_apply,
      ← pullbackHom_apply, map_pow, map_pow, mul_pow, pullbackHom_apply, pullbackHom_apply]
  have hu : E.obj.nonvanishingLocus u =
      p₁ ⁻¹ᵁ L.obj.nonvanishingLocus s ⊓ p₂ ⁻¹ᵁ M.obj.nonvanishingLocus t :=
    (InvertibleSheaf.nonvanishingLocus_tmulSection P₁ P₂ ⊤ s₁ t₂).trans
      (congrArg₂ (· ⊓ ·)
        ((InvertibleSheaf.nonvanishingLocus_pullbackSections p₁ Lm ⊤ sm).trans
          (congrArg (p₁ ⁻¹ᵁ ·) (InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L hn ⊤ s)))
        ((InvertibleSheaf.nonvanishingLocus_pullbackSections p₂ Mn ⊤ tn).trans
          (congrArg (p₂ ⁻¹ᵁ ·) (InvertibleSheaf.nonvanishingLocus_npowSection_of_pos M hm ⊤ t))))
  have haff : IsAffineOpen
      (p₁ ⁻¹ᵁ L.obj.nonvanishingLocus s ⊓ p₂ ⁻¹ᵁ M.obj.nonvanishingLocus t) := by
    let U := L.obj.nonvanishingLocus s
    let V := M.obj.nonvanishingLocus t
    have _ : IsAffine U.toScheme := hsaff
    have _ : IsAffine V.toScheme := htaff
    let φ := Limits.pullback.map (U.ι ≫ f) (V.ι ≫ g) f g U.ι V.ι (𝟙 S)
      (Category.comp_id _) (Category.comp_id _)
    have _ : IsOpenImmersion φ := inferInstance
    have _ : IsAffine (Limits.pullback (U.ι ≫ f) (V.ι ≫ g) : Scheme.{u}) := inferInstance
    have hrange : φ.opensRange = p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V := by
      apply SetLike.ext
      intro w
      change w ∈ Set.range φ ↔ p₁ w ∈ (U : Set X) ∧ p₂ w ∈ (V : Set Y)
      rw [Scheme.Pullback.range_map]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Scheme.Opens.range_ι]
      rfl
    rw [← hrange]
    exact isAffineOpen_opensRange φ
  exact ⟨m * n, Nat.mul_pos hm hn, E, hE, u, hu.symm ▸ ⟨hzs, hzt⟩, hu.symm ▸ haff⟩

end LineBundleClass

namespace AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

/-! ### Ampleness, quasi-affineness, torsion bridge, Segre products, and elliptic witnesses -/

section AmplenessAndProducts

/-- An abelian variety `A` over `K` has quasi-affine underlying scheme if and only if
`A.dim = 0`. -/
@[simp, grind =]
theorem isQuasiAffine_toScheme_iff_dim_eq_zero (A : AbelianVariety K) :
    A.toScheme.IsQuasiAffine ↔ A.dim = 0 := by
  constructor
  · intro _
    rw [← surjective_zeroSection_iff, surjective_iff]
    intro x
    let U : A.toScheme.Opens := ⟨{A.zeroPoint}ᶜ, A.isClosed_singleton_zeroPoint.isOpen_compl⟩
    by_contra hx
    have hxU : x ∈ U := fun h ↦
      hx ⟨IsLocalRing.closedPoint K, A.zeroPoint_def.symm.trans (Set.mem_singleton_iff.mp h).symm⟩
    obtain ⟨_, ⟨r, -, rfl⟩, hxr, hrU⟩ := Opens.isBasis_iff_nbhd.mp
      (Scheme.IsQuasiAffine.isBasis_basicOpen A.toScheme) hxU
    obtain ⟨c, hc⟩ := (appTop_bijective_of_section A.zeroSection_comp_toOver_hom).2 r
    let k := (Scheme.ΓSpecIso (.of K)).hom c
    by_cases hk : k = 0
    · have hc0 : c = 0 := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective
        (by change k = _; rw [hk, map_zero])
      have hr0 : r = 0 := by rw [← hc, hc0, map_zero]
      rw [hr0, A.toScheme.basicOpen_zero] at hxr
      exact hxr
    · have hunit_c : IsUnit c := by
        have hunit_k : IsUnit k := Ne.isUnit hk
        have hck : (Scheme.ΓSpecIso (.of K)).inv k = c :=
          (Scheme.ΓSpecIso (.of K)).hom_inv_id_apply c
        rw [← hck]
        exact hunit_k.map (Scheme.ΓSpecIso (.of K)).inv.hom
      have hunit_r : IsUnit r := hc ▸ hunit_c.map A.toOver.hom.appTop.hom
      rw [A.toScheme.basicOpen_of_isUnit hunit_r] at hrU
      exact hrU (Opens.mem_top A.zeroPoint) rfl
  · intro hdim
    have _ : IsIso A.toOver.hom := (A.isIso_toOver_hom_iff).mpr hdim
    have h1 : (1 : LineBundleClass (Spec (.of K))).IsAmple := LineBundleClass.isAmple_one
    have h2 := h1.pullback_of_isAffineHom A.toOver.hom
    rw [LineBundleClass.pullback_one, LineBundleClass.isAmple_one_iff] at h2
    exact h2

/-- The trivial line-bundle class `1 ∈ Pic(A)` is ample if and only if `A.dim = 0`. -/
-- Deliberately not `@[simp]`: `LineBundleClass.isAmple_one_iff` rewrites the LHS to
-- `A.toScheme.IsQuasiAffine`, which `isQuasiAffine_toScheme_iff_dim_eq_zero` simplifies to
-- `A.dim = 0`.
@[grind =]
theorem isAmple_one_iff_dim_eq_zero (A : AbelianVariety K) :
    (1 : LineBundleClass A.toScheme).IsAmple ↔ A.dim = 0 :=
  LineBundleClass.isAmple_one_iff.trans (isQuasiAffine_toScheme_iff_dim_eq_zero A)

/-- On an abelian variety of nonzero dimension (`A.dim ≠ 0`), every ample line-bundle class `L` is
non-torsion in `Pic(A)`: `L ^ n ≠ 1` for every nonzero integer `n ≠ 0`. -/
theorem zpow_ne_one_of_isAmple {A : AbelianVariety K} (hdim : A.dim ≠ 0)
    {L : LineBundleClass A.toScheme} (hL : L.IsAmple) {n : ℤ} (hn : n ≠ 0) :
    L ^ n ≠ 1 := by
  intro hpow
  have habs_pos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hpow_nat : L ^ n.natAbs = 1 := by
    rw [← zpow_natCast]
    rcases Int.natAbs_eq n with h | h
    · rw [← h]; exact hpow
    · rw [show (n.natAbs : ℤ) = -n by omega, zpow_neg, hpow, inv_one]
  have h1 : (1 : LineBundleClass A.toScheme).IsAmple := hpow_nat ▸ hL.pow habs_pos
  exact hdim ((isAmple_one_iff_dim_eq_zero A).mp h1)

/-- Pulling back an ample line-bundle class along central inversion `[-1]_A` preserves ampleness. -/
theorem isAmple_pullback_mulBy_neg_one {A : AbelianVariety K} {L : LineBundleClass A.toScheme}
    (hL : L.IsAmple) :
    (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L).IsAmple := by
  have _ : IsIso (Hom.toSchemeHom (mulBy A (-1))) := by
    rw [← negOneAut_asIso_hom, ← isoToScheme_hom]
    infer_instance
  exact hL.pullback_of_isAffineHom (Hom.toSchemeHom (mulBy A (-1)))

/-- On an abelian variety of nonzero dimension (`A.dim ≠ 0`), no ample line-bundle class is
primitive. -/
theorem not_isPrimitiveLineBundle_of_isAmple {A : AbelianVariety K} (hdim : A.dim ≠ 0)
    {L : LineBundleClass A.toScheme} (hL : L.IsAmple) :
    ¬ IsPrimitiveLineBundle A L := by
  intro hprim
  have hinv_ample : L⁻¹.IsAmple := by
    rw [← isAntisymmetricLineBundle_iff.mp hprim.isAntisymmetricLineBundle]
    exact isAmple_pullback_mulBy_neg_one hL
  have h1 : (1 : LineBundleClass A.toScheme).IsAmple := by
    rw [← mul_inv_cancel L]
    exact hL.mul hinv_ample
  exact hdim ((isAmple_one_iff_dim_eq_zero A).mp h1)

/-- **Affine `n`-torsion quasi-affineness criterion (quadratic-pullback form).** Let `M ∈ Pic(A)` be
an ample class satisfying `[n]_A^* M = M ^ (n ^ 2)` for `n ≠ 0`. If `i : Z ⟶ A.toScheme` is an
affine morphism whose composite with `[n]_A` factors through `A.zeroSection`, then `1 ∈ Pic(Z)` is
ample. -/
theorem isAmple_one_of_isAffineHom_of_pullback_mulBy_eq_zpow_sq {A : AbelianVariety K}
    {M : LineBundleClass A.toScheme} (hM : M.IsAmple) {n : ℤ} (hn : n ≠ 0)
    (hquad : LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) M = M ^ (n ^ 2))
    {Z : Scheme.{u}} (i : Z ⟶ A.toScheme) [IsAffineHom i]
    (hi : ∃ π : Z ⟶ Spec (.of K), i ≫ Hom.toSchemeHom (mulBy A n) = π ≫ A.zeroSection) :
    (1 : LineBundleClass Z).IsAmple := by
  obtain ⟨π, hπ⟩ := hi
  have hpos : 0 < n.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hn) 2
  have hsq : M ^ (n ^ 2) = M ^ (n.natAbs ^ 2) := by
    rw [← zpow_natCast, Nat.cast_pow, Int.natAbs_sq]
  have hpull_ample : (LineBundleClass.pullback i
      (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) M)).IsAmple := by
    rw [hquad, hsq]
    exact (hM.pow hpos).pullback_of_isAffineHom i
  have htriv : LineBundleClass.pullback i
      (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) M) = 1 := by
    rw [LineBundleClass.pullback_comp, hπ, ← LineBundleClass.pullback_comp, pullback_zeroSection,
      LineBundleClass.pullback_one]
  rwa [htriv] at hpull_ample

/-- **Affine `n`-torsion quasi-affineness criterion (quadratic-pullback form, `IsQuasiAffine`).** -/
theorem isQuasiAffine_of_isAffineHom_of_pullback_mulBy_eq_zpow_sq {A : AbelianVariety K}
    {M : LineBundleClass A.toScheme} (hM : M.IsAmple) {n : ℤ} (hn : n ≠ 0)
    (hquad : LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) M = M ^ (n ^ 2))
    {Z : Scheme.{u}} (i : Z ⟶ A.toScheme) [IsAffineHom i]
    (hi : ∃ π : Z ⟶ Spec (.of K), i ≫ Hom.toSchemeHom (mulBy A n) = π ≫ A.zeroSection) :
    Z.IsQuasiAffine :=
  LineBundleClass.isAmple_one_iff.mp
    (isAmple_one_of_isAffineHom_of_pullback_mulBy_eq_zpow_sq hM hn hquad i hi)

/-- **Affine `n`-torsion ampleness of `1` under a cube-ample bundle.** If `A` carries an ample
line-bundle class `L` satisfying the cube identity, `n ≠ 0`, and `i : Z ⟶ A.toScheme` is an affine
morphism whose composite with `[n]_A` factors through `A.zeroSection`, then
`(1 : LineBundleClass Z)`
is ample. -/
theorem isAmple_one_of_isAffineHom_of_comp_mulBy_eq_zeroSection {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} (hL : L.IsAmple) (hcube : SatisfiesCubeIdentity A L)
    {n : ℤ} (hn : n ≠ 0) {Z : Scheme.{u}} (i : Z ⟶ A.toScheme) [IsAffineHom i]
    (hi : ∃ π : Z ⟶ Spec (.of K), i ≫ Hom.toSchemeHom (mulBy A n) = π ≫ A.zeroSection) :
    (1 : LineBundleClass Z).IsAmple := by
  let M := L * LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L
  have hM : M.IsAmple := hL.mul (isAmple_pullback_mulBy_neg_one hL)
  have hquad : LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) M = M ^ (n ^ 2) :=
    hcube.mul_pullback_neg_one.pullback_mulBy_of_isSymmetricLineBundle
      (isSymmetricLineBundle_mul_pullback_neg_one A L) n
  exact isAmple_one_of_isAffineHom_of_pullback_mulBy_eq_zpow_sq hM hn hquad i hi

/-- **Affine `n`-torsion quasi-affineness under a cube-ample bundle.** Under an ample
cube-satisfying
line-bundle class on `A` and `n ≠ 0`, any scheme `Z` admitting an affine morphism `i : Z ⟶ A` killed
by `[n]_A` (such as the closed immersion `A[n] ↪ A`) is quasi-affine. -/
theorem isQuasiAffine_of_isAffineHom_of_comp_mulBy_eq_zeroSection {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} (hL : L.IsAmple) (hcube : SatisfiesCubeIdentity A L)
    {n : ℤ} (hn : n ≠ 0) {Z : Scheme.{u}} (i : Z ⟶ A.toScheme) [IsAffineHom i]
    (hi : ∃ π : Z ⟶ Spec (.of K), i ≫ Hom.toSchemeHom (mulBy A n) = π ≫ A.zeroSection) :
    Z.IsQuasiAffine :=
  LineBundleClass.isAmple_one_iff.mp
    (isAmple_one_of_isAffineHom_of_comp_mulBy_eq_zeroSection hL hcube hn i hi)

/-- **Segre product ampleness on `prod A B`.** If `L ∈ Pic(A)` and `M ∈ Pic(B)` are ample on abelian
varieties `A` and `B` over `K`, then `(prod.fst A B)^* L * (prod.snd A B)^* M` is ample on
`prod A B`. -/
theorem isAmple_prod_pullback_mul {A B : AbelianVariety K}
    {L : LineBundleClass A.toScheme} {M : LineBundleClass B.toScheme}
    (hL : L.IsAmple) (hM : M.IsAmple) :
    (LineBundleClass.pullback (Hom.toSchemeHom (prod.fst A B)) L *
      LineBundleClass.pullback (Hom.toSchemeHom (prod.snd A B)) M).IsAmple := by
  have hfst : Hom.toSchemeHom (prod.fst A B) =
      eqToHom (prod_toScheme A B) ≫ Limits.pullback.fst A.toOver.hom B.toOver.hom := by
    have h := congrArg Over.Hom.left (prod.toOverHom_fst A B)
    simp only [Over.comp_left, Over.eqToHom_left, CartesianMonoidalCategory.fst] at h
    exact h
  have hsnd : Hom.toSchemeHom (prod.snd A B) =
      eqToHom (prod_toScheme A B) ≫ Limits.pullback.snd A.toOver.hom B.toOver.hom := by
    have h := congrArg Over.Hom.left (prod.toOverHom_snd A B)
    simp only [Over.comp_left, Over.eqToHom_left, CartesianMonoidalCategory.snd] at h
    exact h
  rw [hfst, hsnd, ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp,
    ← LineBundleClass.pullback_mul]
  exact (hL.pullback_fst_mul_pullback_snd A.toOver.hom B.toOver.hom hM).pullback_of_isAffineHom
    (eqToHom (prod_toScheme A B))

/-- Segre box tensor products on `prod A B` preserve `IsSymmetricLineBundle`. -/
theorem isSymmetricLineBundle_prod_pullback_mul {A B : AbelianVariety K}
    {L : LineBundleClass A.toScheme} {M : LineBundleClass B.toScheme}
    (hL : IsSymmetricLineBundle A L) (hM : IsSymmetricLineBundle B M) :
    IsSymmetricLineBundle (prod A B)
      (LineBundleClass.pullback (Hom.toSchemeHom (prod.fst A B)) L *
        LineBundleClass.pullback (Hom.toSchemeHom (prod.snd A B)) M) :=
  (hL.pullback (prod.fst A B)).mul (hM.pullback (prod.snd A B))

/-- Segre box tensor products on `prod A B` preserve `SatisfiesCubeIdentity`. -/
theorem satisfiesCubeIdentity_prod_pullback_mul {A B : AbelianVariety K}
    {L : LineBundleClass A.toScheme} {M : LineBundleClass B.toScheme}
    (hL : SatisfiesCubeIdentity A L) (hM : SatisfiesCubeIdentity B M) :
    SatisfiesCubeIdentity (prod A B)
      (LineBundleClass.pullback (Hom.toSchemeHom (prod.fst A B)) L *
        LineBundleClass.pullback (Hom.toSchemeHom (prod.snd A B)) M) :=
  (hL.pullback (prod.fst A B)).mul (hM.pullback (prod.snd A B))

/-! ### Elliptic Weierstrass curve witnesses -/

private lemma iSup_basicOpen_coord_ulift_eq_top (W : WeierstrassCurve K) :
    ⨆ i : ULift.{u} (Fin 3),
      Proj.basicOpen W.toProjective.grading (W.toProjective.coord i.down) = ⊤ := by
  rw [iSup_ulift]
  exact Proj.iSup_basicOpen_eq_top _ _ W.toProjective.irrelevant_le_span_range_coord

/-- The Serre twisting line-bundle class `[𝒪(1)]` transported to the abelian variety
`W.toAbelianVariety` of an elliptic Weierstrass curve `W` over `K`. -/
def ellipticHyperplaneClass (W : WeierstrassCurve K) [W.IsElliptic] :
    LineBundleClass W.toAbelianVariety.toScheme :=
  LineBundleClass.pullback (eqToHom W.toAbelianVariety_toScheme)
    (LineBundleClass.mk ⟨Proj.twistingSheaf W.toProjective.grading (1 : ℤ),
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (fun i : ULift.{u} (Fin 3) ↦ W.toProjective.coord i.down)
        (fun i ↦ W.toProjective.coord_mem_grading i.down)
        (iSup_basicOpen_coord_ulift_eq_top W) 1⟩)

/-- `ellipticHyperplaneClass W` is ample on `W.toAbelianVariety` for every elliptic curve `W`. -/
theorem isAmple_ellipticHyperplaneClass (W : WeierstrassCurve K) [W.IsElliptic] :
    (ellipticHyperplaneClass W).IsAmple :=
  (Proj.isAmple_twistingSheaf
    (fun i : ULift.{u} (Fin 3) ↦ W.toProjective.coord i.down)
    (fun i ↦ W.toProjective.coord_mem_grading i.down)
    (iSup_basicOpen_coord_ulift_eq_top W) Nat.one_pos).pullback_of_isAffineHom
    (eqToHom W.toAbelianVariety_toScheme)

/-- Every elliptic Weierstrass curve `W` over `K` admits an ample line-bundle class on
`W.toAbelianVariety`. -/
theorem exists_isAmple_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ L : LineBundleClass W.toAbelianVariety.toScheme, L.IsAmple :=
  ⟨ellipticHyperplaneClass W, isAmple_ellipticHyperplaneClass W⟩

/-- On any elliptic Weierstrass curve `W` over `K`, the trivial line-bundle class `1` on
`W.toAbelianVariety` is not ample (`dim W.toAbelianVariety = 1 ≠ 0`). -/
theorem not_isAmple_one_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    ¬ (1 : LineBundleClass W.toAbelianVariety.toScheme).IsAmple := by
  rw [isAmple_one_iff_dim_eq_zero, W.dim_toAbelianVariety]
  exact one_ne_zero

/-- The Picard group `Pic(W.toAbelianVariety)` of any elliptic curve `W` over `K` is nontrivial. -/
instance instNontrivialLineBundleClassToAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    Nontrivial (LineBundleClass W.toAbelianVariety.toScheme) :=
  ⟨⟨ellipticHyperplaneClass W, 1, fun h ↦
    not_isAmple_one_toAbelianVariety W (h ▸ isAmple_ellipticHyperplaneClass W)⟩⟩

end AmplenessAndProducts

/-! ### Non-vacuity and separation witnesses over `ℚ` -/

section RatWitnesses

/-- The congruent-number elliptic curve `Y² = X³ - X` (`⟨0, 0, 0, -1, 0⟩`) over `ℚ`. -/
def ratCongruentCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- The congruent-number curve `ratCongruentCurve` is elliptic over `ℚ` (`Δ = 64 ≠ 0`). -/
instance instIsEllipticRatCongruentCurve : ratCongruentCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [ratCongruentCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Positive and negative witnesses on `ratCongruentCurve.toAbelianVariety` over `ℚ`:
`1` is primitive, symmetric, antisymmetric, and cube-satisfying, but not ample;
`ellipticHyperplaneClass ratCongruentCurve` is ample and not primitive; and its symmetrization
`L * [-1]^* L` is ample, symmetric, non-primitive, and distinct from `1`. -/
theorem exists_ample_and_primitive_separation_rat :
    let E := ratCongruentCurve.toAbelianVariety
    (IsPrimitiveLineBundle E 1 ∧ IsSymmetricLineBundle E 1 ∧ IsAntisymmetricLineBundle E 1 ∧
      SatisfiesCubeIdentity E 1 ∧ ¬ (1 : LineBundleClass E.toScheme).IsAmple) ∧
    (∃ L : LineBundleClass E.toScheme, L.IsAmple ∧ ¬ IsPrimitiveLineBundle E L) ∧
    (∃ M : LineBundleClass E.toScheme,
      M.IsAmple ∧ IsSymmetricLineBundle E M ∧ ¬ IsPrimitiveLineBundle E M ∧ M ≠ 1) := by
  let E := ratCongruentCurve.toAbelianVariety
  have hdim : E.dim ≠ 0 := by
    rw [ratCongruentCurve.dim_toAbelianVariety]
    exact one_ne_zero
  let L := ellipticHyperplaneClass ratCongruentCurve
  have hL : L.IsAmple := isAmple_ellipticHyperplaneClass ratCongruentCurve
  let M := L * LineBundleClass.pullback (Hom.toSchemeHom (mulBy E (-1))) L
  have hM : M.IsAmple := hL.mul (isAmple_pullback_mulBy_neg_one hL)
  refine ⟨⟨isPrimitiveLineBundle_one E, isSymmetricLineBundle_one E,
    isAntisymmetricLineBundle_one E, satisfiesCubeIdentity_one E,
    not_isAmple_one_toAbelianVariety ratCongruentCurve⟩,
    ⟨L, hL, not_isPrimitiveLineBundle_of_isAmple hdim hL⟩,
    ⟨M, hM, isSymmetricLineBundle_mul_pullback_neg_one E L,
      not_isPrimitiveLineBundle_of_isAmple hdim hM,
      fun hM1 ↦ not_isAmple_one_toAbelianVariety ratCongruentCurve (hM1 ▸ hM)⟩⟩

/-- Mordell elliptic curve `Y² = X³ + 1` (`⟨0, 0, 0, 0, 1⟩`) over `ℚ`, carrying the non-`2`-torsion
rational point `(2, 3)`. -/
def ratMordellCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩

/-- The Mordell curve `ratMordellCurve` is elliptic over `ℚ` (`Δ = -432 ≠ 0`). -/
instance instIsEllipticRatMordellCurve : ratMordellCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [ratMordellCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

attribute [local instance high] Scheme.functionFieldBaseAlgebra in
private lemma genus_projModel_eq_one {F : Type u} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    W.projModel.genus F = 1 := by
  have _ : GeometricallyIntegral (W.projModel ↘ Spec (.of F)) := by
    rw [WeierstrassCurve.over_projModel]; infer_instance
  have hsm := Scheme.genus_eq_genus_functionField_of_smooth (k := F) W.projModel
  exact hsm.trans ((genus_eq_of_ringEquiv (RingEquiv.refl F)
    W.projModelFunctionFieldBaseAlgEquiv.symm.toRingEquiv
    W.projModelFunctionFieldBaseAlgEquiv.symm.commutes).trans W.toAffine.genus_functionField)

private lemma toSchemeHom_mulBy_neg_one_toAbelianVariety {F : Type u} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    Hom.toSchemeHom (mulBy W.toAbelianVariety (-1)) =
      eqToHom W.toAbelianVariety_toScheme ≫ W.projModelNeg ≫
        eqToHom W.toAbelianVariety_toScheme.symm := by
  have h1 : mulBy W.toAbelianVariety (-1) = (𝟙 W.toAbelianVariety)⁻¹ := by simp
  rw [h1]
  change (Hom.toOverHom (𝟙 W.toAbelianVariety)⁻¹).left = _
  rw [Hom.toOverHom_inv, Hom.toOverHom_id, CategoryTheory.Hom.inv_def, Category.id_comp]
  have h2 := congrArg Over.Hom.left W.toAbelianVariety_inv
  simp only [Over.comp_left, Over.eqToHom_left, WeierstrassCurve.inv_projModelOver_left] at h2
  rw [← cancel_mono (eqToHom W.toAbelianVariety_toScheme)]
  simpa [Category.assoc] using h2

/-- Negative witnesses for `IsSymmetricLineBundle` and `IsAntisymmetricLineBundle` on
`ratMordellCurve.toAbelianVariety` over `ℚ`: the ideal line bundle `𝒪(-(2, 3))` of the
non-`2`-torsion
rational point `(2, 3)` on `Y² = X³ + 1` is neither symmetric (`[-1]^* L = 𝒪(-(2, -3)) ≠ 𝒪(-(2, 3))`
by positive-genus point separation) nor antisymmetric (`deg [-1]^* L = -1 ≠ 1 = deg L⁻¹`). -/
theorem exists_not_isSymmetric_and_not_isAntisymmetric_rat :
    ∃ L : LineBundleClass ratMordellCurve.toAbelianVariety.toScheme,
      ¬ IsSymmetricLineBundle ratMordellCurve.toAbelianVariety L ∧
        ¬ IsAntisymmetricLineBundle ratMordellCurve.toAbelianVariety L := by
  have heq : ratMordellCurve.toAffine.Equation (2 : ℚ) (3 : ℚ) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    norm_num [ratMordellCurve]
  let P : Spec (.of ℚ) ⟶ ratMordellCurve.projModel := ratMordellCurve.projModelAffinePoint heq
  let Q : Spec (.of ℚ) ⟶ ratMordellCurve.projModel := P ≫ ratMordellCurve.projModelNeg
  have hP : P ≫ (ratMordellCurve.projModel ↘ Spec (.of ℚ)) = 𝟙 _ := by
    rw [WeierstrassCurve.over_projModel]
    exact ratMordellCurve.projModelAffinePoint_projModelOver heq
  have hQ : Q ≫ (ratMordellCurve.projModel ↘ Spec (.of ℚ)) = 𝟙 _ := by
    rw [WeierstrassCurve.over_projModel]
    dsimp only [Q]
    rw [Category.assoc, ratMordellCurve.projModelNeg_projModelOver,
      ratMordellCurve.projModelAffinePoint_projModelOver]
  let IP := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    P hP).isEffectiveCartier
  let IQ := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    Q hQ).isEffectiveCartier
  have hcomapP : P.ker.comap ratMordellCurve.projModelNeg = Q.ker := by
    have _ : IsClosedImmersion P := Scheme.Hom.isClosedImmersion_of_comp_eq_id P hP
    have hpb : IsPullback Q (𝟙 (Spec (.of ℚ))) ratMordellCurve.projModelNeg P :=
      (IsPullback.of_horiz_isIso_mono (fst := 𝟙 (Spec (.of ℚ))) (snd := Q)
        (f := P) (g := ratMordellCurve.projModelNeg) ⟨by
          dsimp only [Q]
          rw [Category.id_comp, Category.assoc, ratMordellCurve.projModelNeg_projModelNeg,
            Category.comp_id]⟩).flip
    exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback P hpb).symm
  let L₀ : LineBundleClass ratMordellCurve.projModel := LineBundleClass.mk IP.toInvertibleSheaf
  have hpull_P : LineBundleClass.pullback ratMordellCurve.projModelNeg L₀ =
      LineBundleClass.mk IQ.toInvertibleSheaf := by
    have hIQ' : (P.ker.comap ratMordellCurve.projModelNeg).IsEffectiveCartier := hcomapP ▸ IQ
    rw [IP.pullback_mk_toInvertibleSheaf hIQ']
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨eqToIso (by rw [hIQ'.toInvertibleSheaf_obj, IQ.toInvertibleSheaf_obj, hcomapP])⟩
  have hPQ_ne : P ≠ Q := by
    dsimp only [P, Q]
    rw [ratMordellCurve.projModelAffinePoint_projModelNeg, Ne,
      ratMordellCurve.projModelAffinePoint_inj]
    norm_num [WeierstrassCurve.Affine.negY, ratMordellCurve]
  have hL₀_ne_Q : L₀ ≠ LineBundleClass.mk IQ.toInvertibleSheaf := fun h ↦
    hPQ_ne (Scheme.Hom.eq_of_mk_toInvertibleSheaf_eq_of_genus_pos
      (show 0 < ratMordellCurve.projModel.genus ℚ by
        rw [genus_projModel_eq_one ratMordellCurve]; exact Nat.one_pos) hP hQ h)
  have hdeg_Q : LineBundleClass.eulerDegree ℚ (LineBundleClass.mk IQ.toInvertibleSheaf) = -1 := by
    rw [LineBundleClass.eulerDegree_mk]
    exact Scheme.Hom.eulerDegree_ker_of_smooth Q hQ
  have hdeg_inv : LineBundleClass.eulerDegree ℚ L₀⁻¹ = 1 := by
    rw [LineBundleClass.inv_mk, LineBundleClass.eulerDegree_mk]
    exact Scheme.Hom.eulerDegree_dual_ker_of_smooth P hP
  have hQ_ne_inv : LineBundleClass.mk IQ.toInvertibleSheaf ≠ L₀⁻¹ := fun h ↦ by
    have hd := congrArg (LineBundleClass.eulerDegree ℚ) h
    rw [hdeg_Q, hdeg_inv] at hd
    omega
  refine ⟨LineBundleClass.pullback (eqToHom ratMordellCurve.toAbelianVariety_toScheme) L₀, ?_, ?_⟩
  · rw [isSymmetricLineBundle_iff, LineBundleClass.pullback_comp,
      toSchemeHom_mulBy_neg_one_toAbelianVariety, Category.assoc, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id, ← LineBundleClass.pullback_comp, hpull_P]
    intro heq
    have heq' := congrArg
      (LineBundleClass.pullback (eqToHom ratMordellCurve.toAbelianVariety_toScheme.symm)) heq
    simp only [LineBundleClass.pullback_comp, eqToHom_trans, eqToHom_refl,
      LineBundleClass.pullback_id] at heq'
    exact hL₀_ne_Q heq'.symm
  · rw [isAntisymmetricLineBundle_iff, LineBundleClass.pullback_comp,
      toSchemeHom_mulBy_neg_one_toAbelianVariety, Category.assoc, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id, ← LineBundleClass.pullback_comp, hpull_P,
      ← LineBundleClass.pullback_inv]
    intro heq
    have heq' := congrArg
      (LineBundleClass.pullback (eqToHom ratMordellCurve.toAbelianVariety_toScheme.symm)) heq
    simp only [LineBundleClass.pullback_comp, eqToHom_trans, eqToHom_refl,
      LineBundleClass.pullback_id] at heq'
    exact hQ_ne_inv heq'

end RatWitnesses

end

end AbelianVariety

end TauCeti.AlgebraicGeometry

end
