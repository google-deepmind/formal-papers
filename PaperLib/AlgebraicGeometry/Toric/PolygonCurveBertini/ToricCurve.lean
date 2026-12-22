module

public import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.NormalFanCones
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over

import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange

/-!
# Affine Chart Structure and Ray-Chart Cover of Toric Hypersurface Curves

For a planar lattice polygon `D : PlanarLatticePolygon S L` with inward normal fan `Φ` and a Laurent
polynomial `f = ∑_{m ∈ L} c(m) χ^m ∈ ℂ[ℤ²]`, this module develops the affine chart structure of the
toric closure `X := (toricCurveIdealSheaf Φ hne f).subscheme ⊆ X_Φ`:

- Primality of `Ideal.span {f}` for irreducible `f ∈ ℂ[ℤ²]` via the UFD isomorphism
  `ℂ[ℤ²] ≃ₐ[ℂ] Localization.Away (X 0 * X 1)`.
- Identification of the pullback of `toricCurveIdealSheaf Φ hne f` on every affine toric chart
  `U_σ` with the contracted ideal `(Ideal.span {f}).comap faceToLaurent`, yielding open immersions
  `chartOpenImm Φ hne f σ : Spec (chartQuotRing Φ f σ) ⟶ X`.
- Explicit principal generation of the contracted ideal on each ray chart `U_{ρ i}` and `ℂ`-algebra
  isomorphism `rayChartQuotEquiv` with `Localization.Away (X 1) ⧸ Ideal.span {rayChartPoly D c i}`.
- Vertex avoidance under vertex nonvanishing (`range_chartOpenImm_rayCone_eq_univ`), proving that
  the `D.r` ray charts cover `X`.

## Main definitions
- `laurentToDenseTorusSectionPlanar`: canonical ring equivalence `ℂ[ℤ²] ≃+* Γ(Φ.denseTorus, ⊤)`.
- `toricCurveIdealSheaf`: pushed-forward ideal sheaf `(j_Φ)_*(s_Φ(f))` on `X_Φ`.
- `chartQuotRing`, `chartOpenImm`: affine chart rings and open immersions into `X`.
- `rayChartPoly`, `rayChartQuotEquiv`: polynomial model of `X ∩ U_{ρ i}`.

## Main results
- `isPrime_span_laurent_of_irreducible`: `(Ideal.span {f}).IsPrime` for irreducible `f ∈ ℂ[ℤ²]`.
- `range_chartOpenImm_rayCone_eq_univ`: the `D.r` ray charts cover `X` when `c` is nonzero at all
  polygon vertices.

## References
- D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, GSM **124**, AMS, 2011, Section 10.5.
- A. G. Khovanskii, Funct. Anal. Appl. **11** (1977), 289–296 (DOI: `10.1007/bf01077143`).
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative MvPolynomial
  TauCeti TauCeti.Toric

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Dense-Torus Coordinate Ring & Primality of Irreducible Laurent Polynomials -/

/-- Canonical ring isomorphism identifying `ℂ[ℤ²]` with `Γ(Φ.denseTorus, ⊤)` via `planarCharEquiv`.
-/
def laurentToDenseTorusSectionPlanar (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2))) :
    AddMonoidAlgebra ℂ (Fin 2 → ℤ) ≃+* Γ(Φ.denseTorus, ⊤) :=
  ((AddMonoidAlgebra.domCongr ℂ ℂ planarCharEquiv).trans
    ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ ((Fin 2 → ℤ) →+ ℤ)).trans
      (denseTorusCoordinateRingEquiv Φ.lattice).symm)).toRingEquiv.trans
    (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice ⊥))).commRingCatIsoToRingEquiv.symm

/-- The `ℂ`-algebra isomorphism identifying `ℂ[ℤ²]` with `affineCoordinateRing hi ⊥`. -/
def laurentToBotCoordRing (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft (Fin 2))) :
    AddMonoidAlgebra ℂ (Fin 2 → ℤ) ≃ₐ[ℂ] affineCoordinateRing hi ⊥ :=
  (AddMonoidAlgebra.domCongr ℂ ℂ planarCharEquiv).trans
    ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ ((Fin 2 → ℤ) →+ ℤ)).trans
      (denseTorusCoordinateRingEquiv hi).symm)

/-- Evaluating `laurentToBotCoordRing` on a single monomial `single m a`. -/
@[simp] theorem laurentToBotCoordRing_single
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft (Fin 2))) (m : Fin 2 → ℤ) (a : ℂ) :
    laurentToBotCoordRing hi (AddMonoidAlgebra.single m a) =
      MonoidAlgebra.single (ofAdd ((denseTorusDualEquiv hi).symm (planarCharEquiv m))) a := by
  simp [laurentToBotCoordRing, AddMonoidAlgebra.domCongr, AddMonoidAlgebra.toMultiplicativeAlgEquiv,
    denseTorusCoordinateRingEquiv_symm_single]

/-- Pushed-forward ideal sheaf `(j_Φ)_*(s_Φ(f))` cutting out `V̄(f) ⊆ X_Φ`. -/
def toricCurveIdealSheaf (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hne : Nonempty Φ.cones) (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) :
    Φ.algebraicRealization.IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop
    (Ideal.span {laurentToDenseTorusSectionPlanar Φ f})).map (Φ.denseTorusι hne)

/-- Unfolding lemma for `toricCurveIdealSheaf`. -/
theorem toricCurveIdealSheaf_def (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hne : Nonempty Φ.cones) (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) :
    toricCurveIdealSheaf Φ hne f =
      (Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {laurentToDenseTorusSectionPlanar Φ f})).map (Φ.denseTorusι hne) := by rfl

/-- Unfolding lemma for `laurentToDenseTorusSectionPlanar`. -/
theorem laurentToDenseTorusSectionPlanar_def
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2))) :
    laurentToDenseTorusSectionPlanar Φ =
      (AddMonoidAlgebra.domCongr ℂ ℂ planarCharEquiv).toRingEquiv.trans
        ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ ((Fin 2 → ℤ) →+ ℤ)).toRingEquiv.trans
          ((denseTorusCoordinateRingEquiv Φ.lattice).symm.toRingEquiv.trans
            (Scheme.ΓSpecIso
              (.of (affineCoordinateRing Φ.lattice ⊥))).commRingCatIsoToRingEquiv.symm)) := by
  rfl

/-- `ℂ[ℤ²]` is isomorphic to `Localization.Away (X 0 * X 1 : MvPolynomial (Fin 2) ℂ)`. -/
private def laurentEquivLocalizationAway :
    AddMonoidAlgebra ℂ (Fin 2 → ℤ) ≃ₐ[ℂ]
      Localization.Away (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
  let A := MvPolynomial (Fin 2) ℂ
  let T := Localization.Away (X (0 : Fin 2) * X (1 : Fin 2) : A)
  have hu01 : IsUnit (algebraMap A T (X 0 * X 1)) :=
    IsLocalization.Away.algebraMap_isUnit (S := T) (X 0 * X 1)
  rw [map_mul] at hu01
  let u₀ : Tˣ := (isUnit_of_mul_isUnit_left hu01).unit
  let u₁ : Tˣ := (isUnit_of_mul_isUnit_right hu01).unit
  have hu₀_val : (u₀ : T) = algebraMap A T (X 0) := rfl
  have hu₁_val : (u₁ : T) = algebraMap A T (X 1) := rfl
  let toMon : Multiplicative (Fin 2 → ℤ) →* T :=
    { toFun := fun g ↦ ((u₀ ^ (toAdd g 0) * u₁ ^ (toAdd g 1) : Tˣ) : T)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul]
        ring }
  let toAlg : AddMonoidAlgebra ℂ (Fin 2 → ℤ) →ₐ[ℂ] T :=
    AddMonoidAlgebra.lift ℂ T (Fin 2 → ℤ) toMon
  let e₀ : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := AddMonoidAlgebra.single ![1, 0] 1
  let e₁ : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := AddMonoidAlgebra.single ![0, 1] 1
  let evA : A →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin 2 → ℤ) := MvPolynomial.aeval ![e₀, e₁]
  have hevA_0 : evA (X 0) = e₀ := MvPolynomial.aeval_X ![e₀, e₁] 0
  have hevA_1 : evA (X 1) = e₁ := MvPolynomial.aeval_X ![e₀, e₁] 1
  have hev_unit : IsUnit (evA (X 0 * X 1)) := by
    have hmul : evA (X 0 * X 1) = AddMonoidAlgebra.single ![1, 1] 1 := by
      rw [map_mul, hevA_0, hevA_1]
      change AddMonoidAlgebra.single ![1, 0] (1 : ℂ) * AddMonoidAlgebra.single ![0, 1] 1 = _
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      have h11 : (![1, 0] : Fin 2 → ℤ) + ![0, 1] = ![1, 1] := by ext j; fin_cases j <;> simp
      rw [h11]
    rw [hmul]
    refine ⟨⟨AddMonoidAlgebra.single ![1, 1] 1, AddMonoidAlgebra.single ![-1, -1] 1, ?_, ?_⟩, rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single, mul_one]
      have h0 : (![1, 1] : Fin 2 → ℤ) + ![-1, -1] = 0 := by ext j; fin_cases j <;> simp
      rw [h0]; exact AddMonoidAlgebra.one_def.symm
    · rw [AddMonoidAlgebra.single_mul_single, mul_one]
      have h0 : (![-1, -1] : Fin 2 → ℤ) + ![1, 1] = 0 := by ext j; fin_cases j <;> simp
      rw [h0]; exact AddMonoidAlgebra.one_def.symm
  let invAlg : T →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
    IsLocalization.Away.liftAlgHom (X 0 * X 1 : A) hev_unit
  have hinv_u₀ : invAlg (u₀ : T) = e₀ := by
    rw [hu₀_val]
    change IsLocalization.Away.liftAlgHom (X 0 * X 1 : A) hev_unit (algebraMap A T (X 0)) = e₀
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; exact hevA_0
  have hinv_u₁ : invAlg (u₁ : T) = e₁ := by
    rw [hu₁_val]
    change IsLocalization.Away.liftAlgHom (X 0 * X 1 : A) hev_unit (algebraMap A T (X 1)) = e₁
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; exact hevA_1
  have hzpow (v : Fin 2 → ℤ) (x : Tˣ) (hx : invAlg (x : T) = AddMonoidAlgebra.single v 1)
      (k : ℤ) : invAlg ((x ^ k : Tˣ) : T) = AddMonoidAlgebra.single (k • v) 1 := by
    have hv_unit : IsUnit (AddMonoidAlgebra.single v (1 : ℂ)) :=
      ⟨⟨AddMonoidAlgebra.single v 1, AddMonoidAlgebra.single (-v) 1,
        by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; exact rfl,
        by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; exact rfl⟩, rfl⟩
    let w : (AddMonoidAlgebra ℂ (Fin 2 → ℤ))ˣ := hv_unit.unit
    have hmap : invAlg ((x ^ k : Tˣ) : T) = ((w ^ k : (AddMonoidAlgebra ℂ (Fin 2 → ℤ))ˣ) : _) := by
      have hu : Units.map invAlg.toRingHom.toMonoidHom x = w := Units.ext hx
      calc invAlg ((x ^ k : Tˣ) : T)
          = ((Units.map invAlg.toRingHom.toMonoidHom (x ^ k) : _) : _) := rfl
        _ = ((w ^ k : _) : _) := by rw [map_zpow, hu]
    rw [hmap]
    have hpow (n : ℕ) : ((w ^ (n : ℤ) : _) : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) =
        AddMonoidAlgebra.single ((n : ℤ) • v) 1 := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      induction n with
      | zero => simp [AddMonoidAlgebra.one_def]
      | succ n ih =>
        rw [pow_succ, ih]
        change AddMonoidAlgebra.single ((n : ℤ) • v) 1 * AddMonoidAlgebra.single v 1 = _
        rw [AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1; push_cast; rw [add_smul, one_smul]
    have hneg (n : ℕ) : ((w ^ (-(n : ℤ)) : _) : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) =
        AddMonoidAlgebra.single ((-(n : ℤ)) • v) 1 := by
      have hmul : ((w ^ (n : ℤ) : _) : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) *
          AddMonoidAlgebra.single ((-(n : ℤ)) • v) 1 = 1 := by
        rw [hpow n, AddMonoidAlgebra.single_mul_single, mul_one, ← add_smul, add_neg_cancel,
          zero_smul]
        exact AddMonoidAlgebra.one_def.symm
      have := congrArg (fun y ↦ ((w ^ (-(n : ℤ)) : _) : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) * y) hmul
      simp only [← mul_assoc, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one, one_mul,
        mul_one] at this
      rw [zpow_neg]; exact this.symm
    cases k with
    | ofNat n => exact hpow n
    | negSucc n => simpa [Int.negSucc_eq] using hneg (n + 1)
  exact AlgEquiv.ofAlgHom toAlg invAlg
    (by
      apply IsLocalization.algHom_ext (Submonoid.powers (X 0 * X 1 : A))
      apply MvPolynomial.algHom_ext; intro j; fin_cases j
      · change toAlg (invAlg (u₀ : T)) = (u₀ : T)
        rw [hinv_u₀]; dsimp only [toAlg, e₀]; rw [AddMonoidAlgebra.lift_single]; simp [toMon]
      · change toAlg (invAlg (u₁ : T)) = (u₁ : T)
        rw [hinv_u₁]; dsimp only [toAlg, e₁]; rw [AddMonoidAlgebra.lift_single]; simp [toMon])
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro m
        dsimp only [AlgHom.comp_apply, AlgHom.id_apply, toAlg]
        rw [AddMonoidAlgebra.lift_single]
        simp only [one_smul, toMon, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Units.val_mul,
          map_mul, hzpow ![1, 0] u₀ hinv_u₀, hzpow ![0, 1] u₁ hinv_u₁,
          AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1; ext j; fin_cases j <;> simp
      · ext)

/-- An irreducible planar Laurent polynomial generates a prime ideal in `ℂ[ℤ²]`. -/
theorem isPrime_span_laurent_of_irreducible {f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)}
    (hf : Irreducible f) : (Ideal.span {f}).IsPrime := by
  have hirr' : Irreducible (laurentEquivLocalizationAway f) :=
    (MulEquiv.irreducible_iff laurentEquivLocalizationAway.toMulEquiv).mpr hf
  have hprime' : Prime (laurentEquivLocalizationAway f) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr'
  have hprime : Prime f := by
    have := (MulEquiv.prime_iff laurentEquivLocalizationAway.symm.toMulEquiv).mpr hprime'
    simpa using this
  exact (Ideal.span_singleton_prime hf.ne_zero).mpr hprime

/-! ### 2. Chart Ideals and Open Chart Immersions of `toricCurveIdealSheaf` -/

/-- Every affine toric chart inclusion `Φ.affineToricChartι σ` is quasi-compact. -/
theorem quasiCompact_affineToricChartι
    {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (Φ : Toric.Fan i) (σ : Φ.cones) : QuasiCompact (Φ.affineToricChartι σ) := by
  constructor
  intro V hV hVc
  have hcov : ∀ y ∈ V, ∃ (τ : Φ.cones) (r : Γ(Φ.affineToricChart τ, ⊤)),
      y ∈ Φ.affineToricChartι τ '' ((Φ.affineToricChart τ).basicOpen r : Set _) ∧
      Φ.affineToricChartι τ '' ((Φ.affineToricChart τ).basicOpen r : Set _) ⊆ V := by
    intro y hyV
    obtain ⟨τ, z, rfl⟩ := Φ.exists_affineToricChartι_apply_eq y
    have hopen : IsOpen ((Φ.affineToricChartι τ) ⁻¹' V) :=
      hV.preimage (Φ.affineToricChartι τ).continuous
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hz, hsub⟩ :=
      (isBasis_basicOpen (Φ.affineToricChart τ)).exists_subset_of_mem_open hyV hopen
    exact ⟨τ, r, ⟨z, hz, rfl⟩, Set.image_subset_iff.mpr hsub⟩
  choose τf rf hmem hsub using fun y : V ↦ hcov y.val y.property
  have hU_open (y : V) :
      IsOpen (Φ.affineToricChartι (τf y) ''
        ((Φ.affineToricChart (τf y)).basicOpen (rf y) : Set _)) :=
    (Φ.affineToricChartι (τf y)).isOpenEmbedding.isOpenMap _
      ((Φ.affineToricChart (τf y)).basicOpen (rf y)).is_open'
  have hV_sub : V ⊆ ⋃ y : V,
      Φ.affineToricChartι (τf y) '' ((Φ.affineToricChart (τf y)).basicOpen (rf y) : Set _) :=
    fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hVc.elim_finite_subcover _ hU_open hV_sub
  have hV_eq : V = ⋃ y ∈ s,
      Φ.affineToricChartι (τf y) '' ((Φ.affineToricChart (τf y)).basicOpen (rf y) : Set _) :=
    Set.Subset.antisymm hs (Set.iUnion₂_subset fun y _ ↦ hsub y)
  rw [hV_eq, Set.preimage_iUnion₂]
  refine s.isCompact_biUnion fun y _ ↦ ?_
  let τ := τf y
  let B : Set (Φ.affineToricChart τ) := (Φ.affineToricChart τ).basicOpen (rf y)
  have hpre : Φ.affineToricChartι σ ⁻¹' (Φ.affineToricChartι τ '' B) =
      Φ.affineToricOverlapLeft σ τ '' (Φ.affineToricOverlapRight σ τ ⁻¹' B) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨z, hzB, hxz⟩
      obtain ⟨w, hwx, hwz⟩ := (Φ.affineToricChartι_eq_affineToricChartι_iff x z).mp hxz.symm
      exact ⟨w, hwz.symm ▸ hzB, hwx⟩
    · rintro ⟨w, hwB, rfl⟩
      refine ⟨Φ.affineToricOverlapRight σ τ w, hwB, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        Φ.affineToricOverlap_comp_affineToricChartι]
  rw [hpre]
  have hB_comp : IsCompact B :=
    ((isAffineOpen_top (Φ.affineToricChart τ)).basicOpen (rf y)).isCompact
  have hB_open : IsOpen B := ((Φ.affineToricChart τ).basicOpen (rf y)).is_open'
  have hqc_R : QuasiCompact (Φ.affineToricOverlapRight σ τ) := inferInstance
  exact (hqc_R.isCompact_preimage B hB_open hB_comp).image (Φ.affineToricOverlapLeft σ τ).continuous

/-- Helper ring hom `affineCoordinateRing hi σ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin 2 → ℤ)`
corresponding to the face inclusion `⊥ ≤ σ`. -/
def faceToLaurentAlgHom (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft (Fin 2)))
    {σ : PointedCone ℝ (Fin 2 → ℝ)} (hbot : (⊥ : PointedCone ℝ (Fin 2 → ℝ)).IsFaceOf σ) :
    affineCoordinateRing hi σ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
  (laurentToBotCoordRing hi).symm.toAlgHom.comp (faceAffineCoordinateRingMap hi hbot)

@[simp] theorem faceToLaurentAlgHom_single
    (hi : IsIntegralLattice ((Int.castAddHom ℝ).compLeft (Fin 2)))
    {σ : PointedCone ℝ (Fin 2 → ℝ)} (hbot : (⊥ : PointedCone ℝ (Fin 2 → ℝ)).IsFaceOf σ)
    (χ : dualSemigroup hi σ) (a : ℂ) :
    faceToLaurentAlgHom hi hbot (MonoidAlgebra.single (ofAdd χ) a) =
      AddMonoidAlgebra.single (planarCharEquiv.symm (χ : (Fin 2 → ℤ) →+ ℤ)) a := by
  have h1 : faceAffineCoordinateRingMap hi hbot (MonoidAlgebra.single (ofAdd χ) a) =
      MonoidAlgebra.single (ofAdd ((denseTorusDualEquiv hi).symm (χ : (Fin 2 → ℤ) →+ ℤ))) a := by
    rw [faceAffineCoordinateRingMap_single]
    congr 2; apply Subtype.ext
    change (χ : (Fin 2 → ℤ) →+ ℤ) = ((denseTorusDualEquiv hi).symm (χ : (Fin 2 → ℤ) →+ ℤ) : _)
    rw [← denseTorusDualEquiv_apply hi, (denseTorusDualEquiv hi).apply_symm_apply]
  rw [faceToLaurentAlgHom, AlgHom.comp_apply, h1]
  have h2 := laurentToBotCoordRing_single hi (planarCharEquiv.symm (χ : (Fin 2 → ℤ) →+ ℤ)) a
  rw [planarCharEquiv.apply_symm_apply] at h2
  exact (laurentToBotCoordRing hi).symm_apply_eq.mpr h2.symm

/-- On every cone chart `σ : Φ.cones`, pulling back `toricCurveIdealSheaf Φ hne f` along
`Φ.affineToricChartι σ` yields the ideal sheaf of `(Ideal.span {f}).comap (faceToLaurentAlgHom)`. -/
theorem comap_toricCurveIdealSheaf_affineToricChartι
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2))) (hne : Nonempty Φ.cones)
    (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) (σ : Φ.cones) :
    (toricCurveIdealSheaf Φ hne f).comap (Φ.affineToricChartι σ) =
      Scheme.IdealSheafData.ofIdealTop
        (((Ideal.span {f}).comap
          (faceToLaurentAlgHom Φ.lattice
              (Φ.isToricCone σ.property).salient.bot_isFaceOf).toRingHom).map
            (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice σ.val))).inv.hom) := by
  let _ : QuasiCompact (Φ.affineToricChartι σ) := quasiCompact_affineToricChartι Φ σ
  have hbot : (⊥ : PointedCone ℝ (Fin 2 → ℝ)).IsFaceOf σ.val :=
    (Φ.isToricCone σ.property).salient.bot_isFaceOf
  have hfactor : Φ.denseTorusι hne =
      faceAffineToricSchemeMap Φ.lattice hbot ≫ Φ.affineToricChartι σ := by
    rw [Φ.denseTorusι_eq hne ⟨σ⟩, Φ.denseTorusι_face σ]
  rw [toricCurveIdealSheaf, hfactor, Scheme.IdealSheafData.map_comp,
    Scheme.IdealSheafData.comap_map_of_flat_of_mono]
  let Rσ := affineCoordinateRing Φ.lattice σ.val
  let Rbot := affineCoordinateRing Φ.lattice ⊥
  let eBot : AddMonoidAlgebra ℂ (Fin 2 → ℤ) ≃+* Rbot :=
    (laurentToBotCoordRing Φ.lattice).toRingEquiv
  let Jbot : Ideal Rbot := (Ideal.span {f}).map eBot.toRingHom
  let q : Rbot →+* Rbot ⧸ Jbot := Ideal.Quotient.mk Jbot
  have hJtop : Ideal.span {laurentToDenseTorusSectionPlanar Φ f} =
      Jbot.map (Scheme.ΓSpecIso (.of Rbot)).inv.hom := by
    dsimp only [Jbot]
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    rfl
  have hker_q : (Spec.map (CommRingCat.ofHom q)).ker =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {laurentToDenseTorusSectionPlanar Φ f}) := by
    rw [Scheme.Hom.ker_Spec_map, hJtop]
    congr 2; exact Ideal.mk_ker
  rw [← hker_q, faceAffineToricSchemeMap_def, Scheme.IdealSheafData.map_ker, ← Spec.map_comp,
    Scheme.Hom.ker_Spec_map]
  congr 2
  ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.mem_ker, RingHom.comp_apply,
    Ideal.mem_comap, q, Ideal.Quotient.eq_zero_iff_mem, Jbot, faceToLaurentAlgHom,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  constructor
  · intro h
    rw [Ideal.mem_map_iff_of_surjective eBot.toRingHom eBot.surjective] at h
    obtain ⟨y, hy, hyr⟩ := h
    have hyr' :
        (laurentToBotCoordRing Φ.lattice) y = (faceAffineCoordinateRingMap Φ.lattice hbot) r := hyr
    rwa [← (laurentToBotCoordRing Φ.lattice).symm_apply_apply y, hyr'] at hy
  · intro h
    have hmap := Ideal.mem_map_of_mem eBot.toRingHom h
    simpa [eBot] using hmap

/-- The quotient ring `affineCoordinateRing Φ.lattice σ ⧸ J_σ` on cone `σ : Φ.cones`. -/
abbrev chartQuotRing (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) (σ : Φ.cones) : Type :=
  affineCoordinateRing Φ.lattice σ.val ⧸
    (Ideal.span {f}).comap
      (faceToLaurentAlgHom Φ.lattice (Φ.isToricCone σ.property).salient.bot_isFaceOf).toRingHom

/-- The open immersion `Spec (R_σ ⧸ J_σ) ⟶ (toricCurveIdealSheaf Φ hne f).subscheme` on cone `σ`. -/
def chartOpenImm (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hne : Nonempty Φ.cones) (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) (σ : Φ.cones) :
    Spec (.of (chartQuotRing Φ f σ)) ⟶ (toricCurveIdealSheaf Φ hne f).subscheme :=
  let Jσ := (Ideal.span {f}).comap
    (faceToLaurentAlgHom Φ.lattice (Φ.isToricCone σ.property).salient.bot_isFaceOf).toRingHom
  let qσ : affineCoordinateRing Φ.lattice σ.val →+* chartQuotRing Φ f σ := Ideal.Quotient.mk Jσ
  let iσ : Spec (.of (chartQuotRing Φ f σ)) ⟶ Φ.affineToricChart σ :=
    Spec.map (CommRingCat.ofHom qσ)
  have hker : iσ.ker = (toricCurveIdealSheaf Φ hne f).comap (Φ.affineToricChartι σ) := by
    rw [comap_toricCurveIdealSheaf_affineToricChartι, Scheme.Hom.ker_Spec_map]
    congr 2; exact Ideal.mk_ker
  (iσ.toImage ≫ Scheme.IdealSheafData.inclusion hker.ge) ≫
    (((toricCurveIdealSheaf Φ hne f).comapIso (Φ.affineToricChartι σ)).hom ≫
      Limits.pullback.snd (Φ.affineToricChartι σ) (toricCurveIdealSheaf Φ hne f).subschemeι)

private lemma isIso_chartOpenImm_toSubscheme
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hne : Nonempty Φ.cones) (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) (σ : Φ.cones) :
    let Jσ := (Ideal.span {f}).comap
      (faceToLaurentAlgHom Φ.lattice (Φ.isToricCone σ.property).salient.bot_isFaceOf).toRingHom
    let iσ : Spec (.of (chartQuotRing Φ f σ)) ⟶ Φ.affineToricChart σ :=
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk Jσ))
    have hker : iσ.ker = (toricCurveIdealSheaf Φ hne f).comap (Φ.affineToricChartι σ) := by
      rw [comap_toricCurveIdealSheaf_affineToricChartι, Scheme.Hom.ker_Spec_map]
      congr 2; exact Ideal.mk_ker
    IsIso (iσ.toImage ≫ Scheme.IdealSheafData.inclusion hker.ge) := by
  intro Jσ iσ hker
  have hi_closed : IsClosedImmersion iσ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have heq : (iσ.toImage ≫ Scheme.IdealSheafData.inclusion hker.ge) ≫
      ((toricCurveIdealSheaf Φ hne f).comap (Φ.affineToricChartι σ)).subschemeι = iσ := by
    rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]
  exact IsClosedImmersion.isIso_of_ker_eq iσ
    ((toricCurveIdealSheaf Φ hne f).comap (Φ.affineToricChartι σ)).subschemeι _ heq
    (by rw [Scheme.IdealSheafData.ker_subschemeι, hker])

instance isOpenImmersion_chartOpenImm
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hne : Nonempty Φ.cones) (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) (σ : Φ.cones) :
    IsOpenImmersion (chartOpenImm Φ hne f σ) := by
  dsimp only [chartOpenImm]
  have _ : IsIso _ := isIso_chartOpenImm_toSubscheme Φ hne f σ
  infer_instance

theorem chartOpenImm_comp_subschemeι
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hne : Nonempty Φ.cones) (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) (σ : Φ.cones) :
    chartOpenImm Φ hne f σ ≫ (toricCurveIdealSheaf Φ hne f).subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((Ideal.span {f}).comap
        (faceToLaurentAlgHom Φ.lattice
            (Φ.isToricCone σ.property).salient.bot_isFaceOf).toRingHom))) ≫
        Φ.affineToricChartι σ := by
  dsimp only [chartOpenImm]
  simp only [Category.assoc, ← Limits.pullback.condition,
    Scheme.IdealSheafData.comapIso_hom_fst_assoc,
    Scheme.IdealSheafData.inclusion_subschemeι_assoc, Scheme.Hom.toImage_imageι_assoc]

theorem chartOpenImm_comp_over
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hne : Nonempty Φ.cones) (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) (σ : Φ.cones) :
    let _ := Φ.algebraicRealization_over
    chartOpenImm Φ hne f σ ≫ ((toricCurveIdealSheaf Φ hne f).subscheme ↘ Spec (.of ℂ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartQuotRing Φ f σ))) := by
  let _ := Φ.algebraicRealization_over
  rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, ← Category.assoc,
    chartOpenImm_comp_subschemeι, Category.assoc]
  have hstruct : Φ.affineToricChartι σ ≫ (Φ.algebraicRealization ↘ Spec (.of ℂ)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing Φ.lattice σ.val))) :=
    Φ.affineToricChartι_comp_algebraicRealizationStructureMap σ
  rw [hstruct, ← Spec.map_comp]
  rfl

theorem range_chartOpenImm
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hne : Nonempty Φ.cones) (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) (σ : Φ.cones) :
    Set.range (chartOpenImm Φ hne f σ) =
      (toricCurveIdealSheaf Φ hne f).subschemeι ⁻¹' Set.range (Φ.affineToricChartι σ) := by
  dsimp only [chartOpenImm]
  let Jσ := (Ideal.span {f}).comap
    (faceToLaurentAlgHom Φ.lattice (Φ.isToricCone σ.property).salient.bot_isFaceOf).toRingHom
  let iσ : Spec (.of (chartQuotRing Φ f σ)) ⟶ Φ.affineToricChart σ :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk Jσ))
  have hker : iσ.ker = (toricCurveIdealSheaf Φ hne f).comap (Φ.affineToricChartι σ) := by
    rw [comap_toricCurveIdealSheaf_affineToricChartι, Scheme.Hom.ker_Spec_map]
    congr 2; exact Ideal.mk_ker
  have _ : IsIso (iσ.toImage ≫ Scheme.IdealSheafData.inclusion hker.ge) :=
    isIso_chartOpenImm_toSubscheme Φ hne f σ
  let g := (iσ.toImage ≫ Scheme.IdealSheafData.inclusion hker.ge) ≫
    ((toricCurveIdealSheaf Φ hne f).comapIso (Φ.affineToricChartι σ)).hom
  have _ : IsIso g := inferInstance
  have hsurj : Function.Surjective g := g.surjective
  have hcomp :
      (iσ.toImage ≫ Scheme.IdealSheafData.inclusion hker.ge) ≫
      (((toricCurveIdealSheaf Φ hne f).comapIso (Φ.affineToricChartι σ)).hom ≫
        Limits.pullback.snd (Φ.affineToricChartι σ) (toricCurveIdealSheaf Φ hne f).subschemeι) =
      g ≫ Limits.pullback.snd (Φ.affineToricChartι σ)
        (toricCurveIdealSheaf Φ hne f).subschemeι := by
    simp only [g, Category.assoc]
  change Set.range ((iσ.toImage ≫ Scheme.IdealSheafData.inclusion hker.ge) ≫
    (((toricCurveIdealSheaf Φ hne f).comapIso (Φ.affineToricChartι σ)).hom ≫
      Limits.pullback.snd (Φ.affineToricChartι σ) (toricCurveIdealSheaf Φ hne f).subschemeι)) = _
  rw [hcomp, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq,
    Set.image_univ, Scheme.Pullback.range_snd]

/-! ### 3. Ray Chart Equations, Ideal Contraction, and Polynomial Models -/

/-- Shifted polynomial `g_i = χ^{-D.z i} f` inside the coordinate ring of the ray cone
`D.rayCone i`. -/
def rayChartElem {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (c : L → ℂ) (i : Fin D.r) :
    affineCoordinateRing (isIntegralLattice_intCast 2) (D.rayCone i) :=
  ∑ m : L,
    have hm : planarCharEquiv (m.val - D.z i) ∈
        dualSemigroup (isIntegralLattice_intCast 2) (D.rayCone i) := by
      rw [D.mem_dualSemigroup_rayCone i, planarDot_sub_left, ← D.hmin_def i]
      linarith [D.h_le_dot i m.val m.property]
    MonoidAlgebra.single (ofAdd (⟨planarCharEquiv (m.val - D.z i), hm⟩ :
      dualSemigroup (isIntegralLattice_intCast 2) (D.rayCone i))) (c m)

/-- The `X 1`-exponent shift `B_i` needed to clear negative `X 1`-powers on edge `i`. -/
def rayChartShift {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L) (i : Fin D.r) :
    ℕ :=
  L.sup fun m ↦ (-(finTwoDet (m - D.z i) (D.rayBasisVec i))).toNat

/-- Polynomial `P_i ∈ ℂ[X₀, X₁]` representing `X₁^{B_i} · e_i(g_i)` on the ray chart `U_{ρ i}`. -/
def rayChartPoly {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (c : L → ℂ) (i : Fin D.r) : MvPolynomial (Fin 2) ℂ :=
  ∑ m : L,
    C (c m) * X 0 ^ (planarDot (m.val - D.z i) (D.n i)).toNat *
      X 1 ^ (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)).toNat

/-- Unfolding lemma for `rayChartPoly`. -/
theorem rayChartPoly_def {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (c : L → ℂ) (i : Fin D.r) :
    rayChartPoly D c i = ∑ m : L,
      C (c m) * X 0 ^ (planarDot (m.val - D.z i) (D.n i)).toNat *
        X 1 ^ (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)).toNat := by
  rfl

/-- Every `m ∈ L` has nonnegative shifted `X₁`-exponent on edge `i`. -/
theorem rayChartShift_add_nonneg {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (i : Fin D.r) {m : Fin 2 → ℤ} (hm : m ∈ L) :
    0 ≤ finTwoDet (m - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) := by
  have hle : (-(finTwoDet (m - D.z i) (D.rayBasisVec i))).toNat ≤ rayChartShift D i :=
    Finset.le_sup (f := fun m' ↦ (-(finTwoDet (m' - D.z i) (D.rayBasisVec i))).toNat) hm
  omega

private lemma rayChart_faceToLaurent {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (c : L → ℂ) (i : Fin D.r)
    (hbot : (⊥ : PointedCone ℝ (Fin 2 → ℝ)).IsFaceOf (D.rayCone i)) :
    faceToLaurentAlgHom (isIntegralLattice_intCast 2) hbot (rayChartElem D c i) =
      AddMonoidAlgebra.single (-D.z i) 1 *
        (∑ m : L, AddMonoidAlgebra.single m.val (c m)) := by
  rw [rayChartElem, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [faceToLaurentAlgHom_single, AddMonoidAlgebra.single_mul_single, one_mul]
  simp [planarCharEquiv.symm_apply_apply, sub_eq_neg_add]

/-- Public wrapper for `rayChart_faceToLaurent`: `faceToLaurentAlgHom` sends `rayChartElem D c i`
to `χ^{-D.z i} * f`. -/
theorem faceToLaurentAlgHom_rayChartElem {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (c : L → ℂ) (i : Fin D.r)
    (hbot : (⊥ : PointedCone ℝ (Fin 2 → ℝ)).IsFaceOf (D.rayCone i)) :
    faceToLaurentAlgHom (isIntegralLattice_intCast 2) hbot (rayChartElem D c i) =
      AddMonoidAlgebra.single (-D.z i) 1 *
        (∑ m : L, AddMonoidAlgebra.single m.val (c m)) :=
  rayChart_faceToLaurent D c i hbot

private lemma rayChartAlgEquiv_rayChartElem {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) (c : L → ℂ) (i : Fin D.r) :
    let A := MvPolynomial (Fin 2) ℂ
    let T := Localization.Away (X (1 : Fin 2) : A)
    let u₁ : Tˣ := (IsLocalization.Away.algebraMap_isUnit (S := T) (X (1 : Fin 2) : A)).unit
    ((u₁ ^ (rayChartShift D i : ℤ) : Tˣ) : T) * D.rayChartAlgEquiv i (rayChartElem D c i) =
      algebraMap A T (rayChartPoly D c i) := by
  intro A T u₁
  have hu₁ : (u₁ : T) = algebraMap A T (X (1 : Fin 2)) := rfl
  rw [rayChartElem, map_sum, Finset.mul_sum, rayChartPoly, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [D.rayChartAlgEquiv_single]
  have ha_nn : 0 ≤ planarDot (m.val - D.z i) (D.n i) := by
    rw [planarDot_sub_left, ← D.hmin_def i]; linarith [D.h_le_dot i m.val m.property]
  have hm : planarCharEquiv (m.val - D.z i) ∈
      dualSemigroup (isIntegralLattice_intCast 2) (D.rayCone i) := by
    rw [D.mem_dualSemigroup_rayCone i]; exact ha_nn
  have h1 : (D.rayDualEquiv i ⟨planarCharEquiv (m.val - D.z i), hm⟩).1 =
      (planarDot (m.val - D.z i) (D.n i)).toNat := by
    rw [D.rayDualEquiv_apply_fst]; simp
  have h2 : (D.rayDualEquiv i ⟨planarCharEquiv (m.val - D.z i), hm⟩).2 =
      finTwoDet (m.val - D.z i) (D.rayBasisVec i) := by
    rw [D.rayDualEquiv_apply_snd]; simp
  rw [h1, h2]
  have hb_nn : 0 ≤ finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) := by
    have hle : (-(finTwoDet (m.val - D.z i) (D.rayBasisVec i))).toNat ≤ rayChartShift D i :=
      Finset.le_sup (f := fun m' ↦ (-(finTwoDet (m' - D.z i) (D.rayBasisVec i))).toNat) m.property
    omega
  rw [mul_smul_comm, map_mul, map_mul, map_pow, map_pow]
  have hC : algebraMap A T (C (c m)) = c m • (1 : T) := by
    rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℂ A T]; rfl
  rw [hC, smul_mul_assoc, one_mul, smul_mul_assoc]
  congr 1
  rw [← mul_assoc, mul_comm ((u₁ ^ (rayChartShift D i : ℤ) : Tˣ) : T), mul_assoc]
  congr 1
  rw [← Units.val_mul, ← zpow_add, add_comm, ← Int.toNat_of_nonneg hb_nn, zpow_natCast,
    Units.val_pow_eq_pow_val, hu₁, Int.toNat_natCast]

/-- Evaluation at `X 0 = 0` from `Localization.Away (X 1 : MvPolynomial (Fin 2) ℂ)` into
`AddMonoidAlgebra ℂ ℤ`. -/
private def evalX0Zero :
    Localization.Away (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) →ₐ[ℂ] AddMonoidAlgebra ℂ ℤ := by
  let A := MvPolynomial (Fin 2) ℂ
  let evA : A →ₐ[ℂ] AddMonoidAlgebra ℂ ℤ :=
    MvPolynomial.aeval ![0, AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)]
  have hunit : IsUnit (evA (X (1 : Fin 2))) := by
    have h1 : evA (X (1 : Fin 2)) = AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) :=
      MvPolynomial.aeval_X _ 1
    rw [h1]
    exact ⟨⟨AddMonoidAlgebra.single 1 1, AddMonoidAlgebra.single (-1) 1,
      by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; exact rfl,
      by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; exact rfl⟩, rfl⟩
  exact IsLocalization.Away.liftAlgHom (X (1 : Fin 2) : A) hunit

private lemma evalX0Zero_algebraMap (p : MvPolynomial (Fin 2) ℂ) :
    evalX0Zero (algebraMap (MvPolynomial (Fin 2) ℂ) _ p) =
      MvPolynomial.aeval ![0, AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)] p := by
  change IsLocalization.Away.liftAlgHom (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) _
      (algebraMap (MvPolynomial (Fin 2) ℂ) _ p) = _
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

private lemma evalX0Zero_eq_zero_iff
    (x : Localization.Away (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ)) :
    evalX0Zero x = 0 ↔
      ∃ y, x = algebraMap (MvPolynomial (Fin 2) ℂ) _ (X 0) * y := by
  let A := MvPolynomial (Fin 2) ℂ
  let T := Localization.Away (X (1 : Fin 2) : A)
  constructor
  · intro hx
    obtain ⟨⟨p, ⟨_, k, rfl⟩⟩, hxp⟩ :=
      IsLocalization.surj (Submonoid.powers (X (1 : Fin 2) : A)) x
    have h0 : evalX0Zero (algebraMap A T p) = 0 := by
      have hmul := congrArg evalX0Zero hxp
      rw [map_mul, hx, zero_mul] at hmul
      exact hmul.symm
    rw [evalX0Zero_algebraMap] at h0
    have hcoeff0 (n : ℕ) : p.coeff (Finsupp.single 1 n) = 0 := by
      have hc := congrArg (fun f : AddMonoidAlgebra ℂ ℤ ↦ f.coeff (n : ℤ)) h0
      simp only [AddMonoidAlgebra.coeff_zero] at hc
      rw [p.as_sum, map_sum, AddMonoidAlgebra.coeff_sum, sum_apply] at hc
      have hterm (s : Fin 2 →₀ ℕ) :
          (MvPolynomial.aeval ![0, AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)]
            (monomial s (p.coeff s))).coeff (n : ℤ) =
          if s = Finsupp.single 1 n then p.coeff s else 0 := by
        rw [aeval_monomial_fin_two, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.single_pow,
          one_pow, nsmul_eq_mul, mul_one]
        by_cases hs0 : s 0 = 0
        · rw [hs0, pow_zero, one_mul, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single,
            smul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          by_cases hsn : n = s 1
          · have hseq : s = Finsupp.single 1 n := by
              ext j; fin_cases j <;> simp [hs0, hsn]
            simp [hseq]
          · have hsne : s ≠ Finsupp.single 1 n := fun h ↦ hsn (by simp [h])
            simp [hsn, hsne]
        · rw [zero_pow hs0, zero_mul, mul_zero, AddMonoidAlgebra.coeff_zero]
          have hsne : s ≠ Finsupp.single 1 n := fun h ↦ hs0 (by simp [h])
          simp [hsne]
      simp_rw [hterm] at hc
      by_cases hmem : Finsupp.single 1 n ∈ p.support
      · rw [Finset.sum_eq_single (Finsupp.single 1 n)] at hc
        · simpa using hc
        · intro s _ hne; simp [hne]
        · intro hnot; exact absurd hmem hnot
      · exact MvPolynomial.notMem_support_iff.mp hmem
    -- Therefore `X 0 ∣ p` in `MvPolynomial (Fin 2) ℂ`.
    let q : A := ∑ s ∈ p.support, monomial (s - Finsupp.single 0 1) (p.coeff s)
    have hpq : p = X 0 * q := by
      conv_lhs => rw [p.as_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs0 : s 0 ≠ 0 := by
        intro h0s
        have hseq : s = Finsupp.single 1 (s 1) := by ext j; fin_cases j <;> simp [h0s]
        have := hcoeff0 (s 1)
        rw [← hseq] at this
        exact MvPolynomial.mem_support_iff.mp hs this
      rw [X, monomial_mul_monomial, one_mul]
      congr 2
      refine Finsupp.ext fun j ↦ ?_
      fin_cases j
      · change s 0 = (Finsupp.single 0 1) 0 + (s 0 - (Finsupp.single 0 1) 0)
        simp only [Finsupp.single_eq_same]; omega
      · change s 1 = (Finsupp.single 0 1) 1 + (s 1 - (Finsupp.single 0 1) 1)
        simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]; omega
    have hu : IsUnit (algebraMap A T (X (1 : Fin 2) ^ k)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := T) (X 1)).pow k
    refine ⟨algebraMap A T q * (hu.unit⁻¹ : Tˣ), ?_⟩
    have hmul : x * (hu.unit : Tˣ) = algebraMap A T (X 0) * algebraMap A T q := by
      rw [← map_mul, ← hpq]; exact hxp
    calc x = x * (hu.unit : Tˣ) * (hu.unit⁻¹ : Tˣ) := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = algebraMap A T (X 0) * (algebraMap A T q * (hu.unit⁻¹ : Tˣ)) := by
          rw [hmul, mul_assoc]
  · rintro ⟨y, rfl⟩
    rw [map_mul, evalX0Zero_algebraMap, MvPolynomial.aeval_X]
    simp

private lemma evalX0Zero_rayChartPoly_ne_zero {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ} (i : Fin D.r)
    (hc : c ⟨D.z i, D.hz_mem i⟩ ≠ 0) :
    evalX0Zero (algebraMap (MvPolynomial (Fin 2) ℂ) _ (rayChartPoly D c i)) ≠ 0 := by
  intro h0
  rw [evalX0Zero_algebraMap, rayChartPoly, map_sum] at h0
  have hcoeff := congrArg (fun g : AddMonoidAlgebra ℂ ℤ ↦ g.coeff (rayChartShift D i : ℤ)) h0
  rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_sum, sum_apply] at hcoeff
  have hterm (m : L) :
      (MvPolynomial.aeval ![0, AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)]
        (C (c m) * X 0 ^ (planarDot (m.val - D.z i) (D.n i)).toNat *
          X 1 ^ (finTwoDet (m.val - D.z i) (D.rayBasisVec i) +
            (rayChartShift D i : ℤ)).toNat)).coeff (rayChartShift D i : ℤ) =
      if m = ⟨D.z i, D.hz_mem i⟩ then c m else 0 := by
    rw [map_mul, map_mul, map_pow, map_pow, aeval_C, aeval_X, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one]
    have ha_nn : 0 ≤ planarDot (m.val - D.z i) (D.n i) := by
      rw [planarDot_sub_left, ← D.hmin_def i]; linarith [D.h_le_dot i m.val m.property]
    have hb_nn : 0 ≤ finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ) := by
      have hle : (-(finTwoDet (m.val - D.z i) (D.rayBasisVec i))).toNat ≤ rayChartShift D i :=
        Finset.le_sup (f := fun m' ↦ (-(finTwoDet (m' - D.z i) (D.rayBasisVec i))).toNat) m.property
      omega
    by_cases ha0 : (planarDot (m.val - D.z i) (D.n i)).toNat = 0
    · rw [ha0, pow_zero, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Int.toNat_of_nonneg hb_nn]
      have hdot0 : planarDot (m.val - D.z i) (D.n i) = 0 := by omega
      have hdet_eq : finTwoDet (m.val - D.z i) (D.rayBasisVec i) = 0 ↔
          m = ⟨D.z i, D.hz_mem i⟩ := by
        constructor
        · intro hdet0
          apply Subtype.ext
          have h0c : D.rayCoordEquiv i (m.val - D.z i) = (0, 0) := by
            rw [D.rayCoordEquiv_apply, hdot0, hdet0]
          have hsub0 : m.val - D.z i = 0 := (D.rayCoordEquiv i).injective (by simp [h0c])
          exact sub_eq_zero.mp hsub0
        · rintro rfl; simp [finTwoDet_apply]
      simp [hdet_eq]
    · rw [zero_pow ha0, mul_zero, zero_mul, AddMonoidAlgebra.coeff_zero]
      have hmne : m ≠ ⟨D.z i, D.hz_mem i⟩ := fun h ↦ ha0 (by subst h; simp [planarDot_def])
      simp [hmne]
  simp_rw [hterm] at hcoeff
  rw [Finset.sum_eq_single (⟨D.z i, D.hz_mem i⟩ : L)] at hcoeff
  · exact hc (by simpa using hcoeff)
  · intro m _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- On each ray cone `D.rayCone i`, the contracted ideal `(Ideal.span {f}).comap faceToLaurent` is
principal, generated by `rayChartElem D c i`. -/
theorem rayChart_comap_eq_span {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ} (i : Fin D.r) (hc : c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    (hbot : (⊥ : PointedCone ℝ (Fin 2 → ℝ)).IsFaceOf (D.rayCone i)) :
    (Ideal.span {∑ m : L, AddMonoidAlgebra.single m.val (c m)}).comap
        (faceToLaurentAlgHom (isIntegralLattice_intCast 2) hbot).toRingHom =
      Ideal.span {rayChartElem D c i} := by
  let hi := isIntegralLattice_intCast 2
  let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
  let A := MvPolynomial (Fin 2) ℂ
  let T := Localization.Away (X (1 : Fin 2) : A)
  let u₀ : T := algebraMap A T (X 0)
  let e_i := D.rayChartAlgEquiv i
  let g_i := rayChartElem D c i
  have hfg : faceToLaurentAlgHom hi hbot g_i = AddMonoidAlgebra.single (-D.z i) 1 * f :=
    rayChart_faceToLaurent D c i hbot
  apply le_antisymm
  · intro h hh
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hh
    obtain ⟨q, hq⟩ := hh
    let q' : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := AddMonoidAlgebra.single (D.z i) 1 * q
    have hq' : faceToLaurentAlgHom hi hbot h = faceToLaurentAlgHom hi hbot g_i * q' := by
      have hcancel_z : AddMonoidAlgebra.single (-D.z i) (1 : ℂ) *
          AddMonoidAlgebra.single (D.z i) 1 = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl
      calc faceToLaurentAlgHom hi hbot h = f * q := hq
        _ = (AddMonoidAlgebra.single (-D.z i) 1 * AddMonoidAlgebra.single (D.z i) 1) * (f * q) := by
            rw [hcancel_z, one_mul]
        _ = (AddMonoidAlgebra.single (-D.z i) 1 * f) * (AddMonoidAlgebra.single (D.z i) 1 * q) := by
            ring
        _ = faceToLaurentAlgHom hi hbot g_i * q' := by rw [hfg]
    -- Pick `k : ℕ` so that `χ^{k • rayBasisVec i} * q'` lies in the ray coordinate ring.
    let k : ℕ := q'.coeff.support.sup fun m ↦ (-(planarDot m (D.n i))).toNat
    have hk_mem (m : Fin 2 → ℤ) (hm : m ∈ q'.coeff.support) :
        planarCharEquiv (m + (k : ℤ) • D.rayBasisVec i) ∈ dualSemigroup hi (D.rayCone i) := by
      rw [D.mem_dualSemigroup_rayCone i, planarDot_add_left, planarDot_smul_left,
        D.planarDot_rayBasisVec_n i, mul_one]
      have hle : (-(planarDot m (D.n i))).toNat ≤ k :=
        Finset.le_sup (f := fun m' ↦ (-(planarDot m' (D.n i))).toNat) hm
      omega
    let qR : affineCoordinateRing hi (D.rayCone i) :=
      ∑ m ∈ q'.coeff.support.attach,
        MonoidAlgebra.single (ofAdd (⟨planarCharEquiv (m.val + (k : ℤ) • D.rayBasisVec i),
          hk_mem m.val m.property⟩ : dualSemigroup hi (D.rayCone i))) (q'.coeff m.val)
    have hq'_sum : q' = ∑ m ∈ q'.coeff.support, AddMonoidAlgebra.single m (q'.coeff m) := by
      ext m
      rw [AddMonoidAlgebra.coeff_sum, sum_apply]
      simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hm : m ∈ q'.coeff.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro x _ hne; simp [hne.symm]
        · intro hnot; exact absurd hm hnot
      · rw [Finsupp.notMem_support_iff.mp hm]
        symm
        exact Finset.sum_eq_zero fun x hx ↦ by simp [show m ≠ x from fun h ↦ hm (h.symm ▸ hx)]
    have hqR_map : faceToLaurentAlgHom hi hbot qR =
        AddMonoidAlgebra.single ((k : ℤ) • D.rayBasisVec i) 1 * q' := by
      rw [map_sum]
      conv_rhs => rw [hq'_sum, Finset.mul_sum]
      rw [← Finset.sum_attach q'.coeff.support]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [faceToLaurentAlgHom_single, AddMonoidAlgebra.single_mul_single, one_mul,
        planarCharEquiv.symm_apply_apply, add_comm]
    let χ_e : dualSemigroup hi (D.rayCone i) :=
      ⟨planarCharEquiv (D.rayBasisVec i), by
        rw [D.mem_dualSemigroup_rayCone i, D.planarDot_rayBasisVec_n i]; omega⟩
    let x₀R : affineCoordinateRing hi (D.rayCone i) := MonoidAlgebra.single (ofAdd χ_e) 1
    have hx₀_pow (n : ℕ) : faceToLaurentAlgHom hi hbot (x₀R ^ n) =
        AddMonoidAlgebra.single ((n : ℤ) • D.rayBasisVec i) 1 := by
      induction n with
      | zero => simp [AddMonoidAlgebra.one_def]
      | succ n ih =>
        rw [pow_succ, map_mul, ih, faceToLaurentAlgHom_single, AddMonoidAlgebra.single_mul_single,
          mul_one, planarCharEquiv.symm_apply_apply]
        congr 1; push_cast; rw [add_smul, one_smul]
    have hinj : Function.Injective (faceToLaurentAlgHom hi hbot) := by
      intro a b hab
      have h1 : faceAffineCoordinateRingMap hi hbot a = faceAffineCoordinateRingMap hi hbot b :=
        (laurentToBotCoordRing hi).symm.injective hab
      ext χ
      have h2 := congrArg (fun z : affineCoordinateRing hi ⊥ ↦
        z.coeff (ofAdd ((denseTorusDualEquiv hi).symm ((toAdd χ : dualSemigroup hi (D.rayCone i)) :
          (Fin 2 → ℤ) →+ ℤ)))) h1
      have hcoeff (z : affineCoordinateRing hi (D.rayCone i)) :
          (faceAffineCoordinateRingMap hi hbot z).coeff
            (ofAdd ((denseTorusDualEquiv hi).symm ((toAdd χ : dualSemigroup hi (D.rayCone i)) :
              (Fin 2 → ℤ) →+ ℤ))) = z.coeff χ := by
        induction z using MonoidAlgebra.induction_on with
        | of g =>
          classical
          rw [MonoidAlgebra.of_apply, ← ofAdd_toAdd g, faceAffineCoordinateRingMap_single,
            MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
            Finsupp.single_apply, Finsupp.single_apply]
          have hiff :
              ofAdd ((denseTorusDualEquiv hi).symm ((toAdd χ : dualSemigroup hi (D.rayCone i)) :
                (Fin 2 → ℤ) →+ ℤ)) =
              ofAdd (⟨((toAdd g : dualSemigroup hi (D.rayCone i)) : (Fin 2 → ℤ) →+ ℤ),
                by simp⟩ : dualSemigroup hi ⊥) ↔ χ = ofAdd (toAdd g) := by
            constructor
            · intro heq
              have hval : ((toAdd χ : dualSemigroup hi (D.rayCone i)) : (Fin 2 → ℤ) →+ ℤ) =
                  ((toAdd g : dualSemigroup hi (D.rayCone i)) : (Fin 2 → ℤ) →+ ℤ) := by
                have := congrArg (fun t ↦ (denseTorusDualEquiv hi) (toAdd t)) heq
                simpa [denseTorusDualEquiv_apply] using this
              rw [ofAdd_toAdd]
              exact toAdd.injective (Subtype.ext hval)
            · intro heq
              rw [ofAdd_toAdd] at heq
              subst heq
              congr 1; apply Subtype.ext
              simp
          rw [if_congr hiff rfl rfl]
        | add x y hx hy =>
          rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
            add_apply, add_apply, hx, hy]
        | smul r x hx =>
          rw [map_smul, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul,
            smul_apply, smul_apply, hx]
      rw [hcoeff a, hcoeff b] at h2; exact h2
    have hmulR : x₀R ^ k * h = g_i * qR := hinj (by
      rw [map_mul, map_mul, hx₀_pow k, hqR_map, hq']
      ring)
    have he_x₀ : e_i x₀R = u₀ := by
      dsimp only [e_i, x₀R]
      rw [D.rayChartAlgEquiv_single]
      have h1 : (D.rayDualEquiv i χ_e).1 = 1 := by
        rw [D.rayDualEquiv_apply_fst]; simp [χ_e, D.planarDot_rayBasisVec_n]
      have h2 : (D.rayDualEquiv i χ_e).2 = 0 := by
        rw [D.rayDualEquiv_apply_snd]; simp [χ_e]
      rw [h1, h2]; simp [u₀]; rfl
    have hmulT : u₀ ^ k * e_i h = e_i g_i * e_i qR := by
      have := congrArg e_i hmulR
      rwa [map_mul, map_pow, map_mul, he_x₀] at this
    have hev_g_ne : evalX0Zero (e_i g_i) ≠ 0 := by
      intro h0
      have hP := congrArg evalX0Zero (rayChartAlgEquiv_rayChartElem D c i)
      rw [map_mul, h0, mul_zero] at hP
      exact evalX0Zero_rayChartPoly_ne_zero D i hc hP.symm
    have hcancel : ∀ (n : ℕ) (Q : T), u₀ ^ n * e_i h = e_i g_i * Q →
        ∃ Q₀ : T, e_i h = e_i g_i * Q₀ := by
      intro n
      induction n with
      | zero => intro Q hQ; exact ⟨Q, by simpa using hQ⟩
      | succ n ih =>
        intro Q hQ
        have hevQ : evalX0Zero Q = 0 := by
          have hev := congrArg evalX0Zero hQ
          rw [map_mul, map_pow, evalX0Zero_algebraMap, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, map_mul] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left hev_g_ne
        obtain ⟨Q', rfl⟩ := (evalX0Zero_eq_zero_iff Q).mp hevQ
        have hu₀_ne : u₀ ≠ 0 := by
          intro h0
          have hinjT : Function.Injective (algebraMap A T) :=
            IsLocalization.injective T (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero
              (MvPolynomial.X_ne_zero 1)))
          exact MvPolynomial.X_ne_zero (0 : Fin 2) (hinjT (by simpa [u₀] using h0))
        have hstep : u₀ * (u₀ ^ n * e_i h) = u₀ * (e_i g_i * Q') := by
          calc u₀ * (u₀ ^ n * e_i h) = u₀ ^ (n + 1) * e_i h := by ring
            _ = e_i g_i * (u₀ * Q') := hQ
            _ = u₀ * (e_i g_i * Q') := by ring
        exact ih Q' (mul_left_cancel₀ hu₀_ne hstep)
    obtain ⟨Q₀, hQ₀⟩ := hcancel k (e_i qR) hmulT
    rw [Ideal.mem_span_singleton]
    refine ⟨e_i.symm Q₀, e_i.injective ?_⟩
    simpa using hQ₀
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    change faceToLaurentAlgHom hi hbot g_i ∈ Ideal.span {f}
    rw [hfg, Ideal.mem_span_singleton]
    exact ⟨AddMonoidAlgebra.single (-D.z i) 1, mul_comm _ _⟩

/-- On each ray cone `D.rayCone i`, the chart quotient ring is `ℂ`-isomorphic to
`Localization.Away (X 1) ⧸ Ideal.span {algebraMap (rayChartPoly D c i)}`. -/
def rayChartQuotEquiv {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    {c : L → ℂ} (i : Fin D.r) (hc : c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hcone : D.rayCone i ∈ Φ.cones) :
    chartQuotRing Φ (∑ m : L, AddMonoidAlgebra.single m.val (c m)) ⟨D.rayCone i, hcone⟩ ≃ₐ[ℂ]
      Localization.Away (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ⧸
        Ideal.span {(algebraMap (MvPolynomial (Fin 2) ℂ)
          (Localization.Away (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ))
          (rayChartPoly D c i))} := by
  let A := MvPolynomial (Fin 2) ℂ
  let T := Localization.Away (X (1 : Fin 2) : A)
  let σ : Φ.cones := ⟨D.rayCone i, hcone⟩
  have hJ : (Ideal.span {∑ m : L, AddMonoidAlgebra.single m.val (c m)}).comap
        (faceToLaurentAlgHom Φ.lattice (Φ.isToricCone σ.property).salient.bot_isFaceOf).toRingHom =
      Ideal.span {rayChartElem D c i} :=
    rayChart_comap_eq_span D i hc _
  have hmap : (Ideal.span {rayChartElem D c i}).map (D.rayChartAlgEquiv i).toRingHom =
      Ideal.span {algebraMap A T (rayChartPoly D c i)} := by
    rw [Ideal.map_span, Set.image_singleton]
    let u₁ : Tˣ := (IsLocalization.Away.algebraMap_isUnit (S := T) (X (1 : Fin 2) : A)).unit
    have hmul := rayChartAlgEquiv_rayChartElem D c i
    rw [← hmul]
    exact (Ideal.span_singleton_mul_left_unit (Units.isUnit (u₁ ^ (rayChartShift D i : ℤ))) _).symm
  exact (Ideal.quotientEquivAlgOfEq ℂ hJ).trans
    (Ideal.quotientEquivAlg _ _ (D.rayChartAlgEquiv i) hmap.symm)

/-- Explicit action of `rayChartQuotEquiv` on quotient classes. -/
theorem rayChartQuotEquiv_mk {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    {c : L → ℂ} (i : Fin D.r) (hc : c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    (Φ : Toric.Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hcone : D.rayCone i ∈ Φ.cones)
    (x : affineCoordinateRing Φ.lattice (D.rayCone i)) :
    rayChartQuotEquiv D i hc Φ hcone (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (D.rayChartAlgEquiv i x) := by
  rfl

/-! ### 4. Vertex Avoidance & Finite Ray-Chart Open Cover -/

/-- Under vertex nonvanishing `hc_vert`, the toric curve avoids every torus-fixed vertex, so the
`D.r` ray charts cover `X := (toricCurveIdealSheaf Φ hne f).subscheme`. -/
theorem range_chartOpenImm_rayCone_eq_univ {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L)
    (eDual : (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ))
    (heDual : ∀ p v : Fin 2 → ℝ, eDual p v = p 0 * v 0 + p 1 * v 1)
    {ι : Type*} [Finite ι] (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hbdd : Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b))
    (h_int : ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) u) b x₀ = ∅)
    (hPoly : eDual '' newtonPolygonHull S =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b)
    (hne : Nonempty (normalFan (isIntegralLattice_intCast 2) hbdd h_int).cones)
    {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0) :
    let Φ := normalFan (isIntegralLattice_intCast 2) hbdd h_int
    let f := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
    ∀ x : (toricCurveIdealSheaf Φ hne f).subscheme,
      ∃ (i : Fin D.r) (hcone : D.rayCone i ∈ Φ.cones),
        x ∈ Set.range (chartOpenImm Φ hne f ⟨D.rayCone i, hcone⟩) := by
  intro Φ f x
  obtain ⟨_, hray_mem, _, hcover⟩ := D.classify_normalFan_cones eDual heDual u b hbdd h_int hPoly
  -- Locate `I.subschemeι x` in some affine toric chart `σ : Φ.cones`.
  obtain ⟨σ, y, hy⟩ :=
    Φ.exists_affineToricChartι_apply_eq ((toricCurveIdealSheaf Φ hne f).subschemeι x)
  rcases hcover σ.val σ.property with hbot | ⟨i, hray⟩ | ⟨i, hvtx⟩
  · -- `σ = ⊥ ≤ D.rayCone 0`: lies in ray chart `0`.
    have hi0 : Fin D.r := ⟨0, by have := D.hr; omega⟩
    have hface : σ.val.IsFaceOf (D.rayCone hi0) := by
      rw [hbot]; exact (Φ.isToricCone (hray_mem hi0)).salient.bot_isFaceOf
    refine ⟨hi0, hray_mem hi0, ?_⟩
    rw [range_chartOpenImm, Set.mem_preimage, ← hy]
    refine ⟨faceAffineToricSchemeMap Φ.lattice hface y, ?_⟩
    rw [← Scheme.Hom.comp_apply,
      Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Φ) (τ := σ)
        (σ := ⟨D.rayCone hi0, hray_mem hi0⟩) hface]
  · -- `σ = D.rayCone i`: already in ray chart `i`!
    refine ⟨i, hray_mem i, ?_⟩
    rw [range_chartOpenImm, Set.mem_preimage, ← hy]
    have hσ_eq : σ = ⟨D.rayCone i, hray_mem i⟩ := Subtype.ext hray
    subst hσ_eq; exact ⟨y, rfl⟩
  · -- `σ = D.vertexCone i`: show `y` cannot vanish on both `χ^{D.w i}` and `χ^{-D.w (prev i)}`.
    let prev : Fin D.r := (finRotate D.r).symm i
    have hx_in_σ : x ∈ Set.range (chartOpenImm Φ hne f σ) := by
      rw [range_chartOpenImm, Set.mem_preimage, ← hy]; exact ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hx_in_σ
    -- `z` is a prime ideal `𝔭` of `R_{v i}` containing `J_{v i}`.
    have hy_eq : y = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) z := by
      apply (Φ.affineToricChartι σ).isOpenEmbedding.injective
      rw [hy, ← hz, ← Scheme.Hom.comp_apply, chartOpenImm_comp_subschemeι, Scheme.Hom.comp_apply]
    -- Construct `f_v = χ^{-D.z i} * f` in `affineCoordinateRing Φ.lattice σ.1`.
    have hm_mem (m : L) : planarCharEquiv (m.val - D.z i) ∈
        dualSemigroup Φ.lattice σ.val := by
      rw [hvtx, D.mem_dualSemigroup_vertexCone i]
      constructor
      · have hprev_z : D.z (finRotate D.r prev) = D.z i :=
          congrArg D.z ((finRotate D.r).apply_symm_apply i)
        have hz_eq : D.z (finRotate D.r prev) = D.z prev + D.ℓ prev • D.w prev :=
          eq_add_of_sub_eq' (D.hzw prev)
        have hdot_prev : planarDot (D.z i) (D.n prev) = D.hmin prev := by
          rw [← hprev_z, hz_eq, planarDot_add_left,
            show D.ℓ prev • D.w prev = (D.ℓ prev : ℤ) • D.w prev from (natCast_zsmul _ _).symm,
            planarDot_smul_left, D.hmin_def prev]
          have hwn : planarDot (D.w prev) (D.n prev) = 0 := (D.w_mem_vertexCone prev).2
          rw [hwn, mul_zero, add_zero]
        rw [planarDot_sub_left, hdot_prev]; linarith [D.h_le_dot prev m.val m.property]
      · rw [planarDot_sub_left, ← D.hmin_def i]; linarith [D.h_le_dot i m.val m.property]
    let fv : affineCoordinateRing Φ.lattice σ.val :=
      ∑ m : L, MonoidAlgebra.single (ofAdd (⟨planarCharEquiv (m.val - D.z i), hm_mem m⟩ :
        dualSemigroup Φ.lattice σ.val)) (c m)
    have hfv_mem : fv ∈ (Ideal.span {f}).comap
        (faceToLaurentAlgHom Φ.lattice
            (Φ.isToricCone σ.property).salient.bot_isFaceOf).toRingHom := by
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      refine ⟨AddMonoidAlgebra.single (-D.z i) 1, ?_⟩
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [faceToLaurentAlgHom_single, AddMonoidAlgebra.single_mul_single, mul_one,
        planarCharEquiv.symm_apply_apply, sub_eq_add_neg]
    have hfv_in_y : fv ∈ y.asIdeal := by
      rw [hy_eq]
      change Ideal.Quotient.mk _ fv ∈ z.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hfv_mem]
      exact z.asIdeal.zero_mem
    -- Elements `χ_{w_i}` and `χ_{-w_prev}` in `affineCoordinateRing Φ.lattice σ.1`.
    have hw_mem : planarCharEquiv (D.w i) ∈ dualSemigroup Φ.lattice σ.val := by
      rw [hvtx, D.mem_dualSemigroup_vertexCone i]
      have hw := D.w_mem_vertexCone i
      exact ⟨by rw [hw.1]; exact (D.h_det_pos i).le, by rw [hw.2]⟩
    have hwp_mem : planarCharEquiv (-D.w prev) ∈ dualSemigroup Φ.lattice σ.val := by
      rw [hvtx, D.mem_dualSemigroup_vertexCone i]
      have hwp := D.neg_prev_w_mem_vertexCone i
      exact ⟨by rw [hwp.1], by rw [hwp.2]; exact (D.h_det_pos i).le⟩
    let χw : dualSemigroup Φ.lattice σ.val := ⟨planarCharEquiv (D.w i), hw_mem⟩
    let χwp : dualSemigroup Φ.lattice σ.val := ⟨planarCharEquiv (-D.w prev), hwp_mem⟩
    let sw : affineCoordinateRing Φ.lattice σ.val := MonoidAlgebra.single (ofAdd χw) 1
    let swp : affineCoordinateRing Φ.lattice σ.val := MonoidAlgebra.single (ofAdd χwp) 1
    have hnot_both : sw ∉ y.asIdeal ∨ swp ∉ y.asIdeal := by
      by_contra hboth
      push Not at hboth
      obtain ⟨hsw, hswp⟩ := hboth
      -- Every `m ≠ D.z i` in `L` satisfies `χ^{m - D.z i} ∈ y.asIdeal`.
      have hterm_mem (m : L) (hm : m ≠ ⟨D.z i, D.hz_mem i⟩) :
          MonoidAlgebra.single (ofAdd (⟨planarCharEquiv (m.val - D.z i), hm_mem m⟩ :
            dualSemigroup Φ.lattice σ.val)) (c m) ∈ y.asIdeal := by
        have hm_ne : m.val - D.z i ≠ 0 := sub_ne_zero.mpr fun h ↦ hm (Subtype.ext h)
        have hdot_nn : 0 ≤ planarDot (m.val - D.z i) (D.n prev) ∧
            0 ≤ planarDot (m.val - D.z i) (D.n i) := by
          have := hm_mem m
          rw [hvtx, D.mem_dualSemigroup_vertexCone i] at this
          exact this
        have hcomb := D.vertexCone_det_smul_eq i (m.val - D.z i)
        have hd_pos : 0 < finTwoDet (D.n prev) (D.n i) := D.h_det_pos i
        let d : ℕ := (finTwoDet (D.n prev) (D.n i)).toNat
        let a : ℕ := (planarDot (m.val - D.z i) (D.n i)).toNat
        let b : ℕ := (planarDot (m.val - D.z i) (D.n prev)).toNat
        have hd_cast : (d : ℤ) = finTwoDet (D.n prev) (D.n i) := Int.toNat_of_nonneg hd_pos.le
        have ha_cast : (a : ℤ) = planarDot (m.val - D.z i) (D.n i) := Int.toNat_of_nonneg hdot_nn.2
        have hb_cast : (b : ℤ) = planarDot (m.val - D.z i) (D.n prev) :=
            Int.toNat_of_nonneg hdot_nn.1
        have hab_pos : 0 < a ∨ 0 < b := by
          by_contra hab0; push Not at hab0
          have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab0.1
          have hb0 : b = 0 := Nat.eq_zero_of_le_zero hab0.2
          rw [← ha_cast, ← hb_cast, ha0, hb0] at hcomb
          simp only [Nat.cast_zero, zero_smul, add_zero] at hcomb
          exact hm_ne (by
            ext j; have := congrFun hcomb j
            simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
            exact (mul_eq_zero.mp this).resolve_left hd_pos.ne')
        let χm : dualSemigroup Φ.lattice σ.val := ⟨planarCharEquiv (m.val - D.z i), hm_mem m⟩
        have hpow_eq : (MonoidAlgebra.single (ofAdd χm) (1 : ℂ)) ^ d = swp ^ a * sw ^ b := by
          rw [MonoidAlgebra.single_pow, MonoidAlgebra.single_pow, MonoidAlgebra.single_pow,
            one_pow, one_pow, one_pow, MonoidAlgebra.single_mul_single, mul_one,
            ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
          congr 2; apply Subtype.ext; apply AddMonoidHom.ext; intro v
          change (d • planarCharEquiv (m.val - D.z i)) v =
            (a • planarCharEquiv (-D.w prev) + b • planarCharEquiv (D.w i)) v
          simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul,
            planarCharEquiv_apply]
          rw [← planarDot_smul_left, ← planarDot_smul_left, ← planarDot_smul_left,
            ← planarDot_add_left, hd_cast, ha_cast, hb_cast, hcomb]
        have hpow_in : (MonoidAlgebra.single (ofAdd χm) (1 : ℂ)) ^ d ∈ y.asIdeal := by
          rw [hpow_eq]
          rcases hab_pos with ha | hb
          · exact y.asIdeal.mul_mem_right _ (y.asIdeal.pow_mem_of_mem hswp a ha)
          · exact y.asIdeal.mul_mem_left _ (y.asIdeal.pow_mem_of_mem hsw b hb)
        have hbase_in : MonoidAlgebra.single (ofAdd χm) (1 : ℂ) ∈ y.asIdeal :=
          y.isPrime.mem_of_pow_mem d hpow_in
        have hsmul : MonoidAlgebra.single (ofAdd χm) (c m) =
            c m • MonoidAlgebra.single (ofAdd χm) (1 : ℂ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsmul, Algebra.smul_def]
        exact y.asIdeal.mul_mem_left _ hbase_in
      -- Subtracting all `m ≠ D.z i` terms leaves `c(D.z i) • 1 ∈ y.asIdeal`, contradiction!
      have hrest_in : ∑ m ∈ Finset.univ.erase (⟨D.z i, D.hz_mem i⟩ : L),
          MonoidAlgebra.single (ofAdd (⟨planarCharEquiv (m.val - D.z i), hm_mem m⟩ :
            dualSemigroup Φ.lattice σ.val)) (c m) ∈ y.asIdeal :=
        y.asIdeal.sum_mem fun m hm ↦ hterm_mem m (Finset.ne_of_mem_erase hm)
      have hconst_in : MonoidAlgebra.single (ofAdd (⟨planarCharEquiv (D.z i - D.z i),
          hm_mem ⟨D.z i, D.hz_mem i⟩⟩ : dualSemigroup Φ.lattice σ.val))
          (c ⟨D.z i, D.hz_mem i⟩) ∈ y.asIdeal := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun m : L ↦
          MonoidAlgebra.single (ofAdd (⟨planarCharEquiv (m.val - D.z i), hm_mem m⟩ :
            dualSemigroup Φ.lattice σ.val)) (c m)) (Finset.mem_univ ⟨D.z i, D.hz_mem i⟩)
        have hsub : MonoidAlgebra.single (ofAdd (⟨planarCharEquiv (D.z i - D.z i),
            hm_mem ⟨D.z i, D.hz_mem i⟩⟩ : dualSemigroup Φ.lattice σ.val))
            (c ⟨D.z i, D.hz_mem i⟩) = fv - ∑ m ∈ Finset.univ.erase (⟨D.z i, D.hz_mem i⟩ : L),
            MonoidAlgebra.single (ofAdd (⟨planarCharEquiv (m.val - D.z i), hm_mem m⟩ :
              dualSemigroup Φ.lattice σ.val)) (c m) := by
          change _ = (∑ m : L, _) - _
          rw [← hsplit]; ring
        rw [hsub]
        exact y.asIdeal.sub_mem hfv_in_y hrest_in
      have hone_in : (1 : affineCoordinateRing Φ.lattice σ.val) ∈ y.asIdeal := by
        have hzero : (⟨planarCharEquiv (D.z i - D.z i), hm_mem ⟨D.z i, D.hz_mem i⟩⟩ :
            dualSemigroup Φ.lattice σ.val) = 0 := by
          apply Subtype.ext; simp [sub_self]
        rw [hzero, ofAdd_zero] at hconst_in
        have hsmul : (c ⟨D.z i, D.hz_mem i⟩)⁻¹ •
            MonoidAlgebra.single (1 : Multiplicative (dualSemigroup Φ.lattice σ.val))
              (c ⟨D.z i, D.hz_mem i⟩) = (1 : affineCoordinateRing Φ.lattice σ.val) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, inv_mul_cancel₀ (hc_vert i)]
          exact MonoidAlgebra.one_def.symm
        rw [← hsmul, Algebra.smul_def]
        exact y.asIdeal.mul_mem_left _ hconst_in
      exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone_in isUnit_one)
    -- If `sw ∉ y.asIdeal`, `y` lies in the face `D.rayCone i`; else in `D.rayCone prev`.
    have hface_lift (j : Fin D.r) (χf : dualSemigroup Φ.lattice σ.val)
        (hχ_not : MonoidAlgebra.single (ofAdd χf) (1 : ℂ) ∉ y.asIdeal)
        (hface_eq :
          σ.val ⊓ PointedCone.ofSubmodule (LinearMap.ker (Φ.lattice.realCharacter χf)) =
          D.rayCone j) :
        x ∈ Set.range (chartOpenImm Φ hne f ⟨D.rayCone j, hray_mem j⟩) := by
      have hface_ker :
          (σ.val ⊓ PointedCone.ofSubmodule (LinearMap.ker (Φ.lattice.realCharacter χf))).IsFaceOf
            σ.val :=
        PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice χf).1 χf.property)
      have hrange := range_faceAffineToricSchemeMap Φ.lattice (Φ.isToricCone σ.property).fg χf
      have hy_basic :
          y ∈ (PrimeSpectrum.basicOpen (MonoidAlgebra.single (ofAdd χf) (1 : ℂ)) :
            Set (PrimeSpectrum (affineCoordinateRing Φ.lattice σ.val))) :=
        hχ_not
      rw [← hrange] at hy_basic
      obtain ⟨y', hy'⟩ := hy_basic
      rw [range_chartOpenImm, Set.mem_preimage, ← hy, ← hy']
      let τker : Φ.cones :=
        ⟨σ.val ⊓ PointedCone.ofSubmodule (LinearMap.ker (Φ.lattice.realCharacter χf)),
          hface_eq.symm ▸ hray_mem j⟩
      have hτ_eq : τker = ⟨D.rayCone j, hray_mem j⟩ := Subtype.ext hface_eq
      rw [← hτ_eq]
      refine ⟨y', ?_⟩
      rw [← Scheme.Hom.comp_apply,
        Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Φ) (τ := τker) (σ := σ)
          hface_ker]
    rcases hnot_both with hsw | hswp
    · refine ⟨i, hray_mem i, hface_lift i χw hsw ?_⟩
      change σ.val ⊓ PointedCone.ofSubmodule
        (LinearMap.ker (Φ.lattice.realCharacter (planarCharEquiv (D.w i)))) = D.rayCone i
      rw [hvtx]
      exact D.vertexCone_inf_ker_w i
    · refine ⟨prev, hray_mem prev, hface_lift prev χwp hswp ?_⟩
      change σ.val ⊓ PointedCone.ofSubmodule
        (LinearMap.ker (Φ.lattice.realCharacter (planarCharEquiv (-D.w prev)))) = D.rayCone prev
      rw [hvtx]
      exact D.vertexCone_inf_ker_neg_prev_w i

end PaperLib.AlgebraicGeometry
