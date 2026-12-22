module

public import PaperLib.AlgebraicGeometry.RationalPoint.PseudoAlgebraicallyClosed
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic

import PaperLib.AlgebraicGeometry.Curves.KummerCurveLift
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.RingTheory.Etale.Field
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.RingTheory.TotallySplit
import TauCeti.RingTheory.WeilRestriction.Splitting

/-!
# The Fried–Jarden Curve Criterion for Pseudo-Algebraically Closed Fields

Over a field $K$ of characteristic zero, an algebraic extension $L / K$ is pseudo-algebraically
closed ($\mathrm{PAC}$) if and only if every geometrically integral regular proper curve over $K$
possesses an $L$-rational point (Fried and Jarden, *Field Arithmetic*, 3rd ed., Springer, 2008,
Theorem 11.2.3 and Proposition 11.1.1). When $K = L$, this specializes to the one-dimensional
characterization of $\mathrm{PAC}$ fields.

The algebraicity hypothesis `Algebra.IsAlgebraic K L` is essential: over $K = \mathbb{C}$ and the
purely transcendental extension $L = \mathbb{C}(t)$, every geometrically integral curve over
$\mathbb{C}$ already has a $\mathbb{C}$-point and hence a $\mathbb{C}(t)$-point, yet
$\mathbb{C}(t)$ is not $\mathrm{PAC}$ because the geometrically integral affine Fermat quartic
twist $X_0^4 + X_1^4 = t$ admits no $\mathbb{C}(t)$-rational point.

## Main definitions

- `AlgebraicGeometry.fermatQuarticTwist`: the affine Fermat-quartic twist polynomial
  $X_0^4 + X_1^4 - t$ over `RatFunc K`.

## Main results

- `AlgebraicGeometry.isPACField_of_isAlgebraic_of_forall_curve`: an algebraic extension $L / K$ in
  characteristic zero is $\mathrm{PAC}$ whenever every geometrically integral regular proper curve
  over $K$ admits an $L$-rational point.
- `AlgebraicGeometry.isPACField_iff_forall_curve_of_isAlgebraic`,
  `AlgebraicGeometry.isPACField_of_forall_curve_self`,
  `AlgebraicGeometry.isPACField_iff_forall_curve_self`: equivalences characterizing `IsPACField L`
  via curve points over $K$ (for algebraic $L / K$) and over $L$ itself.
- `AlgebraicGeometry.forall_curve_rationalPoint_and_isPACField_of_isAlgClosed`,
  `AlgebraicGeometry.forall_curve_rationalPoint_of_isAlgClosed_base`,
  `AlgebraicGeometry.fermatQuarticTwist_def`,
  `AlgebraicGeometry.isAbsolutelyIrreducible_fermatQuarticTwist`,
  `AlgebraicGeometry.not_isPACField_ratFunc`,
  `AlgebraicGeometry.not_isPACField_ratFunc_complex`,
  `AlgebraicGeometry.forall_curve_rationalPoint_and_not_isPACField_ratFunc_of_isAlgClosed`,
  `AlgebraicGeometry.forall_curve_rationalPoint_and_not_isPACField_ratFunc_complex`: base-case and
  hypothesis-sharpness theorems proved under standard Lean axioms.

## References

- [FJ08] M. D. Fried and M. Jarden, *Field Arithmetic*, 3rd ed., Ergebnisse der Mathematik und
  ihrer Grenzgebiete 3. Folge, Vol. 11, Springer, 2008.
* Sara Checcoli, Arno Fehm, *On Widmer's criteria for the Northcott property*, arXiv:2401.03730
  (2024) (source licensed under CC BY 4.0).

## Tags

pseudo-algebraically closed field, Fried-Jarden curve criterion, Weil restriction, Bertini theorem
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### 1. Birational hypersurface models over the ground field and Weil restriction descent -/

section BirationalGroundReduction
open scoped Matrix TensorProduct IntermediateField.algebraAdjoinAdjoin

private theorem isAbsolutelyIrreducible_of_quotient_injective_regular {K E : Type*} [Field K]
    [Field E] [Algebra K E] [Algebra.IsRegularExtension K E] {σ : Type*}
    {H : MvPolynomial σ K} (hH0 : H ≠ 0)
    (φ : MvPolynomial σ K ⧸ Ideal.span {H} →ₐ[K] E) (hφ : Function.Injective φ) :
    H.IsAbsolutelyIrreducible := by
  classical
  let Kbar := AlgebraicClosure K
  have : IsDomain (E ⊗[K] Kbar) := Algebra.IsRegularExtension.isDomain_tensorProduct Kbar
  have : IsDomain ((MvPolynomial σ K ⧸ Ideal.span {H}) ⊗[K] Kbar) :=
    Function.Injective.isDomain (Algebra.TensorProduct.map φ (AlgHom.id K Kbar)).toRingHom
      (Module.Flat.rTensor_preserves_injective_linearMap φ.toLinearMap hφ)
  let e1 :=
    Algebra.TensorProduct.quotientTensorEquiv (R := K) K Kbar (MvPolynomial σ K) (Ideal.span {H})
  let e2 : MvPolynomial σ K ⊗[K] Kbar ≃ₐ[K] MvPolynomial σ Kbar :=
    (Algebra.TensorProduct.comm K (MvPolynomial σ K) Kbar).trans
      ((MvPolynomial.algebraTensorAlgEquiv K Kbar).restrictScalars K)
  have hmap : Ideal.span {H.map (algebraMap K Kbar)} =
      ((Ideal.span {H}).map (algebraMap (MvPolynomial σ K) (MvPolynomial σ K ⊗[K] Kbar))).map
        (e2.toRingEquiv : MvPolynomial σ K ⊗[K] Kbar →+* MvPolynomial σ Kbar) := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
    congr 1
    ext d
    simp [e2, MvPolynomial.algebraTensorAlgEquiv_tmul]
  have hdomQ : IsDomain (MvPolynomial σ Kbar ⧸ Ideal.span {H.map (algebraMap K Kbar)}) :=
    (e1.toRingEquiv.trans (Ideal.quotientEquiv _ _ e2.toRingEquiv hmap)).symm.toMulEquiv.isDomain _
  have hHK : H.map (algebraMap K Kbar) ≠ 0 := fun h0 ↦
    hH0 (MvPolynomial.map_injective _ (algebraMap K Kbar).injective (by simpa using h0))
  rw [MvPolynomial.isAbsolutelyIrreducible_iff]
  exact ((Ideal.span_singleton_prime hHK).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hdomQ))
    |>.irreducible

private theorem exists_clear_poly_denom {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (f : Polynomial F) :
    ∃ (g : Polynomial R) (r0 : R), r0 ≠ 0 ∧
      Polynomial.C (algebraMap R F r0) * f = g.map (algebraMap R F) := by
  classical
  let m0 := IsLocalization.commonDenom (nonZeroDivisors R) f.support f.coeff
  let g : Polynomial R := ∑ j ∈ f.support.attach, Polynomial.monomial j.val
    (IsLocalization.integerMultiple (nonZeroDivisors R) f.support f.coeff j)
  refine ⟨g, m0.val, nonZeroDivisors.ne_zero m0.property, ?_⟩
  ext j
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  by_cases hj : j ∈ f.support
  · have hg_j : g.coeff j =
        IsLocalization.integerMultiple (nonZeroDivisors R) f.support f.coeff ⟨j, hj⟩ := by
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      rw [Finset.sum_eq_single ⟨j, hj⟩
        (fun k _ hne ↦ ite_eq_right fun h : j = k.val ↦ hne (Subtype.ext h.symm))
        (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)]
      simp
    rw [hg_j, IsLocalization.map_integerMultiple]
    exact (Algebra.smul_def m0.val (f.coeff j)).symm
  · have hg0 : g.coeff j = 0 := by
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h : j = k.val ↦ hj (h.symm ▸ k.property)
    rw [Polynomial.notMem_support_iff.mp hj, hg0, mul_zero, map_zero]

private def pacShearMatrix {K : Type*} [CommRing K] {m : ℕ} (c : Fin m → K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  fun i j ↦ Fin.cases (if j = 0 then 1 else 0)
    (fun i' ↦ Fin.cases (c i') (fun j' ↦ if i' = j' then 1 else 0) j) i

private theorem pacShearMatrix_mul_neg {K : Type*} [CommRing K] {m : ℕ} (c : Fin m → K) :
    pacShearMatrix c * pacShearMatrix (-c) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [pacShearMatrix]
    | succ j' => simp [pacShearMatrix, (Fin.succ_ne_zero j').symm]
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      simp only [pacShearMatrix, Fin.cases_succ, Fin.cases_zero, ↓reduceIte, mul_one,
        Fin.succ_ne_zero]
      rw [Finset.sum_eq_single i' (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp
    | succ j' =>
      simp only [pacShearMatrix, Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero, ↓reduceIte,
        mul_zero, zero_add, Fin.succ_inj]
      rw [Finset.sum_eq_single i' (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp

private theorem exists_mv_eval_of_forall_curve
    {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]
    (hcurves : ∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L))
    {h₀ : Polynomial K} (hh₀_monic : h₀.Monic) (hh₀_irr : Irreducible h₀)
    (hh₀_no : ∀ a : L, Polynomial.aeval a h₀ ≠ 0)
    {m : ℕ} {f f_b : MvPolynomial (Fin (m + 1)) K} (hf : f.IsAbsolutelyIrreducible)
    (hndvd : ¬ (f ∣ f_b)) :
    ∃ v : Fin (m + 1) → L, MvPolynomial.aeval v f = 0 ∧ MvPolynomial.aeval v f_b ≠ 0 := by
  classical
  set d := f.totalDegree
  have hd_pos : 1 ≤ d := hf.totalDegree_pos
  have htop_ne : TauCeti.dehomogenize 0 (MvPolynomial.homogeneousComponent d f) ≠ 0 :=
    TauCeti.dehomogenize_ne_zero_of_isHomogeneous 0
      (MvPolynomial.homogeneousComponent_isHomogeneous d f)
      (MvPolynomial.homogeneousComponent_totalDegree_ne_zero f hf.ne_zero)
  obtain ⟨c, hc⟩ := MvPolynomial.exists_eval_ne_zero htop_ne
  rw [TauCeti.eval_dehomogenize] at hc
  set a : K := MvPolynomial.eval ((0 : Fin (m + 1)).insertNth 1 c)
    (MvPolynomial.homogeneousComponent d f)
  have ha_ne : a ≠ 0 := hc
  set M := pacShearMatrix c
  have hM_inv1 : M * pacShearMatrix (-c) = 1 := pacShearMatrix_mul_neg c
  have hM_det : IsUnit M.det := IsUnit.of_mul_eq_one (pacShearMatrix (-c)).det
    (by rw [← Matrix.det_mul, hM_inv1, Matrix.det_one])
  set g : MvPolynomial (Fin (m + 1)) K := MvPolynomial.C a⁻¹ * MvPolynomial.linearSubst M f
  set g_b : MvPolynomial (Fin (m + 1)) K := MvPolynomial.linearSubst M f_b
  have hg_irr : g.IsAbsolutelyIrreducible :=
    (MvPolynomial.isAbsolutelyIrreducible_C_mul_iff (inv_ne_zero ha_ne)).mpr
      ((MvPolynomial.isAbsolutelyIrreducible_linearSubst_iff hM_det).mpr hf)
  have hlead_M : (MvPolynomial.linearSubst M f).coeff (Finsupp.single 0 d) = a := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single d]
    · have hhom :
          (MvPolynomial.linearSubst M (MvPolynomial.homogeneousComponent d f)).IsHomogeneous d :=
        (MvPolynomial.homogeneousComponent_isHomogeneous d f).linearSubst M
      rw [hhom.coeff_single_eq_eval 0, MvPolynomial.eval_linearSubst]
      have hvec : M *ᵥ Pi.single 0 1 = (0 : Fin (m + 1)).insertNth 1 c := by
        ext i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        cases i using Fin.cases with
        | zero => simp [M, pacShearMatrix]
        | succ j => simp [M, pacShearMatrix]
      rw [hvec]
    · intro k _ hne
      have hhom :
          (MvPolynomial.linearSubst M (MvPolynomial.homogeneousComponent k f)).IsHomogeneous k :=
        (MvPolynomial.homogeneousComponent_isHomogeneous k f).linearSubst M
      exact hhom.coeff_eq_zero (by simp [hne.symm])
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  have hg_lead_d : g.coeff (Finsupp.single 0 d) = 1 := by
    rw [show g = MvPolynomial.C a⁻¹ * MvPolynomial.linearSubst M f from rfl,
      MvPolynomial.coeff_C_mul, hlead_M, inv_mul_cancel₀ ha_ne]
  have hg_deg : g.totalDegree = d := by
    apply le_antisymm
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
      exact MvPolynomial.totalDegree_finsetSum_le fun k hk ↦
        ((MvPolynomial.homogeneousComponent_isHomogeneous k f).linearSubst M).totalDegree_le.trans
          (Finset.mem_range_succ_iff.mp hk)
    · have hmem : Finsupp.single (0 : Fin (m + 1)) d ∈ g.support :=
        MvPolynomial.mem_support_iff.mpr (hg_lead_d.symm ▸ one_ne_zero)
      simpa using MvPolynomial.le_totalDegree hmem
  have hg_lead : g.coeff (Finsupp.single 0 g.totalDegree) = 1 := hg_deg ▸ hg_lead_d
  have hg_p0 : MvPolynomial.pderiv 0 g ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun p ↦ p.coeff (Finsupp.single 0 (d - 1))) h0
    rw [MvPolynomial.coeff_pderiv, ← Finsupp.single_add, Nat.sub_add_cancel hd_pos,
      Finsupp.single_eq_same, hg_lead_d, one_mul] at hc0
    have hc0' : ((d - 1 : ℕ) + 1 : K) = 0 := by simpa using hc0
    norm_cast at hc0'
  have hg_ndvd : ¬ (g ∣ g_b) := by
    rintro ⟨q, hq⟩
    apply hndvd
    refine ⟨MvPolynomial.C a⁻¹ * MvPolynomial.linearSubst (pacShearMatrix (-c)) q, ?_⟩
    have h1 := congrArg (MvPolynomial.linearSubst (pacShearMatrix (-c))) hq
    rw [← mul_assoc, mul_comm f (MvPolynomial.C a⁻¹), mul_assoc]
    simpa only [g, g_b, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      ← MvPolynomial.linearSubst_mul_apply, hM_inv1, MvPolynomial.linearSubst_one,
      AlgHom.id_apply, mul_assoc] using h1
  obtain ⟨v, hv_g, hv_b⟩ := PaperLib.AlgebraicGeometry.exists_eval_of_monic_pderiv_ne_zero
    hcurves hh₀_monic hh₀_irr hh₀_no hg_irr hg_lead hg_p0 hg_ndvd
  refine ⟨M.map (algebraMap K L) *ᵥ v, ?_, ?_⟩
  · rw [← MvPolynomial.aeval_linearSubst]
    have hmul : algebraMap K L a⁻¹ * MvPolynomial.aeval v (MvPolynomial.linearSubst M f) = 0 := by
      simpa [g, map_mul] using hv_g
    exact (mul_eq_zero.mp hmul).resolve_left
      ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (inv_ne_zero ha_ne))
  · rw [← MvPolynomial.aeval_linearSubst]
    exact hv_b

private theorem exists_algHom_of_finiteType_regular_ground
    {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]
    (hcurves : ∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L))
    {h₀ : Polynomial K} (hh₀_monic : h₀.Monic) (hh₀_irr : Irreducible h₀)
    (hh₀_no : ∀ a : L, Polynomial.aeval a h₀ ≠ 0)
    (W : Type u) [CommRing W] [IsDomain W] [Algebra K W] [Algebra.FiniteType K W]
    [Algebra.IsRegularExtension K (FractionRing W)] :
    Nonempty (W →ₐ[K] L) := by
  classical
  let E := FractionRing W
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Algebra.EssFiniteType K W := inferInstance
  have : Algebra.EssFiniteType W E :=
    Algebra.EssFiniteType.of_isLocalization (S := E) (nonZeroDivisors W)
  have : Algebra.EssFiniteType K E := Algebra.EssFiniteType.comp K W E
  obtain ⟨t, ht_tb, ht_sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K E
  cases hs : t.card with
  | zero =>
    have htr0 : Algebra.trdeg K E = 0 := by
      rw [← ht_tb.cardinalMk_eq_trdeg, Cardinal.mk_coe_finset, hs, Nat.cast_zero]
    have : Algebra.IsAlgebraic K E := trdeg_eq_zero_iff.mp htr0
    have hbij : Function.Bijective (Algebra.ofId K E) :=
      ⟨(algebraMap K E).injective, fun z ↦
        Algebra.IsRegularExtension.mem_range_algebraMap_of_isAlgebraic
          (Algebra.IsAlgebraic.isAlgebraic z)⟩
    let e_KE := AlgEquiv.ofBijective (Algebra.ofId K E) hbij
    exact ⟨(Algebra.ofId K L).comp (e_KE.symm.toAlgHom.comp (IsScalarTower.toAlgHom K W E))⟩
  | succ m =>
    let s := m + 1
    let e_t : t ≃ Fin s := t.equivFinOfCardEq hs
    let tf : Fin s → E := fun l ↦ (e_t.symm l : E)
    have hrange_tf : Set.range tf = (t : Set E) := by
      ext x
      simp only [Set.mem_range, tf, Finset.mem_coe]
      exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (e_t.symm l).property, fun hx ↦ ⟨e_t ⟨x, hx⟩, by simp⟩⟩
    have htf_indep : AlgebraicIndependent K tf := ht_tb.1.comp e_t.symm e_t.symm.injective
    let Rring := Algebra.adjoin K (Set.range tf)
    let Efield := IntermediateField.adjoin K (Set.range tf)
    have : Algebra.IsAlgebraic Efield E := by
      have h1 := ht_tb.isAlgebraic_field
      rwa [show Set.range ((↑) : t → E) = Set.range tf by
        rw [hrange_tf]
        exact Subtype.range_coe_subtype] at h1
    have : Algebra.EssFiniteType Efield E := Algebra.EssFiniteType.of_comp K Efield E
    have : Module.Finite Efield E := Algebra.finite_of_essFiniteType_of_isAlgebraic
    have : Algebra.IsSeparable Efield E := by
      rwa [show Efield = IntermediateField.adjoin K (t : Set E) by simp only [Efield, hrange_tf]]
    obtain ⟨α, hα_top⟩ := Field.exists_primitive_element Efield E
    have : IsIntegrallyClosed Rring := IsIntegrallyClosed.of_equiv htf_indep.aevalEquiv.toRingEquiv
    have : IsFractionRing Rring Efield := inferInstance
    obtain ⟨⟨m₀, hm₀⟩, hy_int⟩ :=
      (Algebra.IsIntegral.isIntegral (R := Efield) α).exists_multiple_integral_of_isLocalization
        (nonZeroDivisors Rring) α
    set y : E := (⟨m₀, hm₀⟩ : nonZeroDivisors Rring) • α
    have hy_top : IntermediateField.adjoin Efield {y} = ⊤ := by
      have hm₀_ne : (m₀ : E) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hm₀ (Subtype.ext h0)
      rw [eq_top_iff, ← hα_top, IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      have hm₀_E : (m₀ : E) ∈ Efield := IntermediateField.algebra_adjoin_le_adjoin K _ m₀.property
      rw [show z = (algebraMap Efield E ⟨m₀.val, hm₀_E⟩)⁻¹ * y by
        rw [hz]
        change α = (m₀.val)⁻¹ * (m₀.val * α)
        rw [inv_mul_cancel_left₀ hm₀_ne]]
      exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton y))
    let eqR : MvPolynomial (Fin s) K ≃ₐ[K] Rring := htf_indep.aevalEquiv
    let pR : Polynomial Rring := minpoly Rring y
    let H : MvPolynomial (Fin (s + 1)) K :=
      (MvPolynomial.finSuccEquiv K s).symm (pR.map eqR.symm.toRingHom)
    have hH_fin : MvPolynomial.finSuccEquiv K s H = pR.map eqR.symm.toRingHom :=
      (MvPolynomial.finSuccEquiv K s).apply_symm_apply _
    let vE : Fin (s + 1) → E := Fin.cases y tf
    have haeval_eq : ∀ f : MvPolynomial (Fin (s + 1)) K,
        MvPolynomial.aeval vE f =
          Polynomial.aeval y ((MvPolynomial.finSuccEquiv K s f).map eqR.toRingHom) := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq,
          (MvPolynomial.finSuccEquiv K s).commutes]
        change algebraMap K E c =
          Polynomial.aeval y ((Polynomial.C (MvPolynomial.C c)).map eqR.toRingHom)
        rw [Polynomial.map_C, Polynomial.aeval_C]
        change algebraMap K E c = algebraMap Rring E (eqR (algebraMap K _ c))
        rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply K Rring E]
      | add _ _ hp hq => simp [map_add, hp, hq]
      | mul_X _ i hp =>
        rw [map_mul, map_mul, Polynomial.map_mul, map_mul, hp]
        cases i using Fin.cases with
        | zero => simp [MvPolynomial.finSuccEquiv_X_zero, vE]
        | succ l =>
          simp only [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.aeval_C,
            MvPolynomial.aeval_X, vE, Fin.cases_succ]
          congr 1
          have h := htf_indep.algebraMap_aevalEquiv (MvPolynomial.X l)
          rw [MvPolynomial.aeval_X] at h
          exact h.symm
    have hcomp_LR : eqR.symm.toRingHom.comp eqR.toRingHom = RingHom.id _ :=
      RingHom.ext fun z ↦ eqR.symm_apply_apply z
    have hcomp_RL : eqR.toRingHom.comp eqR.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun z ↦ eqR.apply_symm_apply z
    have hdvd : ∀ f : MvPolynomial (Fin (s + 1)) K, MvPolynomial.aeval vE f = 0 ↔ H ∣ f :=
      fun f ↦ by
        rw [haeval_eq f, minpoly.isIntegrallyClosed_dvd_iff hy_int]
        constructor
        · rintro ⟨q, hq⟩
          refine ⟨(MvPolynomial.finSuccEquiv K s).symm (q.map eqR.symm.toRingHom),
            (MvPolynomial.finSuccEquiv K s).injective ?_⟩
          rw [map_mul, hH_fin, (MvPolynomial.finSuccEquiv K s).apply_symm_apply,
            ← Polynomial.map_mul, ← hq, Polynomial.map_map, hcomp_LR, Polynomial.map_id]
        · rintro ⟨q, rfl⟩
          refine ⟨(MvPolynomial.finSuccEquiv K s q).map eqR.toRingHom, ?_⟩
          rw [map_mul, hH_fin, Polynomial.map_mul, Polynomial.map_map, hcomp_RL, Polynomial.map_id]
    let A_H := MvPolynomial (Fin (s + 1)) K ⧸ Ideal.span {H}
    let φ_E : A_H →ₐ[K] E :=
      Ideal.Quotient.liftₐ (Ideal.span {H}) (MvPolynomial.aeval vE) fun f hf ↦ by
        have hker : Ideal.span {H} ≤ RingHom.ker (MvPolynomial.aeval vE).toRingHom :=
          (Ideal.span_singleton_le_iff_mem _).mpr ((hdvd H).mpr dvd_rfl)
        exact hker hf
    have hφ_inj : Function.Injective φ_E := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ((hdvd f).mp hz))
    have hH_ne0 : H ≠ 0 := fun h0 ↦ ((minpoly.monic hy_int).map eqR.symm.toRingHom).ne_zero <| by
      rw [← hH_fin, h0, map_zero]
    have hH_irr : H.IsAbsolutelyIrreducible :=
      isAbsolutelyIrreducible_of_quotient_injective_regular hH_ne0 φ_E hφ_inj
    obtain ⟨S_W, hS_W⟩ := Algebra.FiniteType.out (R := K) (A := W)
    choose a_w b_w hb_w ha_w using show ∀ w : S_W,
        ∃ (aw : MvPolynomial (Fin (s + 1)) K) (bw : MvPolynomial (Fin s) K),
          bw ≠ 0 ∧ MvPolynomial.aeval vE aw = MvPolynomial.aeval tf bw * algebraMap W E w.val from
      fun w ↦ by
        have hmem : algebraMap W E w.val ∈ Algebra.adjoin Efield ({y} : Set E) := by
          rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
            (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z), hy_top]
          trivial
        obtain ⟨gE, hgE⟩ := (Algebra.adjoin_singleton_eq_range_aeval Efield y).symm ▸ hmem
        obtain ⟨gR, bR, hbR_ne, hgR⟩ := exists_clear_poly_denom (R := Rring) (F := Efield) gE
        refine ⟨(MvPolynomial.finSuccEquiv K s).symm (gR.map eqR.symm.toRingHom), eqR.symm bR,
          fun h0 ↦ hbR_ne (eqR.symm.injective (by simpa using h0)), ?_⟩
        rw [haeval_eq, (MvPolynomial.finSuccEquiv K s).apply_symm_apply, Polynomial.map_map,
          hcomp_RL, Polynomial.map_id, ← Polynomial.aeval_map_algebraMap Efield y gR, ← hgR,
          map_mul, Polynomial.aeval_C, show Polynomial.aeval y gE = algebraMap W E w.val from hgE,
          ← IsScalarTower.algebraMap_apply Rring Efield E]
        congr 1
        simpa [eqR] using htf_indep.algebraMap_aevalEquiv (eqR.symm bR)
    let b_base : MvPolynomial (Fin s) K := ∏ w : S_W, b_w w
    let H_b : MvPolynomial (Fin (s + 1)) K := MvPolynomial.rename Fin.succ b_base
    have haev_ren : ∀ p : MvPolynomial (Fin s) K,
        MvPolynomial.aeval vE (MvPolynomial.rename Fin.succ p) = MvPolynomial.aeval tf p := by
      intro p
      rw [MvPolynomial.aeval_rename]
      congr 1
    have hb_vE_ne : MvPolynomial.aeval vE H_b ≠ 0 := by
      rw [haev_ren]
      exact fun h0 ↦ (Finset.prod_ne_zero_iff.mpr fun w _ ↦ hb_w w)
        ((algebraicIndependent_iff_injective_aeval.mp htf_indep) (h0.trans (map_zero _).symm))
    have hndvd_Hb : ¬ (H ∣ H_b) := fun hd ↦ hb_vE_ne ((hdvd H_b).mpr hd)
    obtain ⟨v_L, hvL_H, hvL_Hb⟩ := exists_mv_eval_of_forall_curve
      hcurves hh₀_monic hh₀_irr hh₀_no hH_irr hndvd_Hb
    let mk_b : A_H := Ideal.Quotient.mk (Ideal.span {H}) H_b
    let Loc := Localization.Away mk_b
    have hunit_E : IsUnit (φ_E mk_b) := isUnit_iff_ne_zero.mpr hb_vE_ne
    let ψ_E : Loc →ₐ[K] E := IsLocalization.Away.liftAlgHom (S := Loc) (f := φ_E) mk_b hunit_E
    have hψ_inj : Function.Injective ψ_E := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨⟨x, y_pow⟩, hmk_eq⟩ := IsLocalization.mk'_surjective (Submonoid.powers mk_b) z
      dsimp only at hmk_eq
      subst hmk_eq
      have hspec := congrArg ψ_E (IsLocalization.mk'_spec' Loc x y_pow)
      rw [map_mul, hz, mul_zero] at hspec
      change 0 = IsLocalization.Away.lift mk_b hunit_E (algebraMap A_H Loc x) at hspec
      rw [IsLocalization.Away.lift_eq] at hspec
      rw [hφ_inj (hspec.symm.trans (map_zero _).symm), IsLocalization.mk'_zero]
    have hW_mem : ∀ w : W, algebraMap W E w ∈ ψ_E.range := by
      have htop_mem : (⊤ : Subalgebra K W) ≤ ψ_E.range.comap (IsScalarTower.toAlgHom K W E) := by
        rw [← hS_W, Algebra.adjoin_le_iff]
        intro w hw
        let w' : S_W := ⟨w, hw⟩
        let num_w : MvPolynomial (Fin (s + 1)) K :=
          a_w w' * MvPolynomial.rename Fin.succ (∏ u ∈ Finset.univ.erase w', b_w u)
        let b1 : Submonoid.powers mk_b := ⟨mk_b, ⟨1, pow_one mk_b⟩⟩
        let q_w : A_H := Ideal.Quotient.mk (Ideal.span {H}) num_w
        refine ⟨IsLocalization.mk' Loc q_w b1, ?_⟩
        have hspec := congrArg ψ_E (IsLocalization.mk'_spec' Loc q_w b1)
        rw [map_mul] at hspec
        have hb1_eq : ψ_E (algebraMap A_H Loc b1.val) = φ_E mk_b :=
          IsLocalization.Away.lift_eq mk_b hunit_E mk_b
        have hqw_eq : ψ_E (algebraMap A_H Loc q_w) = φ_E q_w :=
          IsLocalization.Away.lift_eq mk_b hunit_E q_w
        rw [hb1_eq, hqw_eq] at hspec
        apply mul_left_cancel₀ hb_vE_ne
        change φ_E mk_b * ψ_E (IsLocalization.mk' Loc q_w b1) =
          φ_E mk_b * algebraMap W E w'.val
        rw [hspec]
        change MvPolynomial.aeval vE num_w = MvPolynomial.aeval vE H_b * algebraMap W E w'.val
        rw [map_mul, haev_ren, haev_ren, ha_w w']
        have hsplit : b_base = b_w w' * ∏ u ∈ Finset.univ.erase w', b_w u :=
          (Finset.mul_prod_erase _ _ (Finset.mem_univ w')).symm
        rw [hsplit, map_mul]
        ring
      exact fun w ↦ htop_mem Algebra.mem_top
    let φ_L : A_H →ₐ[K] L :=
      Ideal.Quotient.liftₐ (Ideal.span {H}) (MvPolynomial.aeval v_L) fun f hf ↦ by
        have hker : Ideal.span {H} ≤ RingHom.ker (MvPolynomial.aeval v_L).toRingHom :=
          (Ideal.span_singleton_le_iff_mem _).mpr hvL_H
        exact hker hf
    have hunit_L : IsUnit (φ_L mk_b) := isUnit_iff_ne_zero.mpr hvL_Hb
    let ψ_L : Loc →ₐ[K] L := IsLocalization.Away.liftAlgHom (S := Loc) (f := φ_L) mk_b hunit_L
    let e_range : Loc ≃ₐ[K] ψ_E.range := AlgEquiv.ofInjective ψ_E hψ_inj
    exact ⟨ψ_L.comp (e_range.symm.toAlgHom.comp
      ((IsScalarTower.toAlgHom K W E).codRestrict ψ_E.range hW_mem))⟩

end BirationalGroundReduction

section WeilRestrictionDescent
open scoped TensorProduct

private noncomputable def prodQuotientIdeal {Ω : Type u} [CommRing Ω] {n : ℕ} (ι : Type u)
    (J : ι → Ideal (MvPolynomial (Fin n) Ω)) : Ideal (MvPolynomial (ι × Fin n) Ω) :=
  Ideal.span (⋃ i : ι, MvPolynomial.rename (Prod.mk i) '' (J i : Set (MvPolynomial (Fin n) Ω)))

private theorem isDomain_quotient_prodQuotientIdeal {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {n : ℕ} {ι : Type u} [Finite ι] (J : ι → Ideal (MvPolynomial (Fin n) Ω))
    (hdom : ∀ i : ι, IsDomain (MvPolynomial (Fin n) Ω ⧸ J i)) :
    IsDomain (MvPolynomial (ι × Fin n) Ω ⧸ prodQuotientIdeal ι J) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Fintype.induction_empty_option
    (P := fun (α : Type u) _ ↦ ∀ J : α → Ideal (MvPolynomial (Fin n) Ω),
      (∀ i : α, IsDomain (MvPolynomial (Fin n) Ω ⧸ J i)) →
      IsDomain (MvPolynomial (α × Fin n) Ω ⧸ prodQuotientIdeal α J))
    (fun α β _ e ih J hJ ↦ ?_)
    (fun J _ ↦ ?_)
    (fun α _ ih J hJ ↦ ?_)
    ι J hdom
  · have hα := ih (J ∘ e) (fun i ↦ hJ (e i))
    let eqv := MvPolynomial.renameEquiv Ω (e.prodCongr (Equiv.refl (Fin n)))
    have hmap : prodQuotientIdeal β J =
        Ideal.map eqv.toRingEquiv (prodQuotientIdeal α (J ∘ e)) := by
      simp only [prodQuotientIdeal, Ideal.map_span]
      congr 1
      ext p
      simp only [Set.mem_iUnion, Set.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨b, q, hq, rfl⟩
        refine ⟨_, ⟨e.symm b, q, by simpa using hq, rfl⟩, ?_⟩
        change MvPolynomial.rename (e.prodCongr (Equiv.refl (Fin n)))
          (MvPolynomial.rename (Prod.mk (e.symm b)) q) = _
        rw [MvPolynomial.rename_rename]
        congr 1
        ext k
        simp
      · rintro ⟨_, ⟨a, q, hq, rfl⟩, rfl⟩
        refine ⟨e a, q, hq, ?_⟩
        change _ = MvPolynomial.rename (e.prodCongr (Equiv.refl (Fin n)))
          (MvPolynomial.rename (Prod.mk a) q)
        rw [MvPolynomial.rename_rename]
        rfl
    exact (Ideal.quotientEquiv (prodQuotientIdeal α (J ∘ e)) (prodQuotientIdeal β J)
      eqv.toRingEquiv hmap).symm.toMulEquiv.isDomain _
  · have hbot : prodQuotientIdeal PEmpty.{u + 1} J = ⊥ := by
      simp [prodQuotientIdeal]
    rw [hbot]
    exact (RingEquiv.quotientBot (MvPolynomial (PEmpty.{u + 1} × Fin n) Ω)).toMulEquiv.isDomain _
  · have : IsDomain (MvPolynomial (Fin n) Ω ⧸ J none) := hJ none
    have : IsDomain (MvPolynomial (α × Fin n) Ω ⧸ prodQuotientIdeal α (J ∘ some)) :=
      ih (J ∘ some) (fun a ↦ hJ (some a))
    let Q0 := MvPolynomial (Fin n) Ω ⧸ J none
    let Q1 := MvPolynomial (α × Fin n) Ω ⧸ prodQuotientIdeal α (J ∘ some)
    let Qopt := MvPolynomial (Option α × Fin n) Ω ⧸ prodQuotientIdeal (Option α) J
    let v_to : Option α × Fin n → Q0 ⊗[Ω] Q1 := fun ⟨oi, j⟩ ↦
      match oi with
      | none => Ideal.Quotient.mk (J none) (MvPolynomial.X j) ⊗ₜ[Ω] 1
      | some a =>
        1 ⊗ₜ[Ω] Ideal.Quotient.mk (prodQuotientIdeal α (J ∘ some)) (MvPolynomial.X (a, j))
    have hker_to :
        prodQuotientIdeal (Option α) J ≤ RingHom.ker (MvPolynomial.aeval v_to).toRingHom := by
      rw [prodQuotientIdeal, Ideal.span_le]
      intro r hr
      rw [Set.mem_iUnion] at hr
      obtain ⟨oi, q, hq, rfl⟩ := hr
      change MvPolynomial.aeval v_to (MvPolynomial.rename (Prod.mk oi) q) = 0
      rw [MvPolynomial.aeval_rename]
      cases oi with
      | none =>
        have hcomp : MvPolynomial.aeval (v_to ∘ Prod.mk none) =
            Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ Ω (J none)) :=
          MvPolynomial.algHom_ext fun j ↦ by simp [v_to]
        rw [hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
      | some a =>
        have hcomp : MvPolynomial.aeval (v_to ∘ Prod.mk (some a)) =
            Algebra.TensorProduct.includeRight.comp
              ((Ideal.Quotient.mkₐ Ω (prodQuotientIdeal α (J ∘ some))).comp
                (MvPolynomial.rename (Prod.mk a))) :=
          MvPolynomial.algHom_ext fun j ↦ by simp [v_to]
        have hmem_some : MvPolynomial.rename (Prod.mk a) q ∈ prodQuotientIdeal α (J ∘ some) :=
          Ideal.subset_span (Set.mem_iUnion.mpr ⟨a, ⟨q, hq, rfl⟩⟩)
        rw [hcomp, AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem_some, map_zero]
    let toTP : Qopt →ₐ[Ω] Q0 ⊗[Ω] Q1 :=
      Ideal.Quotient.liftₐ (prodQuotientIdeal (Option α) J) (MvPolynomial.aeval v_to)
        fun _ hf ↦ hker_to hf
    let f0 : Q0 →ₐ[Ω] Qopt :=
      Ideal.Quotient.liftₐ (J none)
        ((Ideal.Quotient.mkₐ Ω (prodQuotientIdeal (Option α) J)).comp
          (MvPolynomial.rename (Prod.mk none)))
        fun q hq ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
          (show MvPolynomial.rename (Prod.mk none) q ∈ prodQuotientIdeal (Option α) J from
            Ideal.subset_span (Set.mem_iUnion.mpr ⟨none, ⟨q, hq, rfl⟩⟩))
    let f1 : Q1 →ₐ[Ω] Qopt :=
      Ideal.Quotient.liftₐ (prodQuotientIdeal α (J ∘ some))
        ((Ideal.Quotient.mkₐ Ω (prodQuotientIdeal (Option α) J)).comp
          (MvPolynomial.rename (Prod.map some id)))
        fun p hp ↦ by
          have hle : prodQuotientIdeal α (J ∘ some) ≤
              RingHom.ker (((Ideal.Quotient.mkₐ Ω (prodQuotientIdeal (Option α) J)).comp
                (MvPolynomial.rename (Prod.map some id))).toRingHom) := by
            rw [prodQuotientIdeal, Ideal.span_le]
            intro r hr
            rw [Set.mem_iUnion] at hr
            obtain ⟨a, q, hq, rfl⟩ := hr
            change Ideal.Quotient.mk (prodQuotientIdeal (Option α) J)
              (MvPolynomial.rename (Prod.map some id) (MvPolynomial.rename (Prod.mk a) q)) = 0
            rw [MvPolynomial.rename_rename]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr
              (show MvPolynomial.rename (Prod.map some id ∘ Prod.mk a) q ∈
                prodQuotientIdeal (Option α) J from
                  Ideal.subset_span (Set.mem_iUnion.mpr ⟨some a, ⟨q, hq, rfl⟩⟩))
          exact hle hp
    let fromTP : Q0 ⊗[Ω] Q1 →ₐ[Ω] Qopt :=
      Algebra.TensorProduct.lift f0 f1 (fun _ _ ↦ Commute.all _ _)
    have hleft : Function.LeftInverse fromTP toTP := by
      have hid : fromTP.comp toTP = AlgHom.id Ω Qopt :=
        Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun ⟨oi, j⟩ ↦ by
          rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_comp]
          cases oi with
          | none =>
            have h1 : toTP (Ideal.Quotient.mkₐ Ω (prodQuotientIdeal (Option α) J)
                (MvPolynomial.X (none, j))) =
                Ideal.Quotient.mkₐ Ω (J none) (MvPolynomial.X j) ⊗ₜ[Ω] 1 := by
              change MvPolynomial.aeval v_to (MvPolynomial.X (none, j)) = _
              simp [v_to]
            rw [h1, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
            change Ideal.Quotient.mk (prodQuotientIdeal (Option α) J)
              (MvPolynomial.rename (Prod.mk none) (MvPolynomial.X j)) =
              Ideal.Quotient.mk (prodQuotientIdeal (Option α) J) (MvPolynomial.X (none, j))
            simp
          | some a =>
            have h1 : toTP (Ideal.Quotient.mkₐ Ω (prodQuotientIdeal (Option α) J)
                (MvPolynomial.X (some a, j))) =
                1 ⊗ₜ[Ω] Ideal.Quotient.mkₐ Ω (prodQuotientIdeal α (J ∘ some))
                  (MvPolynomial.X (a, j)) := by
              change MvPolynomial.aeval v_to (MvPolynomial.X (some a, j)) = _
              simp [v_to]
            rw [h1, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
            change Ideal.Quotient.mk (prodQuotientIdeal (Option α) J)
              (MvPolynomial.rename (Prod.map some id) (MvPolynomial.X (a, j))) =
              Ideal.Quotient.mk (prodQuotientIdeal (Option α) J) (MvPolynomial.X (some a, j))
            simp
      exact fun z ↦ AlgHom.congr_fun hid z
    exact Function.Injective.isDomain toTP.toRingHom hleft.injective

private theorem isDomain_tensorProduct_weilRestriction_quotient
    {K K₀ Ω : Type u} [Field K] [Field K₀] [Algebra K K₀] [Module.Finite K K₀]
    [Algebra.Etale K K₀] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {n : ℕ}
    (G₀ : Finset (MvPolynomial (Fin n) K₀))
    (hdom : ∀ τ : K₀ →ₐ[K] Ω,
      IsDomain (MvPolynomial (Fin n) Ω ⧸
        Ideal.span (MvPolynomial.map τ.toRingHom '' (G₀ : Set (MvPolynomial (Fin n) K₀))))) :
    IsDomain (Ω ⊗[K]
      TauCeti.Algebra.WeilRestriction K K₀
        (MvPolynomial (Fin n) K₀ ⧸ Ideal.span (G₀ : Set (MvPolynomial (Fin n) K₀)))) := by
  classical
  let ι := K₀ →ₐ[K] Ω
  let C₀ := MvPolynomial (Fin n) K₀ ⧸ Ideal.span (G₀ : Set (MvPolynomial (Fin n) K₀))
  let W := TauCeti.Algebra.WeilRestriction K K₀ C₀
  let J : ι → Ideal (MvPolynomial (Fin n) Ω) :=
    fun τ ↦ Ideal.span (MvPolynomial.map τ.toRingHom '' (G₀ : Set (MvPolynomial (Fin n) K₀)))
  let P := MvPolynomial (ι × Fin n) Ω ⧸ prodQuotientIdeal ι J
  have : IsDomain P := isDomain_quotient_prodQuotientIdeal J hdom
  let e_KT : ∀ (T : Type u) [CommRing T] [Algebra Ω T] [Algebra K T] [IsScalarTower K Ω T],
      K₀ ⊗[K] T ≃ₐ[K] (ι → T) := fun T _ _ _ _ ↦
    (Algebra.TensorProduct.comm K K₀ T).trans <|
      ((Algebra.TensorProduct.cancelBaseChange K Ω Ω T K₀).symm.restrictScalars K).trans <|
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[Ω] T)
          (TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi K Ω K₀)).restrictScalars K).trans <|
          (Algebra.TensorProduct.piScalarRight Ω Ω T ι).restrictScalars K
  have he_tmul : ∀ (T : Type u) [CommRing T] [Algebra Ω T] [Algebra K T] [IsScalarTower K Ω T]
      (b : K₀) (t : T) (τ : ι),
      e_KT T (b ⊗ₜ[K] t) τ = algebraMap Ω T (τ b) * t := by
    intro T _ _ _ _ b t τ
    have hcan : (Algebra.TensorProduct.cancelBaseChange K Ω Ω T K₀).symm (t ⊗ₜ[K] b) =
        t ⊗ₜ[Ω] (1 ⊗ₜ[K] b) :=
      (Algebra.TensorProduct.cancelBaseChange K Ω Ω T K₀).symm_apply_eq.mpr
        (by simp [Algebra.TensorProduct.cancelBaseChange_tmul])
    simp [e_KT, hcan, Algebra.smul_def]
  have he_nat : ∀ {T T' : Type u} [CommRing T] [Algebra Ω T] [Algebra K T] [IsScalarTower K Ω T]
      [CommRing T'] [Algebra Ω T'] [Algebra K T'] [IsScalarTower K Ω T']
      (f : T →ₐ[Ω] T') (z : K₀ ⊗[K] T) (τ : ι),
      e_KT T' (Algebra.TensorProduct.lTensor (R := K) (S := K₀) K₀ (f.restrictScalars K) z) τ =
        f (e_KT T z τ) := by
    intro T T' _ _ _ _ _ _ _ _ f z τ
    induction z using TensorProduct.inductionOn with
    | tmul b t => simp [he_tmul, map_mul, AlgHom.commutes]
    | add x y hx hy => simp [map_add, hx, hy]
  let bar_ψ : ∀ τ : ι, C₀ →+* P := fun τ ↦
    Ideal.Quotient.lift (Ideal.span (G₀ : Set (MvPolynomial (Fin n) K₀)))
      ((Ideal.Quotient.mk (prodQuotientIdeal ι J)).comp
        ((MvPolynomial.rename (Prod.mk τ)).toRingHom.comp (MvPolynomial.map τ.toRingHom)))
      fun p hp ↦ by
        have hle : Ideal.span (G₀ : Set (MvPolynomial (Fin n) K₀)) ≤
            RingHom.ker ((Ideal.Quotient.mk (prodQuotientIdeal ι J)).comp
              ((MvPolynomial.rename (Prod.mk τ)).toRingHom.comp
                (MvPolynomial.map τ.toRingHom))) := by
          rw [Ideal.span_le]
          intro g hg
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (show MvPolynomial.rename (Prod.mk τ) (g.map τ.toRingHom) ∈ prodQuotientIdeal ι J from
              Ideal.subset_span (Set.mem_iUnion.mpr ⟨τ, ⟨g.map τ.toRingHom,
                Ideal.subset_span ⟨g, hg, rfl⟩, rfl⟩⟩))
        exact hle hp
  let h_P : C₀ →ₐ[K₀] K₀ ⊗[K] P :=
    { toRingHom := (e_KT P).symm.toRingHom.comp (RingHom.pi bar_ψ)
      commutes' := fun b ↦ (e_KT P).symm_apply_eq.mpr <| funext fun τ ↦ by
        change RingHom.pi bar_ψ (Ideal.Quotient.mk
          (Ideal.span (G₀ : Set (MvPolynomial (Fin n) K₀))) (MvPolynomial.C b)) τ =
          e_KT P (b ⊗ₜ[K] 1) τ
        rw [he_tmul, mul_one, RingHom.pi_apply]
        change Ideal.Quotient.mk (prodQuotientIdeal ι J)
          (MvPolynomial.rename (Prod.mk τ) ((MvPolynomial.C b).map τ.toRingHom)) =
          algebraMap Ω P (τ b)
        simp
        rfl }
  let w_to_P : W →ₐ[K] P := (TauCeti.Algebra.WeilRestriction.homEquiv K K₀ C₀ P).symm h_P
  let toP : Ω ⊗[K] W →ₐ[Ω] P := Algebra.TensorProduct.liftEquivRight K Ω W P w_to_P
  let h_univ : C₀ →ₐ[K₀] K₀ ⊗[K] (Ω ⊗[K] W) :=
    (Algebra.TensorProduct.lTensor (R := K) (S := K₀) K₀
      (Algebra.TensorProduct.includeRight : W →ₐ[K] Ω ⊗[K] W)).comp
      (TauCeti.Algebra.WeilRestriction.universalPoint K K₀ C₀)
  let x_univ : ι × Fin n → Ω ⊗[K] W :=
    fun ⟨τ, j⟩ ↦ e_KT (Ω ⊗[K] W) (h_univ (Ideal.Quotient.mk _ (MvPolynomial.X j))) τ
  have hker_from : prodQuotientIdeal ι J ≤ RingHom.ker (MvPolynomial.aeval x_univ).toRingHom := by
    rw [prodQuotientIdeal, Ideal.span_le]
    intro r hr
    rw [Set.mem_iUnion] at hr
    obtain ⟨τ, q_τ, hq, rfl⟩ := hr
    have hle_τ : J τ ≤ RingHom.ker
        (((MvPolynomial.aeval x_univ).comp (MvPolynomial.rename (Prod.mk τ))).toRingHom) := by
      rw [Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      change MvPolynomial.aeval x_univ (MvPolynomial.rename (Prod.mk τ) (g.map τ.toRingHom)) = 0
      rw [MvPolynomial.aeval_rename]
      have hrh : ((MvPolynomial.aeval (x_univ ∘ Prod.mk τ)).toRingHom.comp
          (MvPolynomial.map τ.toRingHom)) =
          ((Pi.evalRingHom (fun _ ↦ Ω ⊗[K] W) τ).comp (e_KT (Ω ⊗[K] W)).toRingHom).comp
            (h_univ.toRingHom.comp
              (Ideal.Quotient.mk (Ideal.span (G₀ : Set (MvPolynomial (Fin n) K₀))))) := by
        apply MvPolynomial.ringHom_ext
        · intro b
          simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, MvPolynomial.aeval_C, Pi.evalRingHom_apply]
          change algebraMap Ω (Ω ⊗[K] W) (τ b) =
            e_KT (Ω ⊗[K] W) (h_univ (algebraMap K₀ C₀ b)) τ
          rw [AlgHom.commutes]
          change algebraMap Ω (Ω ⊗[K] W) (τ b) = e_KT (Ω ⊗[K] W) (b ⊗ₜ[K] 1) τ
          rw [he_tmul, mul_one]
        · intro j
          simp [x_univ]
      have hval := RingHom.congr_fun hrh g
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg), map_zero] using hval
    exact hle_τ hq
  let fromP : P →ₐ[Ω] Ω ⊗[K] W :=
    Ideal.Quotient.liftₐ (prodQuotientIdeal ι J) (MvPolynomial.aeval x_univ)
      fun _ hf ↦ hker_from hf
  have hleft : Function.LeftInverse fromP toP := by
    have hid : fromP.comp toP = AlgHom.id Ω (Ω ⊗[K] W) := by
      apply (Algebra.TensorProduct.liftEquivRight K Ω W (Ω ⊗[K] W)).symm.injective
      have h_rhs : ((Algebra.TensorProduct.liftEquivRight K Ω W (Ω ⊗[K] W)).symm
          (AlgHom.id Ω (Ω ⊗[K] W))) = Algebra.TensorProduct.includeRight :=
        AlgHom.ext fun w ↦ by simp
      have h_lhs : ((Algebra.TensorProduct.liftEquivRight K Ω W (Ω ⊗[K] W)).symm
          (fromP.comp toP)) = (fromP.restrictScalars K).comp w_to_P :=
        AlgHom.ext fun w ↦ by simp [toP]
      rw [h_lhs, h_rhs]
      apply (TauCeti.Algebra.WeilRestriction.homEquiv K K₀ C₀ (Ω ⊗[K] W)).injective
      rw [TauCeti.Algebra.WeilRestriction.homEquiv_comp,
        show TauCeti.Algebra.WeilRestriction.homEquiv K K₀ C₀ P w_to_P = h_P from
          Equiv.apply_symm_apply _ _,
        TauCeti.Algebra.WeilRestriction.homEquiv_apply]
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro j
      apply (e_KT (Ω ⊗[K] W)).injective
      funext τ
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [he_nat fromP]
      have hbar : e_KT P (h_P (Ideal.Quotient.mk _ (MvPolynomial.X j))) τ =
          Ideal.Quotient.mk (prodQuotientIdeal ι J) (MvPolynomial.X (τ, j)) := by
        have h1 : e_KT P (h_P (Ideal.Quotient.mk _ (MvPolynomial.X j))) τ =
            bar_ψ τ (Ideal.Quotient.mk _ (MvPolynomial.X j)) := by
          change e_KT P
            ((e_KT P).symm (fun τ' ↦ bar_ψ τ' (Ideal.Quotient.mk _ (MvPolynomial.X j)))) τ = _
          rw [AlgEquiv.apply_symm_apply]
        rw [h1]
        change Ideal.Quotient.mk (prodQuotientIdeal ι J)
          (MvPolynomial.rename (Prod.mk τ) ((MvPolynomial.X j).map τ.toRingHom)) = _
        simp
      rw [hbar]
      change MvPolynomial.aeval x_univ (MvPolynomial.X (τ, j)) = _
      simp [x_univ, h_univ]
    exact fun z ↦ AlgHom.congr_fun hid z
  exact Function.Injective.isDomain toP.toRingHom hleft.injective

private theorem exists_algHom_of_weilRestriction_domain
    {K L K₀ C₀ : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]
    [Field K₀] [Algebra K K₀] [Algebra K₀ L] [IsScalarTower K K₀ L] [Module.Finite K K₀]
    [CommRing C₀] [Algebra K₀ C₀] [Algebra.FiniteType K₀ C₀]
    (hcurves : ∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L))
    {h₀ : Polynomial K} (hh₀_monic : h₀.Monic) (hh₀_irr : Irreducible h₀)
    (hh₀_no : ∀ a : L, Polynomial.aeval a h₀ ≠ 0)
    (hdom_Ω : IsDomain (AlgebraicClosure K ⊗[K] TauCeti.Algebra.WeilRestriction K K₀ C₀)) :
    Nonempty (C₀ →ₐ[K₀] L) := by
  let W := TauCeti.Algebra.WeilRestriction K K₀ C₀
  let Ω := AlgebraicClosure K
  have : IsDomain (W ⊗[K] Ω) := (Algebra.TensorProduct.comm K W Ω).toMulEquiv.isDomain (Ω ⊗[K] W)
  have : IsDomain W := Function.Injective.isDomain
    (Algebra.TensorProduct.includeRight : W →ₐ[K] Ω ⊗[K] W).toRingHom
    (Algebra.TensorProduct.includeRight_injective (algebraMap K Ω).injective)
  have : IsDomain (FractionRing W ⊗[K] Ω) :=
    TauCeti.isDomain_tensorProduct_of_isLocalization (K := K) (nonZeroDivisors W) le_rfl
      (FractionRing W) Ω
  have : Algebra.IsRegularExtension K (FractionRing W) :=
    Algebra.IsRegularExtension.of_isDomain_tensorProduct_of_isAlgClosed' Ω
  obtain ⟨φ_W⟩ := exists_algHom_of_finiteType_regular_ground hcurves hh₀_monic hh₀_irr hh₀_no W
  let h_C0 : C₀ →ₐ[K₀] K₀ ⊗[K] L := TauCeti.Algebra.WeilRestriction.homEquiv K K₀ C₀ L φ_W
  let mult_L : K₀ ⊗[K] L →ₐ[K₀] L :=
    { toRingHom := (Algebra.TensorProduct.productMap
        (IsScalarTower.toAlgHom K K₀ L) (AlgHom.id K L)).toRingHom
      commutes' := fun b ↦ by simp }
  exact ⟨mult_L.comp h_C0⟩

private theorem exists_finite_etale_lift_finset {K L : Type u} [Field K] [CharZero K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] {n : ℕ} (G_L : Finset (MvPolynomial (Fin n) L)) :
    ∃ (K₀ : Type u) (_ : Field K₀) (_ : Algebra K K₀) (_ : Algebra K₀ L)
      (_ : IsScalarTower K K₀ L) (_ : Module.Finite K K₀) (_ : Algebra.Etale K K₀)
      (G₀ : Finset (MvPolynomial (Fin n) K₀)),
      MvPolynomial.map (algebraMap K₀ L) '' (G₀ : Set (MvPolynomial (Fin n) K₀)) =
        (G_L : Set (MvPolynomial (Fin n) L)) := by
  classical
  let coeffs : Finset L := G_L.biUnion fun p ↦ p.support.image p.coeff
  let K₀ : IntermediateField K L := IntermediateField.adjoin K (coeffs : Set L)
  have hfin : FiniteDimensional K K₀ :=
    IntermediateField.finiteDimensional_adjoin fun c _ ↦
      isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic c)
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap K K₀).injective
  have : Algebra.IsSeparable K K₀ := inferInstance
  have het : Algebra.Etale K K₀ := Algebra.Etale.of_isSeparable K K₀
  have hcoeff_mem : ∀ p ∈ G_L, ∀ d ∈ p.support, p.coeff d ∈ K₀ := fun p hp d hd ↦
    IntermediateField.subset_adjoin K (coeffs : Set L)
      (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hd⟩)
  let liftPoly : ∀ p : G_L, MvPolynomial (Fin n) K₀ := fun p ↦
    ∑ d ∈ p.val.support.attach,
      MvPolynomial.monomial d.val ⟨p.val.coeff d.val, hcoeff_mem p.val p.property d.val d.property⟩
  have hlift_map : ∀ p : G_L, (liftPoly p).map (algebraMap K₀ L) = p.val := fun p ↦ by
    ext d
    rw [MvPolynomial.coeff_map]
    by_cases hd : d ∈ p.val.support
    · simp only [liftPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single ⟨d, hd⟩
        (fun k _ hne ↦ ite_eq_right fun h : d = k.val ↦ hne (Subtype.ext h.symm))
        (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)]
      simp
    · simp only [liftPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h : d = k.val ↦ hd (h.symm ▸ k.property),
        MvPolynomial.notMem_support_iff.mp hd, map_zero]
  let G₀ : Finset (MvPolynomial (Fin n) K₀) := G_L.attach.image liftPoly
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, hfin, het, G₀, ?_⟩
  ext p
  simp only [G₀, Finset.coe_image, Finset.coe_attach, Set.image_univ, Set.mem_image,
    Set.mem_range, exists_exists_eq_and, Finset.mem_coe]
  exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ (hlift_map q).symm ▸ q.property,
    fun hp ↦ ⟨⟨p, hp⟩, hlift_map ⟨p, hp⟩⟩⟩

private theorem isDomain_quotient_map_of_isRegularExtension {K L K₀ A : Type u} [Field K]
    [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [Field K₀] [Algebra K K₀] [Algebra K₀ L]
    [IsScalarTower K K₀ L] [CommRing A] [IsDomain A] [Algebra L A]
    [Algebra.IsRegularExtension L (FractionRing A)] {n : ℕ}
    {I_L : Ideal (MvPolynomial (Fin n) L)} (e_A : (MvPolynomial (Fin n) L ⧸ I_L) ≃ₐ[L] A)
    {G_L : Finset (MvPolynomial (Fin n) L)}
    (hG_L : Ideal.span (G_L : Set (MvPolynomial (Fin n) L)) = I_L)
    {G₀ : Finset (MvPolynomial (Fin n) K₀)}
    (himg_G₀ : MvPolynomial.map (algebraMap K₀ L) '' (G₀ : Set (MvPolynomial (Fin n) K₀)) =
      (G_L : Set (MvPolynomial (Fin n) L)))
    (τ : K₀ →ₐ[K] AlgebraicClosure K) :
    IsDomain (MvPolynomial (Fin n) (AlgebraicClosure K) ⧸
      Ideal.span (MvPolynomial.map τ.toRingHom '' (G₀ : Set (MvPolynomial (Fin n) K₀)))) := by
  classical
  let Ω := AlgebraicClosure K
  let _ : Algebra K₀ Ω := τ.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K₀ L := Algebra.IsAlgebraic.tower_top (K := K) K₀
  let τ_ext : L →ₐ[K₀] Ω := IsAlgClosed.lift
  let _ : Algebra L Ω := τ_ext.toRingHom.toAlgebra
  have : IsDomain (FractionRing A ⊗[L] Ω) := Algebra.IsRegularExtension.isDomain_tensorProduct Ω
  let emb_Q : (MvPolynomial (Fin n) L ⧸ I_L) →ₐ[L] FractionRing A :=
    (IsScalarTower.toAlgHom L A (FractionRing A)).comp e_A.toAlgHom
  have hemb_inj : Function.Injective emb_Q :=
    (IsFractionRing.injective A (FractionRing A)).comp e_A.injective
  have hdom_IL : IsDomain ((MvPolynomial (Fin n) L ⧸ I_L) ⊗[L] Ω) :=
    Function.Injective.isDomain (Algebra.TensorProduct.map emb_Q (AlgHom.id L Ω)).toRingHom
      (Module.Flat.rTensor_preserves_injective_linearMap emb_Q.toLinearMap hemb_inj)
  let e1 := Algebra.TensorProduct.quotientTensorEquiv (R := L) L Ω (MvPolynomial (Fin n) L) I_L
  let e2 : MvPolynomial (Fin n) L ⊗[L] Ω ≃ₐ[L] MvPolynomial (Fin n) Ω :=
    (Algebra.TensorProduct.comm L (MvPolynomial (Fin n) L) Ω).trans
      ((MvPolynomial.algebraTensorAlgEquiv L Ω).restrictScalars L)
  have hset_eq : MvPolynomial.map τ.toRingHom '' (G₀ : Set (MvPolynomial (Fin n) K₀)) =
      MvPolynomial.map (algebraMap L Ω) '' (G_L : Set (MvPolynomial (Fin n) L)) := by
    rw [← himg_G₀, ← Set.image_comp]
    congr 1
    ext q d
    simp only [Function.comp_apply, MvPolynomial.coeff_map]
    exact (τ_ext.commutes (q.coeff d)).symm
  have hmap : Ideal.span (MvPolynomial.map τ.toRingHom ''
      (G₀ : Set (MvPolynomial (Fin n) K₀))) =
      (I_L.map (algebraMap (MvPolynomial (Fin n) L) (MvPolynomial (Fin n) L ⊗[L] Ω))).map
        (e2.toRingEquiv : MvPolynomial (Fin n) L ⊗[L] Ω →+* MvPolynomial (Fin n) Ω) := by
    rw [hset_eq, ← hG_L, Ideal.map_map, Ideal.map_span]
    congr 1
    ext p
    simp only [Set.mem_image]
    refine ⟨fun ⟨q, hq, hp⟩ ↦ ⟨q, hq, ?_⟩, fun ⟨q, hq, hp⟩ ↦ ⟨q, hq, ?_⟩⟩
    · rw [← hp]
      ext d
      simp [e2, MvPolynomial.algebraTensorAlgEquiv_tmul]
    · rw [← hp]
      ext d
      simp [e2, MvPolynomial.algebraTensorAlgEquiv_tmul]
  exact (e1.toRingEquiv.trans
    (Ideal.quotientEquiv _ _ e2.toRingEquiv hmap)).symm.toMulEquiv.isDomain _

private theorem exists_fin_mvPolynomial_quotient_equiv (L A : Type u) [Field L] [CommRing A]
    [Algebra L A] [Algebra.FiniteType L A] :
    ∃ (n : ℕ) (I_L : Ideal (MvPolynomial (Fin n) L)) (G_L : Finset (MvPolynomial (Fin n) L)),
      Ideal.span (G_L : Set (MvPolynomial (Fin n) L)) = I_L ∧
        Nonempty ((MvPolynomial (Fin n) L ⧸ I_L) ≃ₐ[L] A) := by
  obtain ⟨n, π_A, hπ_surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  have : IsNoetherianRing (MvPolynomial (Fin n) L) := MvPolynomial.isNoetherianRing
  obtain ⟨G_L, hG_L⟩ := IsNoetherian.noetherian (RingHom.ker π_A.toRingHom)
  exact ⟨n, RingHom.ker π_A.toRingHom, G_L, hG_L,
    ⟨Ideal.quotientKerAlgEquivOfSurjective hπ_surj⟩⟩

private theorem exists_algHom_self_of_forall_curve
    {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (hcurves : ∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L))
    {h₀ : Polynomial K} (hh₀_monic : h₀.Monic) (hh₀_irr : Irreducible h₀)
    (hh₀_no : ∀ a : L, Polynomial.aeval a h₀ ≠ 0)
    (A : Type u) [CommRing A] [IsDomain A] [Algebra L A] [Algebra.FiniteType L A]
    [Algebra.IsRegularExtension L (FractionRing A)] :
    Nonempty (A →ₐ[L] L) := by
  classical
  obtain ⟨n, I_L, G_L, hG_L, ⟨e_A⟩⟩ := exists_fin_mvPolynomial_quotient_equiv L A
  obtain ⟨K₀, _, _, _, _, _, _, G₀, himg_G₀⟩ := exists_finite_etale_lift_finset (K := K) G_L
  let C₀ := MvPolynomial (Fin n) K₀ ⧸ Ideal.span (G₀ : Set (MvPolynomial (Fin n) K₀))
  have hdom_τ : ∀ τ : K₀ →ₐ[K] AlgebraicClosure K,
      IsDomain (MvPolynomial (Fin n) (AlgebraicClosure K) ⧸
        Ideal.span (MvPolynomial.map τ.toRingHom '' (G₀ : Set (MvPolynomial (Fin n) K₀)))) :=
    isDomain_quotient_map_of_isRegularExtension e_A hG_L himg_G₀
  obtain ⟨ψ₀⟩ := exists_algHom_of_weilRestriction_domain (K := K) (L := L) (K₀ := K₀) (C₀ := C₀)
    hcurves hh₀_monic hh₀_irr hh₀_no
    (isDomain_tensorProduct_weilRestriction_quotient G₀ hdom_τ)
  let x_L : Fin n → L := fun j ↦ ψ₀ (Ideal.Quotient.mk _ (MvPolynomial.X j))
  have hker_L : I_L ≤ RingHom.ker (MvPolynomial.aeval x_L).toRingHom := by
    rw [← hG_L, Ideal.span_le]
    intro p hp
    obtain ⟨q₀, hq₀_mem, rfl⟩ := himg_G₀.symm ▸ (hp : p ∈ (G_L : Set (MvPolynomial (Fin n) L)))
    change MvPolynomial.aeval x_L (q₀.map (algebraMap K₀ L)) = 0
    have hrh : (MvPolynomial.aeval x_L).toRingHom.comp (MvPolynomial.map (algebraMap K₀ L)) =
        ψ₀.toRingHom.comp
          (Ideal.Quotient.mk (Ideal.span (G₀ : Set (MvPolynomial (Fin n) K₀)))) := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        exact (ψ₀.commutes b).symm
      · intro j
        simp [x_L]
    have hval := RingHom.congr_fun hrh q₀
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hq₀_mem), map_zero] using hval
  let φ_quot : (MvPolynomial (Fin n) L ⧸ I_L) →ₐ[L] L :=
    Ideal.Quotient.liftₐ I_L (MvPolynomial.aeval x_L) fun _ hf ↦ hker_L hf
  exact ⟨φ_quot.comp e_A.symm.toAlgHom⟩

end WeilRestrictionDescent

/-- **Fried–Jarden Curve Criterion for Algebraic Extensions** (M. D. Fried and M. Jarden,
*Field Arithmetic*, 3rd ed., Ergebnisse der Mathematik und ihrer Grenzgebiete 3. Folge, Vol. 11,
Springer, 2008, Theorem 11.2.3 & Proposition 11.1.1): if `L` is an algebraic field extension of a
characteristic-zero field `K` such that every geometrically integral regular proper curve over `K`
admits an `L`-rational point, then `L` is pseudo-algebraically closed (`IsPACField L`). -/
theorem isPACField_of_isAlgebraic_of_forall_curve
    {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (hcurves : ∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L)) :
    IsPACField L := by
  by_cases hAlg : IsAlgClosed L
  · exact @IsPACField.of_isAlgClosed L _ hAlg
  · obtain ⟨h₀, hh₀_monic, hh₀_irr, hh₀_no⟩ :=
      PaperLib.AlgebraicGeometry.exists_monic_irreducible_no_root_of_not_isAlgClosed (K := K) hAlg
    constructor
    intro X _ hX
    have : IsIntegral X := hX.toIsIntegral
    have : LocallyOfFiniteType (X ↘ Spec (.of L)) := hX.toLocallyOfFiniteType
    obtain ⟨U, hU, _, _, _, _, hw⟩ :=
      TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing (k := L) (X := X)
    let A := Γ(X, U)
    have hft_spec : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap L A))) :=
      hw ▸ inferInstance
    have : Algebra.FiniteType L A := by
      rwa [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
        RingHom.finiteType_algebraMap] at hft_spec
    have : Algebra.IsRegularExtension L X.functionField := hX.isRegularExtension_functionField
    let e_frac : FractionRing A ≃ₐ[L] X.functionField :=
      (IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A)
        X.functionField).restrictScalars L
    have : Algebra.IsRegularExtension L (FractionRing A) :=
      Algebra.IsRegularExtension.of_algHom e_frac.toAlgHom
    obtain ⟨φ_A⟩ := exists_algHom_self_of_forall_curve hcurves hh₀_monic hh₀_irr hh₀_no A
    refine ⟨⟨Spec.map (CommRingCat.ofHom φ_A.toRingHom) ≫ hU.fromSpec, ?_⟩⟩
    rw [Category.assoc, hw, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hcomp_id : φ_A.toRingHom.comp (algebraMap L Γ(X, U)) = RingHom.id L :=
      RingHom.ext fun c ↦ φ_A.commutes c
    rw [hcomp_id, CommRingCat.ofHom_id, Spec.map_id]

/-- An algebraic extension `L / K` in characteristic zero is `PAC` if and only if every
geometrically integral regular proper curve over `K` admits an `L`-rational point. -/
theorem isPACField_iff_forall_curve_of_isAlgebraic
    {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] :
    IsPACField L ↔
      ∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
        [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
        Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L) :=
  ⟨fun _ C _ ↦ IsPACField.nonempty_rationalPoint_curve_of_algebra C,
    isPACField_of_isAlgebraic_of_forall_curve⟩

/-- Over a characteristic-zero field `L`, if every geometrically integral regular proper curve
over `L` has an `L`-rational point, then `L` is `PAC`. -/
theorem isPACField_of_forall_curve_self {L : Type u} [Field L] [CharZero L]
    (hcurves : ∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat L)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of L))],
      Nonempty ((C.toScheme ↘ Spec (.of L)).RationalPoint L)) :
    IsPACField L :=
  isPACField_of_isAlgebraic_of_forall_curve (K := L) (L := L) hcurves

/-- A characteristic-zero field `L` is `PAC` if and only if every geometrically integral regular
proper curve over `L` has an `L`-rational point. -/
theorem isPACField_iff_forall_curve_self {L : Type u} [Field L] [CharZero L] :
    IsPACField L ↔
      ∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat L)
        [GeometricallyIntegral (C.toScheme ↘ Spec (.of L))],
        Nonempty ((C.toScheme ↘ Spec (.of L)).RationalPoint L) :=
  isPACField_iff_forall_curve_of_isAlgebraic (K := L) (L := L)

/-! ### 2. Base cases and sharpness of `Algebra.IsAlgebraic` under standard Lean axioms -/

/-- Unconditional base case under standard Lean axioms: when `L` is algebraically closed over `K`,
every geometrically integral regular proper curve over `K` has an `L`-rational point and `L` is
`PAC`. -/
theorem forall_curve_rationalPoint_and_isPACField_of_isAlgClosed
    {K L : Type u} [Field K] [Field L] [Algebra K L] [IsAlgClosed L] :
    (∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L)) ∧
      IsPACField L :=
  ⟨fun C _ ↦ IsPACField.nonempty_rationalPoint_curve_of_algebra C, inferInstance⟩

/-- Over an algebraically closed base field `K`, every geometrically integral regular proper curve
over `K` acquires an `L`-rational point over *every* `K`-algebra field `L` (including
transcendental extensions), by scalar extension from a `K`-point. -/
theorem forall_curve_rationalPoint_of_isAlgClosed_base
    {K L : Type u} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
    [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))] :
    Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L) := by
  obtain ⟨p⟩ := IsPACField.nonempty_rationalPoint_curve (L := K) C
  exact ⟨p.extendScalars (Algebra.ofId K L)⟩

/-- The affine Fermat-quartic twist polynomial `X_0^4 + X_1^4 - t` over the rational function
field `K(t) = RatFunc K`. -/
@[expose] noncomputable def fermatQuarticTwist (K : Type u) [Field K] :
    MvPolynomial (Fin 2) (RatFunc K) :=
  MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 - MvPolynomial.C RatFunc.X

/-- Definitional equation for `AlgebraicGeometry.fermatQuarticTwist`. -/
theorem fermatQuarticTwist_def (K : Type u) [Field K] :
    fermatQuarticTwist K =
      MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 - MvPolynomial.C RatFunc.X :=
  rfl

section FermatQuarticSharpness
open scoped Polynomial Polynomial.Bivariate

/-- Over any characteristic-zero field `K`, the Fermat-quartic twist `X_0^4 + X_1^4 - t` in
`RatFunc K[X_0, X_1]` is absolutely irreducible (by Eisenstein's criterion at `X_0 - τ` over
`Ω[X_0]`, where `τ^4 = t` in `Ω = AlgebraicClosure (RatFunc K)`). -/
theorem isAbsolutelyIrreducible_fermatQuarticTwist (K : Type u) [Field K] [CharZero K] :
    MvPolynomial.IsAbsolutelyIrreducible (fermatQuarticTwist K) := by
  rw [MvPolynomial.isAbsolutelyIrreducible_iff]
  have : CharZero (RatFunc K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  let Ω := AlgebraicClosure (RatFunc K)
  have : CharZero Ω :=
    charZero_of_injective_algebraMap (algebraMap (RatFunc K) Ω).injective
  let t : Ω := algebraMap (RatFunc K) Ω RatFunc.X
  have ht : t ≠ 0 := by
    simpa [t] using (algebraMap (RatFunc K) Ω).injective.ne RatFunc.X_ne_zero
  have hdeg_aux : (Polynomial.X ^ 4 - Polynomial.C t : Polynomial Ω).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < 4) t]
    norm_num
  obtain ⟨τ, hτ_root⟩ := IsAlgClosed.exists_root _ hdeg_aux
  have hτ4 : τ ^ 4 = t := sub_eq_zero.mp (by simpa using hτ_root)
  have hτ : τ ≠ 0 := fun h0 ↦ ht (by rw [← hτ4, h0, zero_pow (by omega)])
  let c0 : Polynomial Ω := Polynomial.X ^ 4 - Polynomial.C (τ ^ 4)
  let Q : Polynomial (Polynomial Ω) := Y ^ 4 + Polynomial.C c0
  have heq : (fermatQuarticTwist K).map (algebraMap (RatFunc K) Ω) =
      Polynomial.Bivariate.equivMvPolynomial Ω Q := by
    simp [fermatQuarticTwist, Q, c0, hτ4, t, sub_eq_add_neg, add_assoc, add_left_comm]
  rw [heq]
  refine (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial Ω).toMulEquiv).mpr ?_
  let π : Polynomial Ω := Polynomial.X - Polynomial.C τ
  let P : Ideal (Polynomial Ω) := Ideal.span {π}
  have hπ_prime : Prime π := Polynomial.prime_X_sub_C τ
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hπ_prime.ne_zero).mpr hπ_prime
  have hmonic : Q.Monic := Polynomial.monic_X_pow_add_C c0 (by omega : 4 ≠ 0)
  have hQdeg : Q.degree = 4 := Polynomial.degree_X_pow_add_C (by omega : 0 < 4) c0
  let S : Polynomial Ω :=
    Polynomial.X ^ 3 + Polynomial.C τ * Polynomial.X ^ 2 +
      Polynomial.C (τ ^ 2) * Polynomial.X + Polynomial.C (τ ^ 3)
  have hfac : c0 = π * S := by
    simp only [c0, π, S, map_pow]
    ring
  refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hmonic.isPrimitive
  · rw [hmonic.leadingCoeff]
    exact fun h1 ↦ hP_prime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  · intro n hn
    rw [hQdeg] at hn
    have hn4 : n < 4 := WithBot.coe_lt_coe.mp hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa [Q, P, Ideal.mem_span_singleton] using ⟨S, hfac⟩
    · have hc : Q.coeff n = 0 := by
        simp [Q, Polynomial.coeff_X_pow, Polynomial.coeff_C, hn0, Nat.ne_of_lt hn4]
      rw [hc]
      exact P.zero_mem
  · rw [hQdeg]
    norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    have hQ0 : Q.coeff 0 = c0 := by simp [Q]
    rw [hQ0, hfac, sq, mul_assoc] at hr
    have hdvd : π ∣ S := ⟨r, (mul_right_inj' hπ_prime.ne_zero).mp hr⟩
    have hroot : Polynomial.IsRoot S τ := (Polynomial.dvd_iff_isRoot).mp hdvd
    have heval : S.eval τ = 4 * τ ^ 3 := by
      simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [Polynomial.IsRoot.def, heval] at hroot
    have h4 : (4 : Ω) ≠ 0 := by norm_num
    exact mul_ne_zero h4 (pow_ne_zero 3 hτ) hroot

/-- Degree bound for the Wronskian `4 P^3 P' X R^4 - P^4 (R^4 + 4 X R^3 R')`. -/
private theorem natDegree_wronskian_le {K : Type*} [Field K] (P R : Polynomial K) :
    (4 * P ^ 3 * Polynomial.derivative P * Polynomial.X * R ^ 4 -
      P ^ 4 * (R ^ 4 + 4 * Polynomial.X * R ^ 3 * Polynomial.derivative R)).natDegree ≤
      4 * P.natDegree + 4 * R.natDegree := by
  have h4 : (4 : Polynomial K).natDegree = 0 := by
    rw [← Polynomial.C_ofNat, Polynomial.natDegree_C]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · by_cases hP1 : Polynomial.derivative P = 0
    · simp [hP1]
    · have hPpos : 0 < P.natDegree := by
        by_contra h0
        refine hP1 ?_
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)]
        simp
      calc (4 * P ^ 3 * Polynomial.derivative P * Polynomial.X * R ^ 4).natDegree
          ≤ (4 * P ^ 3 * Polynomial.derivative P * Polynomial.X).natDegree +
              (R ^ 4).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (4 * P ^ 3 * Polynomial.derivative P).natDegree + Polynomial.X.natDegree +
              4 * R.natDegree := by
            rw [Polynomial.natDegree_pow]
            exact Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ ((4 : Polynomial K).natDegree + (P ^ 3).natDegree +
              (Polynomial.derivative P).natDegree) + 1 + 4 * R.natDegree := by
            rw [Polynomial.natDegree_X]
            refine Nat.add_le_add_right (Nat.add_le_add_right ?_ 1) _
            exact Polynomial.natDegree_mul_le.trans
              (Nat.add_le_add_right Polynomial.natDegree_mul_le _)
        _ ≤ (0 + 3 * P.natDegree + (P.natDegree - 1)) + 1 + 4 * R.natDegree := by
            rw [h4, Polynomial.natDegree_pow]
            exact Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.add_le_add_left P.natDegree_derivative_le _) 1) _
        _ = 4 * P.natDegree + 4 * R.natDegree := by omega
  · calc (P ^ 4 * (R ^ 4 + 4 * Polynomial.X * R ^ 3 * Polynomial.derivative R)).natDegree
        ≤ (P ^ 4).natDegree +
            (R ^ 4 + 4 * Polynomial.X * R ^ 3 * Polynomial.derivative R).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 4 * P.natDegree + max (4 * R.natDegree)
            (4 * Polynomial.X * R ^ 3 * Polynomial.derivative R).natDegree := by
          rw [Polynomial.natDegree_pow]
          refine Nat.add_le_add_left ((Polynomial.natDegree_add_le _ _).trans ?_) _
          rw [Polynomial.natDegree_pow]
      _ ≤ 4 * P.natDegree + 4 * R.natDegree := by
          refine Nat.add_le_add_left (max_le le_rfl ?_) _
          by_cases hR1 : Polynomial.derivative R = 0
          · simp [hR1]
          · have hRpos : 0 < R.natDegree := by
              by_contra h0
              refine hR1 ?_
              rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)]
              simp
            calc (4 * Polynomial.X * R ^ 3 * Polynomial.derivative R).natDegree
                ≤ ((4 : Polynomial K).natDegree + Polynomial.X.natDegree + (R ^ 3).natDegree) +
                    (Polynomial.derivative R).natDegree := by
                  refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right ?_ _)
                  exact Polynomial.natDegree_mul_le.trans
                    (Nat.add_le_add_right Polynomial.natDegree_mul_le _)
              _ ≤ (0 + 1 + 3 * R.natDegree) + (R.natDegree - 1) := by
                  rw [h4, Polynomial.natDegree_X, Polynomial.natDegree_pow]
                  exact Nat.add_le_add_left R.natDegree_derivative_le _
              _ = 4 * R.natDegree := by omega

/-- Wronskian degree-bound step: over any characteristic-zero field `K`, coprime polynomials
`P, Q ∈ K[X]` cannot satisfy `P^4 + Q^4 = X * R^4` with `R ≠ 0`. -/
private theorem false_of_coprime_pow_four_add_eq_X_mul_pow_four {K : Type*} [Field K] [CharZero K]
    {P Q R : Polynomial K} (hR : R ≠ 0) (hcop : IsCoprime P Q)
    (heq : P ^ 4 + Q ^ 4 = Polynomial.X * R ^ 4) : False := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    have hdeg := congrArg Polynomial.natDegree heq
    rw [zero_pow (by omega), zero_add, Polynomial.natDegree_pow,
      Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 4 hR),
      Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
    omega
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    have hdeg := congrArg Polynomial.natDegree heq
    rw [zero_pow (by omega), add_zero, Polynomial.natDegree_pow,
      Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 4 hR),
      Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
    omega
  have hcop_PR : IsCoprime P R := by
    obtain ⟨u, v, huv⟩ := hcop.pow (n := 4) (m := 4)
    exact ⟨(u - v) * P ^ 3, v * Polynomial.X * R ^ 3, by linear_combination huv + v * heq.symm⟩
  have hcop_QR : IsCoprime Q R := by
    obtain ⟨u, v, huv⟩ := hcop.symm.pow (n := 4) (m := 4)
    exact ⟨(u - v) * Q ^ 3, v * Polynomial.X * R ^ 3, by linear_combination huv + v * heq.symm⟩
  let W : Polynomial K :=
    4 * P ^ 3 * Q ^ 3 * (Polynomial.derivative P * Q - P * Polynomial.derivative Q)
  have hW_P : W =
      4 * P ^ 3 * Polynomial.derivative P * Polynomial.X * R ^ 4 -
        P ^ 4 * (R ^ 4 + 4 * Polynomial.X * R ^ 3 * Polynomial.derivative R) := by
    have hQ4 : Q ^ 4 = Polynomial.X * R ^ 4 - P ^ 4 := eq_sub_of_add_eq' heq
    have hW_alt : W =
        4 * P ^ 3 * Polynomial.derivative P * Q ^ 4 - P ^ 4 * Polynomial.derivative (Q ^ 4) := by
      simp only [W, Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.C_ofNat]
      ring
    rw [hW_alt, hQ4]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, Nat.cast_ofNat, Polynomial.C_ofNat]
    ring
  have hW_Q : -W =
      4 * Q ^ 3 * Polynomial.derivative Q * Polynomial.X * R ^ 4 -
        Q ^ 4 * (R ^ 4 + 4 * Polynomial.X * R ^ 3 * Polynomial.derivative R) := by
    have hP4 : P ^ 4 = Polynomial.X * R ^ 4 - Q ^ 4 := eq_sub_of_add_eq heq
    have hW_alt : -W =
        4 * Q ^ 3 * Polynomial.derivative Q * P ^ 4 - Q ^ 4 * Polynomial.derivative (P ^ 4) := by
      simp only [W, Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.C_ofNat]
      ring
    rw [hW_alt, hP4]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, Nat.cast_ofNat, Polynomial.C_ofNat]
    ring
  by_cases hW0 : W = 0
  · have h4ne : (4 : Polynomial K) ≠ 0 := by
      rw [← Polynomial.C_ofNat]
      exact Polynomial.C_ne_zero.mpr (by norm_num)
    have hpre : 4 * P ^ 3 * Q ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero h4ne (pow_ne_zero 3 hP0)) (pow_ne_zero 3 hQ0)
    have hdiff0 : Polynomial.derivative P * Q - P * Polynomial.derivative Q = 0 :=
      (mul_eq_zero.mp hW0).resolve_left hpre
    have heq_d : Polynomial.derivative P * Q = P * Polynomial.derivative Q :=
      sub_eq_zero.mp hdiff0
    have hdvdP : P ∣ Polynomial.derivative P :=
      hcop.dvd_of_dvd_mul_right ⟨Polynomial.derivative Q, heq_d⟩
    have hdP0 : Polynomial.derivative P = 0 := by
      by_contra hdP
      have hle1 := Polynomial.natDegree_le_of_dvd hdvdP hdP
      have hle2 := Polynomial.natDegree_derivative_lt (mt Polynomial.derivative_eq_zero.mpr hdP)
      omega
    have hdvdQ : Q ∣ Polynomial.derivative Q :=
      hcop.symm.dvd_of_dvd_mul_right ⟨Polynomial.derivative P, by linear_combination -heq_d⟩
    have hdQ0 : Polynomial.derivative Q = 0 := by
      by_contra hdQ
      have hle1 := Polynomial.natDegree_le_of_dvd hdvdQ hdQ
      have hle2 := Polynomial.natDegree_derivative_lt (mt Polynomial.derivative_eq_zero.mpr hdQ)
      omega
    have hPdeg0 : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp hdP0
    have hQdeg0 : Q.natDegree = 0 := Polynomial.derivative_eq_zero.mp hdQ0
    have hLHS : (P ^ 4 + Q ^ 4).natDegree = 0 := by
      refine Nat.eq_zero_of_le_zero ((Polynomial.natDegree_add_le _ _).trans ?_)
      simp [Polynomial.natDegree_pow, hPdeg0, hQdeg0]
    have hRHS : (Polynomial.X * R ^ 4).natDegree = 1 + 4 * R.natDegree := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 4 hR),
        Polynomial.natDegree_X, Polynomial.natDegree_pow]
    rw [heq, hRHS] at hLHS
    omega
  · have hdvd_P : P ^ 3 ∣ W :=
      ⟨4 * Q ^ 3 * (Polynomial.derivative P * Q - P * Polynomial.derivative Q), by
        simp only [W]
        ring⟩
    have hdvd_Q : Q ^ 3 ∣ W :=
      ⟨4 * P ^ 3 * (Polynomial.derivative P * Q - P * Polynomial.derivative Q), by
        simp only [W]
        ring⟩
    have hdvd_R : R ^ 3 ∣ W :=
      ⟨4 * P ^ 3 * Polynomial.derivative P * Polynomial.X * R -
        P ^ 4 * (R + 4 * Polynomial.X * Polynomial.derivative R), by
        rw [hW_P]
        ring⟩
    have hdvd_PQ : P ^ 3 * Q ^ 3 ∣ W :=
      (hcop.pow (n := 3) (m := 3)).mul_dvd hdvd_P hdvd_Q
    have hcop_PQR : IsCoprime (P ^ 3 * Q ^ 3) (R ^ 3) :=
      (hcop_PR.pow (n := 3) (m := 3)).mul_left (hcop_QR.pow (n := 3) (m := 3))
    have hdvd_all : P ^ 3 * Q ^ 3 * R ^ 3 ∣ W := hcop_PQR.mul_dvd hdvd_PQ hdvd_R
    have hlow : 3 * P.natDegree + 3 * Q.natDegree + 3 * R.natDegree ≤ W.natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd hdvd_all hW0
      rwa [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero 3 hP0) (pow_ne_zero 3 hQ0))
        (pow_ne_zero 3 hR), Polynomial.natDegree_mul (pow_ne_zero 3 hP0) (pow_ne_zero 3 hQ0),
        Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at h1
    have hup1 : W.natDegree ≤ 4 * P.natDegree + 4 * R.natDegree := by
      rw [hW_P]
      exact natDegree_wronskian_le P R
    have hup2 : W.natDegree ≤ 4 * Q.natDegree + 4 * R.natDegree := by
      rw [← Polynomial.natDegree_neg, hW_Q]
      exact natDegree_wronskian_le Q R
    have hXR_deg : 1 + 4 * R.natDegree ≤ 4 * P.natDegree + 4 * Q.natDegree := by
      have h1 : (Polynomial.X * R ^ 4).natDegree ≤ (P ^ 4 + Q ^ 4).natDegree := by rw [heq]
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 4 hR),
        Polynomial.natDegree_X, Polynomial.natDegree_pow] at h1
      exact h1.trans ((Polynomial.natDegree_add_le _ _).trans (by
        simp only [Polynomial.natDegree_pow]
        omega))
    omega

/-- Over an algebraically closed field `Ω` of characteristic zero, the equation
`P^4 + Q^4 = X * R^4` has no solutions in `Ω[X]` with `R ≠ 0`. -/
private theorem false_of_pow_four_add_eq_X_mul_pow_four {Ω : Type*} [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] :
    ∀ (n : ℕ) {P Q R : Polynomial Ω}, R.natDegree = n → R ≠ 0 →
      P ^ 4 + Q ^ 4 = Polynomial.X * R ^ 4 → False := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P Q R hdeg hR heq
    by_cases hcop : IsCoprime P Q
    · exact false_of_coprime_pow_four_add_eq_X_mul_pow_four hR hcop heq
    · let g := EuclideanDomain.gcd P Q
      have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
      have hgQ : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
      have hnot_unit : ¬ IsUnit g := fun hu ↦ hcop (EuclideanDomain.gcd_isUnit_iff.mp hu)
      have hg_deg : g.degree ≠ 0 := fun hd0 ↦
        hnot_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root g hg_deg
      let π : Polynomial Ω := Polynomial.X - Polynomial.C α
      have hπ_prime : Prime π := Polynomial.prime_X_sub_C α
      have hπg : π ∣ g := Polynomial.dvd_iff_isRoot.mpr hα
      obtain ⟨P', rfl⟩ := hπg.trans hgP
      obtain ⟨Q', rfl⟩ := hπg.trans hgQ
      have hπ4 : π ^ 4 ∣ Polynomial.X * R ^ 4 := by
        rw [← heq]
        exact ⟨P' ^ 4 + Q' ^ 4, by ring⟩
      have hπR : π ∣ R := by
        by_contra hndvd
        have hcop_πR : IsCoprime π R := hπ_prime.irreducible.coprime_iff_not_dvd.mpr hndvd
        have hπ4_X : π ^ 4 ∣ Polynomial.X :=
          (hcop_πR.pow (n := 4) (m := 4)).dvd_of_dvd_mul_right hπ4
        have hle := Polynomial.natDegree_le_of_dvd hπ4_X Polynomial.X_ne_zero
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X] at hle
        omega
      obtain ⟨R', rfl⟩ := hπR
      have hR'0 : R' ≠ 0 := right_ne_zero_of_mul hR
      have heq' : P' ^ 4 + Q' ^ 4 = Polynomial.X * R' ^ 4 := by
        have hπ4_ne : π ^ 4 ≠ 0 := pow_ne_zero 4 hπ_prime.ne_zero
        apply mul_left_cancel₀ hπ4_ne
        linear_combination heq
      have hdeg' : R'.natDegree < n := by
        rw [← hdeg, Polynomial.natDegree_mul hπ_prime.ne_zero hR'0, Polynomial.natDegree_X_sub_C]
        omega
      exact ih R'.natDegree hdeg' rfl hR'0 heq'

/-- Over *any* field `K` of characteristic zero, the rational function field `RatFunc K` is not
pseudo-algebraically closed. -/
theorem not_isPACField_ratFunc (K : Type u) [Field K] [CharZero K] :
    ¬ IsPACField (RatFunc K) := by
  intro hPAC
  obtain ⟨x, hx⟩ := IsPACField.exists_eval_eq_zero_of_isAbsolutelyIrreducible
    (isAbsolutelyIrreducible_fermatQuarticTwist K)
  have hxy : x 0 ^ 4 + x 1 ^ 4 = RatFunc.X := by
    simpa [fermatQuarticTwist, sub_eq_zero] using hx
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let b0 := (x 0).denom.map (algebraMap K Ω)
  let b1 := (x 1).denom.map (algebraMap K Ω)
  have hb0 : b0 ≠ 0 := Polynomial.map_ne_zero (RatFunc.denom_ne_zero (x 0))
  have hb1 : b1 ≠ 0 := Polynomial.map_ne_zero (RatFunc.denom_ne_zero (x 1))
  have hinj : Function.Injective (algebraMap (Polynomial K) (RatFunc K)) :=
    IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hb0_map : algebraMap (Polynomial K) (RatFunc K) (x 0).denom ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (RatFunc.denom_ne_zero (x 0))
  have hb1_map : algebraMap (Polynomial K) (RatFunc K) (x 1).denom ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (RatFunc.denom_ne_zero (x 1))
  have hx0 : x 0 = algebraMap _ _ (x 0).num / algebraMap _ _ (x 0).denom :=
    (RatFunc.num_div_denom (x 0)).symm
  have hx1 : x 1 = algebraMap _ _ (x 1).num / algebraMap _ _ (x 1).denom :=
    (RatFunc.num_div_denom (x 1)).symm
  have hpoly_K_map :
      algebraMap (Polynomial K) (RatFunc K)
        (((x 0).num * (x 1).denom) ^ 4 + ((x 1).num * (x 0).denom) ^ 4) =
      algebraMap (Polynomial K) (RatFunc K)
        (Polynomial.X * ((x 0).denom * (x 1).denom) ^ 4) := by
    rw [hx0, hx1] at hxy
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X]
    have h40 : algebraMap (Polynomial K) (RatFunc K) (x 0).denom ^ 4 ≠ 0 := pow_ne_zero 4 hb0_map
    have h41 : algebraMap (Polynomial K) (RatFunc K) (x 1).denom ^ 4 ≠ 0 := pow_ne_zero 4 hb1_map
    field_simp [h40, h41] at hxy ⊢
    linear_combination hxy
  have hpoly_K := hinj hpoly_K_map
  have hpoly_Ω := congrArg (Polynomial.map (algebraMap K Ω)) hpoly_K
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X] at hpoly_Ω
  exact false_of_pow_four_add_eq_X_mul_pow_four (b0 * b1).natDegree rfl (mul_ne_zero hb0 hb1)
    hpoly_Ω

end FermatQuarticSharpness

/-- Over any algebraically closed field `K` of characteristic zero, *every* geometrically integral
regular proper curve over `K` admits a `RatFunc K`-rational point, yet `RatFunc K` is not `PAC`. -/
theorem forall_curve_rationalPoint_and_not_isPACField_ratFunc_of_isAlgClosed
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] :
    (∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint (RatFunc K))) ∧
      ¬ IsPACField (RatFunc K) :=
  ⟨fun C _ ↦ forall_curve_rationalPoint_of_isAlgClosed_base C, not_isPACField_ratFunc K⟩

/-- The rational function field `ℂ(t) = RatFunc ℂ` is not pseudo-algebraically closed. -/
theorem not_isPACField_ratFunc_complex : ¬ IsPACField (RatFunc ℂ) :=
  not_isPACField_ratFunc ℂ

/-- **Sharpness of `Algebra.IsAlgebraic K L` in the Fried–Jarden curve criterion**: for `K = ℂ`
and the purely transcendental extension `L = RatFunc ℂ`, *every* geometrically integral regular
proper curve over `ℂ` admits a `RatFunc ℂ`-rational point, yet `RatFunc ℂ` is not `PAC`. -/
theorem forall_curve_rationalPoint_and_not_isPACField_ratFunc_complex :
    (∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat ℂ)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of ℂ))],
      Nonempty ((C.toScheme ↘ Spec (.of ℂ)).RationalPoint (RatFunc ℂ))) ∧
      ¬ IsPACField (RatFunc ℂ) :=
  forall_curve_rationalPoint_and_not_isPACField_ratFunc_of_isAlgClosed ℂ

end AlgebraicGeometry
