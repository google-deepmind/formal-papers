module

public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import PaperLib.NumberTheory.NumberField.NormValuation
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Frobenius
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Katz Two-Torsion Parity Criteria and Mod-2 Galois Representation Witnesses

Criteria for the parity of local Frobenius traces of elliptic curves over number fields
(Katz's $m = 2$ criterion), together with concrete mod-$2$ irreducibility and isogeny sharpness
witnesses over $\mathbb{Q}$, proved under standard Lean axioms.

## Main declarations

- `WeierstrassCurve.even_frobeniusTrace_of_exists_twoTorsion`
- `WeierstrassCurve.exists_odd_frobeniusTrace_of_not_exists_twoTorsion`
- `WeierstrassCurve.even_frobeniusTrace_frey_one_neg_one_five`
- `WeierstrassCurve.not_isModPIrreducible_frey_two`
- `WeierstrassCurve.exists_isogenous_same_frobeniusTrace_not_areModPTorsionIso_two`

## References

* Narasimha Kumar, Satyabrat Sahoo, *On the solutions of $x^2= By^p+Cz^p$ and $2x^2= By^p+Cz^p$
  over totally real fields*, arXiv:2301.09263 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped NumberField Polynomial

universe u

namespace WeierstrassCurve

/-! ### 1. Katz `m = 2` Parity and Chebotarev Criteria -/

private lemma exists_twoTorsion_of_variableChange {K : Type u} [Field K] [DecidableEq K]
    {W W' : WeierstrassCurve K} (C : VariableChange K) (hC : C • W = W')
    (h2 : ∃ P : W.toAffine.Point, P ≠ 0 ∧ (2 : ℤ) • P = 0) :
    ∃ P' : W'.toAffine.Point, P' ≠ 0 ∧ (2 : ℤ) • P' = 0 := by
  classical
  subst hC; obtain ⟨P, hP0, hP2⟩ := h2
  let e := (Affine.Point.addEquivVariableChange W C).symm
  exact ⟨e P, fun h0 ↦ hP0 (e.injective (by simpa using h0)), by rw [← map_zsmul, hP2, map_zero]⟩

private lemma odd_natCard_of_two_ne_zero {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) : Odd (Nat.card F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hord : orderOf (-1 : Fˣ) = 2 := orderOf_eq_prime (by simp) fun h ↦ h2 (by
    have hv : (-1 : F) = 1 := by simpa using congrArg Units.val h
    linear_combination -hv)
  obtain ⟨k, hk⟩ := hord ▸ orderOf_dvd_natCard (-1 : Fˣ)
  have hpos : 0 < Nat.card F := Nat.card_pos
  have h1 : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
  exact ⟨k, by omega⟩

private lemma finite_residueField_atPrime {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) :=
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  Finite.of_equiv (𝓞 K ⧸ v.asIdeal) (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
    (Localization.AtPrime v.asIdeal)).toEquiv

private lemma isUnit_of_notMem_atPrime {K : Type u} [Field K]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {x : 𝓞 K} (hx : x ∉ v.asIdeal) :
    IsUnit (algebraMap (𝓞 K) (Localization.AtPrime v.asIdeal) x) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  exact fun h ↦ hx ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ v.asIdeal x).mp h)

private lemma isUnit_two_atPrime {K : Type u} [Field K]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    IsUnit (2 : Localization.AtPrime v.asIdeal) := by
  simpa only [map_ofNat] using isUnit_of_notMem_atPrime hv2

/-- **Katz $m = 2$ parity criterion (even case)**: if an elliptic curve `W` over a number field
`K` admits a $K$-rational point of order $2$, then at every prime $v \nmid 2$ of good reduction
for `W`, the local Frobenius trace $a_v(W)$ is even. -/
theorem even_frobeniusTrace_of_exists_twoTorsion
    {K : Type u} [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve K)
    [W.IsElliptic] (h2 : ∃ P : W.toAffine.Point, P ≠ 0 ∧ (2 : ℤ) • P = 0)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (hgood : (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal)) :
    Even (((W.minimal (Localization.AtPrime v.asIdeal)).reduction
      (Localization.AtPrime v.asIdeal)).frobeniusTrace) := by
  classical
  let R := Localization.AtPrime v.asIdeal
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal R
  obtain ⟨P, hP0, hP2⟩ := exists_twoTorsion_of_variableChange C hC h2
  have : (W.minimal R).IsElliptic := inferInstance
  cases P with
  | zero => exact absurd rfl hP0
  | some x₀ y₀ hns =>
    have hroot' := Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hns
      (by simpa [two_zsmul] using hP2)
    rw [Polynomial.IsRoot.def, eval_toPoly_twoTorsionPolynomial] at hroot'
    have hu2 : IsUnit (2 : R) := isUnit_two_atPrime hv2
    have hu4 : IsUnit (4 : R) := by rw [show (4 : R) = 2 * 2 by norm_num]; exact hu2.mul hu2
    let u4 : Rˣ := hu4.unit; let Wint := (W.minimal R).integralModel R
    let Qint : R[X] := Polynomial.X ^ 3 + Polynomial.C ((↑u4⁻¹ : R) * Wint.b₂) *
      Polynomial.X ^ 2 + Polynomial.C ((↑u4⁻¹ : R) * (2 * Wint.b₄)) * Polynomial.X +
      Polynomial.C ((↑u4⁻¹ : R) * Wint.b₆)
    have hb₂ : algebraMap R K Wint.b₂ = (W.minimal R).b₂ := integralModel_b₂_eq R (W.minimal R)
    have hb₄ : algebraMap R K Wint.b₄ = (W.minimal R).b₄ := integralModel_b₄_eq R (W.minimal R)
    have hb₆ : algebraMap R K Wint.b₆ = (W.minimal R).b₆ := integralModel_b₆_eq R (W.minimal R)
    have hQeval : Polynomial.eval₂ (algebraMap R K) x₀ Qint = 0 := by
      have hu4k : algebraMap R K (↑u4⁻¹ : R) * 4 = 1 := by
        rw [← map_ofNat (algebraMap R K) 4, show (4 : R) = (u4 : R) from rfl, ← map_mul,
          Units.inv_mul, map_one]
      simp only [Qint, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp only [map_mul, map_ofNat, hb₂, hb₄, hb₆]
      linear_combination (algebraMap R K ↑u4⁻¹) * hroot' - (x₀ ^ 3) * hu4k
    obtain ⟨x_int, hx_eq⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ⟨Qint, by dsimp [Qint]; monicity!, hQeval⟩
    have hroot_int : Wint.twoTorsionPolynomial.toPoly.IsRoot x_int := by
      apply IsFractionRing.injective R K; rw [map_zero, eval_toPoly_twoTorsionPolynomial]
      simpa only [map_add, map_mul, map_pow, map_ofNat, hx_eq, hb₂, hb₄, hb₆] using hroot'
    let res := IsLocalRing.residue R
    have hroot_res :
        ((W.minimal R).reduction R).twoTorsionPolynomial.toPoly.IsRoot (res x_int) := by
      have h0 := congrArg res (Polynomial.IsRoot.def.mp hroot_int)
      rw [map_zero, eval_toPoly_twoTorsionPolynomial] at h0
      rw [Polynomial.IsRoot.def, eval_toPoly_twoTorsionPolynomial]
      simp only [reduction, map_b₂, map_b₄, map_b₆]
      simpa only [map_add, map_mul, map_pow, map_ofNat] using h0
    have h2res : (2 : IsLocalRing.ResidueField R) ≠ 0 := (hu2.map res).ne_zero
    have : ((W.minimal R).reduction R).IsElliptic :=
      (hasGoodReduction_iff_isElliptic_reduction R).mp hgood
    obtain ⟨y_res, hns_res, hadd_res⟩ :=
      (Affine.Point.isRoot_twoTorsionPolynomial_iff (W := ((W.minimal R).reduction R).toAffine)
        ⟨h2res⟩ ((W.minimal R).reduction R).isUnit_Δ.ne_zero (res x_int)).mp hroot_res
    let P_res : ((W.minimal R).reduction R).toAffine.Point := .some (res x_int) y_res hns_res
    have : Finite (IsLocalRing.ResidueField R) := finite_residueField_atPrime v
    obtain ⟨k, hk⟩ := odd_natCard_of_two_ne_zero h2res
    have hord : addOrderOf P_res = 2 :=
      addOrderOf_eq_prime (by rw [two_nsmul]; exact hadd_res) (by simp [P_res])
    obtain ⟨m, hm⟩ := hord ▸ addOrderOf_dvd_natCard P_res
    rw [frobeniusTrace_eq_card_point, hk, hm]; exact ⟨(k : ℤ) + 1 - (m : ℤ), by push_cast; ring⟩

private lemma cubic_discr_eq_zero_of_repeated_root {F : Type*} [CommRing F] {c : Cubic F}
    {r s t : F} (hpoly : c.toPoly = (Polynomial.X - Polynomial.C r) *
      (Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C t)) (hrs : r = s) :
    c.discr = 0 := by
  subst hrs
  have hexp : c.toPoly = Polynomial.C 1 * Polynomial.X ^ 3 + Polynomial.C (-(2 * r + t)) *
      Polynomial.X ^ 2 + Polynomial.C (r * r + 2 * r * t) * Polynomial.X +
      Polynomial.C (-(r * r * t)) := by
    rw [hpoly]; simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul,
      Polynomial.C_ofNat, map_one, one_mul]; ring
  have hcoeff (k : ℕ) := congrArg (fun p : F[X] ↦ p.coeff k) hexp
  simp only [Cubic.toPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hcoeff
  rw [Cubic.discr, show c.a = 1 by have h := hcoeff 3; norm_num at h; exact h,
    show c.b = -(2 * r + t) by have h := hcoeff 2; norm_num at h; rw [h]; ring,
    show c.c = r * r + 2 * r * t by have h := hcoeff 1; norm_num at h; exact h,
    show c.d = -(r * r * t) by have h := hcoeff 0; norm_num at h; exact h]; ring

private lemma exists_num_den_ne_zero {K : Type u} [Field K] [NumberField K] (x : K) :
    ∃ a b : 𝓞 K, b ≠ 0 ∧ x = algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, hab.symm⟩

private lemma finite_prime_mem_ideal {K : Type u} [Field K] [NumberField K] {d : 𝓞 K}
    (hd : d ≠ 0) : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | d ∈ v.asIdeal}.Finite := by
  convert Ideal.finite_factors (mt Ideal.span_singleton_eq_bot.mp hd) using 1
  ext v; simp [Ideal.dvd_span_singleton]

private lemma isRoot_map_algEquiv {K L : Type*} [Field K] [Field L] [Algebra K L] {Q : K[X]}
    (σ : L ≃ₐ[K] L) {r : L} (hr : (Q.map (algebraMap K L)).IsRoot r) :
    (Q.map (algebraMap K L)).IsRoot (σ r) := by
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hr ⊢
  have hhom := congrArg σ.toRingHom hr
  rwa [Polynomial.hom_eval₂, show σ.toRingHom.comp (algebraMap K L) = algebraMap K L from
    RingHom.ext σ.commutes, map_zero] at hhom

private lemma localRingHom_comp_algebraMap {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (w : Ideal (𝓞 L)) [w.IsPrime] (hv : v.asIdeal = Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w) :
    (algebraMap (Localization.AtPrime w) L).comp
        (Localization.localRingHom v.asIdeal w (algebraMap (𝓞 K) (𝓞 L)) hv) =
      (algebraMap K L).comp (algebraMap (Localization.AtPrime v.asIdeal) K) := by
  refine IsLocalization.ringHom_ext v.asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)
  simp only [RingHom.comp_apply, Localization.localRingHom_to_map,
    ← IsScalarTower.algebraMap_apply (𝓞 L) (Localization.AtPrime w) L,
    ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
    ← IsScalarTower.algebraMap_apply (𝓞 K) (Localization.AtPrime v.asIdeal) K]
  exact IsScalarTower.algebraMap_apply (𝓞 K) K L a

private lemma orderThree_no_fixed_root {K L : Type*} [Field K] [Field L] [Algebra K L]
    {Q : K[X]} (hQ_deg : Q.natDegree = 3) (hQ_monic : Q.Monic) (hQ_sep : Q.Separable)
    (hsplit : (Q.map (algebraMap K L)).Splits) (hadj : Algebra.adjoin K (Q.rootSet L) = ⊤)
    {σ : L ≃ₐ[K] L} (hσ_ord : orderOf σ = 3) {r : L}
    (hr : (Q.map (algebraMap K L)).IsRoot r) : σ r ≠ r := by
  classical
  intro hσr
  let Rfin : Finset L := (Q.map (algebraMap K L)).roots.toFinset
  have hRfin_card : Rfin.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hQ_sep.map)),
      ← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map, hQ_deg]
  have hQ0 := Polynomial.map_ne_zero (f := algebraMap K L) hQ_monic.ne_zero
  have hr_mem : r ∈ Rfin := (Multiset.mem_toFinset).mpr ((Polynomial.mem_roots hQ0).mpr hr)
  obtain ⟨u, v, huv, hS_eq⟩ :=
    Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hr_mem, hRfin_card])
  have hσ_mem : ∀ x ∈ Rfin, σ x ∈ Rfin := fun x hx ↦ (Multiset.mem_toFinset).mpr
    ((Polynomial.mem_roots hQ0).mpr (isRoot_map_algEquiv σ
      ((Polynomial.mem_roots hQ0).mp (Multiset.mem_toFinset.mp hx))))
  have hσS : ∀ x ∈ Rfin.erase r, σ x ∈ Rfin.erase r := fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (σ.injective (h.trans hσr.symm)),
      hσ_mem x (Finset.mem_erase.mp hx).2⟩
  have hσ2_fix : ∀ x ∈ Rfin, (σ ^ 2) x = x := fun x hx ↦ by
    by_cases hxr : x = r
    · subst hxr; simp [pow_two, hσr]
    · have h0 := hS_eq ▸ Finset.mem_erase.mpr ⟨hxr, hx⟩
      have h1 := hS_eq ▸ hσS x (Finset.mem_erase.mpr ⟨hxr, hx⟩)
      have h2 := hS_eq ▸ hσS (σ x) (hσS x (Finset.mem_erase.mpr ⟨hxr, hx⟩))
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
      rcases h0 with rfl | rfl <;> rcases h1 with hσx | hσx <;>
        simp only [pow_two, AlgEquiv.mul_apply, hσx] <;> rw [hσx] at h2
      · exact h2.resolve_right fun h ↦ huv (σ.injective (hσx.trans h.symm))
      · exact h2.resolve_left fun h ↦ huv (σ.injective (h.trans hσx.symm))
  have hσ2_id : σ ^ 2 = 1 := AlgEquiv.ext fun z ↦ by
    have hz : z ∈ Algebra.adjoin K (Q.rootSet L) := hadj ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem w hw => exact hσ2_fix w (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ0).mpr (by
        simpa [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def] using
          (Polynomial.mem_rootSet.mp hw).2)))
    | algebraMap _ => simp
    | add _ _ _ _ ha hb => simp [map_add, ha, hb]
    | mul _ _ _ _ ha hb => simp [map_mul, ha, hb]
  have h2dvd3 : 3 ∣ 2 := hσ_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hσ2_id; norm_num at h2dvd3

private lemma no_twoTorsion_root_of_frob {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (W : WeierstrassCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (hW_int : IsIntegral (Localization.AtPrime v.asIdeal) W)
    (hW_min : IsMinimal (Localization.AtPrime v.asIdeal) W)
    (hWR_Δ : IsUnit (W.integralModel (Localization.AtPrime v.asIdeal)).Δ) (σ : L ≃ₐ[K] L)
    (w : Ideal (𝓞 L)) [w.IsPrime] [w.LiesOver v.asIdeal] (hFrob : IsArithFrobAt (𝓞 K) σ w)
    (hsplit : ((⟨1, W.b₂, 8 * W.b₄, 16 * W.b₆⟩ : Cubic K).toPoly.map (algebraMap K L)).Splits)
    (hσ_no_fix : ∀ r : L,
      ((⟨1, W.b₂, 8 * W.b₄, 16 * W.b₆⟩ : Cubic K).toPoly.map (algebraMap K L)).IsRoot r → σ r ≠ r)
    (x_res : IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))
    (hx_res :
      (W.reduction (Localization.AtPrime v.asIdeal)).twoTorsionPolynomial.toPoly.IsRoot x_res) :
    False := by
  classical
  let R := Localization.AtPrime v.asIdeal; let S := Localization.AtPrime w
  have hv_over : v.asIdeal = Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w := Ideal.LiesOver.over.symm
  let _ : Algebra R S :=
    (Localization.localRingHom v.asIdeal w (algebraMap (𝓞 K) (𝓞 L)) hv_over).toAlgebra
  have hRS : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K) :=
    localRingHom_comp_algebraMap v w hv_over
  let Q : K[X] := (⟨1, W.b₂, 8 * W.b₄, 16 * W.b₆⟩ : Cubic K).toPoly
  have hQ_monic : Q.Monic := by dsimp only [Q, Cubic.toPoly]; monicity!
  have hQ_deg : Q.natDegree = 3 := by dsimp only [Q, Cubic.toPoly]; compute_degree!
  let Wint := W.integralModel R
  let cint : Cubic R := ⟨1, Wint.b₂, 8 * Wint.b₄, 16 * Wint.b₆⟩; let Qint : R[X] := cint.toPoly
  have hQint_map : Qint.map (algebraMap R K) = Q := by
    have hb₂ : algebraMap R K Wint.b₂ = W.b₂ := integralModel_b₂_eq R W
    have hb₄ : algebraMap R K (8 * Wint.b₄) = 8 * W.b₄ := by
      rw [map_mul, map_ofNat, integralModel_b₄_eq]
    have hb₆ : algebraMap R K (16 * Wint.b₆) = 16 * W.b₆ := by
      rw [map_mul, map_ofNat, integralModel_b₆_eq]
    dsimp only [Qint, cint, Q, Cubic.toPoly]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, hb₂, hb₄, hb₆]; simp only [map_one]
  have hQint_monic : Qint.Monic := by dsimp only [Qint, cint, Cubic.toPoly]; monicity!
  have hQ_prod : Q.map (algebraMap K L) =
      ((Q.map (algebraMap K L)).roots.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod := by
    simpa [(hQ_monic.map _).leadingCoeff] using hsplit.eq_prod_roots
  let _ : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have _ : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq' hRS.symm
  have hroots_int : ∀ α ∈ (Q.map (algebraMap K L)).roots, ∃ αS : S, algebraMap S L αS = α := by
    intro α hα
    have hα_root := (Polynomial.mem_roots (Polynomial.map_ne_zero hQ_monic.ne_zero)).mp hα
    have hα_int : _root_.IsIntegral R α := ⟨Qint, hQint_monic, by
      rw [← hQint_map, Polynomial.map_map, ← hRS, ← Polynomial.map_map,
        Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_map] at hα_root
      change Qint.eval₂ ((algebraMap S L).comp (algebraMap R S)) α = 0 at hα_root
      rwa [hRS] at hα_root⟩
    exact IsIntegrallyClosed.isIntegral_iff.mp (hα_int.tower_top : _root_.IsIntegral S α)
  obtain ⟨r₁, r₂, r₃, hr_eq⟩ := Multiset.card_eq_three.mp
    (by rw [← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map, hQ_deg])
  obtain ⟨s₁, hs₁⟩ := hroots_int r₁ (hr_eq ▸ by simp)
  obtain ⟨s₂, hs₂⟩ := hroots_int r₂ (hr_eq ▸ by simp)
  obtain ⟨s₃, hs₃⟩ := hroots_int r₃ (hr_eq ▸ by simp)
  have hQ_S : Qint.map (algebraMap R S) = (Polynomial.X - Polynomial.C s₁) *
      (Polynomial.X - Polynomial.C s₂) * (Polynomial.X - Polynomial.C s₃) := by
    apply Polynomial.map_injective (algebraMap S L) (IsFractionRing.injective S L)
    rw [Polynomial.map_map, hRS, ← Polynomial.map_map, hQint_map, hQ_prod, hr_eq]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      hs₁, hs₂, hs₃, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]; ring
  let qS := Ideal.Quotient.mk (IsLocalRing.maximalIdeal S)
  have hy_Q : (Qint.map (IsLocalRing.residue R)).IsRoot (4 * x_res) := by
    have hx' := hx_res; rw [Polynomial.IsRoot.def, eval_toPoly_twoTorsionPolynomial] at hx'
    have hb₂ : IsLocalRing.residue R Wint.b₂ = (W.reduction R).b₂ := by rw [reduction, map_b₂]
    have hb₄ : IsLocalRing.residue R Wint.b₄ = (W.reduction R).b₄ := by rw [reduction, map_b₄]
    have hb₆ : IsLocalRing.residue R Wint.b₆ = (W.reduction R).b₆ := by rw [reduction, map_b₆]
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    simp only [Qint, cint, Cubic.toPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
    simp only [map_one, map_mul, map_ofNat, hb₂, hb₄, hb₆]; linear_combination 16 * hx'
  obtain ⟨y_int, hy_int⟩ := IsLocalRing.residue_surjective (4 * x_res)
  have : IsLocalHom (algebraMap R S) := Localization.isLocalHom_localRingHom v.asIdeal w _ hv_over
  have hy_S : algebraMap R S (Qint.eval y_int) ∈ IsLocalRing.maximalIdeal S := by
    rw [← Ideal.mem_comap, IsLocalRing.maximalIdeal_comap, ← IsLocalRing.residue_eq_zero_iff,
      ← Polynomial.eval₂_hom, hy_int]
    simpa [Polynomial.IsRoot.def, Polynomial.eval_map] using hy_Q
  have hy_QS : qS (algebraMap R S y_int) = qS s₁ ∨ qS (algebraMap R S y_int) = qS s₂ ∨
      qS (algebraMap R S y_int) = qS s₃ := by
    have h0 : ((Qint.map (algebraMap R S)).map qS).eval (qS (algebraMap R S y_int)) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_map]
      change Qint.eval₂ (qS.comp (algebraMap R S)) ((qS.comp (algebraMap R S)) y_int) = 0
      rw [Polynomial.eval₂_hom]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hy_S
    rw [hQ_S] at h0
    simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero, or_assoc] using h0
  let H : 𝓞 L →ₐ[𝓞 K] 𝓞 L := MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ
  have hH_frob : H.IsArithFrobAt w := hFrob; let φS := hH_frob.localize
  have hφS_frob : φS.IsArithFrobAt (IsLocalRing.maximalIdeal S) := hH_frob.isArithFrobAt_localize
  have hφS_fix : ∀ z : R, φS (algebraMap R S z) = algebraMap R S z := fun z ↦ by
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq v.asIdeal.primeCompl z
    have hloc (x : 𝓞 K) : algebraMap R S (algebraMap (𝓞 K) R x) = algebraMap (𝓞 K) S x :=
      (Localization.localRingHom_to_map v.asIdeal w _ hv_over x).trans
        (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) S x).symm
    have hmul := congrArg (algebraMap R S) (IsLocalization.mk'_spec' R a b)
    rw [map_mul, hloc, hloc] at hmul
    have hφ := congrArg φS hmul; rw [map_mul, AlgHom.commutes, AlgHom.commutes] at hφ
    exact mul_left_cancel₀ (fun h0 ↦
      (nonZeroDivisors.ne_zero (Ideal.primeCompl_le_nonZeroDivisors v.asIdeal b.property))
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L) (FaithfulSMul.algebraMap_injective
          (𝓞 L) S (by simpa [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) S] using h0))))
      (hφ.trans hmul.symm)
  have hφS_L : ∀ s : S, algebraMap S L (φS s) = σ (algebraMap S L s) := fun s ↦ by
    obtain ⟨x, t, rfl⟩ := IsLocalization.exists_mk'_eq w.primeCompl s
    have hmul : algebraMap (𝓞 L) S (t : 𝓞 L) * IsLocalization.mk' S x t =
        algebraMap (𝓞 L) S x := IsLocalization.mk'_spec' S x t
    have hφ := congrArg (fun z ↦ algebraMap S L (φS z)) hmul
    rw [map_mul, map_mul, hH_frob.localize_algebraMap, hH_frob.localize_algebraMap,
      ← IsScalarTower.algebraMap_apply (𝓞 L) S L, ← IsScalarTower.algebraMap_apply (𝓞 L) S L]
      at hφ
    have hσ := congrArg (fun z ↦ σ (algebraMap S L z)) hmul
    rw [map_mul, map_mul, ← IsScalarTower.algebraMap_apply (𝓞 L) S L,
      ← IsScalarTower.algebraMap_apply (𝓞 L) S L] at hσ
    exact mul_left_cancel₀ (fun h0 ↦
      (nonZeroDivisors.ne_zero (Ideal.primeCompl_le_nonZeroDivisors w t.property))
        (FaithfulSMul.algebraMap_injective (𝓞 L) L
          (σ.injective (h0.trans (map_zero σ).symm))))
      (hφ.trans hσ.symm)
  have hσ_mem {r} (hr : r ∈ ({r₁, r₂, r₃} : Multiset L)) :
      (Q.map (algebraMap K L)).IsRoot r ∧ (σ r = r₁ ∨ σ r = r₂ ∨ σ r = r₃) := by
    have hrt := (Polynomial.mem_roots (Polynomial.map_ne_zero hQ_monic.ne_zero)).mp (hr_eq ▸ hr)
    have hmem := (Polynomial.mem_roots (Polynomial.map_ne_zero hQ_monic.ne_zero)).mpr
      (isRoot_map_algEquiv σ hrt)
    rw [hr_eq] at hmem; exact ⟨hrt, by simpa [or_assoc] using hmem⟩
  have hstep {a b c : L} {sa sb sc : S} (ha : (Q.map (algebraMap K L)).IsRoot a)
      (hsa : algebraMap S L sa = a) (hsb : algebraMap S L sb = b) (hsc : algebraMap S L sc = c)
      (hres : qS (algebraMap R S y_int) = qS sa) (hmem : σ a = a ∨ σ a = b ∨ σ a = c) :
      qS sa = qS sb ∨ qS sa = qS sc := by
    have heq : qS (φS sa) = qS sa := by
      rw [← AlgHom.IsArithFrobAt.restrict_mk hφS_frob sa, ← hres,
        AlgHom.IsArithFrobAt.restrict_mk hφS_frob, hφS_fix y_int]
    rcases hmem with haa | hab | hac
    · exact absurd haa (hσ_no_fix a ha)
    · exact Or.inl (heq.symm.trans (congrArg qS (IsFractionRing.injective S L
        (by rw [hφS_L, hsa, hsb, hab]))))
    · exact Or.inr (heq.symm.trans (congrArg qS (IsFractionRing.injective S L
        (by rw [hφS_L, hsa, hsc, hac]))))
  have hrep_root : qS s₁ = qS s₂ ∨ qS s₁ = qS s₃ ∨ qS s₂ = qS s₃ := by
    rcases hy_QS with h | h | h
    · obtain ⟨hr1, hm1⟩ := hσ_mem (r := r₁) (by simp)
      have := hstep hr1 hs₁ hs₂ hs₃ h hm1; tauto
    · obtain ⟨hr2, hm2⟩ := hσ_mem (r := r₂) (by simp)
      have := hstep hr2 hs₂ hs₁ hs₃ h (by tauto); tauto
    · obtain ⟨hr3, hm3⟩ := hσ_mem (r := r₃) (by simp)
      have := hstep hr3 hs₃ hs₁ hs₂ h (by tauto); tauto
  let fRS : R →+* S ⧸ IsLocalRing.maximalIdeal S := qS.comp (algebraMap R S)
  have hpoly_fRS : (cint.map fRS).toPoly = (Polynomial.X - Polynomial.C (qS s₁)) *
      (Polynomial.X - Polynomial.C (qS s₂)) * (Polynomial.X - Polynomial.C (qS s₃)) := by
    have h1 : (cint.map fRS).toPoly = (Qint.map (algebraMap R S)).map qS := by
      rw [Polynomial.map_map]; dsimp only [cint, Qint, Cubic.toPoly, Cubic.map, fRS]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_pow, Polynomial.map_one, map_one, RingHom.comp_apply]
    rw [h1, hQ_S]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hdiscr_zero : (cint.map fRS).discr = 0 := by
    rcases hrep_root with h12 | h13 | h23
    · exact cubic_discr_eq_zero_of_repeated_root hpoly_fRS h12
    · exact cubic_discr_eq_zero_of_repeated_root (t := qS s₂)
        (by rw [hpoly_fRS, mul_right_comm]) h13
    · exact cubic_discr_eq_zero_of_repeated_root (t := qS s₁) (by rw [hpoly_fRS]; ring) h23
  have hdiscr_eq : (cint.map fRS).discr = fRS (256 * Wint.Δ) := by
    have h2tp : cint.discr = 256 * Wint.Δ := by
      have h2t : cint.discr = 16 * Wint.twoTorsionPolynomial.discr := by
        simp only [cint, twoTorsionPolynomial, Cubic.discr]; ring
      rw [h2t, Wint.twoTorsionPolynomial_discr]; ring
    rw [← h2tp]; simp only [Cubic.map, Cubic.discr, map_mul, map_sub, map_add, map_pow, map_ofNat]
  have hunit_discr : IsUnit (256 * Wint.Δ) := by
    rw [show (256 : R) = 2 ^ 8 by norm_num]; exact ((isUnit_two_atPrime hv2).pow 8).mul hWR_Δ
  exact (hunit_discr.map fRS).ne_zero (hdiscr_eq.symm.trans hdiscr_zero)

/-- **Katz $m = 2$ Chebotarev criterion (odd case)**: if an elliptic curve `W` over a number
field `K` has no $K$-rational point of order $2$, then outside any finite set `Bad` of primes
there exists a prime $v \notin \mathrm{Bad}$ with $v \nmid 2$ where `W` has good reduction and
odd Frobenius trace $a_v(W)$. -/
theorem exists_odd_frobeniusTrace_of_not_exists_twoTorsion
    {K : Type u} [Field K] [DecidableEq K] [NumberField K] (W : WeierstrassCurve K)
    [W.IsElliptic] (hno : ¬ ∃ P : W.toAffine.Point, P ≠ 0 ∧ (2 : ℤ) • P = 0)
    (Bad : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v ∉ Bad ∧ (2 : 𝓞 K) ∉ v.asIdeal ∧
      (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal) ∧
      Odd (((W.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace) := by
  classical
  let c : Cubic K := ⟨1, W.b₂, 8 * W.b₄, 16 * W.b₆⟩; let Q : K[X] := c.toPoly
  have hQ_no_root : ∀ y : K, ¬ Q.IsRoot y := fun y hy ↦ by
    have h16 : Q.eval (4 * (y / 4)) = 16 * W.twoTorsionPolynomial.toPoly.eval (y / 4) := by
      rw [eval_toPoly_twoTorsionPolynomial]
      simp only [Q, c, Cubic.toPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]; ring
    rw [show 4 * (y / 4) = y by ring, hy] at h16
    obtain ⟨yP, hns, hadd⟩ := (Affine.Point.isRoot_twoTorsionPolynomial_iff (W := W.toAffine)
      ⟨by norm_num⟩ W.isUnit_Δ.ne_zero (y / 4)).mp
      (mul_eq_zero.mp h16.symm |>.resolve_left (by norm_num))
    exact hno ⟨.some (y / 4) yP hns, by simp, by simpa [two_zsmul] using hadd⟩
  have hQ_monic : Q.Monic := by dsimp only [Q, c, Cubic.toPoly]; monicity!
  have hQ_deg : Q.natDegree = 3 := by dsimp only [Q, c, Cubic.toPoly]; compute_degree!
  have hQ_irred : Irreducible Q :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hQ_deg]; decide) hQ_no_root
  let L := Q.SplittingField
  have : FiniteDimensional ℚ L := Module.Finite.trans K L; have : NumberField L := {}
  have hQ_sep : Q.Separable := hQ_irred.separable
  have : IsGalois K L := IsGalois.of_separable_splitting_field hQ_sep
  have hsplit : (Q.map (algebraMap K L)).Splits := Polynomial.SplittingField.splits Q
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  have h3dvd : 3 ∣ Fintype.card (L ≃ₐ[K] L) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    obtain ⟨α, hα⟩ := hsplit.exists_eval_eq_zero (by
      rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg]; decide)
    have hα_aeval : Polynomial.aeval α Q = 0 := by
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
    have hfinKα : Module.finrank K (IntermediateField.adjoin K ({α} : Set L)) = 3 := by
      rw [IntermediateField.adjoin.finrank
        ⟨Q, hQ_monic, by rwa [Polynomial.aeval_def] at hα_aeval⟩,
        (minpoly.eq_of_irreducible_of_monic hQ_irred hα_aeval hQ_monic).symm, hQ_deg]
    rw [← Module.finrank_mul_finrank K (IntermediateField.adjoin K ({α} : Set L)) L, hfinKα]
    exact dvd_mul_right 3 _
  obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  have hσ_no_fix : ∀ r : L, (Q.map (algebraMap K L)).IsRoot r → σ r ≠ r := fun r hr ↦
    orderThree_no_fixed_root hQ_deg hQ_monic hQ_sep hsplit
      (Polynomial.SplittingField.adjoin_rootSet (f := Q)) hσ_ord hr
  obtain ⟨n1, d1, hd1, ha1⟩ := exists_num_den_ne_zero W.a₁
  obtain ⟨n2, d2, hd2, ha2⟩ := exists_num_den_ne_zero W.a₂
  obtain ⟨n3, d3, hd3, ha3⟩ := exists_num_den_ne_zero W.a₃
  obtain ⟨n4, d4, hd4, ha4⟩ := exists_num_den_ne_zero W.a₄
  obtain ⟨n6, d6, hd6, ha6⟩ := exists_num_den_ne_zero W.a₆
  obtain ⟨cΔ, dΔ, hdΔ, hΔeq⟩ := exists_num_den_ne_zero W.Δ
  have hcΔ : cΔ ≠ 0 := fun h0 ↦ W.isUnit_Δ.ne_zero (by simp [hΔeq, h0])
  let D : 𝓞 K := 2 * d1 * d2 * d3 * d4 * d6 * dΔ * cΔ
  have hD : D ≠ 0 := by simp [D, hd1, hd2, hd3, hd4, hd6, hdΔ, hcΔ]
  obtain ⟨v, hv_cheb, hv_not_bad⟩ :=
    ((NumberField.Chebotarev.infinite_frobeniusPrimeSet K L (ConjClasses.mk σ)).sdiff
      (Bad.finite_toSet.union (finite_prime_mem_ideal hD))).nonempty
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or] at hv_not_bad
  obtain ⟨hvBad, hvD⟩ := hv_not_bad
  have hvnd {x : 𝓞 K} (hx : x ∣ D) : x ∉ v.asIdeal := fun h ↦ hvD (v.asIdeal.mem_of_dvd hx h)
  have hv2 : (2 : 𝓞 K) ∉ v.asIdeal :=
    hvnd ⟨d1 * d2 * d3 * d4 * d6 * dΔ * cΔ, by simp only [D]; ring⟩
  let R := Localization.AtPrime v.asIdeal
  let mkR (n d : 𝓞 K) (hd : d ∉ v.asIdeal) : R :=
    algebraMap (𝓞 K) R n * (↑((isUnit_of_notMem_atPrime hd).unit⁻¹) : R)
  have hmkR (n d : 𝓞 K) (hd : d ∉ v.asIdeal) :
      algebraMap R K (mkR n d hd) = algebraMap (𝓞 K) K n / algebraMap (𝓞 K) K d := by
    have hdk : algebraMap (𝓞 K) K d ≠ 0 := fun h0 ↦ hd (by
      rw [← map_zero (algebraMap (𝓞 K) K)] at h0
      rw [FaithfulSMul.algebraMap_injective (𝓞 K) K h0]; exact v.asIdeal.zero_mem)
    dsimp only [mkR]
    rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) R K, eq_div_iff hdk, mul_assoc,
      IsScalarTower.algebraMap_apply (𝓞 K) R K d, ← map_mul,
      show (↑((isUnit_of_notMem_atPrime hd).unit⁻¹) : R) * algebraMap (𝓞 K) R d = 1 from
        (isUnit_of_notMem_atPrime hd).unit.inv_mul, map_one, mul_one]
  have hvd1 : d1 ∉ v.asIdeal := hvnd ⟨2 * d2 * d3 * d4 * d6 * dΔ * cΔ, by dsimp [D]; ring⟩
  have hvd2 : d2 ∉ v.asIdeal := hvnd ⟨2 * d1 * d3 * d4 * d6 * dΔ * cΔ, by dsimp [D]; ring⟩
  have hvd3 : d3 ∉ v.asIdeal := hvnd ⟨2 * d1 * d2 * d4 * d6 * dΔ * cΔ, by dsimp [D]; ring⟩
  have hvd4 : d4 ∉ v.asIdeal := hvnd ⟨2 * d1 * d2 * d3 * d6 * dΔ * cΔ, by dsimp [D]; ring⟩
  have hvd6 : d6 ∉ v.asIdeal := hvnd ⟨2 * d1 * d2 * d3 * d4 * dΔ * cΔ, by dsimp [D]; ring⟩
  have hvdΔ : dΔ ∉ v.asIdeal := hvnd ⟨2 * d1 * d2 * d3 * d4 * d6 * cΔ, by dsimp [D]; ring⟩
  have hvcΔ : cΔ ∉ v.asIdeal := hvnd ⟨2 * d1 * d2 * d3 * d4 * d6 * dΔ, by dsimp [D]; ring⟩
  let WR : WeierstrassCurve R :=
    ⟨mkR n1 d1 hvd1, mkR n2 d2 hvd2, mkR n3 d3 hvd3, mkR n4 d4 hvd4, mkR n6 d6 hvd6⟩
  have hWR_base : WR.baseChange K = W := by
    ext <;> simp only [baseChange, WR, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
    · exact (hmkR n1 d1 hvd1).trans ha1.symm
    · exact (hmkR n2 d2 hvd2).trans ha2.symm
    · exact (hmkR n3 d3 hvd3).trans ha3.symm
    · exact (hmkR n4 d4 hvd4).trans ha4.symm
    · exact (hmkR n6 d6 hvd6).trans ha6.symm
  have hWR_Δ_unit : IsUnit WR.Δ := by
    have hΔR : WR.Δ = mkR cΔ dΔ hvdΔ := IsFractionRing.injective R K (by
      rw [← map_Δ]; change (WR.baseChange K).Δ = _; rw [hWR_base, hΔeq, hmkR cΔ dΔ hvdΔ])
    rw [hΔR]
    exact (isUnit_of_notMem_atPrime hvcΔ).mul ((isUnit_of_notMem_atPrime hvdΔ).unit⁻¹).isUnit
  have hW_int : IsIntegral R W := ⟨⟨WR, hWR_base.symm⟩⟩
  have hW_min : IsMinimal R W :=
    hWR_base ▸ isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄ R WR (Or.inl hWR_Δ_unit)
  have hWint_eq : W.integralModel R = WR := integralModel_eq_of_baseChange_eq hWR_base
  have hW_good : W.HasGoodReduction R :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ R W).mpr (hWint_eq ▸ hWR_Δ_unit)
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal R
  obtain ⟨Cres, hCres⟩ := exists_smul_reduction_eq_of_isMinimal_smul R C hC
  refine ⟨v, hvBad, hv2, hW_good.hasGoodReduction_minimal, ?_⟩
  rw [← hCres, variableChange_frobeniusTrace]
  obtain ⟨⟨w, _, _⟩, hFrob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_cheb
  have h2res : (2 : IsLocalRing.ResidueField R) ≠ 0 :=
    ((isUnit_two_atPrime hv2).map (IsLocalRing.residue R)).ne_zero
  have : (W.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hW_good
  have hno_res_2tor : ∀ P : (W.reduction R).toAffine.Point, ¬ (P ≠ 0 ∧ (2 : ℕ) • P = 0) := by
    rintro P ⟨hP0, hP2⟩; cases P with
    | zero => exact hP0 rfl
    | some x_res y_res hns_res =>
      exact no_twoTorsion_root_of_frob W v hv2 hW_int hW_min (hWint_eq ▸ hWR_Δ_unit) σ w hFrob
        hsplit hσ_no_fix x_res (Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hns_res
          (by simpa [two_nsmul] using hP2))
  have : Finite (IsLocalRing.ResidueField R) := finite_residueField_atPrime v
  have hodd_pts : Odd (Nat.card (W.reduction R).toAffine.Point) := by
    rw [← Nat.not_even_iff_odd]; rintro ⟨m, hm⟩
    have : Finite (WithZero {p : IsLocalRing.ResidueField R × IsLocalRing.ResidueField R //
        (W.reduction R).toAffine.Equation p.1 p.2}) := inferInstanceAs (Finite (Option _))
    have : Finite (W.reduction R).toAffine.Point :=
      Finite.of_equiv _ (W.reduction R).toAffine.pointEquiv.symm
    let eM : Multiplicative (W.reduction R).toAffine.Point ≃ (W.reduction R).toAffine.Point :=
      ⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have : Finite (Multiplicative (W.reduction R).toAffine.Point) := Finite.of_equiv _ eM.symm
    let _ : Fintype (Multiplicative (W.reduction R).toAffine.Point) := Fintype.ofFinite _
    obtain ⟨P, hP⟩ := exists_prime_orderOf_dvd_card
      (G := Multiplicative (W.reduction R).toAffine.Point) 2
      (by rw [← Nat.card_eq_fintype_card, Nat.card_congr eM]; exact ⟨m, by omega⟩)
    exact hno_res_2tor P.toAdd ⟨fun h0 ↦ by
      have : P = 1 := Multiplicative.toAdd.injective (by simpa using h0); simp [this] at hP,
      Multiplicative.ofAdd.injective (by simpa [ofAdd_nsmul] using (hP ▸ pow_orderOf_eq_one P))⟩
  obtain ⟨k, hk⟩ := odd_natCard_of_two_ne_zero h2res; obtain ⟨m, hm⟩ := hodd_pts
  rw [frobeniusTrace_eq_card_point, hk, hm]; exact ⟨(k : ℤ) - (m : ℤ), by push_cast; ring⟩

/-! ### 2. Concrete Witnesses and Sharpness Counterexamples -/

private lemma isElliptic_frey_one_neg_one {K : Type*} [Field K] [CharZero K] :
    (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve K).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num [Δ, b₂, b₄, b₆, b₈])⟩

private lemma frey_zero_zero_nonsingular {K F : Type*} [Field K] [Field F] [Algebra K F] :
    ((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve K)⁄F).toAffine.Nonsingular (0 : F) 0 := by
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  simp [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]

private lemma frey_zero_zero_twoTorsion {K F : Type*} [Field K] [Field F] [DecidableEq F]
    [Algebra K F] :
    (2 : ℤ) • (Affine.Point.some (0 : F) 0 (frey_zero_zero_nonsingular (K := K))) = 0 := by
  rw [two_zsmul, ← eq_neg_iff_add_eq_zero, Affine.Point.neg_some]
  simp [Affine.negY, baseChange, map_a₁, map_a₃]

/-- **Base-case witness for Katz parity**: the Frey curve $y^2 = x^3 - x$ over $\mathbb{Q}$ has
even Frobenius trace at $v = 5$. -/
theorem even_frobeniusTrace_frey_one_neg_one_five :
    ∃ v ∈ NumberField.primesOverNat ℚ 5,
      Even ((((⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ).minimal
        (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace) := by
  have : Fact (5 : ℕ).Prime := ⟨by decide⟩
  obtain ⟨v, hv⟩ := NumberField.nonempty_primesOverNat ℚ 5; refine ⟨v, hv, ?_⟩
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have : E.IsElliptic := isElliptic_frey_one_neg_one
  have hv2 : (2 : 𝓞 ℚ) ∉ v.asIdeal := fun h2m ↦ by
    have h5 : (5 : 𝓞 ℚ) ∈ v.asIdeal := by
      simpa [Ideal.mem_under] using ((NumberField.mem_primesOverNat_iff.mp hv).over ▸
        Ideal.subset_span rfl : ((5 : ℕ) : ℤ) ∈ Ideal.under ℤ v.asIdeal)
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal (by
      rw [show (1 : 𝓞 ℚ) = 5 - 2 * 2 by ring]
      exact v.asIdeal.sub_mem h5 (v.asIdeal.mul_mem_right 2 h2m)) isUnit_one)
  have hgood : (E.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal) := by
    let R := Localization.AtPrime v.asIdeal
    have : IsIntegral R E := ⟨⟨0, 0, 0, -1, 0⟩, by ext <;> simp [E]⟩
    have hΔ : (E.integralModel R).Δ = (2 : R) ^ 6 := IsFractionRing.injective R ℚ (by
      rw [E.integralModel_Δ_eq R, map_pow, map_ofNat]; norm_num [E, Δ, b₂, b₄, b₆, b₈])
    exact ((hasGoodReduction_iff_isUnit_integralModel_Δ R E).mpr
      (hΔ ▸ (isUnit_two_atPrime hv2).pow 6)).hasGoodReduction_minimal
  have hns : E.toAffine.Nonsingular (0 : ℚ) 0 := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]; norm_num [E]
  let P₀ : E.toAffine.Point := .some 0 0 hns
  have h2P₀ : (2 : ℤ) • P₀ = 0 := by
    rw [two_zsmul, ← eq_neg_iff_add_eq_zero, Affine.Point.neg_some]; simp [P₀, Affine.negY, E]
  exact E.even_frobeniusTrace_of_exists_twoTorsion ⟨P₀, by simp [P₀], h2P₀⟩ hv2 hgood

private lemma natCard_torsionPoints_prime {F : Type*} [Field F] [CharZero F]
    [DecidableEq (AlgebraicClosure F)] (V : WeierstrassCurve F) [V.IsElliptic]
    {p : ℕ} (hp : p ≠ 0) : Nat.card (V.torsionPoints F p) = p ^ 2 := by
  convert (V⁄(AlgebraicClosure F)).natCard_torsionBy (n := (p : ℤ)) (by exact_mod_cast hp)
  exact (Int.natAbs_natCast p).symm

/-- **Sharpness counterexample at $p = 2$**: over any characteristic-zero field $K$, the elliptic
curve $y^2 = x^3 - x$ has reducible mod-$2$ Galois representation because $(0, 0)$ is a
$K$-rational $2$-torsion point, showing `5 ≤ p` cannot be dropped in mod-$p$ irreducibility. -/
theorem not_isModPIrreducible_frey_two (K : Type*) [Field K] [CharZero K]
    [DecidableEq (AlgebraicClosure K)] :
    ¬ (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve K).IsModPIrreducible K 2 := by
  intro hirr; rw [isModPIrreducible_iff] at hirr
  let E : WeierstrassCurve K := ⟨0, 0, 0, -1, 0⟩; let Kbar := AlgebraicClosure K
  have : E.IsElliptic := isElliptic_frey_one_neg_one
  let P0 : (E⁄Kbar).toAffine.Point := .some (0 : Kbar) 0 (frey_zero_zero_nonsingular (K := K))
  let P : E.torsionPoints K 2 := ⟨P0, AddSubgroup.torsionBy.nsmul_iff.mpr
    (by rw [← natCast_zsmul]; exact frey_zero_zero_twoTorsion (K := K) (F := Kbar))⟩
  have hPne : P ≠ 0 := fun h0 ↦ by have := congrArg Subtype.val h0; simp [P, P0] at this
  let H : AddSubgroup (E.torsionPoints K 2) := AddSubgroup.zmultiples P
  have hHinv : ∀ σ : Field.absoluteGaloisGroup K,
      ∀ Q ∈ H, Multiplicative.toAdd (E.modPGaloisRep K 2 σ) Q ∈ H := fun σ Q hQ ↦ by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ
    have hPfix : Multiplicative.toAdd (E.modPGaloisRep K 2 σ) P = P := Subtype.ext (by
      rw [coe_modPGaloisRep_apply]; simp [P, P0, Affine.Point.map_some])
    rw [map_zsmul, hPfix]; exact AddSubgroup.zsmul_mem H (AddSubgroup.mem_zmultiples P) k
  rcases hirr H hHinv with hbot | htop
  · exact hPne ((AddSubgroup.eq_bot_iff_forall H).mp hbot P (AddSubgroup.mem_zmultiples P))
  · have hcardE : Nat.card (E.torsionPoints K 2) = 4 := by
      simpa using natCard_torsionPoints_prime E (p := 2) (by decide)
    have hsurj : Function.Surjective (fun k : Fin 2 ↦ (⟨(k : ℤ) • P,
        AddSubgroup.zsmul_mem H (AddSubgroup.mem_zmultiples P) _⟩ : H)) := by
      rintro ⟨Q, hQ⟩; obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ
      refine ⟨⟨(k % 2).toNat, by omega⟩, Subtype.ext ?_⟩
      have h2P : (2 : ℤ) • P = 0 := Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
      dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
      conv_rhs => rw [(Int.mul_ediv_add_emod k 2).symm]
      rw [add_zsmul, mul_zsmul, zsmul_comm, h2P, zsmul_zero, zero_add]
    have hle : Nat.card H ≤ 2 := by simpa using Nat.card_le_card_of_surjective _ hsurj
    have htop_card : Nat.card H = Nat.card (E.torsionPoints K 2) := by
      rw [htop]; exact Nat.card_congr (Equiv.Set.univ (E.torsionPoints K 2))
    omega

private lemma frobeniusTrace_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [Finite F₁] [Finite F₂] (W : WeierstrassCurve F₁) (e : F₁ ≃+* F₂) :
    (W.map e.toRingHom).frobeniusTrace = W.frobeniusTrace := by
  rw [frobeniusTrace_def, frobeniusTrace_def, pointCount_def, pointCount_def]
  have hcardF : Nat.card F₂ = Nat.card F₁ := Nat.card_congr e.symm.toEquiv
  have hcardEq : Nat.card {p : F₂ × F₂ // (W.map e.toRingHom).toAffine.Equation p.1 p.2} =
      Nat.card {p : F₁ × F₁ // W.toAffine.Equation p.1 p.2} := by
    refine Nat.card_congr ⟨fun p ↦ ⟨(e.symm p.val.1, e.symm p.val.2), ?_⟩,
      fun p ↦ ⟨(e p.val.1, e p.val.2), ?_⟩, fun ⟨⟨x, y⟩, _⟩ ↦ by simp, fun ⟨⟨x, y⟩, _⟩ ↦ by simp⟩
    · have hp := p.property; rw [Affine.equation_iff] at hp ⊢
      simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg e.symm hp
    · have hp := p.property; rw [Affine.equation_iff] at hp ⊢
      simpa [map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg e hp
  rw [hcardF, hcardEq]

open scoped ValuativeRel in
private lemma hasGoodReduction_adicCompletion_of_pow_two {K : Type*} [Field K] [NumberField K]
    (EZ : WeierstrassCurve ℤ) (E : WeierstrassCurve K) (hEZ : EZ.baseChange K = E)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv2 : (2 : 𝓞 K) ∉ v.asIdeal)
    {k : ℕ} {s : ℤ} (hs : IsUnit s) (hΔ : EZ.Δ = s * 2 ^ k) :
    (E⁄(v.adicCompletion K)).HasGoodReduction 𝒪[v.adicCompletion K] := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have : IsDiscreteValuationRing 𝒪[v.adicCompletion K] :=
    inferInstanceAs (IsDiscreteValuationRing 𝒪[v.adicCompletion K])
  have hu2O : IsUnit (2 : v.adicCompletionIntegers K) := by
    simpa only [map_ofNat] using
      (v.isUnit_algebraMap_adicCompletionIntegers_iff (K := K) 2).mpr hv2
  let C : WeierstrassCurve (v.adicCompletionIntegers K) := EZ.map (algebraMap ℤ _)
  have : C.IsElliptic := ⟨by
    simp only [C, map_Δ, hΔ, map_mul, map_pow, map_ofNat]; exact (hs.map _).mul (hu2O.pow k)⟩
  have hES : C.baseChange (v.adicCompletion K) = E⁄(v.adicCompletion K) := by
    have hhom : (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)).comp
        (algebraMap ℤ (v.adicCompletionIntegers K)) =
        (algebraMap K (v.adicCompletion K)).comp (algebraMap ℤ K) := RingHom.ext_int _ _
    rw [← hEZ]; ext <;> simp only [C, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      ← RingHom.comp_apply, hhom]
  exact hES ▸ hasGoodReduction_baseChange_adicCompletion C

open scoped ValuativeRel in
private lemma good_reduction_frobeniusTrace_completion {K : Type*} [Field K] [NumberField K]
    (EZ : WeierstrassCurve ℤ) (E : WeierstrassCurve K) [E.IsElliptic] (hEZ : EZ.baseChange K = E)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} [Finite (𝓞 K ⧸ v.asIdeal)]
    [IsDiscreteValuationRing 𝒪[v.adicCompletion K]]
    [(E⁄(v.adicCompletion K)).IsMinimal 𝒪[v.adicCompletion K]]
    (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) {k : ℕ} {s : ℤ} (hs : IsUnit s) (hΔ : EZ.Δ = s * 2 ^ k) :
    let R := Localization.AtPrime v.asIdeal; let Kv := v.adicCompletion K
    (E.minimal R).HasGoodReduction R ∧
    ((E.minimal R).reduction R).frobeniusTrace = ((E⁄Kv).reduction 𝒪[Kv]).frobeniusTrace := by
  let R := Localization.AtPrime v.asIdeal; let Kv := v.adicCompletion K
  have hu2R : IsUnit (2 : R) := isUnit_two_atPrime hv2
  have hR : IsUnit (EZ.map (algebraMap ℤ R)).Δ := by
    simp only [map_Δ, hΔ, map_mul, map_pow, map_ofNat]; exact (hs.map _).mul (hu2R.pow k)
  have hER_base : (EZ.map (algebraMap ℤ R)).baseChange K = E := by
    have hhom : (algebraMap R K).comp (algebraMap ℤ R) = algebraMap ℤ K := RingHom.ext_int _ _
    rw [← hEZ]; ext <;> simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      ← RingHom.comp_apply, hhom]
  have hES_base : (EZ.map (algebraMap ℤ 𝒪[Kv])).baseChange Kv = E⁄Kv := by
    have hhom : (algebraMap 𝒪[Kv] Kv).comp (algebraMap ℤ 𝒪[Kv]) =
        (algebraMap K Kv).comp (algebraMap ℤ K) := RingHom.ext_int _ _
    rw [← hEZ]; ext <;> simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      ← RingHom.comp_apply, hhom]
  have hminR : IsMinimal R E :=
    hER_base ▸ isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄ R _ (Or.inl hR)
  have hgoodR : E.HasGoodReduction R := by
    rw [hasGoodReduction_iff_isUnit_integralModel_Δ, integralModel_eq_of_baseChange_eq hER_base]
    exact hR
  have : Finite (IsLocalRing.ResidueField R) := finite_residueField_atPrime v
  have : Finite (IsLocalRing.ResidueField 𝒪[Kv]) :=
    Finite.of_equiv (𝓞 K ⧸ v.asIdeal) (v.residueFieldEquivAdicCompletion (K := K)).toEquiv
  let e : IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField 𝒪[Kv] :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal R).symm.toRingEquiv.trans
      (v.residueFieldEquivAdicCompletion (K := K))
  have hred_eq : (E.reduction R).map e.toRingHom = (E⁄Kv).reduction 𝒪[Kv] := by
    rw [reduction, reduction, integralModel_eq_of_baseChange_eq hER_base,
      integralModel_eq_of_baseChange_eq hES_base, map_map, map_map, map_map]
    exact congrArg (EZ.map ·) (RingHom.ext_int _ _)
  obtain ⟨C', hC'⟩ := E.exists_smul_eq_minimal R
  obtain ⟨Cres, hCres⟩ := exists_smul_reduction_eq_of_isMinimal_smul R C' hC'
  refine ⟨hgoodR.hasGoodReduction_minimal, ?_⟩
  rw [← hCres, variableChange_frobeniusTrace, ← frobeniusTrace_map_ringEquiv (E.reduction R) e,
    hred_eq]

/-- **Sharpness counterexample for `AreModPTorsionIso` at $p = 2$**: over any totally real number
field $K$, there exist $2$-isogenous elliptic curves $W_1, W_2$ (`y² = x³ - x` and `y² = x³ + 4x`)
with good reduction and equal Frobenius traces at all non-dyadic primes, yet non-isomorphic mod-$2$
Galois representations (`W₁[2]` is pointwise fixed by `Gal(K^{alg}/K)` while `W₂[2]` is not). -/
theorem exists_isogenous_same_frobeniusTrace_not_areModPTorsionIso_two
    (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [DecidableEq (AlgebraicClosure K)] :
    ∃ (W₁ W₂ : WeierstrassCurve K) (_ : W₁.IsElliptic) (_ : W₂.IsElliptic)
      (φ : TauCeti.Isogeny W₁.toAffine W₂.toAffine), φ.degree = 2 ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∉ v.asIdeal →
        (W₁.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
          (Localization.AtPrime v.asIdeal) ∧
        (W₂.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
          (Localization.AtPrime v.asIdeal) ∧
        ((W₁.minimal (Localization.AtPrime v.asIdeal)).reduction
            (Localization.AtPrime v.asIdeal)).frobeniusTrace =
          ((W₂.minimal (Localization.AtPrime v.asIdeal)).reduction
            (Localization.AtPrime v.asIdeal)).frobeniusTrace) ∧
      ¬ AreModPTorsionIso K 2 W₁ W₂ := by
  classical
  let E₁ : WeierstrassCurve K := ⟨0, 0, 0, -1, 0⟩
  have hE₁ : E₁.IsElliptic := isElliptic_frey_one_neg_one
  have hns : (E₁.toAffine⁄K).toAffine.Nonsingular (0 : K) 0 := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]; norm_num [E₁]
  let P₀ : (E₁.toAffine⁄K).toAffine.Point := .some 0 0 hns
  have h2P₀ : (2 : ℤ) • P₀ = 0 := by
    rw [two_zsmul, ← eq_neg_iff_add_eq_zero, Affine.Point.neg_some]; simp [P₀, Affine.negY, E₁]
  let Φ : AddSubgroup (E₁.toAffine⁄K).toAffine.Point := AddSubgroup.zmultiples P₀
  let P₀' : Φ := ⟨P₀, AddSubgroup.mem_zmultiples P₀⟩
  have hmem01 : ∀ Q : Φ, Q = 0 ∨ Q = P₀' := fun ⟨Q, hQ⟩ ↦ by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ
    have hmod : k • P₀ = (k % 2) • P₀ := by
      conv_lhs => rw [(Int.mul_ediv_add_emod k 2).symm]
      rw [add_zsmul, mul_zsmul, zsmul_comm, h2P₀, zsmul_zero, zero_add]
    rcases show k % 2 = 0 ∨ k % 2 = 1 by omega with h | h <;> [left; right] <;>
      exact Subtype.ext (by simp [hmod, h, P₀'])
  have h0P0 : (0 : Φ) ≠ P₀' := fun h ↦ by
    have : (0 : (E₁.toAffine⁄K).toAffine.Point) = P₀ := congrArg Subtype.val h; simp [P₀] at this
  let eΦ : Fin 2 ≃ Φ := ⟨fun i ↦ if i = 0 then 0 else P₀', fun Q ↦ if Q = 0 then 0 else 1,
    fun i ↦ by fin_cases i <;> simp [h0P0.symm],
    fun Q ↦ by rcases hmem01 Q with rfl | rfl <;> simp [h0P0.symm]⟩
  have : Finite Φ := Finite.of_equiv (Fin 2) eΦ; let _ : Fintype Φ := Fintype.ofFinite Φ
  let E₂ : WeierstrassCurve K := Affine.veluCurve E₁.toAffine Φ
  have hE₂ : E₂.IsElliptic := Affine.isElliptic_veluCurve E₁.toAffine Φ
  let φ : TauCeti.Isogeny E₁.toAffine E₂.toAffine := Affine.veluIsogeny E₁.toAffine Φ
  have hdeg : φ.degree = 2 := by
    rw [Affine.degree_veluIsogeny]; simpa using (Nat.card_congr eΦ).symm
  have hE₂_eq : E₂ = ⟨0, 0, 0, 4, 0⟩ := by
    symm; apply Affine.eq_veluCurve_of_equation
    set x := E₁.toAffine.genericX; set y := E₁.toAffine.genericY
    have hgx_ne : x ≠ 0 := (Affine.transcendental_genericX E₁.toAffine).ne_zero
    have heq_xy : y ^ 2 = x ^ 3 - x := by
      have h := Affine.equation_genericX_genericY E₁.toAffine; rw [Affine.equation_iff] at h
      simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, E₁, map_zero, map_neg,
        map_one] at h; linear_combination h
    have huniv : (Finset.univ : Finset Φ) = {0, P₀'} := by
      ext Q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hmem01 Q
    have hveluX_eq : Affine.veluX E₁.toAffine Φ = x + Affine.translation E₁.toAffine P₀ x := by
      rw [Affine.veluX_def, huniv, Finset.sum_pair h0P0, Finset.sum_pair h0P0,
        show Affine.translation E₁.toAffine (0 : Φ).val x = x by
          change Affine.translation E₁.toAffine 0 x = x; rw [Affine.translation_zero]; rfl,
        show Affine.Point.xCoord (0 : Φ).val + Affine.Point.xCoord P₀'.val = 0 by
          change Affine.Point.xCoord (0 : _) + Affine.Point.xCoord P₀ = 0; simp [P₀],
        map_zero, sub_zero]
    have hveluY_eq : Affine.veluY E₁.toAffine Φ = y + Affine.translation E₁.toAffine P₀ y := by
      rw [Affine.veluY_def, huniv, Finset.sum_pair h0P0, Finset.sum_pair h0P0,
        show Affine.translation E₁.toAffine (0 : Φ).val y = y by
          change Affine.translation E₁.toAffine 0 y = y; rw [Affine.translation_zero]; rfl,
        show Affine.Point.yCoord (0 : Φ).val + Affine.Point.yCoord P₀'.val = 0 by
          change Affine.Point.yCoord (0 : _) + Affine.Point.yCoord P₀ = 0; simp [P₀],
        map_zero, sub_zero]
    have hsl : (E₁.toAffine⁄E₁.toAffine.FunctionField).toAffine.slope x (algebraMap K _ 0)
        y (algebraMap K _ 0) = y / x := by
      rw [Affine.slope_of_X_ne (by simpa using hgx_ne), map_zero, sub_zero, sub_zero]
    have haddX : (E₁.toAffine⁄E₁.toAffine.FunctionField).toAffine.addX x (algebraMap K _ 0)
        (y / x) = -1 / x := by
      simp only [Affine.addX, baseChange, map_a₁, map_a₂, map_zero, E₁, sub_zero, zero_mul,
        add_zero]; rw [div_pow, heq_xy]; field_simp [hgx_ne]; ring
    have htrX : Affine.translation E₁.toAffine P₀ x = -1 / x := by
      rw [Affine.translation_apply_genericX_some E₁.toAffine hns, hsl, haddX]
    have htrY : Affine.translation E₁.toAffine P₀ y = y / x ^ 2 := by
      rw [Affine.translation_apply_genericY_some E₁.toAffine hns, hsl, Affine.addY,
        Affine.negAddY, Affine.negY, haddX]
      simp only [baseChange, map_a₁, map_a₃, map_zero, E₁, zero_mul]; field_simp [hgx_ne]; ring
    rw [Affine.equation_iff]
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_ofNat, zero_mul,
      add_zero, hveluX_eq, hveluY_eq, htrX, htrY]
    field_simp [hgx_ne]; linear_combination (x ^ 2 + 1) ^ 2 * heq_xy
  refine ⟨E₁, E₂, hE₁, hE₂, φ, hdeg, ?_, ?_⟩
  · open scoped ValuativeRel in
    intro v hv2; let Kv := v.adicCompletion K
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
    have : IsDiscreteValuationRing 𝒪[Kv] := inferInstanceAs (IsDiscreteValuationRing 𝒪[Kv])
    have hs1 := hasGoodReduction_adicCompletion_of_pow_two ⟨0, 0, 0, -1, 0⟩ E₁
      (by ext <;> simp [E₁]) hv2 (k := 6) (s := 1) isUnit_one (by norm_num [Δ, b₂, b₄, b₆, b₈])
    have hs2 := hasGoodReduction_adicCompletion_of_pow_two ⟨0, 0, 0, 4, 0⟩ E₂
      (by rw [hE₂_eq]; ext <;> simp) hv2 (k := 12) (s := -1) isUnit_one.neg
      (by norm_num [Δ, b₂, b₄, b₆, b₈])
    have : (E₁⁄Kv).IsMinimal 𝒪[Kv] := hs1.toIsMinimal
    have : (E₂⁄Kv).IsMinimal 𝒪[Kv] := hs2.toIsMinimal
    obtain ⟨hg1, htr1⟩ := good_reduction_frobeniusTrace_completion ⟨0, 0, 0, -1, 0⟩ E₁
      (by ext <;> simp [E₁]) hv2 (k := 6) (s := 1) isUnit_one (by norm_num [Δ, b₂, b₄, b₆, b₈])
    obtain ⟨hg2, htr2⟩ := good_reduction_frobeniusTrace_completion ⟨0, 0, 0, 4, 0⟩ E₂
      (by rw [hE₂_eq]; ext <;> simp) hv2 (k := 12) (s := -1) isUnit_one.neg
      (by norm_num [Δ, b₂, b₄, b₆, b₈])
    exact ⟨hg1, hg2, htr1.trans ((φ.baseChange Kv).frobeniusTrace_reduction_eq.trans
      htr2.symm)⟩
  · intro hiso; rw [areModPTorsionIso_iff] at hiso; obtain ⟨e, he⟩ := hiso
    let Kbar := AlgebraicClosure K
    have hfix₁ : ∀ σ : Field.absoluteGaloisGroup K, ∀ P : E₁.torsionPoints K 2,
        Multiplicative.toAdd (E₁.modPGaloisRep K 2 σ) P = P := fun σ P ↦ Subtype.ext (by
      have hP2 : (2 : ℤ) • (P : (E₁⁄Kbar).toAffine.Point) = 0 :=
        AddSubgroup.torsionBy.nsmul_iff.mp P.property
      cases hP : (P : (E₁⁄Kbar).toAffine.Point) with
      | zero => rw [coe_modPGaloisRep_apply, hP]; rfl
      | some x y hns =>
        rw [coe_modPGaloisRep_apply, hP]
        have hxroot := Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hns
          (by simpa [hP, two_zsmul] using hP2)
        rw [Polynomial.IsRoot.def, eval_toPoly_twoTorsionPolynomial,
          show (E₁⁄Kbar).b₂ = 0 by simp [baseChange, b₂, E₁],
          show (E₁⁄Kbar).b₄ = -2 by simp [baseChange, b₄, E₁],
          show (E₁⁄Kbar).b₆ = 0 by simp [baseChange, b₆, E₁]] at hxroot
        have hfac : 4 * (x * (x - 1) * (x + 1)) = 0 := by linear_combination hxroot
        have hx01 : x = 0 ∨ x = 1 ∨ x = -1 := by
          rcases mul_eq_zero.mp hfac with h4 | h
          · exact absurd h4 (by norm_num)
          · simpa [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc] using h
        have heq_y : y ^ 2 = x ^ 3 - x := by
          have heq := hns.1; rw [Affine.equation_iff] at heq
          simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, E₁, map_zero, map_neg,
            map_one, zero_mul, add_zero] at heq; linear_combination heq
        rcases hx01 with rfl | rfl | rfl <;>
          simp [Affine.Point.map_some, sq_eq_zero_iff.mp (by norm_num [heq_y] : y ^ 2 = 0)])
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.C (4 : Kbar))
      (by rw [Polynomial.degree_X_pow_add_C (by norm_num) (4 : Kbar)]; decide)
    have hr2 : r ^ 2 = -4 := by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_X_pow,
        Polynomial.eval_C] at hr; linear_combination hr
    have hnsQ : (E₂⁄Kbar).toAffine.Nonsingular r 0 := by
      rw [Affine.equation_iff_nonsingular.symm, hE₂_eq, Affine.equation_iff]
      simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_ofNat,
        zero_mul, add_zero]; linear_combination -r * hr2
    let Q_pt : (E₂⁄Kbar).toAffine.Point := .some r 0 hnsQ
    have h2Q : (2 : ℤ) • Q_pt = 0 := by
      rw [two_zsmul, ← eq_neg_iff_add_eq_zero, Affine.Point.neg_some]
      simp [Q_pt, Affine.negY, hE₂_eq, baseChange, map_a₁, map_a₃]
    let Q : E₂.torsionPoints K 2 :=
      ⟨Q_pt, AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← natCast_zsmul]; exact h2Q)⟩
    let K₀ := IntermediateField.adjoin K ({r} : Set Kbar)
    have : FiniteDimensional K K₀ := IntermediateField.adjoin.finiteDimensional
      ⟨Polynomial.X ^ 2 + Polynomial.C (4 : K), by monicity!, by
        rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_ofNat, hr2]
        ring⟩
    let N₀ := IntermediateField.normalClosure K K₀ Kbar
    have : Normal K Kbar := (IsAlgClosure.isGalois K Kbar).to_normal
    have : IsGalois K N₀ := IsGalois.normalClosure K K₀ Kbar
    have : FiniteDimensional K N₀ := normalClosure.is_finiteDimensional K K₀ Kbar
    have hrN₀ : r ∈ N₀ := (IntermediateField.le_normalClosure (F := K) (K := K₀) (L := Kbar))
      (IntermediateField.subset_adjoin K _ (Set.mem_singleton r))
    obtain ⟨τ, hτ⟩ : ∃ τ : N₀ ≃ₐ[K] N₀, τ ⟨r, hrN₀⟩ ≠ ⟨r, hrN₀⟩ := by
      by_contra h; push Not at h
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr h)
      have hqr : algebraMap K Kbar q = r := congrArg Subtype.val hq
      have hq0 : q ^ 2 + 4 = 0 := FaithfulSMul.algebraMap_injective K Kbar (by
        simp only [map_add, map_pow, map_ofNat, hqr, hr2, map_zero]; ring)
      let w : NumberField.InfinitePlace K := Classical.arbitrary _
      let ψ : K →+* ℝ := w.embedding_of_isReal (NumberField.IsTotallyReal.isReal w)
      have hψ0 : (ψ q) ^ 2 + 4 = 0 := by simpa [map_add, map_pow, map_ofNat] using congrArg ψ hq0
      nlinarith [sq_nonneg (ψ q)]
    let σ : Field.absoluteGaloisGroup K := τ.liftNormal Kbar
    have hQfix := congrArg (fun x : E₂.torsionPoints K 2 ↦ (x : (E₂⁄Kbar).toAffine.Point))
      (he σ (e.symm Q))
    rw [hfix₁ σ (e.symm Q), e.apply_symm_apply, coe_modPGaloisRep_apply] at hQfix
    simp only [Q, Q_pt, Affine.Point.map_some, Affine.Point.some.injEq] at hQfix
    exact hτ (Subtype.ext ((AlgEquiv.liftNormal_commutes (K₁ := N₀) (K₂ := N₀) (E := Kbar)
      τ ⟨r, hrN₀⟩).symm.trans hQfix.1.symm))

end WeierstrassCurve
