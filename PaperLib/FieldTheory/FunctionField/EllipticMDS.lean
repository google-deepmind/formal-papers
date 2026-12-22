module

public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.NumberTheory.FunctionField.ClosedPoint
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
public import TauCeti.FieldTheory.FunctionField.Elliptic.Basic

import PaperLib.Combinatorics.Additive.EllipticSubsetSum
import PaperLib.NumberTheory.FunctionField.HasseWeilSerre
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.PrimeKernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.FieldTheory.Finite.Four
import TauCeti.FieldTheory.FunctionField.Elliptic.Nonsingular
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations
import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Munuera's Bound on Elliptic Maximum Distance Separable Goppa Codes

This module formalizes Munuera's theorem (1993, Proposition 3.4) bounding the length of
nontrivial Maximum Distance Separable (`IsMDS`) algebraic-geometry Goppa evaluation codes arising
from genus-one algebraic function fields over finite constant fields: whenever `C_L(P, G)` is an
`[n, k, n - k + 1]` MDS code on an elliptic function field `F / k` with `2 ≤ k ≤ n - 2`,
`0 < deg G < n`, and `n > |k| + 1`, necessarily `|k| = 4`, `n = 6`, `k = 3`, and `N_1(F / k) = 9`.

The proof combines:
1. **MDS shortening bound** (`PaperLib.LinearCode.card_sub_finrank_le_card_sub_one_of_isMDS`):
   shortening an `[n, k, n - k + 1]` MDS code (`2 ≤ k ≤ n - 2`) to `n - k + 2` coordinates yields
   an `[n - k + 2, 2, n - k + 1]` MDS code whose dual generator matrix embeds its columns
   injectively into `ℙ(F^2)`, forcing `n - k ≤ q - 1`, and Euclidean duality gives `k ≤ q - 1`.
2. **Elliptic `2`-torsion bounds**
   (`PaperLib.WeierstrassCurve.natCard_torsionBy_two_le_four`,
   `PaperLib.WeierstrassCurve.natCard_torsionBy_two_le_two_of_char_two`,
   `PaperLib.FunctionField.natCard_torsionBy_two_degreeOneAddCommGroup_le`): `|E[2]| ≤ 4` over any
   field, `|E[2]| ≤ 2` in characteristic `2`, and transport to the group law on degree-one places
   of a genus-one function field over a finite field.
3. **Finite abelian `k`-subset-sum theorem**
   (`PaperLib.Combinatorics.Additive.EllipticSubsetSum`,
   `PaperLib.AddCommGroup.subsumSet_eq_univ_of_ellipticBound`): `S.val.subsumSet k = Finset.univ`
   under the Hasse–Weil–Serre and `2`-torsion constraints except at `(q, n, k, N) = (4, 6, 3, 9)`.
4. **Munuera's theorem** (`PaperLib.FunctionField.goppaEvalCode_elliptic_isMDS_gt_card_add_one`):
   transporting the non-equivalence obstruction `G ≁ ∑_{Q ∈ T} Q` into
   `S.val.subsumSet k ≠ Finset.univ`.
5. **Non-vacuity witness**
   (`PaperLib.FunctionField.exists_ellipticMDS_six_three_galoisField_four`):
   the `[6, 3, 4]` elliptic MDS code on `y^2 + y = x^3` over `GaloisField 2 2` (`|k| = 4`,
   `9` rational points).

## Main declarations

* `PaperLib.LinearCode.card_sub_finrank_le_card_sub_one_of_isMDS`: `n - k ≤ |F| - 1` and
  `k ≤ |F| - 1` for every MDS code with `2 ≤ k ≤ n - 2`.
* `PaperLib.WeierstrassCurve.natCard_torsionBy_two_le_four`: `|E[2]| ≤ 4` for any elliptic curve.
* `PaperLib.WeierstrassCurve.natCard_torsionBy_two_le_two_of_char_two`: `|E[2]| ≤ 2` in
  characteristic `2`.
* `PaperLib.FunctionField.natCard_torsionBy_two_degreeOneAddCommGroup_le`: `2`-torsion bound on
  the group of degree-one places of an elliptic function field over a finite field.
* `PaperLib.FunctionField.goppaEvalCode_elliptic_isMDS_gt_card_add_one`: Munuera's theorem on
  elliptic MDS Goppa evaluation codes.
* `PaperLib.FunctionField.exists_ellipticMDS_six_three_galoisField_four`: concrete `[6, 3, 4]`
  elliptic MDS witness over `GaloisField 2 2`.

## References

* Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping Xing, *A new construction of nonlinear codes via
  algebraic function fields*, arXiv:2208.14569 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

/-! ### 1. MDS Shortening Bound (`k ≤ q - 1` and `n - k ≤ q - 1`) -/

namespace PaperLib.LinearCode

open TauCeti
open TauCeti.LinearCode

private lemma card_sub_finrank_le_card_sub_one_left
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (hMDS : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hkn : Module.finrank F C ≤ Fintype.card ι - 2) :
    Fintype.card ι - Module.finrank F C ≤ Fintype.card F - 1 := by
  classical
  have hle_n : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hs_le : Module.finrank F C - 2 ≤ (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨sc, -, hsc_card⟩ := Finset.exists_subset_card_eq hs_le
  let sf : Finset ι := Finset.univ \ sc
  let s : Set ι := (sf : Set ι)
  have hsc_set : (sᶜ : Set ι) = (sc : Set ι) := by
    ext i
    simp [s, sf]
  have hs_fcard : Fintype.card s = Fintype.card ι - Module.finrank F C + 2 := by
    rw [Set.fintypeCard_eq_ncard]
    have hsf_set : s = (sf : Set ι) := rfl
    rw [hsf_set, Set.ncard_coe_finset]
    have hsf : sf.card = Fintype.card ι - sc.card := by
      simp [sf, Finset.card_sdiff, Finset.card_univ]
    omega
  have hpunc_top : puncture C sᶜ = ⊤ := by
    have hle_univ : Module.finrank F C ≤ (Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]; exact hle_n
    obtain ⟨tc, hsub, htc_card⟩ := Finset.exists_superset_card_eq
      (s := sc) (by rw [hsc_card]; omega : sc.card ≤ Module.finrank F C) hle_univ
    have ht_info : IsInformationSet C (tc : Set ι) :=
      (isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS (tc : Set ι)
        (by rw [Set.ncard_coe_finset, htc_card])
    refine eq_top_iff.mpr fun y _ ↦ mem_puncture.mpr ?_
    let y' : ↥(tc : Set ι) → F := fun j ↦ if hj : j.val ∈ (sᶜ : Set ι) then y ⟨j.val, hj⟩ else 0
    let x := ht_info.equiv.symm y'
    refine ⟨x.val, x.property, fun j ↦ ?_⟩
    have hj_tc : j.val ∈ (tc : Set ι) := by
      have hj_sc : j.val ∈ sc := by simpa [hsc_set] using j.property
      exact hsub hj_sc
    have hx := ht_info.equiv_symm_apply y' ⟨j.val, hj_tc⟩
    dsimp only [x, y'] at hx
    split_ifs at hx with hmem
    · exact hx
    · exact absurd j.property hmem
  let D : LinearCode F s := shorten C s
  have hD_dim : Module.finrank F D = 2 := by
    have hrn := finrank_shorten_add_finrank_puncture_compl C s
    have hsc_ncard : (sᶜ : Set ι).ncard = Module.finrank F C - 2 := by
      rw [hsc_set, Set.ncard_coe_finset, hsc_card]
    rw [hpunc_top, finrank_top, Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard,
      hsc_ncard] at hrn
    dsimp only [D]
    omega
  have hD_ne_bot : D ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hD_dim
    omega
  have hD_ne_top : D ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, hs_fcard] at hD_dim
    omega
  have hD_mds : IsMDS D := by
    rw [isMDS_iff_of_ne_bot hD_ne_bot]
    have hup := finrank_add_hammingMinDist_le_card_add_one hD_ne_bot
    have hlow : (C : Set (ι → F)).hammingMinDist ≤ (D : Set (s → F)).hammingMinDist := by
      convert hammingMinDist_le_hammingMinDist_shorten C s hD_ne_bot
    rw [hMDS.hammingMinDist_eq] at hlow
    rw [hD_dim, hs_fcard] at hup ⊢
    omega
  have hDdual_mds : IsMDS D.euclideanDual := hD_mds.euclideanDual hD_ne_top
  have hDdual_dist : (D.euclideanDual : Set (s → F)).hammingMinDist = 3 := by
    have hds := Submodule.finrank_add_finrank_euclideanDual D
    rw [hD_dim, hs_fcard] at hds
    rw [hDdual_mds.hammingMinDist_eq, hs_fcard]
    omega
  obtain ⟨G, hG, -⟩ := exists_isGeneratorMatrix D
  have hG_pcm : IsParityCheckMatrix D.euclideanDual G :=
    isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual.mp hG
  obtain ⟨hcol, hinj⟩ := (three_le_hammingMinDist_iff_projectivization_injective
    hDdual_mds.ne_bot hG_pcm).mp (by omega)
  have hcard_le :
      Fintype.card s ≤ Nat.card (Projectivization F (Fin (Module.finrank F D) → F)) := by
    simpa only [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ hinj
  have hproj_card : Nat.card (Projectivization F (Fin (Module.finrank F D) → F)) =
      Fintype.card F + 1 := by
    rw [Projectivization.card_of_finrank_two F _ (by rw [Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, hD_dim]), Nat.card_eq_fintype_card]
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  rw [hs_fcard, hproj_card] at hcard_le
  omega

/-- **MDS shortening bound**: every MDS linear code `C ≤ ι → F` over a finite field `F` with
`2 ≤ dim C ≤ |ι| - 2` satisfies `|ι| - dim C ≤ |F| - 1` and `dim C ≤ |F| - 1`. -/
theorem card_sub_finrank_le_card_sub_one_of_isMDS
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (hMDS : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hkn : Module.finrank F C ≤ Fintype.card ι - 2) :
    Fintype.card ι - Module.finrank F C ≤ Fintype.card F - 1 ∧
      Module.finrank F C ≤ Fintype.card F - 1 := by
  have hC_ne_top : C ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hk2 hkn
    omega
  have hdual_mds : IsMDS C.euclideanDual := hMDS.euclideanDual hC_ne_top
  have hds := Submodule.finrank_add_finrank_euclideanDual C
  have hleft := card_sub_finrank_le_card_sub_one_left C hMDS hk2 hkn
  have hright := card_sub_finrank_le_card_sub_one_left C.euclideanDual hdual_mds
    (by omega) (by omega)
  refine ⟨hleft, ?_⟩
  omega

end PaperLib.LinearCode

/-! ### 2. Elliptic `2`-Torsion Bounds and Point-Group Transport -/

namespace PaperLib.WeierstrassCurve

open _root_.WeierstrassCurve

/-- Over any field `k`, the `k`-rational `2`-torsion subgroup of an elliptic curve has cardinality
at most `4`. -/
theorem natCard_torsionBy_two_le_four {k : Type*} [Field k] [DecidableEq k]
    (W : _root_.WeierstrassCurve k) [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) ≤ 4 := by
  have hprime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hWe : W.toAffine.IsElliptic := inferInstance
  have hker := TauCeti.Isogeny.ker_mulByPrimeIsogeny_eq_torsionBy W.toAffine (l := 2)
  have hle_sep := (TauCeti.Isogeny.mulByPrimeIsogeny W.toAffine 2).card_ker_le_separableDegree
  have hmul :=
    (TauCeti.Isogeny.mulByPrimeIsogeny W.toAffine 2).separableDegree_mul_inseparableDegree
  have hpos := (TauCeti.Isogeny.mulByPrimeIsogeny W.toAffine 2).inseparableDegree_pos
  have hdeg : (TauCeti.Isogeny.mulByPrimeIsogeny W.toAffine 2).degree = 4 := by
    simp
  have hsep_le : (TauCeti.Isogeny.mulByPrimeIsogeny W.toAffine 2).separableDegree ≤ 4 := by
    nlinarith
  have hcard : Nat.card (TauCeti.Isogeny.mulByPrimeIsogeny W.toAffine 2).ker =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) := by
    rw [hker, Affine.baseChange_self]
    rfl
  omega

/-- Over a field of characteristic `2`, the `k`-rational `2`-torsion subgroup of an elliptic curve
has cardinality at most `2`. -/
theorem natCard_torsionBy_two_le_two_of_char_two {k : Type*} [Field k] [DecidableEq k]
    [CharP k 2] (W : _root_.WeierstrassCurve k) [W.IsElliptic] :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) ≤ 2 := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have ha13 := W.a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero W.isUnit_Δ.ne_zero h2
  have huniq : ∀ P Q : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ),
      P ≠ 0 → Q ≠ 0 → P = Q := by
    intro P Q hP0 hQ0
    have hP1 : P.val ≠ 0 := fun h ↦ hP0 (Subtype.ext h)
    have hQ1 : Q.val ≠ 0 := fun h ↦ hQ0 (Subtype.ext h)
    obtain ⟨x₁, y₁, hns₁, hPeq⟩ := Affine.Point.exists_eq_some_of_ne_zero hP1
    obtain ⟨x₂, y₂, hns₂, hQeq⟩ := Affine.Point.exists_eq_some_of_ne_zero hQ1
    have h2P : Affine.Point.some x₁ y₁ hns₁ + Affine.Point.some x₁ y₁ hns₁ = 0 := by
      have hp := (Submodule.mem_torsionBy_iff _ _).mp P.property
      rw [hPeq, two_zsmul] at hp
      exact hp
    have h2Q : Affine.Point.some x₂ y₂ hns₂ + Affine.Point.some x₂ y₂ hns₂ = 0 := by
      have hq := (Submodule.mem_torsionBy_iff _ _).mp Q.property
      rw [hQeq, two_zsmul] at hq
      exact hq
    have hψ₁ : W.toAffine.polynomialY.evalEval x₁ y₁ = 0 :=
      (Affine.Point.some_add_self_eq_zero_iff hns₁).mp h2P
    have hψ₂ : W.toAffine.polynomialY.evalEval x₂ y₂ = 0 :=
      (Affine.Point.some_add_self_eq_zero_iff hns₂).mp h2Q
    have hev₁ : W.a₁ * x₁ + W.a₃ = 0 := by
      rw [Affine.evalEval_polynomialY, h2, zero_mul, zero_add] at hψ₁
      exact hψ₁
    have hev₂ : W.a₁ * x₂ + W.a₃ = 0 := by
      rw [Affine.evalEval_polynomialY, h2, zero_mul, zero_add] at hψ₂
      exact hψ₂
    have ha₁ : W.a₁ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hev₁
      exact ha13.elim (fun h ↦ h h0) (fun h ↦ h hev₁)
    have hx : x₁ = x₂ := mul_left_cancel₀ ha₁ (by linear_combination hev₁ - hev₂)
    subst hx
    have hy : y₂ = y₁ := Affine.Y_eq_of_evalEval_polynomialY_eq_zero hns₁.1 hψ₁ hns₂.1
    subst hy
    exact Subtype.ext (hPeq.trans hQeq.symm)
  let f : AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) → Bool := fun x ↦ decide (x = 0)
  have hfinj : Function.Injective f := by
    intro a b hab
    have heq : (a = 0) ↔ (b = 0) := by simpa [f] using hab
    by_cases ha : a = 0
    · exact ha.trans (heq.mp ha).symm
    · exact huniq a b ha (fun hb ↦ ha (heq.mpr hb))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using
    Nat.card_le_card_of_injective f hfinj

end PaperLib.WeierstrassCurve

namespace PaperLib.FunctionField

open TauCeti

/-- On a genus-one algebraic function field `F / k` over a finite field `k`, the `2`-torsion of
the group law on degree-one places (with any base place `P₀`) has cardinality at most `4`, and at
most `2` when `2 ∣ |k|`. -/
theorem natCard_torsionBy_two_degreeOneAddCommGroup_le
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hg : genus k F = 1)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1) :
    let _ := Place.degreeOneAddCommGroup hF hg hP₀
    Nat.card (AddSubgroup.torsionBy {P : Place k F // P.degree = 1} (2 : ℤ)) ≤ 4 ∧
      (2 ∣ Nat.card k →
        Nat.card (AddSubgroup.torsionBy {P : Place k F // P.degree = 1} (2 : ℤ)) ≤ 2) := by
  classical
  let _ := Place.degreeOneAddCommGroup hF hg hP₀
  have hex : IsIntegrallyClosedIn k F := P₀.isIntegrallyClosedIn_of_degree_eq_one hP₀
  obtain ⟨W, x, y, hW, hcoord⟩ :=
    Place.exists_isWeierstrassCoordinates_isElliptic_of_genus_eq_one hF hex hg hP₀
  let e_field : W.toAffine.FunctionField ≃ₐ[k] F :=
    W.toAffine.functionFieldEquivOfAdjoinEqTop hcoord.equation hcoord.transcendental_x
      (hcoord.adjoin_eq_top hF hP₀)
  let e1 := Place.degreeOneAddEquivDegreeZeroClassGroup hF hg hP₀
  let e2 := Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl k)
    e_field.symm.toRingEquiv
    (fun c ↦ e_field.symm.toRingEquiv_algebraMap_of_tower c)
    hF W.toAffine.isFunctionField
  let e3 := W.toAffine.pointEquivDegreeZeroDivisorClass.symm
  let e : {P : Place k F // P.degree = 1} ≃+ W.toAffine.Point := (e1.trans e2).trans e3
  let etor : AddSubgroup.torsionBy {P : Place k F // P.degree = 1} (2 : ℤ) ≃
      AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ) :=
    { toFun := fun P ↦ ⟨e P.val, by
        have hP2 : (2 : ℤ) • P.val = 0 := P.property
        change (2 : ℤ) • e P.val = 0
        rw [← map_zsmul, hP2, map_zero]⟩
      invFun := fun Q ↦ ⟨e.symm Q.val, by
        have hQ2 : (2 : ℤ) • Q.val = 0 := Q.property
        change (2 : ℤ) • e.symm Q.val = 0
        rw [← map_zsmul, hQ2, map_zero]⟩
      left_inv := fun P ↦ Subtype.ext (e.symm_apply_apply P.val)
      right_inv := fun Q ↦ Subtype.ext (e.apply_symm_apply Q.val) }
  have hcard_eq : Nat.card (AddSubgroup.torsionBy {P : Place k F // P.degree = 1} (2 : ℤ)) =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) := Nat.card_congr etor
  change Nat.card (AddSubgroup.torsionBy {P : Place k F // P.degree = 1} (2 : ℤ)) ≤ 4 ∧
    (2 ∣ Nat.card k →
      Nat.card (AddSubgroup.torsionBy {P : Place k F // P.degree = 1} (2 : ℤ)) ≤ 2)
  rw [hcard_eq]
  refine ⟨PaperLib.WeierstrassCurve.natCard_torsionBy_two_le_four W, fun h2k ↦ ?_⟩
  obtain ⟨p, hp⟩ := CharP.exists k
  have hp_prime : Nat.Prime p := CharP.char_is_prime_or_zero k p |>.resolve_right
    (CharP.char_ne_zero_of_finite k p)
  let _ := Fintype.ofFinite k
  obtain ⟨m, hcard_k⟩ := FiniteField.card k p
  have hcard_nat : Nat.card k = p ^ (m : ℕ) := by
    simpa [Nat.card_eq_fintype_card] using hcard_k.2
  rw [hcard_nat] at h2k
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp
    (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2k)).symm
  subst hp2
  exact PaperLib.WeierstrassCurve.natCard_torsionBy_two_le_two_of_char_two W

/-! ### 3. Munuera's Theorem on Elliptic MDS Goppa Codes -/

/-- **Munuera's theorem on elliptic MDS Goppa evaluation codes**: if `C_L(P, G)` is an MDS
functional Goppa code of length `n > |k| + 1` and dimension `2 ≤ k ≤ n - 2` on a genus-one
algebraic function field `F / k` with exact finite constant field `k` and `0 < deg G < n`,
then `|k| = 4`, `n = 6`, `k = 3`, and `N_1(F / k) = 9`. -/
theorem goppaEvalCode_elliptic_isMDS_gt_card_add_one
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 1)
    {n : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F}
    (hGpos : 0 < Divisor.degree G) (hGlt : Divisor.degree G < n)
    (hGsupp : ∀ i, G.coeff (P i) = 0)
    (hMDS : TauCeti.IsMDS (Divisor.goppaEvalCode hP hGsupp))
    (hk2 : 2 ≤ Module.finrank k (Divisor.goppaEvalCode hP hGsupp))
    (hkn : Module.finrank k (Divisor.goppaEvalCode hP hGsupp) ≤ n - 2)
    (hn : Nat.card k + 1 < n) :
    Nat.card k = 4 ∧ n = 6 ∧
      Module.finrank k (Divisor.goppaEvalCode hP hGsupp) = 3 ∧
      closedPointCount k F 1 = 9 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have hq2 : 2 ≤ Nat.card k := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hn0 : 0 < n := by omega
  let P₀ : Place k F := P ⟨0, hn0⟩
  have hP₀ : P₀.degree = 1 := hP ⟨0, hn0⟩
  let A := {Q : Place k F // Q.degree = 1}
  let _ : AddCommGroup A := Place.degreeOneAddCommGroup hF hg hP₀
  have hfinA : Finite A := finite_setOf_place_degree_eq hF 1
  let _ : Fintype A := Fintype.ofFinite A
  let _ : DecidableEq A := Classical.typeDecidableEq A
  have hN : Fintype.card A ≤ Nat.card k + 1 + Nat.sqrt (4 * Nat.card k) := by
    have hhw := natCard_rationalPlaces_le_add_genus_mul_natSqrt_four_mul hF hex
    rw [hg, one_mul, Nat.card_eq_fintype_card] at hhw
    exact hhw
  have htor := natCard_torsionBy_two_degreeOneAddCommGroup_le hF hg hP₀
  let m := Module.finrank k (Divisor.goppaEvalCode hP hGsupp)
  have hmds_bnd := PaperLib.LinearCode.card_sub_finrank_le_card_sub_one_of_isMDS
    (Divisor.goppaEvalCode hP hGsupp) hMDS hk2 (by simpa using hkn)
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hmds_bnd
  have hfinrank_deg : (m : ℤ) = Divisor.degree G := by
    have hns := Divisor.finrank_goppaEvalCode_of_nonspecial hF hex hPinj hP hGsupp
      (by rw [hg]; omega) (by simpa using hGlt)
    rw [hg] at hns
    change (m : ℤ) = Divisor.degree G + 1 - 1 at hns
    omega
  let S : Finset A := Finset.univ.image fun i : Fin n ↦ (⟨P i, hP i⟩ : A)
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hPinj (congrArg Subtype.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hnot_univ : S.val.subsumSet m ≠ Finset.univ := by
    let D_diff : Divisor k F := G - ((m - 1 : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀
    have hD_deg : Divisor.degree D_diff = 1 := by
      rw [Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀, Nat.cast_one,
        mul_one, ← hfinrank_deg]
      omega
    obtain ⟨R₀, hR₀, hlin_G⟩ := Divisor.exists_linearlyEquivalent_ofPoint_of_genus_eq_one hF hex hg
      hD_deg
    intro huniv
    have hmem : (⟨R₀, hR₀⟩ : A) ∈ S.val.subsumSet m := huniv.symm ▸ Finset.mem_univ _
    obtain ⟨T', hT'S, hT'c, hT's⟩ := Multiset.mem_subsumSet.mp hmem
    have hT'nd : T'.Nodup := Multiset.nodup_of_le hT'S S.nodup
    let T : Finset A := ⟨T', hT'nd⟩
    have hTS : T ⊆ S := Finset.val_le_iff.mp hT'S
    have hTc : T.card = m := hT'c
    have hTs : T.sum id = ⟨R₀, hR₀⟩ := by simpa [T] using hT's
    let e := Place.degreeOneAddEquivDegreeZeroClassGroup hF hg hP₀
    have he_eq : ∑ Q ∈ T, e Q = e ⟨R₀, hR₀⟩ := by
      rw [← map_sum, ← hTs]
      rfl
    have he_val : (Place.orderSystem hF).divisorClass
        (∑ Q ∈ T, AlgebraicGeometry.WeilDivisor.pointDifference Q.val P₀) =
        (Place.orderSystem hF).divisorClass
          (AlgebraicGeometry.WeilDivisor.pointDifference R₀ P₀) := by
      have hsub : ((Divisor.degreeClass hF).ker.subtype (∑ Q ∈ T, e Q)) =
          ((Divisor.degreeClass hF).ker.subtype (e ⟨R₀, hR₀⟩)) := congrArg Subtype.val he_eq
      rw [map_sum] at hsub
      simp only [e, AddSubgroup.coe_subtype, Place.degreeOneAddEquivDegreeZeroClassGroup_apply,
        Place.val_degreeOneEquivDegreeZeroClassGroup_apply, ← map_sum] at hsub
      exact hsub
    have hlin_diff : (Place.orderSystem hF).LinearlyEquivalent
        (∑ Q ∈ T, AlgebraicGeometry.WeilDivisor.pointDifference Q.val P₀)
        (AlgebraicGeometry.WeilDivisor.pointDifference R₀ P₀) :=
      (AlgebraicGeometry.WeilDivisor.OrderSystem.divisorClass_eq_iff _).mp he_val
    let D_T : Divisor k F := ∑ Q ∈ T, AlgebraicGeometry.WeilDivisor.ofPoint Q.val
    have hsum_pt : ∑ Q ∈ T, AlgebraicGeometry.WeilDivisor.pointDifference Q.val P₀ =
        D_T - (m : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀ := by
      simp_rw [AlgebraicGeometry.WeilDivisor.pointDifference, sub_eq_add_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, hTc, ← natCast_zsmul]
      abel
    rw [hsum_pt, AlgebraicGeometry.WeilDivisor.pointDifference] at hlin_diff
    have hlin_DT : (Place.orderSystem hF).LinearlyEquivalent D_T G := by
      have hlin1 : (Place.orderSystem hF).LinearlyEquivalent
          (D_T - ((m - 1 : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀)
          (AlgebraicGeometry.WeilDivisor.ofPoint R₀) := by
        rw [AlgebraicGeometry.WeilDivisor.OrderSystem.linearlyEquivalent_iff] at hlin_diff ⊢
        have hdiff_eq :
            D_T - ((m - 1 : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀ -
              AlgebraicGeometry.WeilDivisor.ofPoint R₀ =
            D_T - (m : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀ -
              (AlgebraicGeometry.WeilDivisor.ofPoint R₀ -
                AlgebraicGeometry.WeilDivisor.ofPoint P₀) := by
          have hm1 : (1 : ℕ) ≤ m := by omega
          rw [Nat.cast_sub hm1, Nat.cast_one, sub_zsmul, one_zsmul]
          abel
        rwa [hdiff_eq]
      have hlin2 : (Place.orderSystem hF).LinearlyEquivalent
          (D_T - ((m - 1 : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀) D_diff :=
        hlin1.trans hlin_G.symm
      rw [AlgebraicGeometry.WeilDivisor.OrderSystem.linearlyEquivalent_iff] at hlin2 ⊢
      have hsub_eq : D_T - G =
          D_T - ((m - 1 : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀ - D_diff := by
        dsimp only [D_diff]; abel
      rwa [hsub_eq]
    obtain ⟨f, hf⟩ := (Divisor.linearlyEquivalent_iff hF).mp hlin_DT
    have hfG : (f : F) ∈ riemannRochSpace G := by
      rw [mem_riemannRochSpace_iff_neg_le_ord f.ne_zero]
      intro Q
      have hDT_nonneg : 0 ≤ D_T.coeff Q := by
        dsimp only [D_T]
        rw [AlgebraicGeometry.WeilDivisor.coeff, sum_apply]
        exact Finset.sum_nonneg fun R _ ↦ by
          change 0 ≤ (AlgebraicGeometry.WeilDivisor.ofPoint R.val).coeff Q
          by_cases hRQ : R.val = Q
          · rw [hRQ, AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self]; norm_num
          · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hRQ)]
      have hord := congrArg (fun D : Divisor k F ↦ D.coeff Q) hf
      rw [Divisor.coeff_principal, AlgebraicGeometry.WeilDivisor.coeff_sub] at hord
      omega
    let c := Divisor.goppaEvalLinearMap hP hGsupp ⟨(f : F), hfG⟩
    have hc_mem : c ∈ Divisor.goppaEvalCode hP hGsupp :=
      Divisor.mem_goppaEvalCode_iff.mpr ⟨⟨(f : F), hfG⟩, rfl⟩
    have hc_ne0 : c ≠ 0 := fun h0 ↦ by
      have hinj := Divisor.goppaEvalLinearMap_injective_of_degree_lt hF hPinj hP hGsupp
        (by simpa using hGlt)
      have hzero : (⟨(f : F), hfG⟩ : riemannRochSpace G) = 0 := hinj (by simpa [c] using h0)
      exact f.ne_zero (congrArg Subtype.val hzero)
    let I_T : Finset (Fin n) := Finset.univ.filter fun i ↦ (⟨P i, hP i⟩ : A) ∈ T
    have hI_card : I_T.card = m := by
      have himg : I_T.image (fun i : Fin n ↦ (⟨P i, hP i⟩ : A)) = T := by
        ext Q
        simp only [Finset.mem_image, I_T, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hiT, rfl⟩; exact hiT
        · intro hQT
          obtain ⟨i, _, hiQ⟩ := Finset.mem_image.mp (hTS hQT)
          exact ⟨i, hiQ ▸ hQT, hiQ⟩
      rw [← hTc, ← himg, Finset.card_image_of_injective _
        (fun _ _ h ↦ hPinj (congrArg Subtype.val h))]
    have hI_van : ∀ i ∈ I_T, c i = 0 := fun i hi ↦ by
      have hiT : (⟨P i, hP i⟩ : A) ∈ T := (Finset.mem_filter.mp hi).2
      have hDT_pos : 1 ≤ D_T.coeff (P i) := by
        dsimp only [D_T]
        rw [AlgebraicGeometry.WeilDivisor.coeff, sum_apply]
        change (1 : ℤ) ≤ ∑ Q ∈ T, (AlgebraicGeometry.WeilDivisor.ofPoint Q.val).coeff (P i)
        calc (1 : ℤ) = (AlgebraicGeometry.WeilDivisor.ofPoint (⟨P i, hP i⟩ : A).val).coeff (P i) :=
              (AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self (P i)).symm
          _ ≤ ∑ Q ∈ T, (AlgebraicGeometry.WeilDivisor.ofPoint Q.val).coeff (P i) :=
              Finset.single_le_sum
                (f := fun R : A ↦ (AlgebraicGeometry.WeilDivisor.ofPoint R.val).coeff (P i))
                (fun R _ ↦ by
                  by_cases hR : R.val = P i
                  · rw [hR, AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self]; norm_num
                  · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hR)]) hiT
      have hord : 0 < (P i).ord (f : F) := by
        have hc_eq := congrArg (fun D : Divisor k F ↦ D.coeff (P i)) hf
        rw [Divisor.coeff_principal, AlgebraicGeometry.WeilDivisor.coeff_sub, hGsupp i,
          sub_zero] at hc_eq
        omega
      have hval : (P i).valuation (f : F) < 1 :=
        ((P i).valuation_lt_one_iff_ord_pos f.ne_zero).mpr hord
      dsimp only [c]
      rw [Divisor.goppaEvalLinearMap_apply]
      exact ((P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i) _).mpr hval
    have hwt : hammingNorm c ≤ n - m := by
      have hsub : (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) ⊆ Finset.univ \ I_T := by
        intro i hi
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
          (Finset.mem_filter.mp hi).2 (hI_van i h)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I_T), Finset.card_univ, Fintype.card_fin,
        hI_card] at hle
      exact hle
    have hmin := Set.hammingMinDist_le_hammingNorm
      (Divisor.goppaEvalCode hP hGsupp).zero_mem hc_mem hc_ne0
    rw [hMDS.hammingMinDist_eq, Fintype.card_fin] at hmin
    omega
  have hres := PaperLib.AddCommGroup.subsumSet_eq_univ_of_ellipticBound hq2 hN htor.1 htor.2
    (by rw [hS_card]; exact hn) hk2 (by rw [hS_card]; exact hkn) hmds_bnd.2
    (by rw [hS_card]; exact hmds_bnd.1) hnot_univ
  have hcnt : closedPointCount k F 1 = Fintype.card A := by
    rw [closedPointCount_def, Nat.card_eq_fintype_card]
  exact ⟨hres.1, hS_card ▸ hres.2.1, hres.2.2.1, hcnt ▸ hres.2.2.2⟩

/-! ### 4. Concrete `[6, 3, 4]` Elliptic MDS Witness over `GaloisField 2 2` -/

/-- **Sharpness witness**: over `GaloisField 2 2` (`|k| = 4`), evaluating `L(2 P_∞ + P_{(0,0)})`
at the `6` rational places of `y^2 + y = x^3` outside `E(𝔽_2)` produces a `[6, 3, 4]` elliptic MDS
Goppa evaluation code attaining `n = 6`, `k = 3`, and `N_1 = 9`. -/
theorem exists_ellipticMDS_six_three_galoisField_four :
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
    ∃ (F : Type) (_ : Field F) (_ : Algebra (GaloisField 2 2) F)
      (_ : IsFunctionField (GaloisField 2 2) F)
      (P : Fin 6 → Place (GaloisField 2 2) F) (_ : Function.Injective P)
      (hP : ∀ i, (P i).degree = 1) (G : Divisor (GaloisField 2 2) F)
      (hG : ∀ i, G.coeff (P i) = 0),
      IsIntegrallyClosedIn (GaloisField 2 2) F ∧
        genus (GaloisField 2 2) F = 1 ∧
        0 < Divisor.degree G ∧ Divisor.degree G < 6 ∧
        TauCeti.IsMDS (Divisor.goppaEvalCode hP hG) ∧
        Module.finrank (GaloisField 2 2) (Divisor.goppaEvalCode hP hG) = 3 ∧
        closedPointCount (GaloisField 2 2) F 1 = 9 := by
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  classical
  let k := GaloisField 2 2
  have hk4 : Nat.card k = 4 := by
    dsimp only [k]
    rw [GaloisField.card 2 2 (by decide)]
    norm_num
  have h2 : (2 : k) = 0 := two_eq_zero_of_natCard_eq_four hk4
  have hchar2 : ∀ x : k, -x = x := fun x ↦ neg_eq_iff_add_eq_zero.mpr (by
    calc x + x = 2 * x := by ring
      _ = 0 := by rw [h2, zero_mul])
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hk4
  have hω3 : ω ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hω_ne : ω ≠ 0 ∧ ω ≠ 1 :=
    (sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hk4).mp hω
  have hω2_ne0 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω_ne.1
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h ↦ hω_ne.1 (by linear_combination hω - h - h2)
  have hω2_ne_ω : ω ^ 2 ≠ ω := fun h ↦
    hω_ne.2 (mul_left_cancel₀ hω_ne.1 (by linear_combination h))
  have hω_sq : ω ^ 2 + ω = 1 := by linear_combination hω - h2
  have hω2_sq : (ω ^ 2) ^ 2 + ω ^ 2 = 1 := by
    linear_combination (ω ^ 2 + 1 - ω) * hω - h2
  have hω2_3 : (ω ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]
  let W : WeierstrassCurve k := ⟨0, 0, 1, 0, 0⟩
  have hΔ : W.Δ = 1 := by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination -14 * h2
  let _ : W.IsElliptic := ⟨by rw [hΔ]; exact isUnit_one⟩
  have heq_iff : ∀ x y : k, W.toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 := fun x y ↦ by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp only [W, WeierstrassCurve.toAffine]
    simp only [zero_mul, one_mul, add_zero]
  have hns_iff : ∀ x y : k, W.toAffine.Nonsingular x y ↔ y ^ 2 + y = x ^ 3 := fun x y ↦ by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
      (by change W.Δ ≠ 0; rw [hΔ]; exact one_ne_zero), heq_iff]
  have hnegY : ∀ x y : k, W.toAffine.negY x y = y + 1 := fun x y ↦ by
    dsimp only [W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY]
    simp only [zero_mul, sub_zero]
    rw [hchar2 y, sub_eq_add_neg, hchar2 1]
  have hns_00 : W.toAffine.Nonsingular 0 0 := (hns_iff 0 0).mpr (by ring)
  have hns_01 : W.toAffine.Nonsingular 0 1 := (hns_iff 0 1).mpr (by linear_combination h2)
  have hns_1ω : W.toAffine.Nonsingular 1 ω := (hns_iff 1 ω).mpr (by rw [one_pow, hω_sq])
  have hns_1ω2 : W.toAffine.Nonsingular 1 (ω ^ 2) := (hns_iff 1 (ω ^ 2)).mpr
    (by rw [one_pow, hω2_sq])
  have hns_ωω : W.toAffine.Nonsingular ω ω := (hns_iff ω ω).mpr (by rw [hω_sq, hω3])
  have hns_ωω2 : W.toAffine.Nonsingular ω (ω ^ 2) := (hns_iff ω (ω ^ 2)).mpr
    (by rw [hω2_sq, hω3])
  have hns_ω2ω2 : W.toAffine.Nonsingular (ω ^ 2) (ω ^ 2) := (hns_iff (ω ^ 2) (ω ^ 2)).mpr
    (by rw [hω2_sq, hω2_3])
  have hns_ω2ω : W.toAffine.Nonsingular (ω ^ 2) ω := (hns_iff (ω ^ 2) ω).mpr
    (by rw [hω_sq, hω2_3])
  let A₀ : W.toAffine.Point := .some 0 0 hns_00
  let B₀ : W.toAffine.Point := .some 1 ω hns_1ω
  have hnegA : -A₀ = .some 0 1 hns_01 := by
    simp only [A₀, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
      true_and]
    rw [hnegY, zero_add]
  have hnegB : -B₀ = .some 1 (ω ^ 2) hns_1ω2 := by
    simp only [B₀, WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
      true_and]
    rw [hnegY]
    linear_combination hω - ω ^ 2 * h2
  have h2A : A₀ + A₀ = -A₀ := by
    have hne : (0 : k) ≠ W.toAffine.negY 0 0 := by rw [hnegY, zero_add]; exact zero_ne_one
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne, hnegA]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    have hslope : W.toAffine.slope 0 0 0 0 = 0 := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
      dsimp only [W, WeierstrassCurve.toAffine]
      simp
    refine ⟨?_, ?_⟩
    · dsimp only [W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX]
      rw [hslope]; simp
    · dsimp only [W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.negY]
      rw [hslope]; simp [hchar2 1]
  have h2B : B₀ + B₀ = -B₀ := by
    have hne : ω ≠ W.toAffine.negY 1 ω := by
      rw [hnegY]
      intro h
      exact one_ne_zero (by linear_combination -h)
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne, hnegB]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    have hslope : W.toAffine.slope 1 1 ω ω = 1 := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne]
      dsimp only [W, WeierstrassCurve.toAffine]
      simp only [one_pow, mul_one, mul_zero, zero_mul, add_zero, sub_zero]
      have hnum : (3 : k) = 1 := by linear_combination h2
      have hden : ω - W.toAffine.negY 1 ω = 1 := by
        rw [hnegY]
        linear_combination hchar2 1
      rw [hnum, hden, div_one]
    refine ⟨?_, ?_⟩
    · dsimp only [W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX]
      rw [hslope]
      linear_combination -h2
    · dsimp only [W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.negY]
      rw [hslope]
      linear_combination (-ω - ω ^ 2) * h2 + hω
  have h3A : (3 : ℤ) • A₀ = 0 := by
    rw [show (3 : ℤ) = 2 + 1 by decide, add_zsmul, two_zsmul, one_zsmul, h2A, neg_add_cancel]
  have h3B : (3 : ℤ) • B₀ = 0 := by
    rw [show (3 : ℤ) = 2 + 1 by decide, add_zsmul, two_zsmul, one_zsmul, h2B, neg_add_cancel]
  have hAB : A₀ + B₀ = .some ω ω hns_ωω := by
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne (zero_ne_one)]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    have hslope : W.toAffine.slope 0 1 0 ω = ω := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne zero_ne_one]
      have hden : (0 : k) - 1 = 1 := by rw [zero_sub]; exact hchar2 1
      have hnum : (0 : k) - ω = ω := by rw [zero_sub]; exact hchar2 ω
      rw [hnum, hden, div_one]
    refine ⟨?_, ?_⟩
    · dsimp only [W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX]
      rw [hslope]
      linear_combination hω - (1 + ω) * h2
    · dsimp only [W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.negY]
      rw [hslope]
      linear_combination (ω + 1) * hω - (1 + ω + ω ^ 2 + ω ^ 3) * h2
  have hAmB : A₀ - B₀ = .some (ω ^ 2) (ω ^ 2) hns_ω2ω2 := by
    rw [sub_eq_add_neg, hnegB]
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne zero_ne_one]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    have hslope : W.toAffine.slope 0 1 0 (ω ^ 2) = ω ^ 2 := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne zero_ne_one]
      have hden : (0 : k) - 1 = 1 := by rw [zero_sub]; exact hchar2 1
      have hnum : (0 : k) - ω ^ 2 = ω ^ 2 := by rw [zero_sub]; exact hchar2 (ω ^ 2)
      rw [hnum, hden, div_one]
    refine ⟨?_, ?_⟩
    · dsimp only [W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX]
      rw [hslope]
      linear_combination ω ^ 2 * hω - hω3 - (1 + ω ^ 2) * h2
    · dsimp only [W, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.negY]
      rw [hslope]
      linear_combination (ω ^ 4 + ω ^ 2) * hω + (ω ^ 2 + 1) * hω3 -
        (ω ^ 6 + ω ^ 5 + ω ^ 4 + ω ^ 3) * h2
  have hnegAB : -(A₀ + B₀) = .some ω (ω ^ 2) hns_ωω2 := by
    rw [hAB]
    simp only [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
      true_and]
    rw [hnegY]
    linear_combination hω - ω ^ 2 * h2
  have hnegAmB : -(A₀ - B₀) = .some (ω ^ 2) ω hns_ω2ω := by
    rw [hAmB]
    simp only [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
      true_and]
    rw [hnegY]
    linear_combination hω - ω * h2
  let z3A : ZMod 3 →+ W.toAffine.Point := ZMod.lift 3 ⟨zmultiplesHom _ A₀, by simpa using h3A⟩
  let z3B : ZMod 3 →+ W.toAffine.Point := ZMod.lift 3 ⟨zmultiplesHom _ B₀, by simpa using h3B⟩
  let φ : ZMod 3 × ZMod 3 →+ W.toAffine.Point := z3A.coprod z3B
  have hZ3 : ∀ w : ZMod 3, w = 0 ∨ w = 1 ∨ w = 2 := by decide
  have hφ_apply : ∀ a b : ZMod 3, φ (a, b) = (a.val : ℤ) • A₀ + (b.val : ℤ) • B₀ := fun a b ↦ by
    simp only [φ, AddMonoidHom.coprod_apply, z3A, z3B]
    have hlift : ∀ (x : W.toAffine.Point) (hx : (3 : ℤ) • x = 0) (c : ZMod 3),
        ZMod.lift 3 ⟨zmultiplesHom _ x, by simpa using hx⟩ c = (c.val : ℤ) • x := fun x hx c ↦ by
      rcases hZ3 c with rfl | rfl | rfl
      · simp
      · have hl1 : ZMod.lift 3 ⟨zmultiplesHom _ x, by simpa using hx⟩ ((1 : ℤ) : ZMod 3) =
            (1 : ℤ) • x := by
          rw [ZMod.lift_coe]; simp
        have hc1 : (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) := by decide
        have hv1 : ((1 : ZMod 3).val : ℤ) = 1 := by decide
        rw [hv1, hc1]; exact hl1
      · have hl2 : ZMod.lift 3 ⟨zmultiplesHom _ x, by simpa using hx⟩ ((2 : ℤ) : ZMod 3) =
            (2 : ℤ) • x := by
          rw [ZMod.lift_coe]; simp
        have hc2 : (2 : ZMod 3) = ((2 : ℤ) : ZMod 3) := by decide
        have hv2 : ((2 : ZMod 3).val : ℤ) = 2 := by decide
        rw [hv2, hc2]; exact hl2
    rw [hlift A₀ h3A a, hlift B₀ h3B b]
  let ptTag : W.toAffine.Point → Option (k × k)
    | .zero => none
    | .some x y _ => some (x, y)
  let tag : ZMod 3 × ZMod 3 → Option (k × k)
    | (0, 0) => none
    | (1, 0) => some (0, 0)
    | (2, 0) => some (0, 1)
    | (0, 1) => some (1, ω)
    | (0, 2) => some (1, ω ^ 2)
    | (1, 1) => some (ω, ω)
    | (2, 2) => some (ω, ω ^ 2)
    | (1, 2) => some (ω ^ 2, ω ^ 2)
    | (2, 1) => some (ω ^ 2, ω)
  have hptTag_φ : ∀ z : ZMod 3 × ZMod 3, ptTag (φ z) = tag z := fun ⟨a, b⟩ ↦ by
    have hv0 : ((0 : ZMod 3).val : ℤ) = 0 := by decide
    have hv1 : ((1 : ZMod 3).val : ℤ) = 1 := by decide
    have hv2 : ((2 : ZMod 3).val : ℤ) = 2 := by decide
    rw [hφ_apply a b]
    rcases hZ3 a with rfl | rfl | rfl <;> rcases hZ3 b with rfl | rfl | rfl
    · rw [hv0, zero_zsmul, zero_zsmul, zero_add]
    · rw [hv0, hv1, zero_zsmul, zero_add, one_zsmul]
    · have h2B' : (2 : ℤ) • B₀ = -B₀ := by rw [two_zsmul, h2B]
      rw [hv0, hv2, zero_zsmul, zero_add, h2B', hnegB]
    · rw [hv1, hv0, one_zsmul, zero_zsmul, add_zero]
    · rw [hv1, one_zsmul, one_zsmul, hAB]
    · have h2B' : (2 : ℤ) • B₀ = -B₀ := by rw [two_zsmul, h2B]
      rw [hv1, hv2, one_zsmul, h2B', ← sub_eq_add_neg, hAmB]
    · have h2A' : (2 : ℤ) • A₀ = -A₀ := by rw [two_zsmul, h2A]
      rw [hv2, hv0, zero_zsmul, add_zero, h2A', hnegA]
    · have h2A' : (2 : ℤ) • A₀ = -A₀ := by rw [two_zsmul, h2A]
      rw [hv2, hv1, h2A', one_zsmul, neg_add_eq_sub, ← neg_sub, hnegAmB]
    · have h2A' : (2 : ℤ) • A₀ = -A₀ := by rw [two_zsmul, h2A]
      have h2B' : (2 : ℤ) • B₀ = -B₀ := by rw [two_zsmul, h2B]
      rw [hv2, h2A', h2B', ← neg_add, hnegAB]
  let invTag : Option (k × k) → ZMod 3 × ZMod 3
    | none => (0, 0)
    | some (x, y) =>
      if x = 0 then (if y = 0 then (1, 0) else (2, 0))
      else if x = 1 then (if y = ω then (0, 1) else (0, 2))
      else if x = ω then (if y = ω then (1, 1) else (2, 2))
      else (if y = ω ^ 2 then (1, 2) else (2, 1))
  have hinv_tag : ∀ z : ZMod 3 × ZMod 3, invTag (tag z) = z := fun ⟨a, b⟩ ↦ by
    fin_cases a <;> fin_cases b <;>
      simp [tag, invTag, hω_ne.1, hω_ne.2, hω2_ne0, hω2_ne1, hω2_ne_ω, hω2_ne_ω.symm] <;> rfl
  have hφ_inj : Function.Injective φ := fun z₁ z₂ h ↦ by
    have h1 := congrArg ptTag h
    rw [hptTag_φ z₁, hptTag_φ z₂] at h1
    have h2 := congrArg invTag h1
    simpa [hinv_tag] using h2
  have hptTag_inj : Function.Injective ptTag := by
    intro P Q hPQ
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some _ _ _ => cases hPQ
    | some _ _ _ =>
      cases Q with
      | zero => cases hPQ
      | some _ _ _ =>
        dsimp only [ptTag] at hPQ
        cases hPQ
        rfl
  have hφ_surj : Function.Surjective φ := fun Q ↦ by
    cases Q with
    | zero => exact ⟨(0, 0), map_zero φ⟩
    | some x y hns =>
      have heq := (hns_iff x y).mp hns
      let _ := Fintype.ofFinite k
      have hx_mem : x ∈ ({0, 1, ω, ω ^ 2} : Finset k) := by
        rw [← univ_eq_zero_one_root_sq hk4 hω]
        exact Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
      have hy_of_x3 : x ^ 3 = 1 → y = ω ∨ y = ω ^ 2 := fun hx3 ↦ by
        have hy2 : (y + ω) * (y + ω ^ 2) = 0 := by
          have hid : (y + ω) * (y + ω ^ 2) =
              (y ^ 2 + y) + (y * (ω ^ 2 + ω + 1) - 2 * y) + ω ^ 3 := by ring
          rw [hid, heq, hx3, hω, h2, mul_zero, zero_mul, sub_zero, add_zero, hω3]
          calc (1 : k) + 1 = 2 := one_add_one_eq_two
            _ = 0 := h2
        rcases mul_eq_zero.mp hy2 with hy1 | hy2'
        · exact Or.inl (by rw [eq_neg_of_add_eq_zero_left hy1, hchar2])
        · exact Or.inr (by rw [eq_neg_of_add_eq_zero_left hy2', hchar2])
      have hhit : ∀ z : ZMod 3 × ZMod 3,
          tag z = some (x, y) → φ z = WeierstrassCurve.Affine.Point.some x y hns := fun z htz ↦
        hptTag_inj ((hptTag_φ z).trans htz)
      rcases hx_mem with hx0 | hx1 | hxω | hxω2
      · have hy01 : y = 0 ∨ y = 1 := by
          have hy2 : y * (y + 1) = 0 := by
            rw [hx0, zero_pow (by decide)] at heq
            linear_combination heq
          rcases mul_eq_zero.mp hy2 with rfl | hy1
          · exact Or.inl rfl
          · exact Or.inr (by rw [eq_neg_of_add_eq_zero_left hy1, hchar2])
        rcases hy01 with hy0 | hy1
        · exact ⟨(1, 0), hhit (1, 0) (by simp [tag, hx0, hy0])⟩
        · exact ⟨(2, 0), hhit (2, 0) (by simp [tag, hx0, hy1])⟩
      · have hx3 : x ^ 3 = 1 := by rw [hx1, one_pow]
        rcases hy_of_x3 hx3 with hyω | hyω2
        · exact ⟨(0, 1), hhit (0, 1) (by simp [tag, hx1, hyω])⟩
        · exact ⟨(0, 2), hhit (0, 2) (by simp [tag, hx1, hyω2])⟩
      · have hx3 : x ^ 3 = 1 := by rw [hxω, hω3]
        rcases hy_of_x3 hx3 with hyω | hyω2
        · exact ⟨(1, 1), hhit (1, 1) (by simp [tag, hxω, hyω])⟩
        · exact ⟨(2, 2), hhit (2, 2) (by simp [tag, hxω, hyω2])⟩
      · have hx3 : x ^ 3 = 1 := by rw [hxω2]; linear_combination (ω ^ 3 + 1) * hω3
        rcases hy_of_x3 hx3 with hyω | hyω2
        · exact ⟨(2, 1), hhit (2, 1) (by simp [tag, hxω2, hyω])⟩
        · exact ⟨(1, 2), hhit (1, 2) (by simp [tag, hxω2, hyω2])⟩
  let e_pt : ZMod 3 × ZMod 3 ≃+ W.toAffine.Point := AddEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  let _ : Fintype W.toAffine.Point := Fintype.ofEquiv _ e_pt.toEquiv
  have hcard_pt : Fintype.card W.toAffine.Point = 9 := by
    rw [← Fintype.card_congr e_pt.toEquiv]
    decide
  let F := W.toAffine.FunctionField
  have hF : IsFunctionField k F := W.toAffine.isFunctionField
  have hex : IsIntegrallyClosedIn k F := W.toAffine.isIntegrallyClosedIn_functionField
  have hg : genus k F = 1 := W.toAffine.genus_functionField
  have hcnt : closedPointCount k F 1 = 9 := by
    rw [closedPointCount_def, ← Nat.card_congr W.toAffine.pointEquivDegreeOnePlace,
      Nat.card_eq_fintype_card, hcard_pt]
  let S_idx : Fin 6 → ZMod 3 × ZMod 3 := ![(0, 1), (0, 2), (1, 1), (2, 2), (1, 2), (2, 1)]
  have hS_idx_inj : Function.Injective S_idx := by decide
  let S_pt : Fin 6 → W.toAffine.Point := fun i ↦ e_pt (S_idx i)
  have hS_pt_inj : Function.Injective S_pt := e_pt.injective.comp hS_idx_inj
  let P : Fin 6 → Place k F := fun i ↦ (W.toAffine.pointEquivDegreeOnePlace (S_pt i)).val
  have hPinj : Function.Injective P := fun i j h ↦
    hS_pt_inj ((W.toAffine.pointEquivDegreeOnePlace).injective (Subtype.ext h))
  have hP : ∀ i, (P i).degree = 1 := fun i ↦
    (W.toAffine.pointEquivDegreeOnePlace (S_pt i)).property
  let P_inf : Place k F := Place.infinity W.toAffine
  let P_A : Place k F := (W.toAffine.pointEquivDegreeOnePlace A₀).val
  have hP_inf_deg : P_inf.degree = 1 := Place.degree_infinity
  have hP_A_deg : P_A.degree = 1 := (W.toAffine.pointEquivDegreeOnePlace A₀).property
  let G : Divisor k F := (2 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P_inf +
    AlgebraicGeometry.WeilDivisor.ofPoint P_A
  have hG_deg : Divisor.degree G = 3 := by
    rw [Divisor.degree_add, Divisor.degree_zsmul, Divisor.degree_ofPoint,
      Divisor.degree_ofPoint, hP_inf_deg, hP_A_deg]
    norm_num
  have hGsupp : ∀ i, G.coeff (P i) = 0 := fun i ↦ by
    have hne_inf : P_inf ≠ P i := fun h ↦ by
      have h0 : (0 : W.toAffine.Point) = S_pt i :=
        (W.toAffine.pointEquivDegreeOnePlace).injective (Subtype.ext (by
          rw [WeierstrassCurve.Affine.Point.zero_def,
            WeierstrassCurve.Affine.coe_pointEquivDegreeOnePlace_zero]
          exact h))
      have h0' : (0, 0) = S_idx i := e_pt.injective ((map_zero e_pt).trans h0)
      revert h0'; fin_cases i <;> decide
    have hne_A : P_A ≠ P i := fun h ↦ by
      have hA : A₀ = S_pt i :=
        (W.toAffine.pointEquivDegreeOnePlace).injective (Subtype.ext h)
      have hA' : (1, 0) = S_idx i := e_pt.injective (by
        have h10 : e_pt (1, 0) = A₀ := by
          change φ (1, 0) = A₀
          rw [hφ_apply 1 0, show ((1 : ZMod 3).val : ℤ) = 1 by decide,
            show ((0 : ZMod 3).val : ℤ) = 0 by decide, one_zsmul, zero_zsmul, add_zero]
        exact h10.trans hA)
      revert hA'; fin_cases i <;> decide
    dsimp only [G]
    rw [AlgebraicGeometry.WeilDivisor.coeff_add, AlgebraicGeometry.WeilDivisor.coeff_zsmul,
      AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hne_inf.symm,
      AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hne_A.symm]
    norm_num
  have hdim3 : Module.finrank k (Divisor.goppaEvalCode hP hGsupp) = 3 := by
    have hns := Divisor.finrank_goppaEvalCode_of_nonspecial hF hex hPinj hP hGsupp
      (by rw [hg, hG_deg]; decide) (by rw [hG_deg]; simp)
    rw [hg, hG_deg] at hns
    omega
  have hne_bot : Divisor.goppaEvalCode hP hGsupp ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim3; omega
  have hmin_ge3 : 3 ≤ (Divisor.goppaEvalCode hP hGsupp : Set (Fin 6 → k)).hammingMinDist := by
    have hlow := Divisor.sub_degree_le_hammingMinDist_goppaEvalCode hF hPinj hP hGsupp hne_bot
    rw [Fintype.card_fin, hG_deg] at hlow
    omega
  have hmin_le4 : (Divisor.goppaEvalCode hP hGsupp : Set (Fin 6 → k)).hammingMinDist ≤ 4 := by
    have hup := finrank_add_hammingMinDist_le_card_add_one hne_bot
    rw [Fintype.card_fin, hdim3] at hup
    omega
  have hmin_eq4 : (Divisor.goppaEvalCode hP hGsupp : Set (Fin 6 → k)).hammingMinDist = 4 := by
    by_contra hne4
    have hmin3 : (Divisor.goppaEvalCode hP hGsupp : Set (Fin 6 → k)).hammingMinDist = 3 := by omega
    obtain ⟨c, hc_mem, hc_ne0, hc_norm⟩ := Set.exists_hammingNorm_eq_hammingMinDist
      (E := (Divisor.goppaEvalCode hP hGsupp).toAddSubgroup)
      (fun h ↦ hne_bot (Submodule.toAddSubgroup_injective h))
    rw [Submodule.coe_toAddSubgroup] at hc_norm
    have hc_mem' : c ∈ Divisor.goppaEvalCode hP hGsupp := hc_mem
    obtain ⟨⟨f, hfG⟩, hfeq⟩ := Divisor.mem_goppaEvalCode_iff.mp hc_mem'
    rw [← hfeq] at hc_ne0 hc_norm
    have hf0 : f ≠ 0 := fun h ↦ hc_ne0 (by
      rw [show (⟨f, hfG⟩ : riemannRochSpace G) = 0 from Subtype.ext h, map_zero])
    let Z : Finset (Fin 6) := Finset.univ.filter fun i ↦
      Divisor.goppaEvalLinearMap hP hGsupp ⟨f, hfG⟩ i = 0
    have hcm : hammingNorm (Divisor.goppaEvalLinearMap hP hGsupp ⟨f, hfG⟩) = 3 :=
      hc_norm.trans hmin3
    have hZ_card : Z.card = 3 := by
      let S_nz : Finset (Fin 6) := Finset.univ.filter fun i ↦
        Divisor.goppaEvalLinearMap hP hGsupp ⟨f, hfG⟩ i ≠ 0
      have hS_nz_card : S_nz.card = 3 := by
        rw [← hcm, hammingNorm]
      have hdisj_Z : Disjoint Z S_nz := Finset.disjoint_filter.mpr fun _ _ h0 hnz ↦ hnz h0
      have huniv_Z : Z ∪ S_nz = Finset.univ := by
        ext i
        simp only [Z, S_nz, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact em _
      have hsum_Z := Finset.card_union_of_disjoint hdisj_Z
      rw [huniv_Z, Finset.card_univ, Fintype.card_fin, hS_nz_card] at hsum_Z
      omega
    let D_Z : Divisor k F := ∑ i ∈ Z, AlgebraicGeometry.WeilDivisor.ofPoint (P i)
    have hDZ_deg : Divisor.degree D_Z = 3 := by
      rw [map_sum]; simp [hP, hZ_card]
    have hfDZ : f ∈ riemannRochSpace (G - D_Z) := mem_riemannRochSpace_iff.mpr fun Q ↦ by
      by_cases hQ : ∃ i ∈ Z, P i = Q
      · obtain ⟨i, hiZ, rfl⟩ := hQ
        have hDZ_c : D_Z.coeff (P i) = 1 := by
          dsimp only [D_Z]
          rw [AlgebraicGeometry.WeilDivisor.coeff, sum_apply, Finset.sum_eq_single i]
          · exact AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self (P i)
          · intro j _ hji
            exact AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm)
          · intro hi; exact absurd hiZ hi
        rw [AlgebraicGeometry.WeilDivisor.coeff_sub, hGsupp i, hDZ_c, zero_sub]
        have hzero : (P i).evalAtRational (hP i)
            ⟨f, Divisor.mem_integers_of_mem_riemannRochSpace (hGsupp i) hfG⟩ = 0 := by
          rw [← Divisor.goppaEvalLinearMap_apply hP hGsupp ⟨f, hfG⟩ i]
          exact (Finset.mem_filter.mp hiZ).2
        have hlt : (P i).valuation f < 1 :=
          ((P i).evalAtRational_eq_zero_iff_valuation_lt_one (hP i) _).mp hzero
        have hpos := ((P i).valuation_lt_one_iff_ord_pos hf0).mp hlt
        rw [(P i).valuation_eq_exp_neg_ord hf0, WithZero.exp_le_exp]
        omega
      · push Not at hQ
        have hDZ_c : D_Z.coeff Q = 0 := by
          dsimp only [D_Z]
          rw [AlgebraicGeometry.WeilDivisor.coeff, sum_apply]
          exact Finset.sum_eq_zero fun i hiZ ↦
            AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne fun h ↦ hQ i hiZ h.symm
        rw [AlgebraicGeometry.WeilDivisor.coeff_sub, hDZ_c, sub_zero]
        exact mem_riemannRochSpace_iff.mp hfG Q
    let E : Divisor k F := Divisor.principal hF (Units.mk0 f hf0) + G - D_Z
    have hE_nonneg : 0 ≤ E := fun Q ↦ by
      have hle := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfDZ Q
      have hsub_c := AlgebraicGeometry.WeilDivisor.coeff_sub G D_Z Q
      change (0 : ℤ) ≤ E.coeff Q
      dsimp only [E]
      rw [AlgebraicGeometry.WeilDivisor.coeff_sub, AlgebraicGeometry.WeilDivisor.coeff_add,
        Divisor.coeff_principal, Units.val_mk0]
      omega
    have hE_deg : Divisor.degree E = 0 := by
      rw [Divisor.degree_sub, Divisor.degree_add, Divisor.degree_principal hF, zero_add, hG_deg,
        hDZ_deg, sub_self]
    have hE_zero : E = 0 := (Divisor.degree_eq_zero_iff hF hE_nonneg).mp hE_deg
    have hlin : (Place.orderSystem hF).LinearlyEquivalent D_Z G := by
      rw [Divisor.linearlyEquivalent_iff hF]
      refine ⟨Units.mk0 f hf0, ?_⟩
      have heq0 := congrArg (· + (D_Z - G)) hE_zero
      dsimp only [E] at heq0
      abel_nf at heq0 ⊢
      exact heq0
    have hcls : ∑ i ∈ Z, W.toAffine.pointEquivDegreeZeroDivisorClass (S_pt i) =
        W.toAffine.pointEquivDegreeZeroDivisorClass A₀ := by
      apply Subtype.ext
      change ((Divisor.degreeClass W.toAffine.isFunctionField).ker.subtype
          (∑ i ∈ Z, W.toAffine.pointEquivDegreeZeroDivisorClass (S_pt i))) =
        ((Divisor.degreeClass W.toAffine.isFunctionField).ker.subtype
          (W.toAffine.pointEquivDegreeZeroDivisorClass A₀))
      rw [map_sum]
      simp only [AddSubgroup.coe_subtype,
        WeierstrassCurve.Affine.val_pointEquivDegreeZeroDivisorClass]
      change ∑ i ∈ Z, (Place.orderSystem hF).divisorClass
          (AlgebraicGeometry.WeilDivisor.pointDifference (P i) P_inf) =
        (Place.orderSystem hF).divisorClass
          (AlgebraicGeometry.WeilDivisor.pointDifference P_A P_inf)
      rw [← map_sum, AlgebraicGeometry.WeilDivisor.OrderSystem.divisorClass_eq_iff,
        AlgebraicGeometry.WeilDivisor.OrderSystem.linearlyEquivalent_iff]
      rw [AlgebraicGeometry.WeilDivisor.OrderSystem.linearlyEquivalent_iff] at hlin
      have hdiff : ∑ i ∈ Z, AlgebraicGeometry.WeilDivisor.pointDifference (P i) P_inf -
          AlgebraicGeometry.WeilDivisor.pointDifference P_A P_inf = D_Z - G := by
        simp_rw [AlgebraicGeometry.WeilDivisor.pointDifference, sub_eq_add_neg,
          Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, hZ_card,
          ← natCast_zsmul]
        dsimp only [D_Z, G]
        abel
      rwa [hdiff]
    have hpt_sum : ∑ i ∈ Z, S_pt i = A₀ :=
      W.toAffine.pointEquivDegreeZeroDivisorClass.injective (by rwa [map_sum])
    have hidx_sum : ∑ i ∈ Z, S_idx i = (1, 0) := by
      have hA_eq : e_pt (1, 0) = A₀ := by
        change φ (1, 0) = A₀
        rw [hφ_apply 1 0, show ((1 : ZMod 3).val : ℤ) = 1 by decide,
          show ((0 : ZMod 3).val : ℤ) = 0 by decide, one_zsmul, zero_zsmul, add_zero]
      apply e_pt.injective
      rw [map_sum, hA_eq]
      exact hpt_sum
    have hno : ∀ T : Finset (Fin 6), T.card = 3 → ∑ i ∈ T, S_idx i ≠ (1, 0) := by decide
    exact hno Z hZ_card hidx_sum
  have hMDS : TauCeti.IsMDS (Divisor.goppaEvalCode hP hGsupp) := by
    rw [isMDS_iff_of_ne_bot hne_bot, hdim3, hmin_eq4, Fintype.card_fin]
  exact ⟨F, inferInstance, inferInstance, hF, P, hPinj, hP, G, hGsupp, hex, hg,
    by rw [hG_deg]; decide, by rw [hG_deg]; decide, hMDS, hdim3, hcnt⟩

end PaperLib.FunctionField
