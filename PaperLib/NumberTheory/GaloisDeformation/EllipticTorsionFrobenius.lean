module

public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic

import PaperLib.RepresentationTheory.Algebra.ModularTraceRigidity
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Determinant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Frobenius
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FaithfullyFlat

/-!
# Mod-`p` Elliptic Torsion Frobenius Relations and Brauer–Nesbitt Isomorphism

This module develops the $\mathbb{F}_p$-linear structure, cyclotomic determinant formula,
Eichler–Shimura Frobenius characteristic polynomial, and Chebotarev + Brauer–Nesbitt isomorphism
theorem for mod-$p$ Galois representations of elliptic curves over number fields.

## Main definitions

- `PaperLib.NumberTheory.modPGaloisRepEnd`

## Main results

- `PaperLib.NumberTheory.torsionPoints_zmod_finrank`
- `PaperLib.NumberTheory.modPGaloisRepEnd_apply`
- `PaperLib.NumberTheory.modPGaloisRep_end_det_eq_cyclotomic`
- `PaperLib.NumberTheory.padicInt_toZMod_cyclotomicCharacter_eq_absNorm`
- `PaperLib.NumberTheory.modPGaloisRepEnd_frobenius_poly`
- `PaperLib.NumberTheory.trace_modPGaloisRepEnd_eq_frobeniusTrace`
- `PaperLib.NumberTheory.areModPTorsionIso_of_isModPIrreducible_of_frobeniusTrace_modEq`

## References

- J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), 259–331.
- C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  Wiley-Interscience, 1962 (Brauer–Nesbitt theorem).
-/

public section

open scoped NumberField Pointwise

universe u

namespace PaperLib.NumberTheory

section ZModStructureAndDeterminant

/-- Scalar multiplication of `ZMod p` on the geometric `p`-torsion subgroup
`W.torsionPoints K p`. -/
noncomputable scoped instance instModuleZModTorsionPoints
    {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (p : ℕ) :
    Module (ZMod p) (W.torsionPoints K p) :=
  AddCommGroup.zmodModule fun P ↦ Subtype.ext (by
    rw [AddSubgroup.coe_nsmul, ← natCast_zsmul]
    exact AddSubgroup.torsionBy.nsmul_iff.mp P.property)

private lemma zmod_smul_eq_val_nsmul {n : ℕ} [NeZero n] {M : Type*} [AddCommGroup M]
    [Module (ZMod n) M] (c : ZMod n) (x : M) : c • x = c.val • x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]

private lemma zmod_intCast_val_zsmul {p : ℕ} [NeZero p] {M : Type*} [AddCommGroup M]
    (x : M) (hx : p • x = 0) (z : ℤ) :
    (((z : ZMod p).val : ℤ)) • x = z • x := by
  have hx' : (p : ℤ) • x = 0 := by rwa [natCast_zsmul]
  have hdvd : (p : ℤ) ∣ z - (((z : ZMod p).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hz : z = (((z : ZMod p).val : ℤ)) + (p : ℤ) * q := by linarith
  conv_rhs => rw [hz, add_zsmul, mul_comm (p : ℤ) q, mul_zsmul, hx', zsmul_zero, add_zero]

/-- For any elliptic curve `W` over a characteristic-zero field `K` and any prime `p`, the
geometric `p`-torsion subgroup `W.torsionPoints K p` is a `2`-dimensional vector space over
`ZMod p`. -/
theorem torsionPoints_zmod_finrank
    {K : Type u} [Field K] [CharZero K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic] {p : ℕ} [Fact p.Prime] :
    Module.finrank (ZMod p) (W.torsionPoints K p) = 2 := by
  have hp_ne : ((p : ℤ) : AlgebraicClosure K) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hcard : Nat.card (W.torsionPoints K p) = p ^ 2 := by
    convert (W.baseChange (AlgebraicClosure K)).natCard_torsionBy (n := (p : ℤ)) hp_ne
    exact (Int.natAbs_natCast p).symm
  have : Finite (W.torsionPoints K p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)
  have hcard_mod : Nat.card (W.torsionPoints K p) =
      Nat.card (ZMod p) ^ Module.finrank (ZMod p) (W.torsionPoints K p) :=
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := W.torsionPoints K p)
  rw [hcard, Nat.card_zmod] at hcard_mod
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard_mod.symm

/-- The mod-`p` Galois representation of `W` over `K` viewed as a monoid homomorphism into
`ZMod p`-linear endomorphisms of `W.torsionPoints K p`. -/
noncomputable def modPGaloisRepEnd
    (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (p : ℕ) :
    Field.absoluteGaloisGroup K →* (W.torsionPoints K p →ₗ[ZMod p] W.torsionPoints K p) where
  toFun σ := AddMonoidHom.toZModLinearMap p
    (Multiplicative.toAdd (W.modPGaloisRep K p σ)).toAddMonoidHom
  map_one' := by
    ext P
    simp [map_one]
  map_mul' σ τ := by
    ext P
    simp [map_mul, AddAut.add_apply]

/-- Evaluation of `PaperLib.NumberTheory.modPGaloisRepEnd` agrees with `W.modPGaloisRep`. -/
@[simp]
theorem modPGaloisRepEnd_apply
    (K : Type u) [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) (p : ℕ)
    (σ : Field.absoluteGaloisGroup K) (P : W.torsionPoints K p) :
    modPGaloisRepEnd K W p σ P = Multiplicative.toAdd (W.modPGaloisRep K p σ) P := by
  rw [modPGaloisRepEnd]
  rfl

private lemma tateModule_proj_one_surjective
    {K : Type u} [Field K] [CharZero K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic] {p : ℕ} [Fact p.Prime] :
    Function.Surjective (TauCeti.TateModule.proj (p := p)
      (A := (W.baseChange (AlgebraicClosure K)).toAffine.Point) 1) := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpK : (p : AlgebraicClosure K) ≠ 0 := by exact_mod_cast hp_ne
  refine TauCeti.TateModule.proj_surjective ?_ 1
  exact TauCeti.TateModule.tateModuleTransition_surjective_of_natCard (r := 2) hp_ne fun n ↦ by
    convert WeierstrassCurve.natCard_tateModuleLevel (W.baseChange (AlgebraicClosure K)) hpK n

private lemma padicInt_toZModPow_one_val {p : ℕ} [Fact p.Prime] (c : ℤ_[p]) :
    (PadicInt.toZModPow 1 c).val = (PadicInt.toZMod c).val := by
  have hker : RingHom.ker (PadicInt.toZMod (p := p)) =
      RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
    rw [PadicInt.ker_toZMod, PadicInt.ker_toZModPow, pow_one]
    exact PadicInt.maximalIdeal_eq_span_p
  have hsub : c - (PadicInt.toZMod c).val ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, show PadicInt.toZMod c = c.zmodRepr from rfl,
      ZMod.natCast_zmod_val, sub_self]
  rw [hker, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at hsub
  rw [hsub, ZMod.val_natCast, pow_one]
  exact Nat.mod_eq_of_lt (ZMod.val_lt _)

private lemma proj1_smul_zmod
    {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) {p : ℕ} [Fact p.Prime] (c : ℤ_[p])
    (x : TauCeti.TateModule p (W.baseChange (AlgebraicClosure K)).toAffine.Point) :
    ((TauCeti.TateModule.proj 1 (c • x) :
        TauCeti.TateModuleLevel p (W.baseChange (AlgebraicClosure K)).toAffine.Point 1) :
        (W.baseChange (AlgebraicClosure K)).toAffine.Point) =
      (((PadicInt.toZMod c : ZMod p) •
        (⟨(TauCeti.TateModule.proj 1 x).val, by
          have hx' : p • (TauCeti.TateModule.proj 1 x).val = 0 := by
            simpa only [pow_one] using AddSubgroup.torsionBy.nsmul_iff.mp
              (TauCeti.TateModule.proj 1 x).property
          exact AddSubgroup.torsionBy.nsmul_iff.mpr hx'⟩ :
          W.torsionPoints K p) : W.torsionPoints K p) :
        (W.baseChange (AlgebraicClosure K)).toAffine.Point) := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (Fact.out : p.Prime).ne_zero⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [TauCeti.TateModule.proj_smul, zmod_smul_eq_val_nsmul, zmod_smul_eq_val_nsmul]
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, padicInt_toZModPow_one_val]

/-- For any elliptic curve `W` over a characteristic-zero field `K`, any prime `p`, and any
`σ ∈ Gal(K^{alg}/K)`, the determinant of `modPGaloisRepEnd K W p σ` over `ZMod p` equals the
mod-`p` reduction of `cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv`. -/
theorem modPGaloisRep_end_det_eq_cyclotomic
    {K : Type u} [Field K] [CharZero K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (σ : Field.absoluteGaloisGroup K) :
    LinearMap.det (modPGaloisRepEnd K W p σ) =
      PadicInt.toZMod ((cyclotomicCharacter (AlgebraicClosure K) p) σ.toRingEquiv) := by
  let Kbar := AlgebraicClosure K
  let σGal : Gal(Kbar/K) := σ
  have hp_ne : (p : Kbar) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨eT⟩ := WeierstrassCurve.nonempty_linearEquiv_tateModule (W.baseChange Kbar) (ℓ := p) hp_ne
  have hdec : (fun a b : Kbar ↦ Classical.propDecidable (a = b)) = ‹DecidableEq Kbar› := by
    funext a b; exact Subsingleton.elim _ _
  rw [hdec] at eT
  let bT : Module.Basis (Fin 2) ℤ_[p]
      (TauCeti.TateModule p (W.baseChange Kbar).toAffine.Point) :=
    (Pi.basisFun ℤ_[p] (Fin 2)).map eT.symm
  let proj1 : TauCeti.TateModule p (W.baseChange Kbar).toAffine.Point →+ W.torsionPoints K p :=
    { toFun := fun x ↦ ⟨(TauCeti.TateModule.proj 1 x).val, by
        have hx' : p • (TauCeti.TateModule.proj 1 x).val = 0 := by
          simpa only [pow_one] using AddSubgroup.torsionBy.nsmul_iff.mp
            (TauCeti.TateModule.proj 1 x).property
        exact AddSubgroup.torsionBy.nsmul_iff.mpr hx'⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }
  have hproj_surj : Function.Surjective proj1 := by
    intro P
    have hP2 : (p ^ 1) • P.val = 0 := by
      simpa only [pow_one] using AddSubgroup.torsionBy.nsmul_iff.mp P.property
    obtain ⟨x, hx⟩ := tateModule_proj_one_surjective W
      ⟨P.val, AddSubgroup.torsionBy.nsmul_iff.mpr hP2⟩
    exact ⟨x, Subtype.ext (congrArg
      (fun a : TauCeti.TateModuleLevel p (W.baseChange Kbar).toAffine.Point 1 ↦
        (a : (W.baseChange Kbar).toAffine.Point)) hx)⟩
  have hproj_smul : ∀ (c : ℤ_[p])
      (x : TauCeti.TateModule p (W.baseChange Kbar).toAffine.Point),
      proj1 (c • x) = PadicInt.toZMod c • proj1 x :=
    fun c x ↦ Subtype.ext (proj1_smul_zmod W c x)
  have hproj_gal : ∀ x : TauCeti.TateModule p (W.baseChange Kbar).toAffine.Point,
      proj1 ((W.tateModuleGaloisRepresentation p σGal) x) =
        modPGaloisRepEnd K W p σ (proj1 x) := by
    intro x
    apply Subtype.ext
    have hcoe := WeierstrassCurve.coe_proj_tateModuleGaloisRepresentation (W := W) (K := Kbar)
      (ℓ := p) σGal x 1
    change ((TauCeti.TateModule.proj 1
      ((W.tateModuleGaloisRepresentation p σGal) x) :
      TauCeti.TateModuleLevel p (W.baseChange Kbar).toAffine.Point 1) :
      (W.baseChange Kbar).toAffine.Point) =
      ((Multiplicative.toAdd (W.modPGaloisRep K p σ) (proj1 x) :
        W.torsionPoints K p) : (W.baseChange Kbar).toAffine.Point)
    rw [hcoe, WeierstrassCurve.coe_modPGaloisRep_apply]
    rfl
  let b0Fam : Fin 2 → W.torsionPoints K p := fun i ↦ proj1 (bT i)
  have hspan : ⊤ ≤ Submodule.span (ZMod p) (Set.range b0Fam) := by
    intro P _
    obtain ⟨x, rfl⟩ := hproj_surj P
    rw [← bT.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [hproj_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : Module.finrank (ZMod p) (W.torsionPoints K p) = 2 := torsionPoints_zmod_finrank W
  let b0 : Module.Basis (Fin 2) (ZMod p) (W.torsionPoints K p) :=
    basisOfTopLeSpanOfCardEqFinrank b0Fam hspan (by rw [Fintype.card_fin, hfin])
  let M_T : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
    LinearMap.toMatrix bT bT (W.tateModuleGaloisRepresentation p σGal)
  let M_0 : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    LinearMap.toMatrix b0 b0 (modPGaloisRepEnd K W p σ)
  have hmat : M_0 = (PadicInt.toZMod).mapMatrix M_T := by
    ext i j
    have hEq := congrArg proj1
      (bT.sum_repr ((W.tateModuleGaloisRepresentation p σGal) (bT j)))
    rw [hproj_gal, map_sum] at hEq
    have hb0_apply : ∀ k : Fin 2, b0 k = proj1 (bT k) :=
      fun k ↦ congrFun (coe_basisOfTopLeSpanOfCardEqFinrank b0Fam hspan _) k
    have hEq' : modPGaloisRepEnd K W p σ (b0 j) =
        ∑ k : Fin 2, PadicInt.toZMod (M_T k j) • b0 k := by
      rw [hb0_apply j, ← hEq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hproj_smul, hb0_apply k]
      dsimp [M_T]
      rw [LinearMap.toMatrix_apply]
    have hcoeff := congrArg (fun v ↦ b0.repr v i) hEq'
    have hrhs : b0.repr (∑ k : Fin 2, PadicInt.toZMod (M_T k j) • b0 k) i =
        PadicInt.toZMod (M_T i j) := by
      have hlin : (∑ k : Fin 2, PadicInt.toZMod (M_T k j) • b0 k) =
          Finsupp.linearCombination (ZMod p) b0
            (Finsupp.equivFunOnFinite.symm fun k ↦ PadicInt.toZMod (M_T k j)) := by
        simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      rw [hlin, b0.repr_linearCombination]
      rfl
    rw [hrhs] at hcoeff
    simpa [M_0, LinearMap.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply] using hcoeff
  rw [← LinearMap.det_toMatrix b0 (modPGaloisRepEnd K W p σ)]
  change Matrix.det M_0 = _
  rw [hmat, ← RingHom.map_det]
  have hdetT : Matrix.det M_T =
      LinearMap.det (W.tateModuleGaloisRepresentation p σGal) :=
    LinearMap.det_toMatrix bT (W.tateModuleGaloisRepresentation p σGal)
  rw [hdetT]
  have hcyc := TauCeti.det_tateModuleGaloisRepresentation (W := W) (K := Kbar) hp_ne σGal
  exact congrArg PadicInt.toZMod hcyc

/-- At an unramified prime `v ∤ p` of `𝓞 K` and an arithmetic Frobenius `σ|_L` at a prime `Q | v`
of a normal extension `L / K` inside `AlgebraicClosure K` containing all `p`-th roots of unity,
`PadicInt.toZMod ((cyclotomicCharacter (AlgebraicClosure K) p) σ.toRingEquiv)` equals
`(Ideal.absNorm v.asIdeal : ZMod p)`. -/
theorem padicInt_toZMod_cyclotomicCharacter_eq_absNorm
    {K : Type u} [Field K] [NumberField K]
    {L : IntermediateField K (AlgebraicClosure K)} [Normal K L]
    {p : ℕ} [Fact p.Prime]
    (hμ : ∀ ζ : AlgebraicClosure K, ζ ^ p = 1 → ζ ∈ L)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    {Q : Ideal (𝓞 L)} [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (σ : Field.absoluteGaloisGroup K)
    (hfrob : IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom L σ) Q) :
    PadicInt.toZMod ((cyclotomicCharacter (AlgebraicClosure K) p) σ.toRingEquiv) =
      (Ideal.absNorm v.asIdeal : ZMod p) := by
  let Kbar := AlgebraicClosure K
  let σGal : Gal(Kbar/K) := σ
  have hp : p.Prime := Fact.out
  have : NeZero (p : ℕ) := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p Kbar)
    (Polynomial.degree_cyclotomic_pos p Kbar hp.pos).ne'
  have hζ : IsPrimitiveRoot ζ p := (Polynomial.isRoot_cyclotomic_iff).mp hζ_root
  have hζ_mem : ζ ∈ L := hμ ζ hζ.pow_eq_one
  let ζL : L := ⟨ζ, hζ_mem⟩
  have hζL_pow : ζL ^ p = 1 := Subtype.ext hζ.pow_eq_one
  have hζL_int : IsIntegral ℤ ζL :=
    IsIntegral.of_pow hp.pos (by rw [hζL_pow]; exact isIntegral_one)
  let ζO : 𝓞 L := ⟨ζL, hζL_int⟩
  have hζO_pow : ζO ^ p = 1 := Subtype.ext hζL_pow
  let c : ZMod p := PadicInt.toZMod ((cyclotomicCharacter Kbar p) σ.toRingEquiv)
  have hspec := cyclotomicCharacter.spec p (n := 1) σ.toRingEquiv ζ
    (by simpa [pow_one] using hζ.pow_eq_one)
  have hval1 : (PadicInt.toZModPow 1 ((cyclotomicCharacter Kbar p) σ.toRingEquiv : ℤ_[p])).val =
      c.val :=
    padicInt_toZModPow_one_val _
  have hc_pow : σ.toRingEquiv ζ = ζ ^ c.val := by rwa [hval1] at hspec
  have hσL_ζ : (AlgEquiv.restrictNormalHom L σGal) ζL = ζL ^ c.val := by
    apply Subtype.ext
    change algebraMap L Kbar (AlgEquiv.restrictNormal σGal L ζL) = ζ ^ c.val
    rw [AlgEquiv.restrictNormal_commutes σGal L ζL]
    exact hc_pow
  have hσO_ζ : (AlgEquiv.restrictNormalHom L σ) • ζO = ζO ^ c.val := by
    apply Subtype.ext
    exact hσL_ζ
  have hfrob_mem :
      (AlgEquiv.restrictNormalHom L σ) • ζO - ζO ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ∈ Q :=
    hfrob ζO
  have hcard_eq : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Ideal.absNorm v.asIdeal := by
    rw [← Q.over_def v.asIdeal, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [hσO_ζ, hcard_eq] at hfrob_mem
  by_contra hne
  let d : ZMod p := c - (Ideal.absNorm v.asIdeal : ZMod p)
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun hz ↦ hd_ne (by
    rw [← ZMod.natCast_zmod_val d, hz, Nat.cast_zero])
  have hd_lt : d.val < p := ZMod.val_lt d
  let ξO : 𝓞 L := ζO ^ d.val
  have hξ_pow : ξO ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζO_pow, one_pow]
  have hξ_ne : ξO ≠ 1 := by
    intro h1
    have h1' : ζ ^ d.val = 1 := congrArg (fun x : 𝓞 L ↦ ((x : L) : Kbar)) h1
    have hdvd : p ∣ d.val := hζ.dvd_of_pow_eq_one d.val h1'
    exact absurd (Nat.le_of_dvd hd_pos hdvd) (not_le_of_gt hd_lt)
  have hpow_mod : ∀ n : ℕ, ζO ^ n = ζO ^ (n % p) := fun n ↦ by
    calc ζO ^ n = ζO ^ (p * (n / p) + n % p) := by rw [Nat.div_add_mod]
      _ = (ζO ^ p) ^ (n / p) * ζO ^ (n % p) := by rw [pow_add, pow_mul]
      _ = ζO ^ (n % p) := by rw [hζO_pow, one_pow, one_mul]
  have hmem_ξ : ξO - 1 ∈ Q := by
    have hpow_c : c.val % p = (d.val + Ideal.absNorm v.asIdeal) % p := by
      have hc_eq : c = d + (Ideal.absNorm v.asIdeal : ZMod p) := by simp [d]
      rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
      simpa [ZMod.natCast_zmod_val] using hc_eq
    have hζ_pow_eq : ζO ^ c.val = ζO ^ (d.val + Ideal.absNorm v.asIdeal) := by
      rw [hpow_mod c.val, hpow_mod (d.val + Ideal.absNorm v.asIdeal), hpow_c]
    rw [hζ_pow_eq, pow_add] at hfrob_mem
    have hfac : ζO ^ d.val * ζO ^ Ideal.absNorm v.asIdeal - ζO ^ Ideal.absNorm v.asIdeal =
        (ξO - 1) * ζO ^ Ideal.absNorm v.asIdeal := by ring
    rw [hfac] at hfrob_mem
    rcases (inferInstance : Q.IsPrime).mem_or_mem hfrob_mem with h | h
    · exact h
    · exfalso
      have h1 : (1 : 𝓞 L) ∈ Q := by
        have hmul := Q.mul_mem_right (ζO ^ (p - Ideal.absNorm v.asIdeal % p)) h
        have hpow_one : ζO ^ Ideal.absNorm v.asIdeal *
            ζO ^ (p - Ideal.absNorm v.asIdeal % p) = 1 := by
          rw [← pow_add, hpow_mod]
          have hlt : Ideal.absNorm v.asIdeal % p < p := Nat.mod_lt _ hp.pos
          have hdiv := Nat.div_add_mod (Ideal.absNorm v.asIdeal) p
          have hrem : Ideal.absNorm v.asIdeal % p + (p - Ideal.absNorm v.asIdeal % p) = p :=
            Nat.add_sub_cancel' hlt.le
          have hmul_p : Ideal.absNorm v.asIdeal + (p - Ideal.absNorm v.asIdeal % p) =
              p * (Ideal.absNorm v.asIdeal / p + 1) := by
            calc Ideal.absNorm v.asIdeal + (p - Ideal.absNorm v.asIdeal % p)
                = p * (Ideal.absNorm v.asIdeal / p) +
                    (Ideal.absNorm v.asIdeal % p + (p - Ideal.absNorm v.asIdeal % p)) := by
                  rw [← add_assoc, hdiv]
              _ = p * (Ideal.absNorm v.asIdeal / p) + p := by rw [hrem]
              _ = p * (Ideal.absNorm v.asIdeal / p + 1) := by ring
          rw [hmul_p, Nat.mul_mod_right, pow_zero]
        simpa [hpow_one] using hmul
      exact (inferInstance : Q.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
  have hgeom : (∑ i ∈ Finset.range p, ξO ^ i) = 0 := by
    have hmul : (ξO - 1) * ∑ i ∈ Finset.range p, ξO ^ i = 0 := by
      rw [mul_comm, geom_sum_mul, hξ_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hξ_ne)
  let P : Polynomial (𝓞 L) := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hroot : P.IsRoot ξO := by
    rw [Polynomial.IsRoot, ← Polynomial.coe_evalRingHom, map_sum]
    simpa [Polynomial.coe_evalRingHom] using hgeom
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have heval1 : Polynomial.eval (1 : 𝓞 L) P = (p : 𝓞 L) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  have heval := congrArg (Polynomial.eval (1 : 𝓞 L)) hR
  rw [heval1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at heval
  have hp_mem_Q : (p : 𝓞 L) ∈ Q := by
    rw [heval]
    exact Q.mul_mem_right _ (by simpa using Q.neg_mem hmem_ξ)
  have hp_mem_v : (p : 𝓞 K) ∈ v.asIdeal :=
    (Ideal.mem_of_liesOver Q v.asIdeal (p : 𝓞 K)).mpr (by simpa using hp_mem_Q)
  exact hvp hp_mem_v

end ZModStructureAndDeterminant

section LocalGlobalFrobeniusPoly

private lemma frobeniusTrace_baseChange_of_ringEquiv
    {F₁ F₂ : Type*} [Field F₁] [Finite F₁] [Field F₂] [Finite F₂]
    (e : F₁ ≃+* F₂) (E : WeierstrassCurve F₁) [E.IsElliptic] :
    (let _ : Algebra F₁ F₂ := e.toRingHom.toAlgebra; (E.baseChange F₂).frobeniusTrace) =
      E.frobeniusTrace := by
  classical
  let _ : Algebra F₁ F₂ := e.toRingHom.toAlgebra
  have : (E.baseChange F₂).IsElliptic := inferInstance
  have hcardF : Nat.card F₂ = Nat.card F₁ := Nat.card_congr e.symm.toEquiv
  let f : F₁ →ₐ[F₁] F₂ := Algebra.algHom F₁ F₁ F₂
  have hf : ∀ a : F₁, f a = e a := fun _ ↦ rfl
  have hbij : Function.Bijective (WeierstrassCurve.Affine.Point.map f
      (W' := E.toAffine)) := by
    constructor
    · exact WeierstrassCurve.Affine.Point.map_injective f
    · intro Q
      cases Q with
      | zero => exact ⟨0, map_zero _⟩
      | some x y h =>
        have h' : (E.toAffine.baseChange F₂).Nonsingular (f (e.symm x)) (f (e.symm y)) := by
          simpa [hf] using h
        have hns : (E.toAffine.baseChange F₁).Nonsingular (e.symm x) (e.symm y) :=
          (WeierstrassCurve.Affine.baseChange_nonsingular E.toAffine
            (f := f) e.injective _ _).mp h'
        refine ⟨WeierstrassCurve.Affine.Point.some (e.symm x) (e.symm y) hns, ?_⟩
        rw [WeierstrassCurve.Affine.Point.map_some]
        simp [hf]
  let e0 : E.toAffine.Point ≃ (E.baseChange F₂).toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve.Affine F₁ ↦ V.Point)
      (WeierstrassCurve.Affine.baseChange_self E.toAffine).symm).toEquiv.trans
      (Equiv.ofBijective _ hbij)
  have hcardPt : (E.baseChange F₂).pointCount = E.pointCount := by
    rw [E.pointCount_eq_card_point, (E.baseChange F₂).pointCount_eq_card_point]
    exact Nat.card_congr e0.symm
  rw [E.frobeniusTrace_def, (E.baseChange F₂).frobeniusTrace_def, hcardF, hcardPt]

private lemma residue_frob_of_isArithFrobAt
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    [Finite (𝓞 K ⧸ v.asIdeal)] [Finite (𝓞 L ⧸ w.asIdeal)]
    [Algebra (v.adicCompletion K) (w.adicCompletion L)]
    [instVal : ValuativeExtension (v.adicCompletion K) (w.adicCompletion L)]
    [Module.Finite (v.adicCompletion K) (w.adicCompletion L)]
    {σL : Gal(L/K)} (hstab : σL ∈ MulAction.stabilizer Gal(L/K) w.asIdeal)
    (hfrob : IsArithFrobAt (𝓞 K) σL w.asIdeal)
    (τ : Gal(w.adicCompletion L/v.adicCompletion K))
    (hτ_stab : ∀ y : 𝓞 L ⧸ w.asIdeal,
      w.residueFieldEquivAdicCompletion
        (((Ideal.Quotient.stabilizerHom w.asIdeal
          (Ideal.under (𝓞 K) w.asIdeal) Gal(L/K)) ⟨σL, hstab⟩) y) =
        (MulSemiringAction.toAlgAut Gal(w.adicCompletion L/v.adicCompletion K)
          (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.adicCompletion K)).integer)
          (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (w.adicCompletion L)).integer) τ)
          (w.residueFieldEquivAdicCompletion y)) :
    ∀ x : IsLocalRing.ResidueField ↥(ValuativeRel.valuation (w.adicCompletion L)).integer,
      τ • x =
        x ^ Nat.card (IsLocalRing.ResidueField
          ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) := by
  intro x
  have hcard_Kv :
      Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) =
        Ideal.absNorm v.asIdeal := by
    rw [Nat.card_congr v.residueFieldEquivAdicCompletion.symm.toEquiv, Ideal.absNorm_eq_natCard]
  obtain ⟨y, rfl⟩ := w.residueFieldEquivAdicCompletion.surjective x
  have hy_frob : (Ideal.Quotient.stabilizerHom w.asIdeal
      (Ideal.under (𝓞 K) w.asIdeal) Gal(L/K)) ⟨σL, hstab⟩ y =
      y ^ Ideal.absNorm v.asIdeal := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hz := hfrob z
    rw [← w.asIdeal.over_def v.asIdeal] at hz
    have hsub : (Ideal.Quotient.stabilizerHom w.asIdeal
        (Ideal.under (𝓞 K) w.asIdeal) Gal(L/K)) ⟨σL, hstab⟩ (Ideal.Quotient.mk _ z) =
        Ideal.Quotient.mk _ (σL • z) := rfl
    rw [hsub, Ideal.absNorm_eq_natCard, ← map_pow, Ideal.Quotient.eq]
    exact hz
  have hsmul : τ • w.residueFieldEquivAdicCompletion y =
      (MulSemiringAction.toAlgAut Gal(w.adicCompletion L/v.adicCompletion K)
        (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.adicCompletion K)).integer)
        (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (w.adicCompletion L)).integer) τ)
        (w.residueFieldEquivAdicCompletion y) := by
    rw [MulSemiringAction.toAlgAut_apply]
    rfl
  rw [hsmul, ← hτ_stab y, hy_frob, map_pow, hcard_Kv]

private lemma cast_point_some {F : Type*} [Field F] [DecidableEq F] {V₁ V₂ : WeierstrassCurve F}
    (hV : V₁ = V₂) {x y : F} (h₁ : V₁.toAffine.Nonsingular x y) :
    AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point) hV
        (WeierstrassCurve.Affine.Point.some x y h₁) =
      WeierstrassCurve.Affine.Point.some x y (hV ▸ h₁) := by
  subst hV
  rfl

/-- Auxiliary version of `modPGaloisRepEnd_frobenius_poly` when `W` already has good reduction
at `Localization.AtPrime v.asIdeal`. -/
private theorem modPGaloisRepEnd_frobenius_poly_of_hasGoodReduction
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) {p : ℕ} [Fact p.Prime]
    {L : IntermediateField K (AlgebraicClosure K)} [Normal K L] [FiniteDimensional K L]
    (hL_pts : ∀ P : W.torsionPoints K p,
      ∃ Q : (W.baseChange L).toAffine.Point, WeierstrassCurve.Affine.Point.map L.val Q = P.val)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (hgood : W.HasGoodReduction (Localization.AtPrime v.asIdeal))
    {Q : Ideal (𝓞 L)} [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (σ : Field.absoluteGaloisGroup K)
    (hfrob : IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom L σ) Q) :
    let T := modPGaloisRepEnd K W p σ
    let av : ZMod p :=
      ((W.reduction (Localization.AtPrime v.asIdeal)).frobeniusTrace : ZMod p)
    let qv : ZMod p := (Ideal.absNorm v.asIdeal : ZMod p)
    T ^ 2 - av • T + qv • (1 : W.torsionPoints K p →ₗ[ZMod p] W.torsionPoints K p) = 0 := by
  classical
  let R := Localization.AtPrime v.asIdeal
  let Kbar := AlgebraicClosure K
  have hQ_ne : Q ≠ ⊥ := fun h0 ↦ v.ne_bot (by
    have h := Q.over_def v.asIdeal
    rw [h0, Ideal.under, Ideal.comap_bot_of_injective (algebraMap (𝓞 K) (𝓞 L))
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))] at h
    exact h)
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨Q, ‹_›, hQ_ne⟩
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := ⟨⟩
  have : IsGalois K L := isGalois_iff.mpr ⟨inferInstance, ‹_›⟩
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  let Kv := v.adicCompletion K
  let Lw := w.adicCompletion L
  let _ : Algebra Kv Lw := v.adicCompletionExtensionAlgebra K L w
  have : IsScalarTower K Kv Lw := v.completionIsScalarTower w
  have hval : ValuativeExtension Kv Lw := ⟨fun {a b} ↦ by
    have halg : algebraMap (v.adicCompletion K) (w.adicCompletion L) =
        (v.completionAlgHom w).toRingHom := v.algebraMap_eq_completionAlgHom w
    change (algebraMap (v.adicCompletion K) (w.adicCompletion L)) a ≤ᵥ
      (algebraMap (v.adicCompletion K) (w.adicCompletion L)) b ↔ a ≤ᵥ b
    rw [halg]
    exact v.completionAlgHom_vle_iff_vle w a b⟩
  have : ValuativeExtension Kv Lw := hval
  have : Module.Finite Kv Lw := Module.finite_of_finrank_pos (by
    rw [← v.card_stabilizer_eq_finrank_adicCompletion w]; exact Nat.card_pos)
  let Rv_int := ↥(ValuativeRel.valuation Kv).integer
  have hcard_Kv : Nat.card (IsLocalRing.ResidueField Rv_int) = Ideal.absNorm v.asIdeal := by
    rw [Nat.card_congr v.residueFieldEquivAdicCompletion.symm.toEquiv, Ideal.absNorm_eq_natCard]
  let σGal : Gal(Kbar/K) := σ
  let σL : Gal(L/K) := AlgEquiv.restrictNormalHom L σGal
  have hstab : σL ∈ MulAction.stabilizer Gal(L/K) w.asIdeal := hfrob.mem_stabilizer
  let τ : Gal(Lw/Kv) := (v.decompositionHom w) ⟨σL, hstab⟩
  have hτ_frob := residue_frob_of_isArithFrobAt (instVal := hval) v w hstab hfrob τ
    (v.residueFieldEquivAdicCompletion_stabilizerHom w ⟨σL, hstab⟩)
  let Rv := v.adicCompletionIntegers K
  let fR : R →+* Rv := algebraMap R Rv
  let eRv : Rv ≃+* Rv_int := RingEquiv.subringCongr (v.integer_eq_adicCompletionIntegers).symm
  let fR' : R →+* Rv_int := eRv.toRingHom.comp fR
  have : IsLocalHom eRv.toRingHom := ⟨fun _ hx ↦ by simpa using hx.map eRv.symm.toRingHom⟩
  have : IsLocalHom fR' := RingHom.isLocalHom_comp eRv.toRingHom fR
  let _ : Algebra R Rv_int := fR'.toAlgebra
  have hcomp_R : (algebraMap Rv_int Kv).comp (algebraMap R Rv_int) =
      (algebraMap K Kv).comp (algebraMap R K) := by
    refine IsLocalization.ringHom_ext v.asIdeal.primeCompl (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra, fR', RingEquiv.toRingHom_eq_coe]
    change (algebraMap Rv_int Kv) (eRv (algebraMap R Rv (algebraMap (𝓞 K) R x))) =
      (algebraMap K Kv) ((IsLocalization.lift (M := v.asIdeal.primeCompl)
        (g := algebraMap (𝓞 K) K) _) (algebraMap (𝓞 K) R x))
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) R Rv x, IsLocalization.lift_eq]
    change (algebraMap Rv Kv) (algebraMap (𝓞 K) Rv x) =
      (algebraMap K Kv) (algebraMap (𝓞 K) K x)
    rw [← v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
  have hgood_Kv : (W.baseChange Kv).HasGoodReduction Rv_int :=
    WeierstrassCurve.HasGoodReduction.baseChange R Rv_int hcomp_R hgood
  have : (W.baseChange Kv).IsMinimal Rv_int := hgood_Kv.toIsMinimal
  have hred_Kv : (W.baseChange Kv).reduction Rv_int =
      (W.reduction R).baseChange (IsLocalRing.ResidueField Rv_int) :=
    WeierstrassCurve.reduction_baseChange R Rv_int hcomp_R W
  have hcard_R : Nat.card (IsLocalRing.ResidueField R) = Ideal.absNorm v.asIdeal := by
    let e1 : 𝓞 K ⧸ v.asIdeal ≃+* IsLocalRing.ResidueField R :=
      (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal R).toRingEquiv
    rw [Nat.card_congr e1.symm.toEquiv, Ideal.absNorm_eq_natCard]
  have hres_eq : ((W.baseChange Kv).reduction Rv_int).frobeniusTrace =
      (W.reduction R).frobeniusTrace := by
    have : Finite (IsLocalRing.ResidueField R) :=
      Finite.of_equiv (𝓞 K ⧸ v.asIdeal)
        (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal R).toEquiv
    have : Finite (IsLocalRing.ResidueField Rv_int) :=
      Finite.of_equiv (𝓞 K ⧸ v.asIdeal) v.residueFieldEquivAdicCompletion.toEquiv
    have : (W.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
    let fRes : IsLocalRing.ResidueField R →+* IsLocalRing.ResidueField Rv_int :=
      IsLocalRing.ResidueField.map fR'
    let eRes : IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField Rv_int :=
      RingEquiv.ofBijective fRes (Function.Injective.bijective_of_nat_card_le fRes.injective
        (by rw [hcard_R, hcard_Kv]))
    rw [hred_Kv]
    exact frobeniusTrace_baseChange_of_ringEquiv eRes (W.reduction R)
  have hquad_W : ∀ P : W.torsionPoints K p,
      modPGaloisRepEnd K W p σ (modPGaloisRepEnd K W p σ P) =
        ((W.reduction R).frobeniusTrace : ZMod p) • (modPGaloisRepEnd K W p σ P) -
          (Ideal.absNorm v.asIdeal : ZMod p) • P := by
    intro P
    obtain ⟨Q_L, hQ_L⟩ := hL_pts P
    let ιL : L →ₐ[K] Lw := Algebra.algHom K L Lw
    have hbase_Lw : (W.baseChange Kv).baseChange Lw = W.baseChange Lw := by
      ext <;> simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
        WeierstrassCurve.map_a₆, ← IsScalarTower.algebraMap_apply K Kv Lw]
    let castLw : (W.baseChange Lw).toAffine.Point ≃+
        ((W.baseChange Kv).baseChange Lw).toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve Lw ↦ V.toAffine.Point) hbase_Lw.symm
    let Q_Lw : ((W.baseChange Kv).baseChange Lw).toAffine.Point :=
      castLw (WeierstrassCurve.Affine.Point.map ιL Q_L)
    have hp_res : ((p : ℕ) : IsLocalRing.ResidueField Rv_int) ≠ 0 := by
      intro h0
      have h0' :
          v.residueFieldEquivAdicCompletion (K := K) (Ideal.Quotient.mk v.asIdeal (p : 𝓞 K)) =
            0 := by
        rw [map_natCast, map_natCast]
        exact h0
      rw [map_eq_zero_iff _ (v.residueFieldEquivAdicCompletion (K := K)).injective,
        Ideal.Quotient.eq_zero_iff_mem] at h0'
      exact hvp h0'
    have hp_QL : (p : ℕ) • Q_L = 0 := by
      apply WeierstrassCurve.Affine.Point.map_injective L.val
      rw [map_nsmul, map_zero, hQ_L, ← natCast_zsmul]
      exact AddSubgroup.torsionBy.nsmul_iff.mp P.property
    have hp_QLw : (p : ℕ) • Q_Lw = 0 := by
      dsimp [Q_Lw]
      rw [← map_nsmul, ← map_nsmul, hp_QL, map_zero, map_zero]
    have hloc := @WeierstrassCurve.Affine.Point.map_map_eq_of_hasGoodReduction
      Kv Lw _ _ _ _ _ _ _ _ _ hval _ _ (W.baseChange Kv) _ hgood_Kv τ hτ_frob p hp_res Q_Lw hp_QLw
    have hcomm_τ : ∀ R_L : (W.baseChange L).toAffine.Point,
        WeierstrassCurve.Affine.Point.map τ.toAlgHom
          (castLw (WeierstrassCurve.Affine.Point.map ιL R_L)) =
          castLw (WeierstrassCurve.Affine.Point.map ιL
            (WeierstrassCurve.Affine.Point.map σL.toAlgHom R_L)) := by
      intro R_L
      cases R_L with
      | zero =>
        change WeierstrassCurve.Affine.Point.map τ.toAlgHom (castLw 0) =
          castLw (WeierstrassCurve.Affine.Point.map ιL
            (WeierstrassCurve.Affine.Point.map σL.toAlgHom 0))
        simp only [map_zero]
      | some x y h =>
        dsimp only [castLw]
        rw [WeierstrassCurve.Affine.Point.map_some, cast_point_some hbase_Lw.symm,
          WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some,
          WeierstrassCurve.Affine.Point.map_some, cast_point_some hbase_Lw.symm]
        congr 1
        · exact v.decompositionHom_algebraMap (K := K) (L := L) ⟨σL, hstab⟩ x
        · exact v.decompositionHom_algebraMap (K := K) (L := L) ⟨σL, hstab⟩ y
    rw [hcomm_τ Q_L, hcomm_τ (WeierstrassCurve.Affine.Point.map σL.toAlgHom Q_L), hres_eq,
      hcard_Kv] at hloc
    have hmap_back : (WeierstrassCurve.Affine.Point.map L.val)
        (WeierstrassCurve.Affine.Point.map σL.toAlgHom Q_L) =
        (modPGaloisRepEnd K W p σ P : (W.baseChange Kbar).toAffine.Point) := by
      rw [modPGaloisRepEnd_apply, WeierstrassCurve.coe_modPGaloisRep_apply, ← hQ_L]
      change WeierstrassCurve.Affine.Point.map L.val
          (WeierstrassCurve.Affine.Point.map σL.toAlgHom Q_L) =
        WeierstrassCurve.Affine.Point.map σGal.toAlgHom
          (WeierstrassCurve.Affine.Point.map L.val Q_L)
      cases Q_L with
      | zero => rfl
      | some x y h =>
        simp only [WeierstrassCurve.Affine.Point.map_some]
        congr 1
        · exact AlgEquiv.restrictNormal_commutes σGal L x
        · exact AlgEquiv.restrictNormal_commutes σGal L y
    have hmap_back2 : (WeierstrassCurve.Affine.Point.map L.val)
        (WeierstrassCurve.Affine.Point.map σL.toAlgHom
          (WeierstrassCurve.Affine.Point.map σL.toAlgHom Q_L)) =
        (modPGaloisRepEnd K W p σ (modPGaloisRepEnd K W p σ P) :
          (W.baseChange Kbar).toAffine.Point) := by
      have hcomm_L : ∀ R_L : (W.baseChange L).toAffine.Point,
          WeierstrassCurve.Affine.Point.map L.val
            (WeierstrassCurve.Affine.Point.map σL.toAlgHom R_L) =
            WeierstrassCurve.Affine.Point.map σGal.toAlgHom
              (WeierstrassCurve.Affine.Point.map L.val R_L) := by
        intro R_L
        cases R_L with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.map_some]
          congr 1 <;> exact AlgEquiv.restrictNormal_commutes σGal L _
      rw [hcomm_L, hcomm_L, hQ_L]
      change WeierstrassCurve.Affine.Point.map σGal.toAlgHom
          (WeierstrassCurve.Affine.Point.map σGal.toAlgHom P.val) =
        (modPGaloisRepEnd K W p σ (modPGaloisRepEnd K W p σ P) :
          (W.baseChange Kbar).toAffine.Point)
      simp [modPGaloisRepEnd_apply, WeierstrassCurve.coe_modPGaloisRep_apply, σGal]
    have hQL_eq : WeierstrassCurve.Affine.Point.map σL.toAlgHom
        (WeierstrassCurve.Affine.Point.map σL.toAlgHom Q_L) =
        (W.reduction R).frobeniusTrace • (WeierstrassCurve.Affine.Point.map σL.toAlgHom Q_L) -
          Ideal.absNorm v.asIdeal • Q_L := by
      apply (WeierstrassCurve.Affine.Point.map_injective ιL)
      apply castLw.injective
      simpa only [map_sub, map_zsmul, map_nsmul] using hloc
    apply Subtype.ext
    rw [← hmap_back2, hQL_eq, map_sub, map_zsmul, map_nsmul, hmap_back, hQ_L]
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [AddSubgroup.coe_sub, zmod_smul_eq_val_nsmul, zmod_smul_eq_val_nsmul,
      AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul]
    congr 1
    · conv_rhs => rw [← natCast_zsmul]
      exact (zmod_intCast_val_zsmul _ (AddSubgroup.torsionBy.nsmul_iff.mp
        (modPGaloisRepEnd K W p σ P).property) _).symm
    · rw [← natCast_zsmul]
      conv_rhs => rw [← natCast_zsmul]
      simpa only [Int.cast_natCast] using
        (zmod_intCast_val_zsmul P.val (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
          (Ideal.absNorm v.asIdeal : ℤ)).symm
  refine LinearMap.ext fun P ↦ ?_
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, pow_apply_eq_iterate,
    Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, one_apply_eq_self,
    LinearMap.zero_apply]
  rw [hquad_W P]
  abel

private lemma point_map_cast_baseChange
    {K : Type*} [Field K] {L : IntermediateField K (AlgebraicClosure K)}
    [DecidableEq (AlgebraicClosure K)] [DecidableEq L]
    {V₁ V₂ : WeierstrassCurve K} (hV : V₁ = V₂)
    (P : (V₁.baseChange L).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map L.val
        (AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point)
          (congrArg (fun V : WeierstrassCurve K ↦ V.baseChange L) hV) P) =
      AddEquiv.cast (M := fun V : WeierstrassCurve (AlgebraicClosure K) ↦ V.toAffine.Point)
        (congrArg (fun V : WeierstrassCurve K ↦ V.baseChange (AlgebraicClosure K)) hV)
        (WeierstrassCurve.Affine.Point.map L.val P) := by
  subst hV
  rfl

private lemma point_cast_map_gal
    {K F : Type*} [Field K] [Field F] [Algebra K F] [DecidableEq F]
    (σ : F →ₐ[K] F) {V₁ V₂ : WeierstrassCurve K} (hV : V₁ = V₂)
    (P : (V₁.baseChange F).toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
        (congrArg (fun V : WeierstrassCurve K ↦ V.baseChange F) hV)
        (WeierstrassCurve.Affine.Point.map σ P) =
      WeierstrassCurve.Affine.Point.map σ
        (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.toAffine.Point)
          (congrArg (fun V : WeierstrassCurve K ↦ V.baseChange F) hV) P) := by
  subst hV
  rfl

/-- **Eichler–Shimura / Cayley–Hamilton Frobenius polynomial on `W[p]`**: if all points of
`W[p]` are rational over a finite Galois extension `L / K` inside `AlgebraicClosure K`,
`v` is a height-one prime not dividing `p` at which `(W.minimal (Localization.AtPrime v.asIdeal))`
has good reduction, and `σ|_L` is an arithmetic Frobenius at `Q | v`, then
`T := modPGaloisRepEnd K W p σ` satisfies
`T^2 - (a_v(W) : ZMod p) • T + (Nm(v) : ZMod p) • 1 = 0`. -/
theorem modPGaloisRepEnd_frobenius_poly
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    {L : IntermediateField K (AlgebraicClosure K)} [Normal K L] [FiniteDimensional K L]
    (hL_pts : ∀ P : W.torsionPoints K p,
      ∃ Q : (W.baseChange L).toAffine.Point, WeierstrassCurve.Affine.Point.map L.val Q = P.val)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (hgood : (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal))
    {Q : Ideal (𝓞 L)} [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (σ : Field.absoluteGaloisGroup K)
    (hfrob : IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom L σ) Q) :
    let T := modPGaloisRepEnd K W p σ
    let av : ZMod p := (((W.minimal (Localization.AtPrime v.asIdeal)).reduction
      (Localization.AtPrime v.asIdeal)).frobeniusTrace : ZMod p)
    let qv : ZMod p := (Ideal.absNorm v.asIdeal : ZMod p)
    T ^ 2 - av • T + qv • (1 : W.torsionPoints K p →ₗ[ZMod p] W.torsionPoints K p) = 0 := by
  classical
  let R := Localization.AtPrime v.asIdeal
  let Wv := W.minimal R
  have : Wv.IsElliptic := W.isElliptic_minimal R
  obtain ⟨C, hCW⟩ := WeierstrassCurve.exists_smul_eq_minimal R W
  let Kbar := AlgebraicClosure K
  let σGal : Gal(Kbar/K) := σ
  have hbase_Kbar : (C • W).baseChange Kbar = Wv.baseChange Kbar :=
    congrArg (fun V : WeierstrassCurve K ↦ V.baseChange Kbar) hCW
  let eW_pt : (W.baseChange Kbar).toAffine.Point ≃+ (Wv.baseChange Kbar).toAffine.Point :=
    (W.pointEquivVariableChange Kbar C).symm.trans
      (AddEquiv.cast (M := fun V : WeierstrassCurve Kbar ↦ V.toAffine.Point) hbase_Kbar)
  have heW_gal : ∀ P : (W.baseChange Kbar).toAffine.Point,
      eW_pt (WeierstrassCurve.Affine.Point.map σGal.toAlgHom P) =
        WeierstrassCurve.Affine.Point.map σGal.toAlgHom (eW_pt P) := by
    intro P
    dsimp only [eW_pt]
    rw [AddEquiv.trans_apply, AddEquiv.trans_apply,
      ← W.map_pointEquivVariableChange_symm Kbar C σGal.toAlgHom P]
    exact point_cast_map_gal σGal.toAlgHom hCW _
  let eW_tor : W.torsionPoints K p ≃+ Wv.torsionPoints K p :=
    AddEquiv.torsionByCongr eW_pt (p : ℤ)
  have heW_tor_gal : ∀ P : W.torsionPoints K p,
      eW_tor (modPGaloisRepEnd K W p σ P) = modPGaloisRepEnd K Wv p σ (eW_tor P) := by
    intro P
    apply Subtype.ext
    rw [modPGaloisRepEnd_apply, modPGaloisRepEnd_apply, AddEquiv.torsionByCongr_apply_coe,
      WeierstrassCurve.coe_modPGaloisRep_apply, WeierstrassCurve.coe_modPGaloisRep_apply,
      AddEquiv.torsionByCongr_apply_coe]
    exact heW_gal P.val
  have hL_pts_v : ∀ P : Wv.torsionPoints K p,
      ∃ Q : (Wv.baseChange L).toAffine.Point, WeierstrassCurve.Affine.Point.map L.val Q =
          P.val := by
    intro P
    obtain ⟨Q₀, hQ₀⟩ := hL_pts (eW_tor.symm P)
    have hbase_L : (C • W).baseChange L = Wv.baseChange L :=
      congrArg (fun V : WeierstrassCurve K ↦ V.baseChange L) hCW
    let Q₁ : (Wv.baseChange L).toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point) hbase_L
        ((W.pointEquivVariableChange L C).symm Q₀)
    refine ⟨Q₁, ?_⟩
    have h1 := W.map_pointEquivVariableChange_symm Kbar C L.val Q₀
    have hQ₁_map : WeierstrassCurve.Affine.Point.map L.val Q₁ =
        eW_pt (WeierstrassCurve.Affine.Point.map L.val Q₀) := by
      dsimp only [Q₁, eW_pt]
      rw [AddEquiv.trans_apply, ← h1]
      exact point_map_cast_baseChange hCW ((W.pointEquivVariableChange L C).symm Q₀)
    rw [hQ₁_map, hQ₀, ← AddEquiv.torsionByCongr_apply_coe (e := eW_pt) (n := (p : ℤ))
      (eW_tor.symm P)]
    exact congrArg Subtype.val (eW_tor.apply_symm_apply P)
  have hpoly := modPGaloisRepEnd_frobenius_poly_of_hasGoodReduction Wv hL_pts_v hvp hgood σ hfrob
  refine LinearMap.ext fun P ↦ eW_tor.injective ?_
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 : eW_tor (((modPGaloisRepEnd K W p σ ^ 2 -
      (((Wv.reduction R).frobeniusTrace : ZMod p) • modPGaloisRepEnd K W p σ) +
      ((Ideal.absNorm v.asIdeal : ZMod p) •
        (1 : W.torsionPoints K p →ₗ[ZMod p] W.torsionPoints K p))) P)) =
      ((modPGaloisRepEnd K Wv p σ ^ 2 -
        (((Wv.reduction R).frobeniusTrace : ZMod p) • modPGaloisRepEnd K Wv p σ) +
        ((Ideal.absNorm v.asIdeal : ZMod p) •
          (1 : Wv.torsionPoints K p →ₗ[ZMod p] Wv.torsionPoints K p))) (eW_tor P)) := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      pow_apply_eq_iterate, one_apply_eq_self, map_add, map_sub]
    rw [zmod_smul_eq_val_nsmul, zmod_smul_eq_val_nsmul, zmod_smul_eq_val_nsmul,
      zmod_smul_eq_val_nsmul, map_nsmul, map_nsmul]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      heW_tor_gal]
  rw [LinearMap.zero_apply, map_zero, h1, hpoly, LinearMap.zero_apply]

end LocalGlobalFrobeniusPoly

section FrobeniusTraceAndBrauerNesbitt

/-- **Mod-`p` Frobenius trace identity**: at a good prime `v ∤ p` unramified in a finite Galois
splitting field `L / K` containing `W[p]` and `μ_p`, the `ZMod p`-trace of `modPGaloisRepEnd` at
an arithmetic Frobenius lift equals `(a_v(W) : ZMod p)`. -/
theorem trace_modPGaloisRepEnd_eq_frobeniusTrace
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    {L : IntermediateField K (AlgebraicClosure K)} [Normal K L] [FiniteDimensional K L]
    (hL_pts : ∀ P : W.torsionPoints K p,
      ∃ Q : (W.baseChange L).toAffine.Point, WeierstrassCurve.Affine.Point.map L.val Q = P.val)
    (hμ : ∀ ζ : AlgebraicClosure K, ζ ^ p = 1 → ζ ∈ L)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (hgood : (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
      (Localization.AtPrime v.asIdeal))
    {Q : Ideal (𝓞 L)} [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (σ : Field.absoluteGaloisGroup K)
    (hfrob : IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom L σ) Q) :
    LinearMap.trace (ZMod p) (W.torsionPoints K p) (modPGaloisRepEnd K W p σ) =
      (((W.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace : ZMod p) := by
  have hdim : Module.finrank (ZMod p) (W.torsionPoints K p) = 2 := torsionPoints_zmod_finrank W
  have hpoly := modPGaloisRepEnd_frobenius_poly W hL_pts hvp hgood σ hfrob
  have hdet : LinearMap.det (modPGaloisRepEnd K W p σ) = (Ideal.absNorm v.asIdeal : ZMod p) :=
    (modPGaloisRep_end_det_eq_cyclotomic W σ).trans
      (padicInt_toZMod_cyclotomicCharacter_eq_absNorm hμ hvp σ hfrob)
  have hq_ne : (Ideal.absNorm v.asIdeal : ZMod p) ≠ 0 := by
    rw [← (padicInt_toZMod_cyclotomicCharacter_eq_absNorm hμ hvp σ hfrob)]
    exact (Units.isUnit
      ((cyclotomicCharacter (AlgebraicClosure K) p) σ.toRingEquiv)).map PadicInt.toZMod |>.ne_zero
  exact PaperLib.RepresentationTheory.trace_eq_of_sq_sub_smul_add_det hdim hq_ne hpoly hdet

private noncomputable def pointCoords {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    [DecidableEq F] : W.Point → Finset F
  | .zero => ∅
  | .some x y _ => {x, y}

private lemma mem_pointCoords_of_some {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    [DecidableEq F] {x y : F} (h : W.Nonsingular x y) :
    x ∈ pointCoords (WeierstrassCurve.Affine.Point.some x y h) ∧
      y ∈ pointCoords (WeierstrassCurve.Affine.Point.some x y h) := by
  simp [pointCoords]

private lemma exists_point_baseChange_of_coords_mem
    {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) {L : IntermediateField K (AlgebraicClosure K)} [DecidableEq L]
    (P : (W.baseChange (AlgebraicClosure K)).toAffine.Point)
    (hP : ∀ x ∈ pointCoords P, x ∈ L) :
    ∃ Q : (W.baseChange L).toAffine.Point, WeierstrassCurve.Affine.Point.map L.val Q = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y hns =>
    have hx : x ∈ L := hP x (mem_pointCoords_of_some hns).1
    have hy : y ∈ L := hP y (mem_pointCoords_of_some hns).2
    have hns_L : (W.baseChange L).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
      (WeierstrassCurve.Affine.baseChange_nonsingular W.toAffine
        (f := L.val) Subtype.val_injective ⟨x, hx⟩ ⟨y, hy⟩).mp hns
    exact ⟨WeierstrassCurve.Affine.Point.some ⟨x, hx⟩ ⟨y, hy⟩ hns_L, rfl⟩

/-- **Brauer–Nesbitt isomorphism for mod-`p` elliptic Galois representations**: if `W` and `W'` are
elliptic curves over a number field `K`, the mod-`p` representation of `W` is irreducible, and for
all primes `v ∉ S` with `v ∤ p` both minimal models have good reduction and congruent Frobenius
traces `a_v(W) ≡ a_v(W') (mod p)`, then `W[p] ≅ W'[p]` as `Gal(K^{alg}/K)`-modules. -/
theorem areModPTorsionIso_of_isModPIrreducible_of_frobeniusTrace_modEq
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W W' : WeierstrassCurve K) [W.IsElliptic] [W'.IsElliptic]
    {p : ℕ} [Fact p.Prime]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hirr : W.IsModPIrreducible K p)
    (hmatch : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      v ∉ S → (p : 𝓞 K) ∉ v.asIdeal →
      (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
          (Localization.AtPrime v.asIdeal) ∧
        (W'.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
          (Localization.AtPrime v.asIdeal) ∧
        ((((W.minimal (Localization.AtPrime v.asIdeal)).reduction
            (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : ZMod p) =
          ((((W'.minimal (Localization.AtPrime v.asIdeal)).reduction
            (Localization.AtPrime v.asIdeal)).frobeniusTrace : ℤ) : ZMod p)) :
    WeierstrassCurve.AreModPTorsionIso K p W W' := by
  classical
  let Kbar := AlgebraicClosure K
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpK : ((p : ℤ) : Kbar) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hfin_W : Finite (W.torsionPoints K p) := Nat.finite_of_card_ne_zero (by
    convert pow_ne_zero 2 hp.ne_zero
    convert (W.baseChange Kbar).natCard_torsionBy (n := (p : ℤ)) hpK
    exact (Int.natAbs_natCast p).symm)
  have hfin_W' : Finite (W'.torsionPoints K p) := Nat.finite_of_card_ne_zero (by
    convert pow_ne_zero 2 hp.ne_zero
    convert (W'.baseChange Kbar).natCard_torsionBy (n := (p : ℤ)) hpK
    exact (Int.natAbs_natCast p).symm)
  let _ : Fintype (W.torsionPoints K p) := Fintype.ofFinite _
  let _ : Fintype (W'.torsionPoints K p) := Fintype.ofFinite _
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p Kbar)
    (Polynomial.degree_cyclotomic_pos p Kbar hp.pos).ne'
  have hζ : IsPrimitiveRoot ζ p := (Polynomial.isRoot_cyclotomic_iff).mp hζ_root
  let S_gen : Finset Kbar := {ζ} ∪
    ((Finset.univ : Finset (W.torsionPoints K p)).biUnion fun P ↦ pointCoords P.val) ∪
    ((Finset.univ : Finset (W'.torsionPoints K p)).biUnion fun P ↦ pointCoords P.val)
  have hS_alg : ∀ x ∈ (S_gen : Set Kbar), IsIntegral K x :=
    fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let E₀ : IntermediateField K Kbar := IntermediateField.adjoin K (S_gen : Set Kbar)
  have : FiniteDimensional K E₀ := IntermediateField.finiteDimensional_adjoin hS_alg
  let L : IntermediateField K Kbar := IntermediateField.normalClosure K E₀ Kbar
  have hnc : IsNormalClosure K E₀ L :=
    (Algebra.IsAlgebraic.of_finite K E₀).isNormalClosure_normalClosure fun _ ↦ IsAlgClosed.splits _
  have : Normal K L := hnc.normal
  have : FiniteDimensional K L := inferInstance
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := ⟨⟩
  have : IsGalois K L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hE₀L : E₀ ≤ L := IntermediateField.le_normalClosure E₀
  have hζ_mem : ζ ∈ L :=
    hE₀L (IntermediateField.subset_adjoin K (S_gen : Set Kbar) (by simp [S_gen]))
  have hμ : ∀ ξ : Kbar, ξ ^ p = 1 → ξ ∈ L := by
    intro ξ hξ
    obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    exact pow_mem hζ_mem i
  have hL_W : ∀ P : W.torsionPoints K p,
      ∃ Q : (W.baseChange L).toAffine.Point, WeierstrassCurve.Affine.Point.map L.val Q = P.val :=
    fun P ↦ exists_point_baseChange_of_coords_mem W P.val fun x hx ↦
      hE₀L (IntermediateField.subset_adjoin K (S_gen : Set Kbar) (by
        simp only [S_gen, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨P, hx⟩)))
  have hL_W' : ∀ P : W'.torsionPoints K p,
      ∃ Q : (W'.baseChange L).toAffine.Point, WeierstrassCurve.Affine.Point.map L.val Q = P.val :=
    fun P ↦ exists_point_baseChange_of_coords_mem W' P.val fun x hx ↦
      hE₀L (IntermediateField.subset_adjoin K (S_gen : Set Kbar) (by
        simp only [S_gen, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨P, hx⟩))
  have hp_ideal_ne : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  let S_bad : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
    S ∪ (Ideal.finite_factors hp_ideal_ne).toFinset
  have htr : ∀ σ : Field.absoluteGaloisGroup K,
      LinearMap.trace (ZMod p) (W.torsionPoints K p) (modPGaloisRepEnd K W p σ) =
        LinearMap.trace (ZMod p) (W'.torsionPoints K p) (modPGaloisRepEnd K W' p σ) := by
    intro σ
    let σGal : Gal(Kbar/K) := σ
    let g : Gal(L/K) := AlgEquiv.restrictNormalHom L σGal
    have hinf : (NumberField.Chebotarev.frobeniusPrimeSet K L (ConjClasses.mk g)).Infinite :=
      NumberField.Chebotarev.infinite_frobeniusPrimeSet K L (ConjClasses.mk g)
    obtain ⟨v, hv_mem, hv_not⟩ := (hinf.sdiff (Finset.finite_toSet S_bad)).nonempty
    have hvS : v ∉ S := fun h ↦ hv_not (Finset.mem_union_left _ h)
    have hvp : (p : 𝓞 K) ∉ v.asIdeal := fun h ↦ hv_not (Finset.mem_union_right _
      ((Set.Finite.mem_toFinset _).mpr (Ideal.dvd_span_singleton.mpr h)))
    obtain ⟨Q, hQ⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_mem
    have : Q.val.IsPrime := Q.property.1
    have : Q.val.LiesOver v.asIdeal := Q.property.2
    obtain ⟨hgoodW, hgoodW', htrace_eq⟩ := hmatch v hvS hvp
    have htrW := trace_modPGaloisRepEnd_eq_frobeniusTrace W hL_W hμ hvp hgoodW σ hQ
    have htrW' := trace_modPGaloisRepEnd_eq_frobeniusTrace W' hL_W' hμ hvp hgoodW' σ hQ
    exact htrW.trans (htrace_eq.trans htrW'.symm)
  have hMirr : ∀ H : Submodule (ZMod p) (W.torsionPoints K p),
      (∀ σ : Field.absoluteGaloisGroup K, ∀ P ∈ H, modPGaloisRepEnd K W p σ P ∈ H) →
      H = ⊥ ∨ H = ⊤ := by
    intro H hH
    have hirr' := (WeierstrassCurve.isModPIrreducible_iff K W p).mp hirr H.toAddSubgroup
      fun σ P hP ↦ by
        change modPGaloisRepEnd K W p σ P ∈ H
        exact hH σ P hP
    rcases hirr' with hbot | htop
    · left; ext x; exact AddSubgroup.ext_iff.mp hbot x
    · right; ext x; exact AddSubgroup.ext_iff.mp htop x
  obtain ⟨e, he⟩ :=
    PaperLib.RepresentationTheory.nonempty_linearEquiv_of_trace_eq_of_isSimple_finrank_two
      (torsionPoints_zmod_finrank W) (torsionPoints_zmod_finrank W')
      (modPGaloisRepEnd K W p) (modPGaloisRepEnd K W' p) hMirr htr
  refine (WeierstrassCurve.areModPTorsionIso_iff K p W W').mpr ⟨e.toAddEquiv, fun σ P ↦ ?_⟩
  exact he σ P

end FrobeniusTraceAndBrauerNesbitt

end PaperLib.NumberTheory
