module

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import TauCeti.FieldTheory.Galois.Abelian.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation
public import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
public import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet

import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Maximal Real Cyclotomic Field, Artin–Dirichlet `L`-Values, and Cosine Zeta Evaluation

For an odd prime `p ≥ 5`, let `K = CyclotomicField p ℚ` and let `K⁺ = realCyclotomicField p`
be its maximal real subfield (the fixed field of complex conjugation). This module establishes:

1. Basic invariants of `K⁺`: total reality, degree `(p - 1) / 2`, unit rank `(p - 3) / 2`,
   `torsionOrder K⁺ = 2`, abelian Galois property over `ℚ`, and the unit factorization
   `E_K = μ_p · E_{K⁺}` (`units_cyclotomic_eq_mul_real`).
2. Conductor–discriminant evaluation `|discr K⁺| = p ^ ((p - 3) / 2)` and identification of the
   primitive Artin–Hecke `L`-values `L_cont(1, ψ_χ)` with `DirichletCharacter.LFunction ψ 1`.
3. Evaluation of `HurwitzZeta.cosZeta a 1 = -Real.log ‖1 - cexp (2 * π * I * a)‖` by uniform
   Abel summation by parts, giving the explicit logarithm formula for
   `DirichletCharacter.LFunction ψ 1`.
-/

public noncomputable section

namespace Iwasawa

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.Units
open IsCyclotomicExtension.Rat TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped ComplexConjugate nonZeroDivisors NumberField Pointwise Real Topology

/-! ### 1. The Maximal Real Cyclotomic Field `K⁺` and `E_K = μ_p · E_{K⁺}` -/

private lemma isCyclotomicExtension_cyclotomicField (p : ℕ) [Fact p.Prime] :
    IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
  CyclotomicField.isCyclotomicExtension p ℚ

/-- Complex conjugation on `CyclotomicField p ℚ`. -/
def cyclotomicComplexConj (p : ℕ) [Fact p.Prime] :
    @AlgEquiv ℚ (CyclotomicField p ℚ) (CyclotomicField p ℚ)
      _ _ _ _ Algebra.toSMul Algebra.toSMul :=
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    isCyclotomicExtension_cyclotomicField p
  (galEquivZMod p (CyclotomicField p ℚ)).symm (-1)

@[simp]
lemma cyclotomicComplexConj_eq (p : ℕ) [Fact p.Prime] :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    cyclotomicComplexConj p = (galEquivZMod p (CyclotomicField p ℚ)).symm (-1) := by rfl

/-- The maximal real subfield `K⁺ = ℚ(ζ_p)⁺` of `CyclotomicField p ℚ`, realized as the
fixed field of complex conjugation `ζ_p ↦ ζ_p⁻¹`. -/
abbrev realCyclotomicField (p : ℕ) [Fact p.Prime] :
    IntermediateField ℚ (CyclotomicField p ℚ) :=
  IntermediateField.fixedField (Subgroup.zpowers (cyclotomicComplexConj p))

/-- Ring homomorphism embedding `𝓞 K⁺` into `𝓞 K`. -/
def realRingOfIntegersMap (p : ℕ) [Fact p.Prime] :
    𝓞 (realCyclotomicField p) →+* 𝓞 (CyclotomicField p ℚ) :=
  NumberField.RingOfIntegers.mapRingHom (realCyclotomicField p).val.toRingHom

@[simp]
lemma realRingOfIntegersMap_coe (p : ℕ) [Fact p.Prime] (x : 𝓞 (realCyclotomicField p)) :
    ((realRingOfIntegersMap p x : 𝓞 (CyclotomicField p ℚ)) : CyclotomicField p ℚ) =
      ((x : realCyclotomicField p) : CyclotomicField p ℚ) := by rfl

section RealFieldBasics

variable {p : ℕ} [hp : Fact p.Prime]

instance instIsTotallyReal_realCyclotomicField : IsTotallyReal (realCyclotomicField p) := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := isCyclotomicExtension_cyclotomicField p
  have hsub :=
    TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one p K
  let e : (realCyclotomicField p : Type) ≃+* (maximalRealSubfield K : Type) :=
    RingEquiv.subfieldCongr hsub
  exact IsTotallyReal.ofRingEquiv e.symm

instance instIsAbelianGalois_realCyclotomicField :
    IsAbelianGalois ℚ (realCyclotomicField p) := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := isCyclotomicExtension_cyclotomicField p
  have _ : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  exact IsAbelianGalois.tower_bot ℚ (realCyclotomicField p) K

lemma orderOf_cyclotomicComplexConj (hp3 : 3 ≤ p) :
    orderOf (cyclotomicComplexConj p) = 2 := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    isCyclotomicExtension_cyclotomicField p
  have hord : orderOf (cyclotomicComplexConj p) = orderOf (-1 : (ZMod p)ˣ) :=
    (congrArg orderOf (cyclotomicComplexConj_eq p)).trans
      (MulEquiv.orderOf_eq (galEquivZMod p (CyclotomicField p ℚ)).symm (-1))
  rw [hord]
  have hsq : (-1 : (ZMod p)ˣ) ^ 2 = 1 := by simp
  have hne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have hval := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at hval
    have h2 : (2 : ZMod p) = 0 := by linear_combination -hval
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  exact orderOf_eq_prime hsq hne

lemma finrank_over_realCyclotomicField (hp3 : 3 ≤ p) :
    Module.finrank (realCyclotomicField p) (CyclotomicField p ℚ) = 2 := by
  have _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    isCyclotomicExtension_cyclotomicField p
  have _ : IsGalois ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.isGalois {p} ℚ (CyclotomicField p ℚ)
  rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
    orderOf_cyclotomicComplexConj hp3]

lemma finrank_realCyclotomicField (hp3 : 3 ≤ p) :
    Module.finrank ℚ (realCyclotomicField p) = (p - 1) / 2 := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := isCyclotomicExtension_cyclotomicField p
  have hmul := Module.finrank_mul_finrank ℚ (realCyclotomicField p) K
  have hK : Module.finrank ℚ K = p - 1 := by
    rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
      Nat.totient_prime hp.out]
  rw [finrank_over_realCyclotomicField hp3, hK] at hmul
  omega

lemma nrComplexPlaces_realCyclotomicField :
    nrComplexPlaces (realCyclotomicField p) = 0 :=
  IsTotallyReal.nrComplexPlaces_eq_zero (realCyclotomicField p)

lemma nrRealPlaces_realCyclotomicField (hp3 : 3 ≤ p) :
    nrRealPlaces (realCyclotomicField p) = (p - 1) / 2 := by
  rw [← IsTotallyReal.finrank, finrank_realCyclotomicField hp3]

lemma rank_units_realCyclotomicField (hp3 : 3 ≤ p) :
    NumberField.Units.rank (realCyclotomicField p) = (p - 3) / 2 := by
  have htot : Fintype.card (InfinitePlace (realCyclotomicField p)) = (p - 1) / 2 := by
    have h1 := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces
      (realCyclotomicField p)
    rw [h1, nrRealPlaces_realCyclotomicField hp3, nrComplexPlaces_realCyclotomicField, add_zero]
  rw [NumberField.Units.rank, htot]
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨m, rfl⟩
  omega

lemma torsion_eq_one_or_neg_one_of_isTotallyReal {L : Type*} [Field L] [NumberField L]
    [IsTotallyReal L] (u : NumberField.Units.torsion L) :
    (u : (𝓞 L)ˣ) = 1 ∨ (u : (𝓞 L)ˣ) = -1 := by
  obtain ⟨n, hn, hpow⟩ :=
      isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion u.val).mp u.property)
  let φ : L →+* ℂ := Classical.arbitrary (L →+* ℂ)
  set z : ℂ := φ ((u.val : 𝓞 L) : L)
  have hz_real : star z = z := by
    have h := RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal φ) ((u.val : 𝓞 L) : L)
    simpa [z, Complex.star_def] using h
  have hz_pow : z ^ n = 1 := by
    have h := congrArg (fun x : (𝓞 L)ˣ ↦ φ ((x : 𝓞 L) : L)) hpow
    simpa [z, map_pow] using h
  have hz_norm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz_pow hn.ne'
  have hz_im : z.im = 0 := Complex.conj_eq_iff_im.mp hz_real
  have hz_sq : z ^ 2 = 1 := by
    have hre : |z.re| = 1 := by
      have h1 : ‖z‖ = |z.re| := by
        rw [Complex.norm_def, Complex.normSq_apply, hz_im, mul_zero, add_zero, ← sq,
          Real.sqrt_sq_eq_abs]
      linarith
    have hre2 : z.re * z.re = 1 := by
      have : z.re ^ 2 = 1 := by rw [← sq_abs, hre, one_pow]
      simpa [sq] using this
    apply Complex.ext
    · simp [sq, hz_im, hre2]
    · simp [sq, hz_im]
  have hu2 : (u.val : (𝓞 L)ˣ) ^ 2 = 1 := by
    apply Units.ext
    apply NumberField.RingOfIntegers.coe_injective
    apply φ.injective
    simpa [z, map_pow] using hz_sq
  have hmul : ((u.val : 𝓞 L) - 1) * ((u.val : 𝓞 L) + 1) = 0 := by
    have h0 : ((u.val : 𝓞 L) : 𝓞 L) ^ 2 = 1 := congrArg Units.val hu2
    calc ((u.val : 𝓞 L) - 1) * ((u.val : 𝓞 L) + 1) = (u.val : 𝓞 L) ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr h0
  rcases mul_eq_zero.mp hmul with h1 | h2
  · left; exact Units.ext (sub_eq_zero.mp h1)
  · right; exact Units.ext (eq_neg_of_add_eq_zero_left h2)

lemma torsionOrder_eq_two_of_isTotallyReal (L : Type*) [Field L] [NumberField L]
    [IsTotallyReal L] : NumberField.Units.torsionOrder L = 2 :=
  NumberField.Units.torsionOrder_eq_two_of_nrRealPlaces_pos
    (by rw [← IsTotallyReal.finrank]; exact Module.finrank_pos)

lemma torsionOrder_realCyclotomicField :
    NumberField.Units.torsionOrder (realCyclotomicField p) = 2 :=
  torsionOrder_eq_two_of_isTotallyReal (realCyclotomicField p)

lemma realRingOfIntegersMap_injective :
    Function.Injective (realRingOfIntegersMap p) := by
  intro x y h
  have h1 := congrArg (algebraMap (𝓞 (CyclotomicField p ℚ)) (CyclotomicField p ℚ)) h
  exact NumberField.RingOfIntegers.coe_injective (Subtype.ext h1)

/-- **Unit group factorization `E_K = μ_p · E_{K⁺}`** (Washington, Thm. 4.12 / Cor. 4.13):
for an odd prime `p`, every unit of `𝓞 (CyclotomicField p ℚ)` is the product of a power of
`ζ_p` and a unit of `𝓞 (realCyclotomicField p)`. -/
theorem units_cyclotomic_eq_mul_real (hp3 : 3 ≤ p)
    (u : (𝓞 (CyclotomicField p ℚ))ˣ) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    ∃ (a : ℕ) (w : (𝓞 (realCyclotomicField p))ˣ),
      (u : 𝓞 (CyclotomicField p ℚ)) =
        (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger ^ a *
          realRingOfIntegersMap p (w : 𝓞 (realCyclotomicField p)) := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := isCyclotomicExtension_cyclotomicField p
  set τ := cyclotomicComplexConj p
  set hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  set ζ : 𝓞 K := hζ.toInteger
  -- Consider `v = u / τ(u) ∈ (𝓞 K)ˣ`.
  let τO : 𝓞 K ≃+* 𝓞 K := MulSemiringAction.toRingEquiv _ (𝓞 K) τ
  let u' : (𝓞 K)ˣ := Units.map τO.toRingHom.toMonoidHom u
  set v : (𝓞 K)ˣ := u * u'⁻¹
  -- Step 1: `v` has absolute value `1` at every infinite place, hence `v ∈ torsion K`.
  have hv_tors : v ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.mem_torsion]
    intro w
    let φ := w.embedding
    rw [← NumberField.InfinitePlace.norm_embedding_eq w]
    change ‖φ ((v : 𝓞 K) : K)‖ = 1
    have hval : ((v : 𝓞 K) : K) = ((u : 𝓞 K) : K) * (τ ((u : 𝓞 K) : K))⁻¹ := by
      have hmul : ((v : 𝓞 K) : K) * τ ((u : 𝓞 K) : K) = ((u : 𝓞 K) : K) := by
        have h1 : (v : 𝓞 K) * τO (u : 𝓞 K) = (u : 𝓞 K) := by
          change ((u * u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u' : 𝓞 K) = (u : 𝓞 K)
          rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
        simpa [τO] using congrArg (algebraMap (𝓞 K) K) h1
      have hne : τ ((u : 𝓞 K) : K) ≠ 0 := by
        have hu0 : ((u : 𝓞 K) : K) ≠ 0 :=
          NumberField.RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
        exact map_ne_zero_iff τ τ.injective |>.mpr hu0
      exact (eq_mul_inv_iff_mul_eq₀ hne).mpr hmul
    rw [hval, map_mul, map_inv₀]
    have hconj : φ (τ ((u : 𝓞 K) : K)) = starRingEnd ℂ (φ ((u : 𝓞 K) : K)) :=
      TauCeti.IsCyclotomicExtension.Rat.complexEmbedding_galEquivZMod_symm_neg_one_apply p φ _
    rw [hconj, norm_mul, norm_inv, Complex.norm_conj]
    have hne : ‖φ ((u : 𝓞 K) : K)‖ ≠ 0 := norm_ne_zero_iff.mpr
      ((map_ne_zero_iff φ φ.injective).mpr
        (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero))
    exact mul_inv_cancel₀ hne
  -- Step 2: `τO x ≡ x mod (ζ - 1)` for every `x : 𝓞 K` because `𝓞 K = ℤ[ζ]`.
  set P : Ideal (𝓞 K) := Ideal.span {ζ - 1}
  have hPprime : Prime (ζ - 1) := hζ.zeta_sub_one_prime'
  have hP_isPrime : P.IsPrime := (Ideal.span_singleton_prime hPprime.ne_zero).mpr hPprime
  have hP_isMax : P.IsMaximal :=
    hP_isPrime.isMaximal (mt Ideal.span_singleton_eq_bot.mp hPprime.ne_zero)
  have hval_neg_one : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
    rw [Units.val_neg, Units.val_one]
    have hlt : (-1 : ZMod p).val < p := ZMod.val_lt _
    have hne : (-1 : ZMod p).val ≠ 0 := fun h0 ↦
      (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) ((ZMod.val_eq_zero _).mp h0)
    have h1 : (1 : ZMod p).val = 1 := by have : Fact (1 < p) := ⟨by omega⟩; exact ZMod.val_one p
    have hadd : ((-1 : ZMod p).val + 1) % p = 0 := by
      rw [← h1, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hadd
    have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq; omega
  have hτ_mod : ∀ x : 𝓞 K, τO x - x ∈ P := by
    intro x
    have hmem : x ∈ Algebra.adjoin ℤ ({ζ} : Set (𝓞 K)) := by
      have htop := hζ.integralPowerBasis.adjoin_gen_eq_top
      rw [hζ.integralPowerBasis_gen] at htop
      rw [htop]
      trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ rfl
      have hτζ : τO ζ = ζ ^ (p - 1) := by
        have h1 := galEquivZMod_smul_of_pow_eq p K τ hζ.toInteger_isPrimitiveRoot.pow_eq_one
        have hgal : galEquivZMod p K τ = -1 := MulEquiv.apply_symm_apply _ _
        change τO ζ = ζ ^ ((galEquivZMod p K τ : ZMod p).val) at h1
        rw [h1, hgal, hval_neg_one]
      rw [hτζ]
      have hsub : ζ ^ (p - 1) - ζ = (ζ - 1) * (∑ i ∈ Finset.range (p - 1), ζ ^ i - 1) := by
        have hgeom : (ζ - 1) * ∑ i ∈ Finset.range (p - 1), ζ ^ i = ζ ^ (p - 1) - 1 := by
          rw [mul_comm]; exact geom_sum_mul ζ (p - 1)
        linear_combination -hgeom
      rw [hsub]
      exact Ideal.mul_mem_right _ P (Ideal.subset_span (Set.mem_singleton _))
    · intro r
      rw [eq_intCast, map_intCast, sub_self]
      exact P.zero_mem
    · intro a b _ _ ha hb
      rw [map_add, show τO a + τO b - (a + b) = (τO a - a) + (τO b - b) by ring]
      exact P.add_mem ha hb
    · intro a b _ _ ha hb
      rw [map_mul, show τO a * τO b - a * b = (τO a - a) * τO b + a * (τO b - b) by ring]
      exact P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_left _ hb)
  have hv_mod : (v : 𝓞 K) - 1 ∈ P := by
    have hmul : ((v : 𝓞 K) - 1) * (u' : 𝓞 K) = (u : 𝓞 K) - τO (u : 𝓞 K) := by
      have hv' : (v : 𝓞 K) * (u' : 𝓞 K) = (u : 𝓞 K) := by
        change ((u * u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u' : 𝓞 K) = (u : 𝓞 K)
        rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
      have hu' : (u' : 𝓞 K) = τO (u : 𝓞 K) := rfl
      linear_combination hv' - hu'
    have hmem : ((v : 𝓞 K) - 1) * (u' : 𝓞 K) ∈ P := by
      rw [hmul, ← neg_sub]
      exact P.neg_mem (hτ_mod (u : 𝓞 K))
    have hmem' : ((v : 𝓞 K) - 1) * (u' : 𝓞 K) * ((u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∈ P :=
      P.mul_mem_right _ hmem
    rwa [mul_assoc, Units.mul_inv, mul_one] at hmem'
  -- Step 3: `v` has order dividing `p` (since `v ≡ 1 mod P` kills prime-to-`p` order, and
  -- `K` cannot contain a primitive `p²`-th root of unity by degree comparison).
  have hv_fin : IsOfFinOrder v := (CommGroup.mem_torsion v).mp hv_tors
  set m := orderOf v
  have hm_pos : 0 < m := orderOf_pos_iff.mpr hv_fin
  have hm_pow : v ^ m = 1 := pow_orderOf_eq_one v
  -- Write `m = p ^ e * d` with `¬ p ∣ d`.
  set e := m.factorization p
  set d := m / p ^ e
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hm_eq : p ^ e * d = m := Nat.mul_div_cancel' hpe_dvd
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd0, mul_zero] at hm_eq
    omega
  have hp_ndvd_d : ¬ p ∣ d := by
    intro hdvd
    have hpe1 : p ^ (e + 1) ∣ m := by
      rw [← hm_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ e) hdvd
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp.out hm_pos.ne').mp hpe1
    omega
  -- Show `d = 1` using `v^(p^e) ≡ 1 mod P`.
  have hd_eq_one : d = 1 := by
    by_contra hd_ne
    set w : (𝓞 K)ˣ := v ^ (p ^ e)
    have hw_ne : (w : 𝓞 K) ≠ 1 := by
      intro h1
      have hw1 : w = 1 := Units.ext h1
      have hdvd : m ∣ p ^ e := orderOf_dvd_of_pow_eq_one hw1
      have hle : m ≤ p ^ e := Nat.le_of_dvd (pow_pos hp.out.pos e) hdvd
      have hlt : p ^ e < p ^ e * d := lt_mul_of_one_lt_right (pow_pos hp.out.pos e) (by omega)
      omega
    have hw_pow : (w : 𝓞 K) ^ d = 1 := by
      have : w ^ d = 1 := by rw [← pow_mul, hm_eq, hm_pow]
      exact congrArg Units.val this
    have hsum0 : ∑ i ∈ Finset.range d, (w : 𝓞 K) ^ i = 0 := by
      have hgeom : ((w : 𝓞 K) - 1) * ∑ i ∈ Finset.range d, (w : 𝓞 K) ^ i = 0 := by
        rw [mul_comm, geom_sum_mul, hw_pow, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne)
    have hw_mod : (w : 𝓞 K) - 1 ∈ P := by
      have hv_q : Ideal.Quotient.mk P (v : 𝓞 K) = 1 := by
        rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk P), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem]
        exact hv_mod
      have hw_q : Ideal.Quotient.mk P (w : 𝓞 K) = 1 := by
        change Ideal.Quotient.mk P ((v : 𝓞 K) ^ (p ^ e)) = 1
        rw [map_pow, hv_q, one_pow]
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hw_q, map_one, sub_self]
    have hd_mem : (d : 𝓞 K) ∈ P := by
      have hq : Ideal.Quotient.mk P (d : 𝓞 K) = 0 := by
        have hw_q : Ideal.Quotient.mk P (w : 𝓞 K) = 1 := by
          rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk P), ← map_sub,
            Ideal.Quotient.eq_zero_iff_mem]
          exact hw_mod
        have h0 := congrArg (Ideal.Quotient.mk P) hsum0
        rw [map_sum, map_zero] at h0
        simp_rw [map_pow, hw_q, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one] at h0
        simpa using h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq
    -- Since `(p) = P^(p-1)` and `P` is prime, `(d : 𝓞 K) ∈ P` implies `p ∣ d`.
    have hp_mem : (p : 𝓞 K) ∈ P := by
      obtain ⟨u0, hu0⟩ := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ
      have hpow_mem : (ζ - 1) ^ (p - 1) ∈ P :=
        P.pow_mem_of_mem (Ideal.subset_span (Set.mem_singleton _)) (p - 1) (by omega)
      have hmul_mem : (ζ - 1) ^ (p - 1) * (u0 : 𝓞 K) ∈ P := P.mul_mem_right _ hpow_mem
      rwa [hu0] at hmul_mem
    have hcop : IsCoprime (p : ℤ) (d : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hp_ndvd_d)
    obtain ⟨r, s, hrs⟩ := hcop
    have h1_mem : (1 : 𝓞 K) ∈ P := by
      have hcast := congrArg (Int.cast (R := 𝓞 K)) hrs
      push_cast at hcast
      rw [← hcast]
      exact P.add_mem (P.mul_mem_left _ hp_mem) (P.mul_mem_left _ hd_mem)
    exact hP_isMax.ne_top ((Ideal.eq_top_iff_one P).mpr h1_mem)
  -- Show `e ≤ 1` (else `K` contains a primitive `p²`-th root of unity, impossible by finrank).
  have he_le : e ≤ 1 := by
    by_contra he2
    push Not at he2
    set z : K := (((v ^ (p ^ (e - 2)) : (𝓞 K)ˣ) : 𝓞 K) : K)
    have hz_ord : orderOf (v ^ (p ^ (e - 2))) = p ^ 2 := by
      rw [orderOf_pow' v (pow_ne_zero _ hp.out.ne_zero),
        show orderOf v = p ^ e by change m = p ^ e; rw [← hm_eq, hd_eq_one, mul_one]]
      have hle : e - 2 ≤ e := by omega
      rw [Nat.gcd_eq_right (Nat.pow_dvd_pow p hle), Nat.pow_div hle hp.out.pos,
        show e - (e - 2) = 2 by omega]
    have hz_prim : IsPrimitiveRoot z (p ^ 2) := by
      rw [IsPrimitiveRoot.iff_orderOf]
      have hord_eq : orderOf z = orderOf (v ^ (p ^ (e - 2))) := by
        rw [orderOf_eq_orderOf_iff]
        intro n
        constructor <;> intro h
        · exact Units.ext (NumberField.RingOfIntegers.coe_injective (by simpa [z] using h))
        · simpa [z, map_pow] using congrArg (fun x : (𝓞 K)ˣ ↦ ((x : 𝓞 K) : K)) h
      rw [hord_eq, hz_ord]
    have hmin : minpoly ℚ z = Polynomial.cyclotomic (p ^ 2) ℚ :=
      (hz_prim.minpoly_eq_cyclotomic_of_irreducible
        (Polynomial.cyclotomic.irreducible_rat (pow_pos hp.out.pos 2))).symm
    have hdeg_le : (minpoly ℚ z).natDegree ≤ Module.finrank ℚ K := by
      have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) z)
      have h2 := Submodule.finrank_le (IntermediateField.adjoin ℚ {z}).toSubmodule
      rw [← h1]
      exact h2
    have hdeg_eq : (minpoly ℚ z).natDegree = p * (p - 1) := by
      rw [hmin, Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hp.out (by decide),
        pow_one, mul_comm]
    have hK_rank : Module.finrank ℚ K = p - 1 := by
      rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
        Nat.totient_prime hp.out]
    have hgt : p - 1 < p * (p - 1) := lt_mul_of_one_lt_left (by omega) hp.out.one_lt
    omega
  -- Therefore `v ^ p = 1`, so `v = ζ ^ k` for some `k`.
  have hv_pow_p : ((v : 𝓞 K) : K) ^ p = 1 := by
    have hm_dvd : m ∣ p := by
      rw [← hm_eq, hd_eq_one, mul_one]
      interval_cases e
      · simp
      · simp
    obtain ⟨t, ht⟩ := hm_dvd
    have h1 : v ^ p = 1 := by
      calc v ^ p = v ^ (m * t) := congrArg (v ^ ·) ht
        _ = (v ^ m) ^ t := pow_mul v m t
        _ = 1 := by rw [hm_pow, one_pow]
    simpa [map_pow] using congrArg (fun x : (𝓞 K)ˣ ↦ ((x : 𝓞 K) : K)) h1
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hv_pow_p
  -- Take `b = ((p + 1) / 2) * k`, so `2 * b = p * k + k` and `w = ζ⁻ᵇ u` is fixed by `τ`.
  set b : ℕ := ((p + 1) / 2) * k
  have h2b_eq : 2 * b = p * k + k := by
    have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
    rcases hp_odd with ⟨t, ht⟩
    have hhalf : 2 * ((p + 1) / 2) = p + 1 := by omega
    calc 2 * b = (2 * ((p + 1) / 2)) * k := by ring
      _ = (p + 1) * k := by rw [hhalf]
      _ = p * k + k := by ring
  have hζ_ne0 : IsCyclotomicExtension.zeta p ℚ K ≠ 0 := hζ.ne_zero hp.out.ne_zero
  have hζ_unit : IsUnit ζ := by
    have hpow : ζ ^ p = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
    exact isUnit_iff_exists_inv.mpr
      ⟨ζ ^ (p - 1), by rw [← pow_succ', Nat.sub_add_cancel hp.out.pos, hpow]⟩
  set ζu : (𝓞 K)ˣ := hζ_unit.unit
  set wK : (𝓞 K)ˣ := ζu⁻¹ ^ b * u
  have hτ_wK : τ ((wK : 𝓞 K) : K) = ((wK : 𝓞 K) : K) := by
    have hζ_coe : (ζ : K) = IsCyclotomicExtension.zeta p ℚ K := rfl
    have hζ_inv : ((ζu⁻¹ : (𝓞 K)ˣ) : K) = (IsCyclotomicExtension.zeta p ℚ K)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      have h1 : ((ζu⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ζ = 1 := Units.inv_mul ζu
      have h2 := congrArg (algebraMap (𝓞 K) K) h1
      rw [map_mul, map_one] at h2
      simpa only [hζ_coe] using h2
    have hτ_ζ : τ (IsCyclotomicExtension.zeta p ℚ K) =
        (IsCyclotomicExtension.zeta p ℚ K)⁻¹ := by
      have h1 := galEquivZMod_apply_of_pow_eq p K τ hζ.pow_eq_one
      rw [show galEquivZMod p K τ = -1 from MulEquiv.apply_symm_apply _ _, hval_neg_one] at h1
      rw [h1]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hζ.pow_eq_one]
    have hτ_u : τ ((u : 𝓞 K) : K) =
        (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ k * ((u : 𝓞 K) : K) := by
      have hmul : ((v : 𝓞 K) : K) * τ ((u : 𝓞 K) : K) = ((u : 𝓞 K) : K) := by
        have h1 : (v : 𝓞 K) * τO (u : 𝓞 K) = (u : 𝓞 K) := by
          change ((u * u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u' : 𝓞 K) = (u : 𝓞 K)
          rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
        simpa [τO] using congrArg (algebraMap (𝓞 K) K) h1
      rw [← hk] at hmul
      have hmul2 := congrArg ((IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ k * ·) hmul
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ_ne0, one_pow, one_mul] at hmul2
      exact hmul2
    have hpow_2b : (IsCyclotomicExtension.zeta p ℚ K) ^ (2 * b) =
        (IsCyclotomicExtension.zeta p ℚ K) ^ k := by
      rw [h2b_eq, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have hval_wK : ((wK : 𝓞 K) : K) =
        (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ b * ((u : 𝓞 K) : K) := by
      change (algebraMap (𝓞 K) K) (((ζu⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ b * (u : 𝓞 K)) = _
      rw [map_mul, map_pow]
      exact congrArg (· ^ b * ((u : 𝓞 K) : K)) hζ_inv
    rw [hval_wK, map_mul, map_pow, map_inv₀, hτ_ζ, inv_inv, hτ_u, ← mul_assoc]
    congr 1
    apply mul_right_cancel₀ (pow_ne_zero b hζ_ne0)
    calc (IsCyclotomicExtension.zeta p ℚ K) ^ b * (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ k *
          (IsCyclotomicExtension.zeta p ℚ K) ^ b
        = (IsCyclotomicExtension.zeta p ℚ K) ^ (2 * b) *
            (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ k := by rw [two_mul, pow_add]; ring
      _ = (IsCyclotomicExtension.zeta p ℚ K) ^ k *
            (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ k := by rw [hpow_2b]
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hζ_ne0, one_pow]
      _ = (IsCyclotomicExtension.zeta p ℚ K)⁻¹ ^ b *
            (IsCyclotomicExtension.zeta p ℚ K) ^ b := by
          rw [← mul_pow, inv_mul_cancel₀ hζ_ne0, one_pow]
  have hwK_mem : ((wK : 𝓞 K) : K) ∈ realCyclotomicField p := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    have hfix_zpow : ∀ m : ℤ, (τ ^ m) ((wK : 𝓞 K) : K) = ((wK : 𝓞 K) : K) := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [zpow_add, zpow_one]
        change (τ ^ (k : ℤ)) (τ ((wK : 𝓞 K) : K)) = _
        rw [hτ_wK, ih]
      | pred k ih =>
        rw [zpow_sub, zpow_one]
        change (τ ^ (-(k : ℤ))) (τ⁻¹ ((wK : 𝓞 K) : K)) = _
        have hinv : τ⁻¹ ((wK : 𝓞 K) : K) = ((wK : 𝓞 K) : K) := by
          apply τ.injective
          have hcomp : τ (τ⁻¹ ((wK : 𝓞 K) : K)) = ((wK : 𝓞 K) : K) := by
            change (τ * τ⁻¹) ((wK : 𝓞 K) : K) = _
            simp
          rw [hcomp, hτ_wK]
        rw [hinv, ih]
    exact hfix_zpow n
  have hwK_inv_mem : ((wK⁻¹ : (𝓞 K)ˣ) : K) ∈ realCyclotomicField p := by
    have hinv_eq : ((wK⁻¹ : (𝓞 K)ˣ) : K) = (((wK : 𝓞 K) : K))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      have h := congrArg (algebraMap (𝓞 K) K) (Units.inv_mul wK)
      simpa only [map_mul, map_one] using h
    rw [hinv_eq]
    exact inv_mem hwK_mem
  let wO : 𝓞 (realCyclotomicField p) :=
    ⟨⟨((wK : 𝓞 K) : K), hwK_mem⟩,
      isIntegral_algebraMap_iff.mp (wK : 𝓞 K).property⟩
  let wO_inv : 𝓞 (realCyclotomicField p) :=
    ⟨⟨((wK⁻¹ : (𝓞 K)ˣ) : K), hwK_inv_mem⟩,
      isIntegral_algebraMap_iff.mp (wK⁻¹ : (𝓞 K)ˣ).val.property⟩
  let w : (𝓞 (realCyclotomicField p))ˣ :=
    { val := wO
      inv := wO_inv
      val_inv := by
        apply NumberField.RingOfIntegers.coe_injective
        apply Subtype.ext
        change ((wK : 𝓞 K) : K) * ((wK⁻¹ : (𝓞 K)ˣ) : K) = 1
        have h := congrArg (algebraMap (𝓞 K) K) (Units.mul_inv wK)
        simpa only [map_mul, map_one] using h
      inv_val := by
        apply NumberField.RingOfIntegers.coe_injective
        apply Subtype.ext
        change ((wK⁻¹ : (𝓞 K)ˣ) : K) * ((wK : 𝓞 K) : K) = 1
        have h := congrArg (algebraMap (𝓞 K) K) (Units.inv_mul wK)
        simpa only [map_mul, map_one] using h }
  refine ⟨b, w, ?_⟩
  apply NumberField.RingOfIntegers.coe_injective
  have h1 : (ζu : 𝓞 K) ^ b * ((ζu⁻¹ ^ b * u : (𝓞 K)ˣ) : 𝓞 K) = (u : 𝓞 K) := by
    rw [Units.val_mul, ← mul_assoc, Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, one_pow,
      one_mul]
  have h2 := congrArg (algebraMap (𝓞 K) K) h1
  rw [map_mul, map_pow] at h2
  exact h2.symm

end RealFieldBasics

/-! ### 2. Galois Characters of `K⁺`, Discriminant, and Artin–Dirichlet `L`-Values -/

/-- The subgroup of even Dirichlet characters modulo `p`. -/
def evenDirichletSubgroup (p : ℕ) [Fact p.Prime] : Subgroup (DirichletCharacter ℂ p) where
  carrier := {ψ | ψ.Even}
  mul_mem' {ψ₁ ψ₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, DirichletCharacter.Even, MulChar.mul_apply, h₁, h₂, mul_one]
  one_mem' := by
    rw [Set.mem_ofPred_eq, DirichletCharacter.Even, MulChar.one_apply isUnit_one.neg]
  inv_mem' {ψ} h := by
    rw [Set.mem_ofPred_eq, DirichletCharacter.Even, MulChar.inv_apply', inv_neg, inv_one, h]

@[simp]
lemma mem_evenDirichletSubgroup_iff {p : ℕ} [Fact p.Prime] {ψ : DirichletCharacter ℂ p} :
    ψ ∈ evenDirichletSubgroup p ↔ ψ.Even := Iff.rfl

/-- Equivalence between `Gal(K⁺/ℚ) →* ℂˣ` and even Dirichlet characters modulo `p`. -/
def galRealCharEquivEvenDirichlet (p : ℕ) [hp : Fact p.Prime] :
    (Gal(realCyclotomicField p/ℚ) →* ℂˣ) ≃* evenDirichletSubgroup p := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := isCyclotomicExtension_cyclotomicField p
  have _ : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  let res := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) (realCyclotomicField p)
  have hres_surj : Function.Surjective res :=
    AlgEquiv.restrictNormalHom_surjective K
  have hker : res.ker = Subgroup.zpowers (cyclotomicComplexConj p) := by
    ext σ
    rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
    constructor
    · intro hσ
      have hfix : ∀ x ∈ realCyclotomicField p, σ x = x := by
        intro x hx
        have h := AlgEquiv.restrictNormal_commutes σ (realCyclotomicField p) ⟨x, hx⟩
        change ((res σ ⟨x, hx⟩ : realCyclotomicField p) : K) = σ x at h
        rw [hσ] at h; exact h.symm
      have hmem : σ ∈ (realCyclotomicField p).fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]; exact hfix
      rwa [IntermediateField.fixingSubgroup_fixedField, Subgroup.mem_zpowers_iff] at hmem
    · rintro ⟨n, rfl⟩
      ext ⟨x, hx⟩
      change ((res ((cyclotomicComplexConj p) ^ n) ⟨x, hx⟩ : realCyclotomicField p) : K) = x
      have h := AlgEquiv.restrictNormal_commutes ((cyclotomicComplexConj p) ^ n)
        (realCyclotomicField p) ⟨x, hx⟩
      change ((res ((cyclotomicComplexConj p) ^ n) ⟨x, hx⟩ : realCyclotomicField p) : K) =
        ((cyclotomicComplexConj p) ^ n) x at h
      rw [h]; exact hx ⟨_, ⟨n, rfl⟩⟩
  let toDir (χ : Gal(realCyclotomicField p/ℚ) →* ℂˣ) : DirichletCharacter ℂ p :=
    ratDirichletEquiv p hp.out.ne_zero
      ((χ.comp res).comp (ratModulusEquivGal p K).toMonoidHom)
  have htoDir_even (χ : Gal(realCyclotomicField p/ℚ) →* ℂˣ) : (toDir χ).Even := by
    rw [DirichletCharacter.Even]
    have h1 := ratDirichletEquiv_apply_coe
      ((χ.comp res).comp (ratModulusEquivGal p K).toMonoidHom) (-1)
    change toDir χ ((-1 : (ZMod p)ˣ) : ZMod p) = _ at h1
    rw [Units.val_neg, Units.val_one] at h1; rw [h1]
    have hgal : ratModulusEquivGal p K ((ratModulusEquivZMod p hp.out.ne_zero).symm (-1)) =
        cyclotomicComplexConj p := by
      rw [ratModulusEquivGal_apply, MulEquiv.apply_symm_apply]; rfl
    change ((χ (res (ratModulusEquivGal p K
      ((ratModulusEquivZMod p hp.out.ne_zero).symm (-1)))) : ℂˣ) : ℂ) = 1
    rw [hgal]
    have htriv : res (cyclotomicComplexConj p) = 1 :=
      MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_zpowers (cyclotomicComplexConj p))
    rw [htriv, map_one, Units.val_one]
  let invFun (ψ : evenDirichletSubgroup p) : Gal(realCyclotomicField p/ℚ) →* ℂˣ :=
    let φ :=
      ((ratDirichletEquiv p hp.out.ne_zero).symm ψ.val).comp
        (ratModulusEquivGal p K).symm.toMonoidHom
    res.liftOfSurjective hres_surj ⟨φ, by
      rw [hker, Subgroup.zpowers_le, MonoidHom.mem_ker]
      change ((ratDirichletEquiv p hp.out.ne_zero).symm ψ.val)
        ((ratModulusEquivGal p K).symm (cyclotomicComplexConj p)) = 1
      rw [ratDirichletEquiv_symm_apply]
      have hrz : ratModulusEquivZMod p hp.out.ne_zero
          ((ratModulusEquivGal p K).symm (cyclotomicComplexConj p)) = -1 := by
        have h := galEquivZMod_ratModulusEquivGal p K
          ((ratModulusEquivGal p K).symm (cyclotomicComplexConj p))
        rw [MulEquiv.apply_symm_apply] at h; rw [← h]
        exact MulEquiv.apply_symm_apply (galEquivZMod p K) (-1)
      rw [hrz]
      apply Units.ext
      rw [Units.val_one, MulChar.coe_toUnitHom, Units.val_neg, Units.val_one]
      exact ψ.property⟩
  have hinv_comp (ψ : evenDirichletSubgroup p) (σ') :
      invFun ψ (res σ') =
        (((ratDirichletEquiv p hp.out.ne_zero).symm ψ.val).comp
          (ratModulusEquivGal p K).symm.toMonoidHom) σ' :=
    res.liftOfRightInverse_comp_apply (Function.surjInv hres_surj)
      (Function.rightInverse_surjInv hres_surj) _ σ'
  exact
    { toFun := fun χ ↦ ⟨toDir χ, htoDir_even χ⟩
      invFun := invFun
      left_inv := fun χ ↦ by
        refine MonoidHom.ext fun σ ↦ ?_
        obtain ⟨σ', rfl⟩ := hres_surj σ
        change invFun ⟨toDir χ, htoDir_even χ⟩ (res σ') = χ (res σ')
        rw [hinv_comp ⟨toDir χ, htoDir_even χ⟩ σ']
        simp only [toDir, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]
      right_inv := fun ψ ↦ by
        apply Subtype.ext
        change toDir (invFun ψ) = ψ.val
        dsimp only [toDir]
        have hcomp : (invFun ψ).comp res =
            ((ratDirichletEquiv p hp.out.ne_zero).symm ψ.val).comp
              (ratModulusEquivGal p K).symm.toMonoidHom :=
          MonoidHom.ext (hinv_comp ψ)
        rw [hcomp]
        have hcomp2 : (((ratDirichletEquiv p hp.out.ne_zero).symm ψ.val).comp
            (ratModulusEquivGal p K).symm.toMonoidHom).comp
            (ratModulusEquivGal p K).toMonoidHom =
            (ratDirichletEquiv p hp.out.ne_zero).symm ψ.val :=
          MonoidHom.ext fun c ↦ by simp
        rw [hcomp2, MulEquiv.apply_symm_apply]
      map_mul' := fun χ₁ χ₂ ↦ by
        apply Subtype.ext; change toDir (χ₁ * χ₂) = toDir χ₁ * toDir χ₂
        simp only [toDir, ← map_mul]; congr 1 }

section ArtinDirichlet

variable {p : ℕ} [hp : Fact p.Prime]

lemma galRealCharEquivEvenDirichlet_apply_coe (χ : Gal(realCyclotomicField p/ℚ) →* ℂˣ)
    (a : (ZMod p)ˣ) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    (galRealCharEquivEvenDirichlet p χ).val (a : ZMod p) =
      (χ (AlgEquiv.restrictNormalHom (realCyclotomicField p)
        ((galEquivZMod p (CyclotomicField p ℚ)).symm a)) : ℂ) := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have h1 := ratDirichletEquiv_apply_coe ((χ.comp (AlgEquiv.restrictNormalHom
    (realCyclotomicField p))).comp (ratModulusEquivGal p K).toMonoidHom) a
  have hgal : ratModulusEquivGal p K ((ratModulusEquivZMod p hp.out.ne_zero).symm a) =
      (galEquivZMod p K).symm a := by rw [ratModulusEquivGal_apply, MulEquiv.apply_symm_apply]
  change (ratDirichletEquiv p hp.out.ne_zero ((χ.comp (AlgEquiv.restrictNormalHom
    (realCyclotomicField p))).comp (ratModulusEquivGal p K).toMonoidHom)) (a : ZMod p) = _
  rw [h1]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hgal]; rfl

lemma artinHeckeCharacter_realCyclotomicField_eq_ofDirichlet
    (χ : Gal(realCyclotomicField p/ℚ) →* ℂˣ) :
    artinHeckeCharacter ℚ (realCyclotomicField p) χ =
      HeckeCharacter.ofDirichletCharacter p hp.out.ne_zero
        (galRealCharEquivEvenDirichlet p χ).val := by
  let K := CyclotomicField p ℚ
  have _ : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have _ : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  have hres_eq : (realCyclotomicField p).val.restrictNormalHom =
      AlgEquiv.restrictNormalHom (realCyclotomicField p) := by
    refine MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ Subtype.ext ?_
    have h1 := (realCyclotomicField p).val.restrictNormalHom_commutes σ x
    have h2 := AlgEquiv.restrictNormalHom_apply (realCyclotomicField p) σ x
    exact h1.trans h2.symm
  rw [← artinHeckeCharacter_comp_restrictNormalHom ℚ K (realCyclotomicField p).val χ, hres_eq]
  refine ContinuousMonoidHom.ext fun c ↦ ?_
  rw [artinHeckeCharacter_apply, ideleClassArtinMap_eq_ratModulusEquivGal_rayClassQuotient p K,
    HeckeCharacter.ofDirichletCharacter_eq_ofRayClassCharacter,
    HeckeCharacter.ofRayClassCharacter_apply]
  change (χ.comp (AlgEquiv.restrictNormalHom (realCyclotomicField p)))
      (ratModulusEquivGal p K (rayClassQuotient (ratModulus p hp.out.ne_zero) c)) =
    ((ratDirichletEquiv p hp.out.ne_zero).symm (galRealCharEquivEvenDirichlet p χ).val)
      (rayClassQuotient (ratModulus p hp.out.ne_zero) c)
  have h1 : (ratDirichletEquiv p hp.out.ne_zero).symm (galRealCharEquivEvenDirichlet p χ).val =
      (χ.comp (AlgEquiv.restrictNormalHom (realCyclotomicField p))).comp
        (ratModulusEquivGal p K).toMonoidHom :=
    MulEquiv.symm_apply_apply (ratDirichletEquiv p hp.out.ne_zero) _
  rw [h1]; rfl

lemma dirichlet_conductor_eq_prime_of_ne_one {ψ : DirichletCharacter ℂ p} (hψ : ψ ≠ 1) :
    ψ.conductor = p := by
  have hdvd : ψ.conductor ∣ p := DirichletCharacter.conductor_dvd_level ψ
  rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exfalso
    obtain ⟨hd, ψ₀, hψ₀⟩ := DirichletCharacter.factorsThrough_conductor ψ
    have hsub : Subsingleton (ZMod ψ.conductor) := h1 ▸ inferInstance
    apply hψ
    refine MulChar.ext fun x ↦ ?_
    rw [hψ₀, MulChar.one_apply x.isUnit,
      DirichletCharacter.changeLevel_eq_cast_of_dvd ψ₀ hd x]
    have hcast1 : (ZMod.cast (x : ZMod p) : ZMod ψ.conductor) = 1 := Subsingleton.elim _ _
    rw [hcast1, map_one]
  · exact hp'

lemma card_galRealChar (hp3 : 3 ≤ p) :
    Nat.card (Gal(realCyclotomicField p/ℚ) →* ℂˣ) = (p - 1) / 2 := by
  let G := Gal(realCyclotomicField p/ℚ)
  let cg : CommGroup G :=
    { mul_comm := fun a b ↦ (algEquiv_commute_of_isAbelianGalois a b).eq }
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
  rw [@CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ cg inferInstance _ _,
    IsGalois.card_aut_eq_finrank ℚ (realCyclotomicField p), finrank_realCyclotomicField hp3]

/-- **Discriminant of the maximal real cyclotomic field** via Hasse's conductor–discriminant
formula: `|discr K⁺| = p ^ ((p - 3) / 2)`. -/
theorem abs_discr_realCyclotomicField (hp3 : 3 ≤ p) :
    |(NumberField.discr (realCyclotomicField p) : ℝ)| = (p : ℝ) ^ ((p - 3) / 2) := by
  classical
  have _ : Fintype (Gal(realCyclotomicField p/ℚ) →* ℂˣ) := Fintype.ofFinite _
  have hrel := relDiscr_eq_prod_finiteConductor_artinHeckeCharacter
    (K := ℚ) (L := realCyclotomicField p)
  have hterm (χ : Gal(realCyclotomicField p/ℚ) →* ℂˣ) :
      (artinHeckeCharacter ℚ (realCyclotomicField p) χ).finiteConductor =
        if χ = 1 then (1 : Ideal (𝓞 ℚ)) else Ideal.span {(p : 𝓞 ℚ)} := by
    rw [artinHeckeCharacter_realCyclotomicField_eq_ofDirichlet,
      ← HeckeCharacter.finitePart_conductor (HeckeCharacter.isFiniteOrder_ofDirichletCharacter _),
      HeckeCharacter.conductor_ofDirichletCharacter_finitePart_eq_span]
    by_cases h1 : χ = 1
    · subst h1
      simp only [↓reduceIte, map_one, OneMemClass.coe_one, DirichletCharacter.conductor_one,
        Nat.cast_one, Ideal.span_singleton_one, Ideal.one_eq_top]
    · simp only [h1, ↓reduceIte]
      have hψ1 : (galRealCharEquivEvenDirichlet p χ).val ≠ 1 := by
        intro h
        exact h1 ((galRealCharEquivEvenDirichlet p).injective (Subtype.ext (by simpa using h)))
      rw [dirichlet_conductor_eq_prime_of_ne_one hψ1]
  simp_rw [hterm] at hrel
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const] at hrel
  have hcard_ne :
      (Finset.univ.filter fun χ : Gal(realCyclotomicField p/ℚ) →* ℂˣ ↦ ¬ χ = 1).card =
        (p - 3) / 2 := by
    have hfilt :
        Finset.univ.filter (fun χ : Gal(realCyclotomicField p/ℚ) →* ℂˣ ↦ ¬ χ = 1) =
          Finset.univ.erase 1 := by ext χ; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, card_galRealChar hp3]
    rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩; omega
  rw [hcard_ne] at hrel
  have habs_lhs : Ideal.absNorm (relDiscr (𝓞 ℚ) (𝓞 (realCyclotomicField p))) =
      (NumberField.discr (realCyclotomicField p)).natAbs := by
    rw [relDiscr_def, Ideal.absNorm_relNorm, TauCeti.differentIdeal_ringOfIntegers_rat_eq_int,
      NumberField.absNorm_differentIdeal (realCyclotomicField p) (𝓞 (realCyclotomicField p))]
  have habs_rhs :
      Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)} ^ ((p - 3) / 2)) = p ^ ((p - 3) / 2) := by
    rw [map_pow]; congr 1
    have hmap : Ideal.span {(p : 𝓞 ℚ)} =
        Ideal.map (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [hmap, Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv.symm,
      Int.absNorm_span_singleton, Int.natAbs_natCast]
  have heq_nat : (NumberField.discr (realCyclotomicField p)).natAbs = p ^ ((p - 3) / 2) := by
    rw [← habs_lhs, hrel, habs_rhs]
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast heq_nat

/-- For nontrivial `χ : Gal(K⁺/ℚ) →* ℂˣ`, the continued primitive Artin–Hecke `L`-value at `1`
agrees with `DirichletCharacter.LFunction ψ 1`, where `ψ` is the even Dirichlet character mod `p`.
-/
theorem continuedLFunction_realCyclotomicField_eq_dirichletLFunction
    {χ : Gal(realCyclotomicField p/ℚ) →* ℂˣ} (hχ : χ ≠ 1) :
    continuedLFunctionOfWeight
        (primitiveArtinCharacter ℚ (realCyclotomicField p) χ).character.toUnitaryIdealWeight 1 =
      DirichletCharacter.LFunction (galRealCharEquivEvenDirichlet p χ).val 1 := by
  set ψ : DirichletCharacter ℂ p := (galRealCharEquivEvenDirichlet p χ).val
  have hψ_even : ψ.Even := (galRealCharEquivEvenDirichlet p χ).property
  have hψ_ne : ψ ≠ 1 := fun h ↦
    hχ ((galRealCharEquivEvenDirichlet p).injective (Subtype.ext (by simpa [ψ] using h)))
  have hψ_cond : ψ.conductor = p := dirichlet_conductor_eq_prime_of_ne_one hψ_ne
  set prim := primitiveArtinCharacter ℚ (realCyclotomicField p) χ
  -- Identify the conductor of `prim` as `ratFiniteModulus p _`.
  have hhecke : HeckeCharacter.ofRayClassCharacter prim.conductor prim.character =
      HeckeCharacter.ofDirichletCharacter p hp.out.ne_zero ψ := by
    rw [ofRayClassCharacter_character_primitiveArtinCharacter,
      artinHeckeCharacter_realCyclotomicField_eq_ofDirichlet]
  have hcond_eq : prim.conductor = Modulus.spanNat ℚ p := by
    have hcond1 : prim.conductor =
        (HeckeCharacter.ofDirichletCharacter p hp.out.ne_zero ψ).conductor
          (HeckeCharacter.isFiniteOrder_ofDirichletCharacter ψ) := by
      rw [conductor_primitiveArtinCharacter,
        ← conductor_artinHeckeCharacter χ
          (isFiniteOrder_artinHeckeCharacter ℚ (realCyclotomicField p) χ)]
      congr 1; exact artinHeckeCharacter_realCyclotomicField_eq_ofDirichlet χ
    rw [hcond1]
    apply Modulus.ext
    · rw [HeckeCharacter.conductor_ofDirichletCharacter_finitePart_eq_span, hψ_cond,
        Modulus.spanNat_finitePart]
    · rw [(HeckeCharacter.conductor_ofDirichletCharacter_infinitePart_eq_empty_iff ψ).mpr
        hψ_even, Modulus.spanNat_infinitePart]
  -- Compare `normCoeff ℚ` of `prim.character.toUnitaryIdealWeight` with `ψ`.
  have hdvd_mod : prim.conductor ∣ ratModulus p hp.out.ne_zero := by
    rw [hcond_eq]; exact spanNat_dvd_ratModulus
  have hind : prim.character.induced hdvd_mod = (ratDirichletEquiv p hp.out.ne_zero).symm ψ := by
    apply HeckeCharacter.ofRayClassCharacter_injective (ratModulus p hp.out.ne_zero)
    rw [HeckeCharacter.ofRayClassCharacter_induced, hhecke,
      HeckeCharacter.ofDirichletCharacter_eq_ofRayClassCharacter]
  have hsupp_eq : prim.conductor.support = (ratModulus p hp.out.ne_zero).support := by
    ext v
    simp only [Modulus.mem_support_iff, hcond_eq, Modulus.spanNat_finitePart,
      ratModulus_finitePart]
  have hweight_eq (I : (Ideal (𝓞 ℚ))⁰) :
      prim.character.toUnitaryIdealWeight.toIdealArithmeticFunction I =
        ψ (Ideal.absNorm (I : Ideal (𝓞 ℚ))) := by
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      RayClassCharacter.val_toUnitaryIdealWeight]
    by_cases hpr : Ideal.IsPrimeTo (I : Ideal (𝓞 ℚ)) (prim.conductor.support : Set _)
    · have hpr' : Ideal.IsPrimeTo (I : Ideal (𝓞 ℚ))
          ((ratModulus p hp.out.ne_zero).support : Set _) := hsupp_eq ▸ hpr
      rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hpr]
      let J' : integralIdealsPrimeTo (ratModulus p hp.out.ne_zero) :=
        ⟨(I : Ideal (𝓞 ℚ)), NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
          (Ideal.isPrimeTo_iff.mp hpr')⟩
      have h2 : (prim.character.onIdeals ⟨(I : Ideal (𝓞 ℚ)),
            NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
              (Ideal.isPrimeTo_iff.mp hpr)⟩ : ℂ) =
          (((prim.character.induced hdvd_mod).onIdeals J') : ℂ) := by
        rw [RayClassCharacter.onIdeals_induced]
        exact congrArg (fun x ↦ (prim.character.onIdeals x : ℂ))
          (Subtype.ext (coe_integralIdealsPrimeToInclusion hdvd_mod J').symm)
      rw [h2, hind, onIdeals_ratDirichletEquiv_symm]
    · rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hpr]
      have hI_ne : (I : Ideal (𝓞 ℚ)) ≠ ⊥ := nonZeroDivisors.ne_zero I.property
      rw [Ideal.isPrimeTo_iff] at hpr; push Not at hpr
      obtain ⟨v, hv_supp, hv_dvd⟩ := hpr hI_ne
      have hv_dvd_p : v.asIdeal ∣ Ideal.span {(p : 𝓞 ℚ)} := by
        have hv' := (Modulus.mem_support_iff prim.conductor v).mp hv_supp
        rwa [hcond_eq, Modulus.spanNat_finitePart] at hv'
      have hp_norm : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
        have hmap : Ideal.span {(p : 𝓞 ℚ)} = Ideal.map
            (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) (Ideal.span {(p : ℤ)}) := by
          rw [Ideal.map_span, Set.image_singleton, map_natCast]
        rw [hmap, Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv.symm,
          Int.absNorm_span_singleton, Int.natAbs_natCast]
      have hv_norm_dvd_p : Ideal.absNorm v.asIdeal ∣ p := by
        rw [← hp_norm]; exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hv_dvd_p)
      have hv_norm_ne_one : Ideal.absNorm v.asIdeal ≠ 1 :=
        Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
      have hv_norm_eq_p : Ideal.absNorm v.asIdeal = p :=
        (hp.out.eq_one_or_self_of_dvd _ hv_norm_dvd_p).resolve_left hv_norm_ne_one
      have hp_dvd : p ∣ Ideal.absNorm (I : Ideal (𝓞 ℚ)) := by
        rw [← hv_norm_eq_p]; exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hv_dvd)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd, MulChar.map_zero]
  have hnormCoeff (n : ℕ) :
      normCoeff ℚ prim.character.toUnitaryIdealWeight.toIdealArithmeticFunction n = ψ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [ArithmeticFunction.map_zero, Nat.cast_zero, MulChar.map_zero]
    · rw [normCoeff_eq_sum_absNormFiber]
      let In : Ideal (𝓞 ℚ) := Ideal.span {(n : 𝓞 ℚ)}
      have hIn_norm : Ideal.absNorm In = n := by
        have hmap : In = Ideal.map (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ)
            (Ideal.span {(n : ℤ)}) := by
          rw [Ideal.map_span, Set.image_singleton, map_natCast]
        rw [hmap, Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv.symm,
          Int.absNorm_span_singleton, Int.natAbs_natCast]
      have hIn_ne : In ≠ ⊥ := by
        intro hbot; rw [hbot, Ideal.absNorm_bot] at hIn_norm; exact hn hIn_norm.symm
      let In0 : (Ideal (𝓞 ℚ))⁰ := ⟨In, mem_nonZeroDivisors_of_ne_zero hIn_ne⟩
      have hfib : Ideal.absNormFiber (𝓞 ℚ) n = {In0} := by
        ext J; rw [Ideal.mem_absNormFiber, Finset.mem_singleton]
        constructor
        · intro hJ; apply Subtype.ext
          rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (J : Ideal (𝓞 ℚ)), hJ]
        · rintro rfl; exact hIn_norm
      rw [hfib, Finset.sum_singleton, hweight_eq In0, hIn_norm]
  have hseries_eq (s : ℂ) (hs : 1 < s.re) :
      continuedLFunctionOfWeight prim.character.toUnitaryIdealWeight s =
        DirichletCharacter.LFunction ψ s := by
    rw [continuedLFunctionOfWeight_eq_LSeries _ hs, DirichletCharacter.LFunction_eq_LSeries _ hs]
    congr 1; ext n; exact hnormCoeff n
  -- Take the limit as `σ → 1⁺` using continuity of both sides at `1`.
  have hU_mem : {s : ℂ | 1 - 1 / (Module.finrank ℚ ℚ : ℝ) < s.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hcont1 : ContinuousAt (continuedLFunctionOfWeight prim.character.toUnitaryIdealWeight) 1 :=
    ((differentiableOn_continuedLFunctionOfWeight_primitiveArtinCharacter hχ).differentiableAt
      hU_mem).continuousAt
  have hcont2 : ContinuousAt (DirichletCharacter.LFunction ψ) 1 :=
    (DirichletCharacter.differentiable_LFunction hψ_ne 1).continuousAt
  have ht1 :
      Tendsto (fun σ : ℝ ↦ continuedLFunctionOfWeight prim.character.toUnitaryIdealWeight σ)
        (𝓝[>] 1) (𝓝 (continuedLFunctionOfWeight prim.character.toUnitaryIdealWeight 1)) :=
    (hcont1.tendsto.comp (Complex.ofReal_one ▸ Complex.continuous_ofReal.tendsto 1)).mono_left
      nhdsWithin_le_nhds
  have ht2 : Tendsto (fun σ : ℝ ↦ DirichletCharacter.LFunction ψ σ)
      (𝓝[>] 1) (𝓝 (DirichletCharacter.LFunction ψ 1)) :=
    (hcont2.tendsto.comp (Complex.ofReal_one ▸ Complex.continuous_ofReal.tendsto 1)).mono_left
      nhdsWithin_le_nhds
  refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  exact (hseries_eq σ (by simpa using hσ)).symm

end ArtinDirichlet

/-! ### 3. Evaluation of `cosZeta a 1` and `DirichletCharacter.LFunction ψ 1` -/

section CosineZetaValue

private lemma abel_tail_bound {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ N : ℕ, |∑ n ∈ Finset.Icc 1 N, c n| ≤ C)
    {b : ℕ → ℝ} (hb_nonneg : ∀ n, 1 ≤ n → 0 ≤ b n)
    (hb_anti : ∀ n, 1 ≤ n → b (n + 1) ≤ b n) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |∑ n ∈ Finset.Ioc M N, c n * b n| ≤ 2 * C * b (M + 1) := by
  set S : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Icc 1 k, c n
  have hS_step (n : ℕ) (hn : 1 ≤ n) : c n = S n - S (n - 1) := by
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [S]
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · simp only [Finset.Ioc_eq_empty (lt_irrefl _), Finset.sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hC) (hb_nonneg _ (by omega))
  -- Prove the Abel summation identity by induction on `N > M`.
  have hident : ∀ k : ℕ, M < k →
      ∑ n ∈ Finset.Ioc M k, c n * b n =
        S k * b k - S M * b (M + 1) +
          ∑ n ∈ Finset.Ico (M + 1) k, S n * (b n - b (n + 1)) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hk'
      · have hIoc : Finset.Ioc M (M + 1) = {M + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        rw [hIoc, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero,
          hS_step (M + 1) (by omega), Nat.add_sub_cancel]; ring
      · have hIoc : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIco : Finset.Ico (M + 1) (k + 1) = insert k (Finset.Ico (M + 1) k) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih hk',
          hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
          hS_step (k + 1) (by omega), Nat.add_sub_cancel]; ring
  rw [hident N hlt]
  have htele : ∑ n ∈ Finset.Ico (M + 1) N, (b n - b (n + 1)) = b (M + 1) - b N := by
    have h : ∀ k, M + 1 ≤ k →
        ∑ n ∈ Finset.Ico (M + 1) k, (b n - b (n + 1)) = b (M + 1) - b k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le hk)) with h | hk'
        · rw [h]; simp
        · have hIco : Finset.Ico (M + 1) (k + 1) = insert k (Finset.Ico (M + 1) k) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ih (by omega)]; ring
    exact h N (Nat.succ_le_of_lt hlt)
  have hsum_bound : |∑ n ∈ Finset.Ico (M + 1) N, S n * (b n - b (n + 1))| ≤
      C * (b (M + 1) - b N) := by
    calc |∑ n ∈ Finset.Ico (M + 1) N, S n * (b n - b (n + 1))|
        ≤ ∑ n ∈ Finset.Ico (M + 1) N, |S n * (b n - b (n + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ Finset.Ico (M + 1) N, |S n| * (b n - b (n + 1)) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb_anti n hn1))]
      _ ≤ ∑ n ∈ Finset.Ico (M + 1) N, C * (b n - b (n + 1)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
          exact mul_le_mul_of_nonneg_right (hS n) (sub_nonneg.mpr (hb_anti n hn1))
      _ = C * ∑ n ∈ Finset.Ico (M + 1) N, (b n - b (n + 1)) := (Finset.mul_sum ..).symm
      _ = C * (b (M + 1) - b N) := by rw [htele]
  calc |S N * b N - S M * b (M + 1) + ∑ n ∈ Finset.Ico (M + 1) N, S n * (b n - b (n + 1))|
      ≤ |S N * b N| + |S M * b (M + 1)| +
          |∑ n ∈ Finset.Ico (M + 1) N, S n * (b n - b (n + 1))| := by
        have h1 := abs_add_le (S N * b N - S M * b (M + 1))
          (∑ n ∈ Finset.Ico (M + 1) N, S n * (b n - b (n + 1)))
        have h2 := abs_sub (S N * b N) (S M * b (M + 1))
        linarith
    _ ≤ C * b N + C * b (M + 1) + C * (b (M + 1) - b N) := by
        have hN : |S N * b N| ≤ C * b N := by
          rw [abs_mul, abs_of_nonneg (hb_nonneg N (by omega))]
          exact mul_le_mul_of_nonneg_right (hS N) (hb_nonneg N (by omega))
        have hM' : |S M * b (M + 1)| ≤ C * b (M + 1) := by
          rw [abs_mul, abs_of_nonneg (hb_nonneg (M + 1) (by omega))]
          exact mul_le_mul_of_nonneg_right (hS M) (hb_nonneg (M + 1) (by omega))
        linarith
    _ = 2 * C * b (M + 1) := by ring

private lemma tendsto_of_uniform_tail {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {L C : ℝ}
    {l : Filter ℝ} (hl : l ≤ 𝓝 1) (hF_cont : ∀ M, ContinuousAt (F M) 1)
    (hF_tail : ∀ M, 1 ≤ M → ∀ᶠ x in l, |f x - F M x| ≤ 2 * C / ((M : ℝ) + 1))
    (hL_tail : ∀ M, 1 ≤ M → |L - F M 1| ≤ 2 * C / ((M : ℝ) + 1)) :
    Tendsto f l (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M0, hM0⟩ := exists_nat_gt (6 * C / ε)
  let M : ℕ := max M0 1
  have hM1 : 1 ≤ M := le_max_right M0 1
  have hM_lt : 2 * C / ((M : ℝ) + 1) < ε / 3 := by
    have hMM0 : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left M0 1
    have hgt : 6 * C / ε < (M : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have hgt' := (div_lt_iff₀ hε).mp hgt
    linarith
  have hFM_ev : ∀ᶠ x in l, |F M x - F M 1| < ε / 3 := by
    have h := (Metric.tendsto_nhds.mp ((hF_cont M).tendsto.mono_left hl)) (ε / 3) (by positivity)
    filter_upwards [h] with x hx
    simpa [Real.dist_eq] using hx
  filter_upwards [hF_tail M hM1, hFM_ev] with x hx hFMx
  rw [Real.dist_eq]
  have h2 := hL_tail M hM1
  have ha1 := abs_add_le (f x - F M x) (F M x - L)
  have ha2 := abs_sub (F M x - F M 1) (L - F M 1)
  have heq1 : f x - F M x + (F M x - L) = f x - L := by ring
  have heq2 : F M x - F M 1 - (L - F M 1) = F M x - L := by ring
  rw [heq1] at ha1; rw [heq2] at ha2
  linarith

private lemma continuousAt_sum_real {s : Finset ℕ} {f : ℕ → ℝ → ℝ} {x : ℝ}
    (hf : ∀ n ∈ s, ContinuousAt (f n) x) :
    ContinuousAt (fun y ↦ ∑ n ∈ s, f n y) x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun n hn ↦ hf n (Finset.mem_insert_of_mem hn))).congr
      (Filter.Eventually.of_forall fun y ↦ by simp [Finset.sum_insert ha])

/-- **Explicit value of `HurwitzZeta.cosZeta a 1`** for `0 < a < 1`:
`HurwitzZeta.cosZeta a 1 = -Real.log ‖1 - cexp (2 * π * I * a)‖`. -/
theorem cosZeta_apply_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HurwitzZeta.cosZeta (a : UnitAddCircle) 1 =
      ((-Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * a)‖ : ℝ) : ℂ) := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * a)
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [show (2 * Real.pi * Complex.I * a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz_ne1 : z ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hak : (a : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi
      calc (2 * Real.pi * Complex.I : ℂ) * a = 2 * Real.pi * Complex.I * a := by ring
        _ = k * (2 * Real.pi * Complex.I) := hk
        _ = (2 * Real.pi * Complex.I) * k := by ring
    have hak_r : a = (k : ℝ) := by exact_mod_cast hak
    have hk_pos : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
    have hk_lt : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < (1 : ℝ))
    omega
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z_ne
  set c : ℕ → ℝ := fun n ↦ Real.cos (2 * Real.pi * a * n)
  have hc_re (n : ℕ) : c n = (z ^ n).re := by
    dsimp only [c, z]
    rw [← exp_natCast_mul,
      show (n : ℂ) * (2 * Real.pi * Complex.I * a) =
        ((2 * Real.pi * a * n : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  set C : ℝ := 2 / ‖1 - z‖
  have hC : 0 ≤ C := by positivity
  have hS (N : ℕ) : |∑ n ∈ Finset.Icc 1 N, c n| ≤ C := by
    have hsum_z : ∑ n ∈ Finset.Icc 1 N, z ^ n = z * ((1 - z ^ N) / (1 - z)) := by
      have hgeom : (∑ n ∈ Finset.range N, z ^ n) * (1 - z) = 1 - z ^ N := by
        have := geom_sum_mul z N
        linear_combination -this
      have hshift : ∑ n ∈ Finset.Icc 1 N, z ^ n = z * ∑ n ∈ Finset.range N, z ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
        · intro n hn; have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega)
        · intro k hk
          have := Finset.mem_range.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro n hn; have := Finset.mem_Icc.mp hn; omega
        · intro k _; omega
        · intro n hn; have := Finset.mem_Icc.mp hn; rw [← pow_succ', Nat.sub_add_cancel this.1]
      rw [hshift, mul_div_assoc', eq_div_iff h1z_ne, mul_assoc, hgeom]
    have hre_eq : ∑ n ∈ Finset.Icc 1 N, c n = (∑ n ∈ Finset.Icc 1 N, z ^ n).re := by
      simp_rw [hc_re, Complex.re_sum]
    rw [hre_eq, hsum_z]
    calc |(z * ((1 - z ^ N) / (1 - z))).re|
        ≤ ‖z * ((1 - z ^ N) / (1 - z))‖ := Complex.abs_re_le_norm _
      _ = ‖z‖ * (‖1 - z ^ N‖ / ‖1 - z‖) := by rw [norm_mul, norm_div]
      _ = ‖1 - z ^ N‖ / ‖1 - z‖ := by rw [hz_norm, one_mul]
      _ ≤ (‖(1 : ℂ)‖ + ‖z ^ N‖) / ‖1 - z‖ := by gcongr; exact norm_sub_le 1 (z ^ N)
      _ = C := by rw [norm_one, norm_pow, hz_norm, one_pow]; ring
  -- Partial sums `P_N(σ) = ∑_{n=1}^N c_n / n^σ` and `Q_N(r) = ∑_{n=1}^N c_n * r^n / n`.
  set P : ℕ → ℝ → ℝ := fun N σ ↦ ∑ n ∈ Finset.Icc 1 N, c n * ((n : ℝ) ^ σ)⁻¹
  set Q : ℕ → ℝ → ℝ := fun N r ↦ ∑ n ∈ Finset.Icc 1 N, c n * (r ^ n / n)
  have hP_tail (σ : ℝ) (hσ : 1 ≤ σ) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
      |P N σ - P M σ| ≤ 2 * C / (M + 1) := by
    have hdiff : P N σ - P M σ = ∑ n ∈ Finset.Ioc M N, c n * ((n : ℝ) ^ σ)⁻¹ := by
      have hsub : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega
      dsimp only [P]
      rw [hsub, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hdiff]
    have hbd := abel_tail_bound hC hS (b := fun n ↦ ((n : ℝ) ^ σ)⁻¹)
      (fun n _ ↦ by positivity)
      (fun n _ ↦ inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) (by linarith)))
      hM hMN
    have hle : (((M + 1 : ℕ) : ℝ) ^ σ)⁻¹ ≤ ((M + 1 : ℝ))⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      have h1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le M)
      simpa using Real.rpow_le_rpow_of_exponent_le h1 hσ
    calc |∑ n ∈ Finset.Ioc M N, c n * ((n : ℝ) ^ σ)⁻¹|
        ≤ 2 * C * (((M + 1 : ℕ) : ℝ) ^ σ)⁻¹ := hbd
      _ ≤ 2 * C * ((M + 1 : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * C / (M + 1) := by ring
  have hQ_tail (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {M N : ℕ}
      (hM : 1 ≤ M) (hMN : M ≤ N) :
      |Q N r - Q M r| ≤ 2 * C / (M + 1) := by
    have hdiff : Q N r - Q M r = ∑ n ∈ Finset.Ioc M N, c n * (r ^ n / n) := by
      have hsub : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega
      dsimp only [Q]
      rw [hsub, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hdiff]
    have hbd := abel_tail_bound hC hS (b := fun n ↦ r ^ n / n)
      (fun n _ ↦ by positivity)
      (fun n hn ↦ by
        have h1 : r ^ (n + 1) ≤ r ^ n := pow_le_pow_of_le_one hr0 hr1 (Nat.le_succ n)
        have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        exact div_le_div₀ (pow_nonneg hr0 n) h1 hpos h2)
      hM hMN
    have hle : r ^ (M + 1) / ((M + 1 : ℕ) : ℝ) ≤ 1 / (M + 1 : ℝ) := by
      have h1 : r ^ (M + 1) ≤ 1 := pow_le_one₀ hr0 hr1
      push_cast
      exact div_le_div_of_nonneg_right h1 (by positivity)
    calc |∑ n ∈ Finset.Ioc M N, c n * (r ^ n / n)|
        ≤ 2 * C * (r ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) := hbd
      _ ≤ 2 * C * (1 / (M + 1 : ℝ)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * C / (M + 1) := by ring
  -- `P N 1 = Q N 1` converges to a limit `L : ℝ`.
  have hPQ1 (N : ℕ) : P N 1 = Q N 1 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [Real.rpow_one, one_div]
  have hCauchy : CauchySeq (fun N ↦ P N 1) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * C / ε)
    let K : ℕ := max M 1
    have hK1 : 1 ≤ K := le_max_right M 1
    have hK_lt : 2 * C / ((K : ℝ) + 1) < ε / 2 := by
      have hKM : (M : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left M 1
      have hgt : 4 * C / ε < (K : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity)]
      have hgt' := (div_lt_iff₀ hε).mp hgt
      linarith
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hbm := hP_tail 1 le_rfl hK1 hm
    have hbn := hP_tail 1 le_rfl hK1 hn
    have htri : |P m 1 - P n 1| ≤ |P m 1 - P K 1| + |P n 1 - P K 1| := by
      calc |P m 1 - P n 1| = |(P m 1 - P K 1) - (P n 1 - P K 1)| := by ring_nf
        _ ≤ |P m 1 - P K 1| + |P n 1 - P K 1| := abs_sub _ _
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hL_tail (M : ℕ) (hM : 1 ≤ M) : |L - P M 1| ≤ 2 * C / ((M : ℝ) + 1) := by
    refine le_of_tendsto ((hL.sub tendsto_const_nhds).abs) ?_
    filter_upwards [eventually_ge_atTop M] with N hMN
    exact hP_tail 1 le_rfl hM hMN
  -- Step 1: Identify `L` with `(cosZeta a 1).re` and show `(cosZeta a 1).im = 0`.
  have hcos_gt (σ : ℝ) (hσ : 1 < σ) :
      Tendsto (fun N ↦ P N σ) atTop (𝓝 (HurwitzZeta.cosZeta (a : UnitAddCircle) σ).re) ∧
        (HurwitzZeta.cosZeta (a : UnitAddCircle) σ).im = 0 := by
    have hhs := HurwitzZeta.hasSum_nat_cosZeta a (s := (σ : ℂ)) (by simpa using hσ)
    have hterm (n : ℕ) :
        (Real.cos (2 * Real.pi * a * n) : ℂ) / (n : ℂ) ^ (σ : ℂ) =
          (((if n = 0 then (0 : ℝ) else c n * ((n : ℝ) ^ σ)⁻¹) : ℝ) : ℂ) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (by linarith : σ ≠ 0))]
      · simp only [hn, ↓reduceIte, c, Complex.ofReal_mul, Complex.ofReal_inv,
          ← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n), div_eq_mul_inv]
    have hhs' : HasSum (fun n : ℕ ↦
          (((if n = 0 then (0 : ℝ) else c n * ((n : ℝ) ^ σ)⁻¹) : ℝ) : ℂ))
        (HurwitzZeta.cosZeta (a : UnitAddCircle) σ) :=
      hhs.congr_fun fun n ↦ (hterm n).symm
    have hre := Complex.reCLM.hasSum hhs'
    have him : HasSum (fun _ : ℕ ↦ (0 : ℝ))
        (HurwitzZeta.cosZeta (a : UnitAddCircle) σ).im := by
      simpa using Complex.imCLM.hasSum hhs'
    refine ⟨?_, (hasSum_zero.unique him).symm⟩
    have hsum_eq (N : ℕ) :
        ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else c n * ((n : ℝ) ^ σ)⁻¹) =
          P N σ := by
      rw [Finset.range_eq_Ico]
      have hsplit : Finset.Ico 0 (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [hn0]
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re, hsum_eq] using
      hre.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht_cos_re : Tendsto (fun σ : ℝ ↦ (HurwitzZeta.cosZeta (a : UnitAddCircle) σ).re)
      (𝓝[>] 1) (𝓝 L) := by
    refine tendsto_of_uniform_tail (F := P) (C := C) nhdsWithin_le_nhds (fun M ↦ ?_)
      (fun M hM ↦ ?_) hL_tail
    · refine continuousAt_sum_real fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 0 < n)
      exact continuousAt_const.mul
        ((continuousAt_const.rpow continuousAt_id (Or.inl hn_pos.ne')).inv₀
          (Real.rpow_pos_of_pos hn_pos 1).ne')
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      refine le_of_tendsto (((hcos_gt σ hσ).1.sub tendsto_const_nhds).abs) ?_
      filter_upwards [eventually_ge_atTop M] with N hMN
      exact hP_tail σ (le_of_lt hσ) hM hMN
  have ha_ne_circle : (a : UnitAddCircle) ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk_pos : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
    have hk_lt : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  have hcos_cont :
      ContinuousAt (fun σ : ℝ ↦ HurwitzZeta.cosZeta (a : UnitAddCircle) σ) 1 := by
    have hdiff : ContinuousAt (HurwitzZeta.cosZeta (a : UnitAddCircle)) ((1 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_one] using
        (HurwitzZeta.differentiableAt_cosZeta (a : UnitAddCircle)
          (Or.inr ha_ne_circle)).continuousAt
    exact hdiff.comp Complex.continuous_ofReal.continuousAt
  have hcos_re_eq : (HurwitzZeta.cosZeta (a : UnitAddCircle) 1).re = L := by
    have ht1 : Tendsto (fun σ : ℝ ↦ (HurwitzZeta.cosZeta (a : UnitAddCircle) σ).re)
        (𝓝[>] 1) (𝓝 (HurwitzZeta.cosZeta (a : UnitAddCircle) 1).re) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        (Complex.continuous_re.continuousAt.comp hcos_cont).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht1 ht_cos_re
  have hcos_im_eq : (HurwitzZeta.cosZeta (a : UnitAddCircle) 1).im = 0 := by
    have ht1 : Tendsto (fun σ : ℝ ↦ (HurwitzZeta.cosZeta (a : UnitAddCircle) σ).im)
        (𝓝[>] 1) (𝓝 (HurwitzZeta.cosZeta (a : UnitAddCircle) 1).im) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        (Complex.continuous_im.continuousAt.comp hcos_cont).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    exact (hcos_gt σ hσ).2.symm
  -- Step 2: Identify `L` with `-Real.log ‖1 - z‖` via `Q N r` as `r → 1⁻`.
  have hlog_lt (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
      Tendsto (fun N ↦ Q N r) atTop (𝓝 (-Real.log ‖1 - (r : ℂ) * z‖)) := by
    have hnorm : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0), hz_norm, mul_one]
      exact hr1
    have hre := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log hnorm)
    simp only [Complex.reCLM_apply, Complex.neg_re, Complex.log_re] at hre
    have hterm (n : ℕ) : (((r : ℂ) * z) ^ n / (n : ℂ)).re =
        if n = 0 then 0 else c n * (r ^ n / n) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [hn, ↓reduceIte, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
          mul_div_right_comm, ← Complex.ofReal_div, Complex.re_ofReal_mul, hc_re]
        ring
    have hsum_eq (N : ℕ) :
        ∑ n ∈ Finset.range (N + 1), (((r : ℂ) * z) ^ n / (n : ℂ)).re = Q N r := by
      simp_rw [hterm]
      rw [Finset.range_eq_Ico]
      have hsplit : Finset.Ico 0 (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [hn0]
    simpa only [Function.comp_def, hsum_eq] using
      hre.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht_log_L :
      Tendsto (fun r : ℝ ↦ -Real.log ‖1 - (r : ℂ) * z‖) (𝓝[<] 1) (𝓝 L) := by
    refine tendsto_of_uniform_tail (F := Q) (C := C) nhdsWithin_le_nhds
      (fun M ↦ continuousAt_sum_real fun n _ ↦
        continuousAt_const.mul ((continuousAt_id.pow n).div_const _))
      (fun M hM ↦ ?_) (fun M hM ↦ by rw [← hPQ1]; exact hL_tail M hM)
    have hr_pos_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num))
    filter_upwards [self_mem_nhdsWithin, hr_pos_ev] with r (hr1 : r < 1) hr0
    refine le_of_tendsto (((hlog_lt r hr0 hr1).sub tendsto_const_nhds).abs) ?_
    filter_upwards [eventually_ge_atTop M] with N hMN
    exact hQ_tail r (le_of_lt hr0) (le_of_lt hr1) hM hMN
  have ht_log_val : Tendsto (fun r : ℝ ↦ -Real.log ‖1 - (r : ℂ) * z‖)
      (𝓝[<] 1) (𝓝 (-Real.log ‖1 - z‖)) := by
    have hc1 : ContinuousAt (fun r : ℝ ↦ ‖1 - (r : ℂ) * z‖) 1 :=
      (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).norm.continuousAt
    have hne : ‖1 - ((1 : ℝ) : ℂ) * z‖ ≠ 0 := by simpa using h1z_pos.ne'
    simpa only [Complex.ofReal_one, one_mul] using
      ((hc1.log hne).tendsto.neg.mono_left nhdsWithin_le_nhds)
  have hL_eq : L = -Real.log ‖1 - z‖ := tendsto_nhds_unique ht_log_L ht_log_val
  apply Complex.ext
  · simp [hcos_re_eq, hL_eq]
  · simp [hcos_im_eq]

/-- For a prime `p` and nontrivial Dirichlet character `ψ : DirichletCharacter ℂ p`, the Gauss
sum has norm `√p`. -/
lemma norm_gaussSum_eq_sqrt {p : ℕ} [hp : Fact p.Prime] {ψ : DirichletCharacter ℂ p}
    (hψ : ψ ≠ 1) :
    ‖gaussSum ψ ZMod.stdAddChar‖ = Real.sqrt p := by
  have hprod : gaussSum ψ ZMod.stdAddChar * star (gaussSum ψ ZMod.stdAddChar) = (p : ℂ) := by
    rw [star_gaussSum_eq, gaussSum_mul_gaussSum_eq_card hψ (ZMod.isPrimitive_stdAddChar p),
      ZMod.card]
  have hsq : ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 = (p : ℝ) := by
    have hre := congrArg Complex.re hprod
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.natCast_re] at hre
    exact hre
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- **Explicit logarithm formula for `DirichletCharacter.LFunction ψ 1`** for an even nontrivial
Dirichlet character `ψ` modulo a prime `p`:
`gaussSum ψ⁻¹ ZMod.stdAddChar * DirichletCharacter.LFunction ψ 1 =`
`-∑ a : (ZMod p)ˣ, ψ⁻¹ a * Real.log ‖1 - cexp (2 * π * I * (a.val / p))‖`. -/
theorem gaussSum_mul_dirichletLFunction_one_of_even {p : ℕ} [hp : Fact p.Prime]
    {ψ : DirichletCharacter ℂ p} (hψ_even : ψ.Even) (hψ_ne : ψ ≠ 1) :
    gaussSum ψ⁻¹ ZMod.stdAddChar * DirichletCharacter.LFunction ψ 1 =
      -∑ a : (ZMod p)ˣ,
        ψ⁻¹ (a : ZMod p) *
          ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
            (((a : ZMod p).val : ℝ) / p))‖ : ℝ) : ℂ) := by
  let ψ' : DirichletCharacter ℂ p := ψ⁻¹
  have hψ_inv_ne : ψ' ≠ 1 := fun h ↦ hψ_ne (inv_eq_one.mp h)
  have hψ_inv_prim : ψ'.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive]
    exact dirichlet_conductor_eq_prime_of_ne_one hψ_inv_ne
  have hψ_inv_even : ψ'.Even := by
    rw [DirichletCharacter.Even]
    change ψ⁻¹ (-1) = 1
    rw [MulChar.inv_apply', inv_neg, inv_one, hψ_even]
  -- Identify `ZMod.dft (⇑ψ')` as a scalar multiple of `ψ`.
  have hdft_eq : (ZMod.dft (⇑ψ') : ZMod p → ℂ) =
      fun k ↦ gaussSum ψ' ZMod.stdAddChar * ψ k := by
    ext k
    rw [hψ_inv_prim.fourierTransform_eq_inv_mul_gaussSum]
    have hinv : ψ'⁻¹ = ψ := inv_inv ψ
    rw [hinv]
    have hneg : ψ (-k) = ψ k := by
      rw [← neg_one_mul, map_mul, hψ_even, one_mul]
    rw [hneg, mul_comm]
  have hlhs : ZMod.LFunction (ZMod.dft (⇑ψ')) 1 =
      gaussSum ψ' ZMod.stdAddChar * DirichletCharacter.LFunction ψ 1 := by
    rw [hdft_eq, DirichletCharacter.LFunction, ZMod.LFunction, ZMod.LFunction]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  change gaussSum ψ' ZMod.stdAddChar * DirichletCharacter.LFunction ψ 1 = _
  rw [← hlhs, ZMod.LFunction_dft (⇑ψ') (Or.inl (MulChar.map_zero ψ'))]
  -- Symmetrize `j ↦ -j` using evenness of `ψ'` to replace `expZeta` with `cosZeta`.
  have hpair : ∑ j : ZMod p, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle (-j)) 1 =
      ∑ j : ZMod p, ψ' j * HurwitzZeta.cosZeta (ZMod.toAddCircle j) 1 := by
    have hneg_sum : ∑ j : ZMod p, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle (-j)) 1 =
        ∑ j : ZMod p, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle j) 1 := by
      refine Fintype.sum_equiv (Equiv.neg _) _ _ fun j ↦ ?_
      simp only [Equiv.neg_apply]
      have hje : ψ' (-j) = ψ' j := by rw [← neg_one_mul, map_mul, hψ_inv_even, one_mul]
      rw [hje]
    have h2 : (2 : ℂ) * ∑ j : ZMod p, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle (-j)) 1 =
        (2 : ℂ) * ∑ j : ZMod p, ψ' j * HurwitzZeta.cosZeta (ZMod.toAddCircle j) 1 := by
      calc (2 : ℂ) * ∑ j : ZMod p, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle (-j)) 1
          = (∑ j : ZMod p, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle j) 1) +
              (∑ j : ZMod p, ψ' j * HurwitzZeta.expZeta (ZMod.toAddCircle (-j)) 1) := by
            rw [← hneg_sum]; ring
        _ = ∑ j : ZMod p, ψ' j *
              (HurwitzZeta.expZeta (ZMod.toAddCircle j) 1 +
                HurwitzZeta.expZeta (-ZMod.toAddCircle j) 1) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_neg, ← mul_add]
        _ = (2 : ℂ) * ∑ j : ZMod p, ψ' j * HurwitzZeta.cosZeta (ZMod.toAddCircle j) 1 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [HurwitzZeta.cosZeta_eq]; ring
    exact mul_left_cancel₀ two_ne_zero h2
  rw [hpair, ← Finset.sum_neg_distrib]
  have hdrop : ∑ j : ZMod p, ψ' j * HurwitzZeta.cosZeta (ZMod.toAddCircle j) 1 =
      ∑ a : (ZMod p)ˣ,
        ψ' (a : ZMod p) * HurwitzZeta.cosZeta (ZMod.toAddCircle (a : ZMod p)) 1 := by
    have h0 : ψ' (0 : ZMod p) * HurwitzZeta.cosZeta (ZMod.toAddCircle (0 : ZMod p)) 1 = 0 := by
      rw [MulChar.map_zero, zero_mul]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), h0, add_zero]
    refine Finset.sum_nbij' (fun j ↦ if hj : j = 0 then 1 else Units.mk0 j hj)
      (fun a ↦ (a : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ ↦ Finset.mem_erase.mpr ⟨a.ne_zero, Finset.mem_univ _⟩)
      (fun j hj ↦ by have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1; simp [hj0])
      (fun a _ ↦ by simp [a.ne_zero])
      (fun j hj ↦ by have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1; simp [hj0])
  rw [hdrop]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hval_pos : 0 < (a : ZMod p).val :=
    Nat.pos_of_ne_zero fun h0 ↦ a.ne_zero ((ZMod.val_eq_zero (a : ZMod p)).mp h0)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have ha0 : (0 : ℝ) < ((a : ZMod p).val : ℝ) / p := div_pos (by exact_mod_cast hval_pos) hp_pos
  have ha1 : ((a : ZMod p).val : ℝ) / p < 1 :=
    (div_lt_one hp_pos).mpr (by exact_mod_cast ZMod.val_lt (a : ZMod p))
  rw [ZMod.toAddCircle_apply, cosZeta_apply_one ha0 ha1]; push_cast; ring

/-- Norm of `DirichletCharacter.LFunction ψ 1` for an even nontrivial Dirichlet character `ψ`
modulo a prime `p`. -/
theorem norm_dirichletLFunction_one_of_even {p : ℕ} [hp : Fact p.Prime]
    {ψ : DirichletCharacter ℂ p} (hψ_even : ψ.Even) (hψ_ne : ψ ≠ 1) :
    ‖DirichletCharacter.LFunction ψ 1‖ =
      (1 / Real.sqrt p) *
        ‖∑ a : (ZMod p)ˣ, ψ⁻¹ (a : ZMod p) *
            ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
              (((a : ZMod p).val : ℝ) / p))‖ : ℝ) : ℂ)‖ := by
  have hψ_inv_ne : ψ⁻¹ ≠ 1 := fun h ↦ hψ_ne (inv_eq_one.mp h)
  have h := congrArg norm (gaussSum_mul_dirichletLFunction_one_of_even hψ_even hψ_ne)
  rw [norm_mul, norm_gaussSum_eq_sqrt hψ_inv_ne, norm_neg] at h
  have hsqrt_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.out.pos)
  rw [one_div, eq_comm, inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne']
  exact h.symm

end CosineZetaValue
end Iwasawa
