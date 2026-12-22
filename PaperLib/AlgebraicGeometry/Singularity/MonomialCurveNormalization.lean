module

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.RingTheory.LocalRing.AnalyticallyReduced

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Normalization and Analytic Reducedness of Monomial Curves at the Origin

Let `k` be a field and let `S ⊆ ℕ` be a numerical semigroup with `S ≠ ⊤`. This module formalizes
the normalization inclusion `R = k[S]_o ↪ V = k[X]_{(X)}` of the origin local ring of the
monomial curve `Spec (k[S])`, proving that `V` is a finite `R`-module equal to the integral closure
of `R` in `Frac(R) ≅ Frac(V)`, that `dim R = 1`, that `R` is Noetherian and analytically reduced,
and that `X^c V ⊆ R` with `𝔪_R^n ⊆ X^n V`.

## References

* Alessio Moscariello, *On the boundedness of the type of an almost Gorenstein monomial curve in
  $\mathbb{A}^5$*, arXiv:2208.14100 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u

open IsLocalRing Polynomial
open scoped nonZeroDivisors

namespace AddSubmonoid

/-- The origin prime ideal `(X)` of `k[X]`. -/
noncomputable def polynomialOriginPrime (k : Type u) [Field k] : Ideal k[X] :=
  RingHom.ker (Polynomial.constantCoeff : k[X] →+* k)

/-- `polynomialOriginPrime k` is a prime ideal. -/
theorem polynomialOriginPrime_isPrime (k : Type u) [Field k] :
    (polynomialOriginPrime k).IsPrime :=
  RingHom.ker_isPrime _

/-- Membership characterization of `polynomialOriginPrime k`. -/
theorem mem_polynomialOriginPrime_iff (k : Type u) [Field k] {p : k[X]} :
    p ∈ polynomialOriginPrime k ↔ p.coeff 0 = 0 :=
  Iff.rfl

/-- `Localization.AtPrime (polynomialOriginPrime k)` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_localization_polynomialOriginPrime (k : Type u) [Field k]
    [(polynomialOriginPrime k).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (polynomialOriginPrime k)) := by
  have hne : polynomialOriginPrime k ≠ ⊥ := fun hbot ↦ by
    have hX : (X : k[X]) ∈ polynomialOriginPrime k := by simp [mem_polynomialOriginPrime_iff]
    rw [hbot, Ideal.mem_bot] at hX
    exact Polynomial.X_ne_zero hX
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A := k[X]) hne _

/-- The origin prime ideal of the semigroup algebra `semigroupSubalgebra k S`. -/
noncomputable def monomialCurveOriginPrime (k : Type u) [Field k] (S : AddSubmonoid ℕ) :
    Ideal (semigroupSubalgebra k S) :=
  Ideal.comap (semigroupSubalgebra k S).val.toRingHom (polynomialOriginPrime k)

/-- `monomialCurveOriginPrime k S` equals the defining prime ideal of `monomialCurveOrigin k S`. -/
theorem monomialCurveOriginPrime_eq_asIdeal (k : Type u) [Field k] (S : AddSubmonoid ℕ) :
    monomialCurveOriginPrime k S =
      (monomialCurveOrigin k S : PrimeSpectrum (semigroupSubalgebra k S)).asIdeal := by
  rw [monomialCurveOrigin_def, monomialCurveNormalization_def]
  ext a
  rfl

/-- `monomialCurveOriginPrime k S` is a prime ideal. -/
theorem monomialCurveOriginPrime_isPrime (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(polynomialOriginPrime k).IsPrime] :
    (monomialCurveOriginPrime k S).IsPrime :=
  Ideal.IsPrime.comap _

/-- Membership characterization of `monomialCurveOriginPrime k S`. -/
theorem mem_monomialCurveOriginPrime_iff (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    {a : semigroupSubalgebra k S} :
    a ∈ monomialCurveOriginPrime k S ↔ (a : k[X]).coeff 0 = 0 :=
  Iff.rfl

private lemma geomInv_spec (k : Type u) [Field k] {q : k[X]} (hq : q.coeff 0 ≠ 0) (N : ℕ) :
    let r₀ : k[X] := -C (q.coeff 0)⁻¹ * (q - C (q.coeff 0))
    let u : k[X] := C (q.coeff 0)⁻¹ * ∑ j ∈ Finset.range N, r₀ ^ j
    u * q = 1 - r₀ ^ N ∧ X ^ N ∣ r₀ ^ N := by
  intro r₀ u
  have h1_sub : C (q.coeff 0) * (1 - r₀) = q := by
    dsimp [r₀]
    have hc : C (q.coeff 0) * C (q.coeff 0)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hq, map_one]
    calc C (q.coeff 0) * (1 - -C (q.coeff 0)⁻¹ * (q - C (q.coeff 0)))
        = C (q.coeff 0) + (C (q.coeff 0) * C (q.coeff 0)⁻¹) * (q - C (q.coeff 0)) := by ring
      _ = q := by rw [hc, one_mul]; ring
  have hmul : u * q = 1 - r₀ ^ N := by
    calc u * q
        = (C (q.coeff 0)⁻¹ * ∑ j ∈ Finset.range N, r₀ ^ j) * (C (q.coeff 0) * (1 - r₀)) := by
            rw [h1_sub]
      _ = (C (q.coeff 0)⁻¹ * C (q.coeff 0)) * ((∑ j ∈ Finset.range N, r₀ ^ j) * (1 - r₀)) := by
            ring
      _ = 1 - r₀ ^ N := by
            rw [← map_mul, inv_mul_cancel₀ hq, map_one, one_mul, geom_sum_mul_neg]
  have hdvd : X ^ N ∣ r₀ ^ N := by
    refine pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr ?_) N
    simp [r₀]
  exact ⟨hmul, hdvd⟩

private lemma geomInv_in_subalgebra (k : Type u) [Field k] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) {q : k[X]} (hq : q.coeff 0 ≠ 0) (N : ℕ)
    (hNc : S.numericalConductor ≤ N) :
    let r₀ : k[X] := -C (q.coeff 0)⁻¹ * (q - C (q.coeff 0))
    let sPoly : k[X] := 1 - r₀ ^ N
    sPoly ∈ semigroupSubalgebra k S ∧ sPoly ∉ polynomialOriginPrime k := by
  intro r₀ sPoly
  have hc_pos : 0 < S.numericalConductor := numericalConductor_pos hS hne
  have hspec := geomInv_spec k hq N
  have hdvd : X ^ N ∣ r₀ ^ N := hspec.2
  have hs_mem : sPoly ∈ semigroupSubalgebra k S := by
    rw [mem_semigroupSubalgebra_iff]
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact zero_mem S
    · have hcoeff : sPoly.coeff n = -(r₀ ^ N).coeff n := by
        simp [sPoly, Polynomial.coeff_one, hn_pos.ne']
      have hr_ne : (r₀ ^ N).coeff n ≠ 0 := by
        intro h0
        exact Polynomial.notMem_support_iff.mpr (by simp [hcoeff, h0]) hn
      have hle : N ≤ n := by
        by_contra hlt
        exact hr_ne ((Polynomial.X_pow_dvd_iff.mp hdvd) n (Nat.lt_of_not_ge hlt))
      exact mem_of_numericalConductor_le hS (hNc.trans hle)
  have hs_nmem : sPoly ∉ polynomialOriginPrime k := by
    rw [mem_polynomialOriginPrime_iff]
    have h0 : (r₀ ^ N).coeff 0 = 0 :=
      (Polynomial.X_pow_dvd_iff.mp hdvd) 0 (lt_of_lt_of_le hc_pos hNc)
    simp [sPoly, h0]
  exact ⟨hs_mem, hs_nmem⟩

/-- Canonical `k`-algebra homomorphism `k[S]_o → k[X]_{(X)}` induced by `k[S] ↪ k[X]`. -/
noncomputable def monomialCurveOriginAlgHom (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    Localization.AtPrime (monomialCurveOriginPrime k S) →ₐ[k]
      Localization.AtPrime (polynomialOriginPrime k) :=
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let hle : (monomialCurveOriginPrime k S).primeCompl ≤
      (polynomialOriginPrime k).primeCompl.comap A.val.toRingHom :=
    fun _ hy ↦ hy
  { toRingHom := IsLocalization.map (S := R) V A.val.toRingHom hle
    commutes' := fun c ↦ by
      rw [IsScalarTower.algebraMap_eq k A R, RingHom.comp_apply]
      change (IsLocalization.map V A.val.toRingHom hle) (algebraMap A R (algebraMap k A c)) =
        algebraMap k V c
      rw [IsLocalization.map_eq hle]
      simp [Algebra.algebraMap_eq_smul_one] }

/-- Action of `monomialCurveOriginAlgHom` on elements of `semigroupSubalgebra k S`. -/
@[simp]
theorem monomialCurveOriginAlgHom_apply_algebraMap (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (a : semigroupSubalgebra k S) :
    monomialCurveOriginAlgHom k S (algebraMap (semigroupSubalgebra k S) _ a) =
      algebraMap k[X] (Localization.AtPrime (polynomialOriginPrime k)) (a : k[X]) := by
  let hle : (monomialCurveOriginPrime k S).primeCompl ≤
      (polynomialOriginPrime k).primeCompl.comap (semigroupSubalgebra k S).val.toRingHom :=
    fun _ hy ↦ hy
  change (IsLocalization.map (Localization.AtPrime (polynomialOriginPrime k))
    (semigroupSubalgebra k S).val.toRingHom hle)
      (algebraMap (semigroupSubalgebra k S) _ a) = _
  rw [IsLocalization.map_eq hle]
  rfl

/-- `monomialCurveOriginAlgHom` is injective. -/
theorem monomialCurveOriginAlgHom_injective (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    Function.Injective (monomialCurveOriginAlgHom k S) := by
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  refine (RingHom.injective_iff_ker_eq_bot (monomialCurveOriginAlgHom k S).toRingHom).mpr
    (eq_bot_iff.mpr fun r hr ↦ ?_)
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hr
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (monomialCurveOriginPrime k S).primeCompl r
  have hmul : monomialCurveOriginAlgHom k S (algebraMap A R a) = 0 := by
    calc monomialCurveOriginAlgHom k S (algebraMap A R a)
        = monomialCurveOriginAlgHom k S (algebraMap A R s * IsLocalization.mk' R a s) := by
            rw [IsLocalization.mk'_spec']
      _ = monomialCurveOriginAlgHom k S (algebraMap A R s) *
            monomialCurveOriginAlgHom k S (IsLocalization.mk' R a s) := map_mul _ _ _
      _ = 0 := by rw [hr, mul_zero]
  rw [monomialCurveOriginAlgHom_apply_algebraMap] at hmul
  have ha1 : (a : k[X]) = 0 :=
    IsLocalization.injective V (polynomialOriginPrime k).primeCompl_le_nonZeroDivisors
      (hmul.trans (map_zero _).symm)
  have ha : a = 0 := Subtype.ext ha1
  dsimp only
  exact Ideal.mem_bot.mpr (by rw [ha, IsLocalization.mk'_zero])

/-- The canonical map `k → R / 𝔪_R` is surjective for `R = k[S]_o`. -/
theorem surjective_residue_monomialCurveOrigin (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(monomialCurveOriginPrime k S).IsPrime] :
    Function.Surjective
      ((residue (Localization.AtPrime (monomialCurveOriginPrime k S))).comp
        (algebraMap k (Localization.AtPrime (monomialCurveOriginPrime k S)))) := by
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  intro κ
  obtain ⟨r, rfl⟩ := residue_surjective κ
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (monomialCurveOriginPrime k S).primeCompl r
  let c₀ : k := (a : k[X]).coeff 0 * (((s : A) : k[X]).coeff 0)⁻¹
  refine ⟨c₀, ?_⟩
  have hs0 : ((s : A) : k[X]).coeff 0 ≠ 0 := s.property
  have hdiff_coeff : ((a - algebraMap k A c₀ * s.val : A) : k[X]).coeff 0 = 0 := by
    rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Polynomial.coeff_sub, Polynomial.mul_coeff_zero,
      Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq, Polynomial.coeff_C_zero]
    dsimp [c₀]
    rw [mul_assoc, inv_mul_cancel₀ hs0, mul_one, sub_self]
  have hdiff_mem : a - algebraMap k A c₀ * s.val ∈ monomialCurveOriginPrime k S := hdiff_coeff
  have hdiff_R : IsLocalization.mk' R a s - algebraMap k R c₀ ∈ maximalIdeal R := by
    have hmul : IsLocalization.mk' R a s - algebraMap k R c₀ =
        algebraMap A R (a - algebraMap k A c₀ * s.val) * IsLocalization.mk' R 1 s := by
      have hspec : algebraMap A R s.val * IsLocalization.mk' R a s = algebraMap A R a :=
        IsLocalization.mk'_spec' R a s
      have hspec1 : algebraMap A R s.val * IsLocalization.mk' R 1 s = 1 :=
        (IsLocalization.mk'_spec' R 1 s).trans (map_one _)
      have hs_unit : IsUnit (algebraMap A R s.val) := IsLocalization.map_units R s
      apply hs_unit.mul_left_cancel
      calc algebraMap A R s.val * (IsLocalization.mk' R a s - algebraMap k R c₀)
          = algebraMap A R a - algebraMap A R (algebraMap k A c₀ * s.val) := by
              rw [mul_sub, hspec, IsScalarTower.algebraMap_eq k A R, RingHom.comp_apply,
                mul_comm (algebraMap A R s.val), ← map_mul]
        _ = algebraMap A R (a - algebraMap k A c₀ * s.val) := (map_sub _ _ _).symm
        _ = algebraMap A R (a - algebraMap k A c₀ * s.val) *
              (algebraMap A R s.val * IsLocalization.mk' R 1 s) := by rw [hspec1, mul_one]
        _ = algebraMap A R s.val *
              (algebraMap A R (a - algebraMap k A c₀ * s.val) * IsLocalization.mk' R 1 s) := by ring
    rw [hmul]
    refine Ideal.mul_mem_right _ _ ?_
    rw [IsLocalRing.mem_maximalIdeal]
    intro hunit
    rw [IsLocalization.AtPrime.isUnit_to_map_iff R (monomialCurveOriginPrime k S)] at hunit
    exact hunit hdiff_mem
  have hzero : residue R (IsLocalization.mk' R a s - algebraMap k R c₀) = 0 := by
    rwa [← RingHom.mem_ker, IsLocalRing.ker_residue]
  rw [map_sub, sub_eq_zero] at hzero
  change residue R (algebraMap k R c₀) = residue R (IsLocalization.mk' R a s)
  exact hzero.symm

/-- For `S ≠ ⊤`, `X^c V` lies in the image of `R = k[S]_o`. -/
theorem X_pow_conductor_mul_mem_range_originAlgHom (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (v : Localization.AtPrime (polynomialOriginPrime k)) :
    ∃ r : Localization.AtPrime (monomialCurveOriginPrime k S),
      monomialCurveOriginAlgHom k S r =
        algebraMap k[X] (Localization.AtPrime (polynomialOriginPrime k))
          (X ^ S.numericalConductor) * v := by
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let c := S.numericalConductor
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (polynomialOriginPrime k).primeCompl v
  have hq0 : (q : k[X]).coeff 0 ≠ 0 := q.property
  let r₀ : k[X] := -C ((q : k[X]).coeff 0)⁻¹ * ((q : k[X]) - C ((q : k[X]).coeff 0))
  let u : k[X] := C ((q : k[X]).coeff 0)⁻¹ * ∑ j ∈ Finset.range c, r₀ ^ j
  have hspec := geomInv_spec k hq0 c
  have hs := geomInv_in_subalgebra k hS hne hq0 c le_rfl
  let sA : A := ⟨1 - r₀ ^ c, hs.1⟩
  let sP : (monomialCurveOriginPrime k S).primeCompl := ⟨sA, hs.2⟩
  have hnum_mem : X ^ c * (p * u) ∈ A := by
    rw [mem_semigroupSubalgebra_iff]
    intro n hn
    have hle : c ≤ n := by
      by_contra hlt
      have h0 : (X ^ c * (p * u)).coeff n = 0 :=
        (Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _)) n (Nat.lt_of_not_ge hlt)
      exact Polynomial.notMem_support_iff.mpr h0 hn
    exact mem_of_numericalConductor_le hS hle
  let numA : A := ⟨X ^ c * (p * u), hnum_mem⟩
  refine ⟨IsLocalization.mk' R numA sP, ?_⟩
  have hs_eq : (sA : k[X]) = u * q.val := hspec.1.symm
  let sV : (polynomialOriginPrime k).primeCompl := ⟨(sA : k[X]), hs.2⟩
  have hs_unit : IsUnit (algebraMap k[X] V sV) := IsLocalization.map_units V sV
  have huq : algebraMap k[X] V u * algebraMap k[X] V q.val = algebraMap k[X] V sV := by
    rw [← map_mul, ← hs_eq]
  apply hs_unit.mul_left_cancel
  calc algebraMap k[X] V sV * monomialCurveOriginAlgHom k S (IsLocalization.mk' R numA sP)
      = monomialCurveOriginAlgHom k S (algebraMap A R sP.val) *
          monomialCurveOriginAlgHom k S (IsLocalization.mk' R numA sP) := by
          rw [monomialCurveOriginAlgHom_apply_algebraMap]
    _ = monomialCurveOriginAlgHom k S (algebraMap A R sP.val * IsLocalization.mk' R numA sP) :=
          (map_mul _ _ _).symm
    _ = monomialCurveOriginAlgHom k S (algebraMap A R numA) := by rw [IsLocalization.mk'_spec']
    _ = algebraMap k[X] V (X ^ c * (p * u)) := monomialCurveOriginAlgHom_apply_algebraMap k S numA
    _ = algebraMap k[X] V u * (algebraMap k[X] V (X ^ c) * algebraMap k[X] V p) := by
          rw [map_mul, map_mul]; ring
    _ = algebraMap k[X] V u *
          (algebraMap k[X] V (X ^ c) * (algebraMap k[X] V q.val * IsLocalization.mk' V p q)) := by
          rw [IsLocalization.mk'_spec']
    _ = (algebraMap k[X] V u * algebraMap k[X] V q.val) *
          (algebraMap k[X] V (X ^ c) * IsLocalization.mk' V p q) := by ring
    _ = algebraMap k[X] V sV *
          (algebraMap k[X] V (X ^ c) * IsLocalization.mk' V p q) := by rw [huq]

/-- For `S ≠ ⊤`, `k[X]_{(X)}` is a finite `k[S]_o`-module. -/
theorem moduleFinite_monomialCurveOriginAlgHom (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    let _ : Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) :=
      (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
    Module.Finite (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) := by
  let _ : Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
    (Localization.AtPrime (polynomialOriginPrime k)) :=
    (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let c := S.numericalConductor
  let xV : V := algebraMap k[X] V X
  obtain ⟨gens, hgens⟩ := (Set.finite_range fun i : Fin c ↦ xV ^ i.val).exists_finset_coe
  have htop : Submodule.span R (gens : Set V) = (⊤ : Submodule R V) := by
    refine eq_top_iff.mpr fun v _ ↦ ?_
    obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (polynomialOriginPrime k).primeCompl v
    have hq0 : (q : k[X]).coeff 0 ≠ 0 := q.property
    let r₀ : k[X] := -C ((q : k[X]).coeff 0)⁻¹ * ((q : k[X]) - C ((q : k[X]).coeff 0))
    let u : k[X] := C ((q : k[X]).coeff 0)⁻¹ * ∑ j ∈ Finset.range c, r₀ ^ j
    have hspec := geomInv_spec k hq0 c
    have hs := geomInv_in_subalgebra k hS hne hq0 c le_rfl
    let sA : A := ⟨1 - r₀ ^ c, hs.1⟩
    let sP : (monomialCurveOriginPrime k S).primeCompl := ⟨sA, hs.2⟩
    let headPoly : k[X] := ∑ i : Fin c, C ((p * u).coeff i.val) * X ^ i.val
    let remPoly : k[X] := p * u - headPoly
    have hrem_mem : remPoly ∈ A := by
      rw [mem_semigroupSubalgebra_iff]
      intro n hn
      have hge : c ≤ n := by
        by_contra hlt
        have hlt' : n < c := Nat.lt_of_not_ge hlt
        have hcoeff : headPoly.coeff n = (p * u).coeff n := by
          dsimp [headPoly]
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single ⟨n, hlt'⟩]
          · simp
          · intro b _ hb
            rw [ite_eq_right_iff]
            intro h
            exact absurd (Fin.ext h.symm) hb
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        exact Polynomial.notMem_support_iff.mpr (by simp [remPoly, hcoeff]) hn
      exact mem_of_numericalConductor_le hS hge
    let remA : A := ⟨remPoly, hrem_mem⟩
    have hv_eq : IsLocalization.mk' V p q =
        (∑ i : Fin c,
          IsLocalization.mk' R (algebraMap k A ((p * u).coeff i.val)) sP • xV ^ i.val) +
        IsLocalization.mk' R remA sP • (1 : V) := by
      have hs_eq : (sA : k[X]) = u * q.val := hspec.1.symm
      let sV : (polynomialOriginPrime k).primeCompl := ⟨(sA : k[X]), hs.2⟩
      have hs_unit : IsUnit (algebraMap k[X] V sV) := IsLocalization.map_units V sV
      have huq : algebraMap k[X] V u * algebraMap k[X] V q.val = algebraMap k[X] V sV := by
        rw [← map_mul, ← hs_eq]
      apply hs_unit.mul_left_cancel
      have hsmul_V : ∀ (r : R) (w : V), r • w = monomialCurveOriginAlgHom k S r * w := fun _ _ ↦ rfl
      simp only [hsmul_V, Finset.mul_sum, mul_add]
      have hterm : ∀ i : Fin c,
          algebraMap k[X] V sV *
            (monomialCurveOriginAlgHom k S
              (IsLocalization.mk' R (algebraMap k A ((p * u).coeff i.val)) sP) * xV ^ i.val) =
            algebraMap k[X] V (C ((p * u).coeff i.val) * X ^ i.val) := fun i ↦ by
        have hm1 : monomialCurveOriginAlgHom k S (algebraMap A R sP.val) *
            monomialCurveOriginAlgHom k S
              (IsLocalization.mk' R (algebraMap k A ((p * u).coeff i.val)) sP) =
            algebraMap k[X] V (C ((p * u).coeff i.val)) := by
          rw [← map_mul, IsLocalization.mk'_spec', monomialCurveOriginAlgHom_apply_algebraMap,
            Subalgebra.coe_algebraMap, Polynomial.algebraMap_eq]
        rw [← mul_assoc,
          show algebraMap k[X] V sV = monomialCurveOriginAlgHom k S (algebraMap A R sP.val) from
            (monomialCurveOriginAlgHom_apply_algebraMap k S sA).symm,
          hm1, map_mul, map_pow]
      have hrem : algebraMap k[X] V sV *
          (monomialCurveOriginAlgHom k S (IsLocalization.mk' R remA sP) * (1 : V)) =
          algebraMap k[X] V remPoly := by
        rw [mul_one,
          show algebraMap k[X] V sV = monomialCurveOriginAlgHom k S (algebraMap A R sP.val) from
            (monomialCurveOriginAlgHom_apply_algebraMap k S sA).symm,
          ← map_mul, IsLocalization.mk'_spec', monomialCurveOriginAlgHom_apply_algebraMap]
      have hsum_terms : (∑ i : Fin c, algebraMap k[X] V sV *
          (monomialCurveOriginAlgHom k S
            (IsLocalization.mk' R (algebraMap k A ((p * u).coeff i.val)) sP) * xV ^ i.val)) =
          algebraMap k[X] V headPoly := by
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← map_sum]
      have hLHS : algebraMap k[X] V sV * IsLocalization.mk' V p q =
          algebraMap k[X] V (p * u) := by
        calc algebraMap k[X] V sV * IsLocalization.mk' V p q
            = algebraMap k[X] V u * (algebraMap k[X] V q.val * IsLocalization.mk' V p q) := by
                rw [← huq, mul_assoc]
          _ = algebraMap k[X] V u * algebraMap k[X] V p := by rw [IsLocalization.mk'_spec']
          _ = algebraMap k[X] V (p * u) := by rw [← map_mul, mul_comm]
      rw [hLHS, hsum_terms, hrem, ← map_add]
      congr 1
      simp [remPoly]
    dsimp only
    rw [hv_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_)
    · exact Submodule.subset_span (hgens.symm ▸ Set.mem_range_self i)
    · have h0 : 0 < c := numericalConductor_pos hS hne
      exact Submodule.subset_span (hgens.symm ▸ ⟨⟨0, h0⟩, by simp⟩)
  exact Module.finite_def.mpr ⟨gens, htop⟩

/-- `FractionRing (k[X]_{(X)})` is a fraction field of `k[S]_o` when `S ≠ ⊤`. -/
theorem isFractionRing_monomialCurveOrigin (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    let _ : Algebra (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (polynomialOriginPrime k)) :=
      (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
    IsFractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))
      (FractionRing (Localization.AtPrime (polynomialOriginPrime k))) := by
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let Q := FractionRing V
  let _ : Algebra R V := (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
  have hinjR : Function.Injective (algebraMap R Q) := by
    change Function.Injective ((algebraMap V Q).comp (monomialCurveOriginAlgHom k S).toRingHom)
    exact (IsFractionRing.injective V Q).comp (monomialCurveOriginAlgHom_injective k S)
  have _ : IsDomain R :=
    Function.Injective.isDomain (monomialCurveOriginAlgHom k S).toRingHom
      (monomialCurveOriginAlgHom_injective k S)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    rw [isUnit_iff_ne_zero]
    exact fun h0 ↦ nonZeroDivisors.ne_zero hr (hinjR (h0.trans (map_zero _).symm))
  · intro z
    obtain ⟨a, b, hb, hzw⟩ := IsFractionRing.div_surjective (A := V) z
    have hc_mem : (X : k[X]) ^ S.numericalConductor ∈ semigroupSubalgebra k S :=
      X_pow_mem_semigroupSubalgebra_iff.mpr (mem_of_numericalConductor_le hS le_rfl)
    let xCA : semigroupSubalgebra k S := ⟨X ^ S.numericalConductor, hc_mem⟩
    let tR : R := algebraMap (semigroupSubalgebra k S) R xCA
    have htR_ne : tR ≠ 0 := fun h0 ↦ by
      have hV0 := congrArg (monomialCurveOriginAlgHom k S) h0
      rw [monomialCurveOriginAlgHom_apply_algebraMap, map_zero] at hV0
      change algebraMap k[X] V (X ^ S.numericalConductor) = 0 at hV0
      have hX0 : (X : k[X]) ^ S.numericalConductor = 0 :=
        IsLocalization.injective V (polynomialOriginPrime k).primeCompl_le_nonZeroDivisors
          (hV0.trans (map_zero _).symm)
      exact pow_ne_zero S.numericalConductor Polynomial.X_ne_zero hX0
    obtain ⟨r₁, hr₁⟩ := X_pow_conductor_mul_mem_range_originAlgHom k hS hne a
    obtain ⟨r₂, hr₂⟩ := X_pow_conductor_mul_mem_range_originAlgHom k hS hne b
    have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hV_t : monomialCurveOriginAlgHom k S tR =
        algebraMap k[X] V (X ^ S.numericalConductor) :=
      monomialCurveOriginAlgHom_apply_algebraMap k S xCA
    have hr₂_ne : r₂ ≠ 0 := fun hr20 ↦ by
      have hmul0 : monomialCurveOriginAlgHom k S tR * b = 0 := by
        rw [hV_t, ← hr₂, hr20, map_zero]
      rcases mul_eq_zero.mp hmul0 with htV0 | hb0
      · exact htR_ne ((monomialCurveOriginAlgHom_injective k S) (htV0.trans (map_zero _).symm))
      · exact hb_ne hb0
    refine ⟨⟨r₁, ⟨r₂, mem_nonZeroDivisors_of_ne_zero hr₂_ne⟩⟩, ?_⟩
    have h1 : algebraMap R Q r₂ = algebraMap V Q (monomialCurveOriginAlgHom k S r₂) := rfl
    have h2 : algebraMap R Q r₁ = algebraMap V Q (monomialCurveOriginAlgHom k S r₁) := rfl
    have hbQ_ne : algebraMap V Q b ≠ 0 := fun h0 ↦
      hb_ne ((IsFractionRing.injective V Q) (h0.trans (map_zero _).symm))
    rw [← hzw, h1, h2, hr₁, hr₂, ← hV_t, map_mul, map_mul, mul_left_comm, div_mul_cancel₀ _ hbQ_ne]
  · intro x y hxy
    exact ⟨1, by simp [hinjR hxy]⟩

/-- Characterization of the integral closure of `k[S]_o` inside `FractionRing (k[S]_o)` as the
image of `k[X]_{(X)}` under `FractionRing (k[S]_o) ≃ₐ FractionRing (k[X]_{(X)})`. -/
theorem integralClosure_monomialCurveOrigin_eq (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    let R := Localization.AtPrime (monomialCurveOriginPrime k S)
    let V := Localization.AtPrime (polynomialOriginPrime k)
    let _ : Algebra R V := (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
    let _ : IsFractionRing R (FractionRing V) := isFractionRing_monomialCurveOrigin k hS hne
    ∀ y : FractionRing R,
      y ∈ integralClosure R (FractionRing R) ↔
        ∃ v : V, algebraMap V (FractionRing V) v =
          IsLocalization.algEquiv R⁰ (FractionRing R) (FractionRing V) y := by
  dsimp only
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let _ : Algebra R V := (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
  have _ : IsFractionRing R (FractionRing V) := isFractionRing_monomialCurveOrigin k hS hne
  let eQ : FractionRing R ≃ₐ[R] FractionRing V :=
    IsLocalization.algEquiv R⁰ (FractionRing R) (FractionRing V)
  have _ : IsDiscreteValuationRing V :=
    isDiscreteValuationRing_localization_polynomialOriginPrime k
  have _ : Module.Finite R V := moduleFinite_monomialCurveOriginAlgHom k hS hne
  have _ : Algebra.IsIntegral R V := Algebra.IsIntegral.of_finite R V
  let φVQ : V →ₐ[R] FractionRing V :=
    { toRingHom := algebraMap V (FractionRing V), commutes' := fun _ ↦ rfl }
  intro y
  refine ⟨fun hy ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have hyV : IsIntegral V (eQ y) := IsIntegral.tower_top (IsIntegral.map eQ.toAlgHom hy)
    exact IsIntegrallyClosed.isIntegral_iff.mp hyV
  · have hv_int : IsIntegral R v := Algebra.IsIntegral.isIntegral v
    have hmap : IsIntegral R (eQ.symm (φVQ v)) :=
      IsIntegral.map eQ.symm.toAlgHom (IsIntegral.map φVQ hv_int)
    change IsIntegral R y
    rw [← eQ.symm_apply_apply y, ← hv]
    exact hmap

/-- For `S ≠ ⊤`, `k[S]_o` has Krull dimension `1`. -/
theorem ringKrullDim_monomialCurveOrigin_eq_one (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    ringKrullDim (Localization.AtPrime (monomialCurveOriginPrime k S)) = 1 := by
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let _ : Algebra R V := (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
  have _ : IsDiscreteValuationRing V :=
    isDiscreteValuationRing_localization_polynomialOriginPrime k
  have _ : Module.Finite R V := moduleFinite_monomialCurveOriginAlgHom k hS hne
  have _ : Algebra.IsIntegral R V := Algebra.IsIntegral.of_finite R V
  have _ : FaithfulSMul R V :=
    (faithfulSMul_iff_algebraMap_injective R V).mpr (monomialCurveOriginAlgHom_injective k S)
  exact (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R) (S := V)).symm.trans
    (IsDiscreteValuationRing.ringKrullDim_eq_one V)

/-- `k[S]_o` is Noetherian. -/
theorem isNoetherianRing_monomialCurveOrigin (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(monomialCurveOriginPrime k S).IsPrime] :
    IsNoetherianRing (Localization.AtPrime (monomialCurveOriginPrime k S)) := by
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let G : Finset ℕ := S.finite_minimalGenerators.toFinset
  let ψ : MvPolynomial ↥G k →ₐ[k] A :=
    MvPolynomial.aeval fun i : ↥G ↦
      semigroupMonomial k i.val
        (S.minimalGenerators_subset (S.finite_minimalGenerators.mem_toFinset.mp i.property))
  have hψ_surj : Function.Surjective ψ := fun a ↦ by
    have hmem : ∀ (s : ℕ) (hs : s ∈ S), semigroupMonomial k s hs ∈ ψ.range := by
      intro s hs
      have hs' : s ∈ closure S.minimalGenerators := S.closure_minimalGenerators.symm ▸ hs
      refine closure_induction (motive := fun x hx ↦
        semigroupMonomial k x (S.closure_minimalGenerators ▸ hx) ∈ ψ.range) ?_ ?_ ?_ hs'
      · intro x hx
        refine ⟨MvPolynomial.X ⟨x, S.finite_minimalGenerators.mem_toFinset.mpr hx⟩, ?_⟩
        simp [ψ]
      · refine ⟨1, Subtype.ext ?_⟩
        simp [coe_semigroupMonomial]
      · intro x y hx hy hx_mem hy_mem
        have hmul : semigroupMonomial k (x + y) (S.closure_minimalGenerators ▸ add_mem hx hy) =
            semigroupMonomial k x (S.closure_minimalGenerators ▸ hx) *
              semigroupMonomial k y (S.closure_minimalGenerators ▸ hy) := by
          apply Subtype.ext
          simp [coe_semigroupMonomial, pow_add]
        rw [hmul]
        exact ψ.range.mul_mem hx_mem hy_mem
    have hsum : (a : k[X]) = ∑ n ∈ (a : k[X]).support, (a : k[X]).coeff n • X ^ n :=
      (a : k[X]).as_sum_support_C_mul_X_pow.trans (Finset.sum_congr rfl fun n _ ↦ by
        rw [Algebra.smul_def, algebraMap_eq])
    have ha_eq : a = ∑ n ∈ (a : k[X]).support.attach,
        (a : k[X]).coeff n.val •
          semigroupMonomial k n.val
              (mem_semigroupSubalgebra_iff.mp a.property n.val n.property) := by
      apply Subtype.ext
      change (a : k[X]) =
        (A.val (∑ n ∈ (a : k[X]).support.attach,
          (a : k[X]).coeff n.val •
            semigroupMonomial k n.val (mem_semigroupSubalgebra_iff.mp a.property n.val n.property)))
      rw [map_sum]
      simp only [Subalgebra.coe_val, SetLike.val_smul, coe_semigroupMonomial]
      rw [Finset.sum_attach (a : k[X]).support fun n ↦ (a : k[X]).coeff n • X ^ n]
      exact hsum
    have ha_mem : a ∈ ψ.range := by
      rw [ha_eq]
      exact Subalgebra.sum_mem _ fun n _ ↦
        Subalgebra.smul_mem _ (hmem n.val
            (mem_semigroupSubalgebra_iff.mp a.property n.val n.property)) _
    exact ha_mem
  have hnoethA : IsNoetherianRing A :=
    isNoetherianRing_of_surjective _ _ ψ.toRingHom hψ_surj
  exact IsLocalization.isNoetherianRing (monomialCurveOriginPrime k S).primeCompl R hnoethA

/-- Powers of the maximal ideal of `k[S]_o` contract into powers of `(X)` in `k[X]_{(X)}`. -/
theorem maximalIdeal_pow_le_comap_originAlgHom (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] (n : ℕ) :
    let xV := algebraMap k[X] (Localization.AtPrime (polynomialOriginPrime k)) X
    (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))) ^ n ≤
      Ideal.comap (monomialCurveOriginAlgHom k S).toRingHom (Ideal.span {xV ^ n}) := by
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let xV : V := algebraMap k[X] V X
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro r hr t ht
    have hr' : r ∈ Ideal.comap (monomialCurveOriginAlgHom k S).toRingHom (Ideal.span {xV ^ n}) :=
      ih hr
    have ht' : monomialCurveOriginAlgHom k S t ∈ Ideal.span {xV} := by
      obtain ⟨⟨a, s⟩, rfl⟩ :=
        IsLocalization.mk'_surjective (monomialCurveOriginPrime k S).primeCompl t
      have ha : a ∈ monomialCurveOriginPrime k S := by
        rw [IsLocalRing.mem_maximalIdeal] at ht
        by_contra ha_nmem
        obtain ⟨u, hu⟩ := (IsLocalization.AtPrime.isUnit_to_map_iff R
          (monomialCurveOriginPrime k S) a).mpr ha_nmem
        have hunit : IsUnit (IsLocalization.mk' R a s) := by
          refine ⟨⟨IsLocalization.mk' R a s, algebraMap A R s.val * (u⁻¹ : Rˣ).val, ?_, ?_⟩, rfl⟩
          · rw [← mul_assoc, mul_comm (IsLocalization.mk' R a s), IsLocalization.mk'_spec', ← hu]
            simp
          · rw [mul_assoc, mul_comm (u⁻¹ : Rˣ).val, ← mul_assoc, IsLocalization.mk'_spec', ← hu]
            simp
        exact ht hunit
      obtain ⟨p, hp⟩ := Polynomial.X_dvd_iff.mpr ha
      change (a : k[X]) = X * p at hp
      let sV : (polynomialOriginPrime k).primeCompl := ⟨(s.val : k[X]), s.property⟩
      have hmul : monomialCurveOriginAlgHom k S (algebraMap A R s.val * IsLocalization.mk' R a s) =
          algebraMap k[X] V (X * p) := by
        rw [IsLocalization.mk'_spec', monomialCurveOriginAlgHom_apply_algebraMap, hp]
      rw [map_mul, monomialCurveOriginAlgHom_apply_algebraMap] at hmul
      have hV : monomialCurveOriginAlgHom k S (IsLocalization.mk' R a s) =
          xV * IsLocalization.mk' V p sV := by
        apply (IsLocalization.map_units V sV).mul_left_cancel
        rw [hmul, map_mul, show algebraMap k[X] V X = xV from rfl]
        calc xV * algebraMap k[X] V p
            = xV * (algebraMap k[X] V sV.val * IsLocalization.mk' V p sV) := by
                rw [IsLocalization.mk'_spec']
          _ = algebraMap k[X] V sV.val * (xV * IsLocalization.mk' V p sV) := by ring
      rw [hV]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, pow_succ]
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hr'
    exact Ideal.span_singleton_mul_span_singleton (xV ^ n) xV ▸ Ideal.mul_mem_mul hr' ht'

private lemma mem_maximalIdeal_pow_of_X_pow_dvd (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (n : ℕ) (r : Localization.AtPrime (monomialCurveOriginPrime k S))
    (hdvd : (algebraMap k[X] (Localization.AtPrime (polynomialOriginPrime k)) X) ^
        ((n + 1) * S.numericalConductor) ∣
      monomialCurveOriginAlgHom k S r) :
    r ∈ (maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))) ^ n := by
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let c := S.numericalConductor
  have hc_pos : 0 < c := numericalConductor_pos hS hne
  let xV : V := algebraMap k[X] V X
  obtain ⟨v, hv⟩ := hdvd
  obtain ⟨r', hr'⟩ := X_pow_conductor_mul_mem_range_originAlgHom k hS hne v
  let zc : A := semigroupMonomial k c (mem_of_numericalConductor_le hS le_rfl)
  let zcR : R := algebraMap A R zc
  have hzc_mem : zcR ∈ maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hunit
    rw [IsLocalization.AtPrime.isUnit_to_map_iff R (monomialCurveOriginPrime k S)] at hunit
    apply hunit
    change zc ∈ monomialCurveOriginPrime k S
    rw [mem_monomialCurveOriginPrime_iff, coe_semigroupMonomial, Polynomial.coeff_X_pow]
    simp [hc_pos.ne]
  have heq : monomialCurveOriginAlgHom k S r = monomialCurveOriginAlgHom k S (zcR ^ n * r') := by
    rw [map_mul, map_pow, monomialCurveOriginAlgHom_apply_algebraMap, coe_semigroupMonomial,
      map_pow, show algebraMap k[X] V X = xV from rfl, hr', ← map_pow,
      show algebraMap k[X] V (X ^ c) = xV ^ c from map_pow _ X c]
    calc monomialCurveOriginAlgHom k S r = xV ^ ((n + 1) * c) * v := hv
      _ = xV ^ (n * c) * (xV ^ c * v) := by rw [add_mul, one_mul, pow_add, mul_assoc]
      _ = (xV ^ c) ^ n * (xV ^ c * v) := by rw [← pow_mul, mul_comm n c]
  rw [monomialCurveOriginAlgHom_injective k S heq]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hzc_mem n)

private lemma X_pow_dvd_of_pow_dvd_origin (k : Type u) [Field k]
    [(polynomialOriginPrime k).IsPrime] {M kPow : ℕ} (hk_pos : 0 < kPow)
    {w₀ : Localization.AtPrime (polynomialOriginPrime k)}
    (hdvd : (algebraMap k[X] (Localization.AtPrime (polynomialOriginPrime k)) X) ^ (kPow * M) ∣
      w₀ ^ kPow) :
    (algebraMap k[X] (Localization.AtPrime (polynomialOriginPrime k)) X) ^ M ∣ w₀ := by
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let xV : V := algebraMap k[X] V X
  have _ : IsDiscreteValuationRing V :=
    isDiscreteValuationRing_localization_polynomialOriginPrime k
  obtain ⟨w, hw⟩ := hdvd
  let Q := FractionRing V
  let y : Q := algebraMap V Q w₀ / algebraMap V Q (xV ^ M)
  have hxV_ne : algebraMap V Q (xV ^ M) ≠ 0 := fun h0 ↦ by
    have hV0 : xV ^ M = 0 := (IsFractionRing.injective V Q) (h0.trans (map_zero _).symm)
    have hX0 : (X : k[X]) ^ M = 0 :=
      IsLocalization.injective V (polynomialOriginPrime k).primeCompl_le_nonZeroDivisors
        (by simp [xV, ← map_pow] at hV0)
    exact pow_ne_zero _ Polynomial.X_ne_zero hX0
  have hy_pow : y ^ kPow = algebraMap V Q w := by
    have hwQ : (algebraMap V Q w₀) ^ kPow =
        (algebraMap V Q (xV ^ M)) ^ kPow * algebraMap V Q w := by
      rw [← map_pow, hw, map_mul, mul_comm kPow M, pow_mul, map_pow]
    dsimp [y]
    rw [div_pow, hwQ]
    exact mul_div_cancel_left₀ _ (pow_ne_zero kPow hxV_ne)
  have hy_int : IsIntegral V y := ⟨X ^ kPow - C (w : V), monic_X_pow_sub_C w hk_pos.ne', by
    simp [eval₂_sub, eval₂_X_pow, eval₂_C, hy_pow]⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy_int
  refine ⟨z, (IsFractionRing.injective V Q) ?_⟩
  rw [map_mul, hz]
  exact (mul_div_cancel₀ _ hxV_ne).symm

/-- For `S ≠ ⊤`, `k[S]_o` is analytically reduced. -/
theorem isAnalyticallyReduced_monomialCurveOrigin (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    IsAnalyticallyReduced (Localization.AtPrime (monomialCurveOriginPrime k S)) := by
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let c := S.numericalConductor
  have hc_pos : 0 < c := numericalConductor_pos hS hne
  let xV : V := algebraMap k[X] V X
  rw [isAnalyticallyReduced_iff, isReduced_iff]
  intro x ⟨m, hm⟩
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R x
  refine AdicCompletion.mk_zero_of (maximalIdeal R) R f ⟨0, fun n _ ↦ ?_⟩
  let kPow : ℕ := max m 1
  have hk_pos : 0 < kPow := lt_of_lt_of_le Nat.one_pos (le_max_right m 1)
  have hx_pow : AdicCompletion.mk (maximalIdeal R) R f ^ kPow = 0 := by
    rw [show kPow = m + (kPow - m) from (Nat.add_sub_of_le (le_max_left m 1)).symm, pow_add, hm,
      zero_mul]
  let N : ℕ := kPow * ((n + 1) * c)
  have hN_ge : n ≤ N := by
    calc n ≤ (n + 1) * c := le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_right _ hc_pos)
      _ ≤ kPow * ((n + 1) * c) := Nat.le_mul_of_pos_left _ hk_pos
  have hr_pow : (f N) ^ kPow ∈ (maximalIdeal R) ^ N := by
    let qHom := Ideal.Quotient.mk (maximalIdeal R ^ N)
    let eHom := AdicCompletion.evalₐ (maximalIdeal R) N
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    exact (map_pow qHom (f N) kPow).trans
      ((congrArg (· ^ kPow) (AdicCompletion.evalₐ_mk (maximalIdeal R) N f).symm).trans
        ((map_pow eHom _ kPow).symm.trans (hx_pow ▸ map_zero eHom)))
  have hdvd_pow : xV ^ N ∣ (monomialCurveOriginAlgHom k S (f N)) ^ kPow := by
    have hpow := maximalIdeal_pow_le_comap_originAlgHom k S N hr_pow
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow] at hpow
    exact Ideal.mem_span_singleton.mp hpow
  have hdvd_single : xV ^ ((n + 1) * c) ∣ monomialCurveOriginAlgHom k S (f N) :=
    X_pow_dvd_of_pow_dvd_origin k hk_pos hdvd_pow
  have hr_mem_n : f N ∈ (maximalIdeal R) ^ n :=
    mem_maximalIdeal_pow_of_X_pow_dvd k hS hne n (f N) hdvd_single
  refine ⟨N, hN_ge, n, le_rfl, ?_⟩
  simpa only [smul_eq_mul, mul_one] using
    Submodule.smul_mem_smul hr_mem_n (Submodule.mem_top : (1 : R) ∈ ⊤)

end AddSubmonoid
