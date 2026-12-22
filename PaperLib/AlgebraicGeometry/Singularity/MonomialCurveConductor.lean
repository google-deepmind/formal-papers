module

public import PaperLib.AlgebraicGeometry.Singularity.MonomialCurveNormalization
public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import TauCeti.RingTheory.Conductor

import PaperLib.RingTheory.Gorenstein.LocalTypeLength
import Mathlib.Algebra.Polynomial.Div

/-!
# Truncation, Conductor, and Colength Formulas for Monomial Curves

Let `k` be a field and let `S ⊆ ℕ` be a numerical semigroup with `S ≠ ⊤` and conductor `c = c(S)`.
Building on the normalization `R = k[S]_o ↪ V = k[X]_{(X)}` from
`PaperLib.AlgebraicGeometry.Singularity.MonomialCurveNormalization`, this module defines the
truncation linear map `AddSubmonoid.monomialCurveOriginTrunc : V →ₗ[k] (Fin c → k)` modulo `X^c`,
characterizes its kernel `X^c V` and the image of `R`, proves `𝔠 = (R :_R Rbar) = X^c V ∩ R`,
and establishes `ℓ_R(R / 𝔠) = n(S)` and `ℓ_R(Rbar / R) = g(S)`.

## References

* Alessio Moscariello, *On the boundedness of the type of an almost Gorenstein monomial curve in
  $\mathbb{A}^5$*, arXiv:2208.14100 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u

open IsLocalRing Polynomial
open scoped nonZeroDivisors

namespace AddSubmonoid

private lemma geomInv_cond (k : Type u) [Field k] {q : k[X]} (hq : q.coeff 0 ≠ 0) (N : ℕ) :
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

private noncomputable def truncQuotAlgHom (k : Type u) [Field k] (c : ℕ)
    [(polynomialOriginPrime k).IsPrime] :
    Localization.AtPrime (polynomialOriginPrime k) →ₐ[k]
      (k[X] ⧸ Ideal.span {(X : k[X]) ^ c}) :=
  let π : k[X] →ₐ[k] (k[X] ⧸ Ideal.span {(X : k[X]) ^ c}) :=
    Ideal.Quotient.mkₐ k (Ideal.span {(X : k[X]) ^ c})
  IsLocalization.liftAlgHom (M := (polynomialOriginPrime k).primeCompl)
    (S := Localization.AtPrime (polynomialOriginPrime k)) (f := π) fun q ↦ by
      have hq0 : (q : k[X]).coeff 0 ≠ 0 :=
          fun h ↦ q.property ((mem_polynomialOriginPrime_iff k).mpr h)
      have hspec := geomInv_cond k hq0 c
      let r₀ : k[X] := -C ((q : k[X]).coeff 0)⁻¹ * ((q : k[X]) - C ((q : k[X]).coeff 0))
      let u : k[X] := C ((q : k[X]).coeff 0)⁻¹ * ∑ j ∈ Finset.range c, r₀ ^ j
      have hr0_mem : r₀ ^ c ∈ Ideal.span {(X : k[X]) ^ c} := Ideal.mem_span_singleton.mpr hspec.2
      have hπr0 : π (r₀ ^ c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr0_mem
      have hmul : π u * π q.val = 1 := by
        rw [← map_mul, hspec.1, map_sub, map_one, hπr0, sub_zero]
      exact ⟨⟨π q.val, π u, by rw [mul_comm, hmul], hmul⟩, rfl⟩

private lemma truncQuotAlgHom_apply_algebraMap (k : Type u) [Field k] (c : ℕ)
    [(polynomialOriginPrime k).IsPrime] (p : k[X]) :
    truncQuotAlgHom k c (algebraMap k[X] (Localization.AtPrime (polynomialOriginPrime k)) p) =
      Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ c}) p :=
  IsLocalization.lift_eq _ p

private lemma truncQuotAlgHom_apply_mk' (k : Type u) [Field k] (c : ℕ)
    [(polynomialOriginPrime k).IsPrime] (p : k[X])
    (q : (polynomialOriginPrime k).primeCompl) :
    let r₀ : k[X] := -C ((q : k[X]).coeff 0)⁻¹ * ((q : k[X]) - C ((q : k[X]).coeff 0))
    let u : k[X] := C ((q : k[X]).coeff 0)⁻¹ * ∑ j ∈ Finset.range c, r₀ ^ j
    truncQuotAlgHom k c (IsLocalization.mk' (Localization.AtPrime (polynomialOriginPrime k)) p q) =
      Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ c}) (p * u) := by
  dsimp only
  let r₀ : k[X] := -C ((q : k[X]).coeff 0)⁻¹ * ((q : k[X]) - C ((q : k[X]).coeff 0))
  let u : k[X] := C ((q : k[X]).coeff 0)⁻¹ * ∑ j ∈ Finset.range c, r₀ ^ j
  let π : k[X] →+* (k[X] ⧸ Ideal.span {(X : k[X]) ^ c}) :=
    Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ c})
  have hq0 : (q : k[X]).coeff 0 ≠ 0 := fun h ↦ q.property ((mem_polynomialOriginPrime_iff k).mpr h)
  have hspec := geomInv_cond k hq0 c
  have hπr0 : π (r₀ ^ c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hspec.2)
  have h1 : π u * π q.val = 1 := by
    rw [← map_mul, hspec.1, map_sub, map_one, hπr0, sub_zero]
  have hm := congrArg (truncQuotAlgHom k c)
    (IsLocalization.mk'_spec' (Localization.AtPrime (polynomialOriginPrime k)) p q)
  rw [map_mul, truncQuotAlgHom_apply_algebraMap, truncQuotAlgHom_apply_algebraMap] at hm
  have hm' : π u * (π q.val * truncQuotAlgHom k c (IsLocalization.mk' _ p q)) = π u * π p :=
    congrArg (π u * ·) hm
  rw [← mul_assoc, h1, one_mul] at hm'
  exact hm'.trans (by rw [← map_mul, mul_comm])

private noncomputable def truncQuotLinearEquiv (k : Type u) [Field k] (c : ℕ) :
    (k[X] ⧸ Ideal.span {(X : k[X]) ^ c}) ≃ₗ[k] (Fin c → k) :=
  let I : Ideal k[X] := Ideal.span {(X : k[X]) ^ c}
  let f : k[X] →ₗ[k] (Fin c → k) :=
    { toFun := fun p i ↦ p.coeff i.val
      map_add' := fun p q ↦ by ext i; simp
      map_smul' := fun a p ↦ by ext i; simp }
  have hker : I.restrictScalars k ≤ LinearMap.ker f := fun p hp ↦ by
    have hdvd : (X : k[X]) ^ c ∣ p := Ideal.mem_span_singleton.mp hp
    ext i
    exact (Polynomial.X_pow_dvd_iff.mp hdvd) i.val i.isLt
  { toFun := (I.restrictScalars k).liftQ f hker
    map_add' := ((I.restrictScalars k).liftQ f hker).map_add
    map_smul' := ((I.restrictScalars k).liftQ f hker).map_smul
    invFun := fun v ↦ Ideal.Quotient.mk I (∑ i : Fin c, C (v i) * X ^ i.val)
    left_inv := fun z ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (Polynomial.X_pow_dvd_iff.mpr ?_))
      intro d hd
      change (∑ i : Fin c, C (p.coeff i.val) * X ^ i.val - p).coeff d = 0
      rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro b _ hb
        rw [ite_eq_right_iff]
        intro h
        exact absurd (Fin.ext h.symm) hb
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    right_inv := fun v ↦ by
      ext j
      change (∑ i : Fin c, C (v i) * X ^ i.val).coeff j.val = v j
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [ite_eq_right_iff]
        intro h
        exact absurd (Fin.ext h.symm) hb
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem }

/-- Truncation modulo `X ^ S.numericalConductor` on `k[X]_{(X)}`, valued in `Fin c → k`. -/
noncomputable def monomialCurveOriginTrunc (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(polynomialOriginPrime k).IsPrime] :
    Localization.AtPrime (polynomialOriginPrime k) →ₗ[k] (Fin S.numericalConductor → k) :=
  (truncQuotLinearEquiv k S.numericalConductor).toLinearMap.comp
    (truncQuotAlgHom k S.numericalConductor).toLinearMap

/-- On a polynomial `p : k[X]`, `monomialCurveOriginTrunc` extracts the coefficients below `c`. -/
@[simp]
theorem monomialCurveOriginTrunc_algebraMap (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(polynomialOriginPrime k).IsPrime] (p : k[X]) (i : Fin S.numericalConductor) :
    monomialCurveOriginTrunc k S
        (algebraMap k[X] (Localization.AtPrime (polynomialOriginPrime k)) p) i =
      p.coeff i.val := by
  change (truncQuotLinearEquiv k S.numericalConductor
    (truncQuotAlgHom k S.numericalConductor (algebraMap k[X] _ p))) i = p.coeff i.val
  rw [truncQuotAlgHom_apply_algebraMap]
  rfl

/-- Cauchy product formula for `monomialCurveOriginTrunc` on products in `k[X]_{(X)}`. -/
theorem monomialCurveOriginTrunc_mul (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(polynomialOriginPrime k).IsPrime]
    (v₁ v₂ : Localization.AtPrime (polynomialOriginPrime k)) (i : Fin S.numericalConductor) :
    monomialCurveOriginTrunc k S (v₁ * v₂) i =
      ∑ a : Fin (i.val + 1),
        monomialCurveOriginTrunc k S v₁ ⟨a.val, lt_of_lt_of_le a.isLt i.isLt⟩ *
          monomialCurveOriginTrunc k S v₂ ⟨i.val -
              a.val, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  let c := S.numericalConductor
  let pv₁ : k[X] := ∑ j : Fin c, C (monomialCurveOriginTrunc k S v₁ j) * X ^ j.val
  let pv₂ : k[X] := ∑ j : Fin c, C (monomialCurveOriginTrunc k S v₂ j) * X ^ j.val
  have hv₁ : truncQuotAlgHom k c v₁ = Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ c}) pv₁ :=
    ((truncQuotLinearEquiv k c).symm_apply_apply (truncQuotAlgHom k c v₁)).symm
  have hv₂ : truncQuotAlgHom k c v₂ = Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ c}) pv₂ :=
    ((truncQuotLinearEquiv k c).symm_apply_apply (truncQuotAlgHom k c v₂)).symm
  have hmul : truncQuotAlgHom k c (v₁ * v₂) =
      Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ c}) (pv₁ * pv₂) := by
    rw [map_mul, hv₁, hv₂, ← map_mul]
  have hcoeff : monomialCurveOriginTrunc k S (v₁ * v₂) i = (pv₁ * pv₂).coeff i.val := by
    change (truncQuotLinearEquiv k c (truncQuotAlgHom k c (v₁ * v₂))) i = _
    rw [hmul]
    rfl
  rw [hcoeff, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ pv₁.coeff a * pv₂.coeff b),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpv₁ : pv₁.coeff a.val =
      monomialCurveOriginTrunc k S v₁ ⟨a.val, lt_of_lt_of_le a.isLt i.isLt⟩ := by
    have heq := (truncQuotLinearEquiv k c).right_inv (monomialCurveOriginTrunc k S v₁)
    exact congrFun heq ⟨a.val, lt_of_lt_of_le a.isLt i.isLt⟩
  have hpv₂ : pv₂.coeff (i.val - a.val) =
      monomialCurveOriginTrunc k S v₂ ⟨i.val - a.val, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
    have heq := (truncQuotLinearEquiv k c).right_inv (monomialCurveOriginTrunc k S v₂)
    exact congrFun heq ⟨i.val - a.val, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  rw [hpv₁, hpv₂]

/-- The kernel of `monomialCurveOriginTrunc` equals `X^c V`. -/
theorem ker_monomialCurveOriginTrunc (k : Type u) [Field k] (S : AddSubmonoid ℕ)
    [(polynomialOriginPrime k).IsPrime] :
    let xVc := algebraMap k[X] (Localization.AtPrime (polynomialOriginPrime k))
      (X ^ S.numericalConductor)
    LinearMap.ker (monomialCurveOriginTrunc k S) =
      (Ideal.span {xVc} : Submodule (Localization.AtPrime (polynomialOriginPrime k))
        (Localization.AtPrime (polynomialOriginPrime k))).restrictScalars k := by
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let c := S.numericalConductor
  ext v
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
  refine ⟨fun hv0 ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
    · have hc0' : S.numericalConductor = 0 := hc0
      refine ⟨v, ?_⟩
      simp [hc0']
    · have hq0 : truncQuotAlgHom k c v = 0 :=
        (truncQuotLinearEquiv k c).injective (hv0.trans (map_zero _).symm)
      obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective (polynomialOriginPrime k).primeCompl v
      have hq0_coeff : (q : k[X]).coeff 0 ≠ 0 :=
        fun h ↦ q.property ((mem_polynomialOriginPrime_iff k).mpr h)
      let r₀ : k[X] := -C ((q : k[X]).coeff 0)⁻¹ * ((q : k[X]) - C ((q : k[X]).coeff 0))
      let u : k[X] := C ((q : k[X]).coeff 0)⁻¹ * ∑ j ∈ Finset.range c, r₀ ^ j
      have hspec := geomInv_cond k hq0_coeff c
      have hmk := truncQuotAlgHom_apply_mk' k c p q
      rw [hq0] at hmk
      have hmem : p * u ∈ Ideal.span {(X : k[X]) ^ c} :=
        Ideal.Quotient.eq_zero_iff_mem.mp hmk.symm
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
      let sV : (polynomialOriginPrime k).primeCompl := ⟨1 - r₀ ^ c, fun hmem ↦ by
        have h0 := (mem_polynomialOriginPrime_iff k).mp hmem
        have hrc0 : (r₀ ^ c).coeff 0 = 0 := (Polynomial.X_pow_dvd_iff.mp hspec.2) 0 hc_pos
        simp [hrc0] at h0⟩
      obtain ⟨uV, huV⟩ := IsLocalization.map_units V sV
      refine ⟨uV⁻¹ * algebraMap k[X] V w, ?_⟩
      apply (IsLocalization.map_units V sV).mul_left_cancel
      have hm1 : algebraMap k[X] V sV * IsLocalization.mk' V p q = algebraMap k[X] V (p * u) := by
        calc algebraMap k[X] V sV * IsLocalization.mk' V p q
            = algebraMap k[X] V u * (algebraMap k[X] V q.val * IsLocalization.mk' V p q) := by
                change algebraMap k[X] V (1 - r₀ ^ c) * _ = _
                rw [← hspec.1, map_mul]; ring
          _ = algebraMap k[X] V u * algebraMap k[X] V p := by rw [IsLocalization.mk'_spec']
          _ = algebraMap k[X] V (p * u) := by rw [← map_mul, mul_comm]
      rw [hm1, hw, map_mul, ← huV]
      change algebraMap k[X] V (X ^ c) * algebraMap k[X] V w =
        ↑uV * (algebraMap k[X] V (X ^ c) * (↑uV⁻¹ * algebraMap k[X] V w))
      calc algebraMap k[X] V (X ^ c) * algebraMap k[X] V w
          = (↑uV * ↑uV⁻¹) * (algebraMap k[X] V (X ^ c) * algebraMap k[X] V w) := by simp
        _ = ↑uV * (algebraMap k[X] V (X ^ c) * (↑uV⁻¹ * algebraMap k[X] V w)) := by ring
  · rintro ⟨w, rfl⟩
    ext i
    rw [monomialCurveOriginTrunc_mul]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [monomialCurveOriginTrunc_algebraMap, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (ne_of_lt
          (lt_of_lt_of_le a.isLt i.isLt) h)), zero_mul]

/-- An element `v ∈ k[X]_{(X)}` lies in the image of `k[S]_o` if and only if all of its
coefficients at gaps `i < c(S)` (`i ∉ S`) vanish. -/
theorem mem_range_monomialCurveOriginAlgHom_iff (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    (v : Localization.AtPrime (polynomialOriginPrime k)) :
    v ∈ Set.range (monomialCurveOriginAlgHom k S) ↔
      ∀ i : Fin S.numericalConductor, i.val ∉ S → monomialCurveOriginTrunc k S v i = 0 := by
  let _ := Classical.propDecidable
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let c := S.numericalConductor
  refine ⟨?_, fun hv_zero ↦ ?_⟩
  · rintro ⟨r, rfl⟩ i hi
    obtain ⟨⟨a, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (monomialCurveOriginPrime k S).primeCompl r
    let r₀ : k[X] := -C (((s : A) : k[X]).coeff 0)⁻¹ *
      ((s : k[X]) - C (((s : A) : k[X]).coeff 0))
    let u : k[X] := C (((s : A) : k[X]).coeff 0)⁻¹ * ∑ j ∈ Finset.range c, r₀ ^ j
    have hr₀_mem : r₀ ∈ A :=
      A.mul_mem (A.neg_mem (A.algebraMap_mem _)) (A.sub_mem s.val.property (A.algebraMap_mem _))
    have hu_mem : u ∈ A :=
      A.mul_mem (A.algebraMap_mem _) (A.sum_mem fun j _ ↦ A.pow_mem hr₀_mem j)
    have hau_mem : (a : k[X]) * u ∈ A := A.mul_mem a.property hu_mem
    let sV : (polynomialOriginPrime k).primeCompl := ⟨(s.val : k[X]), fun h ↦
      s.property ((mem_monomialCurveOriginPrime_iff k S).mpr
          ((mem_polynomialOriginPrime_iff k).mp h))⟩
    have hmkV : monomialCurveOriginAlgHom k S (IsLocalization.mk' R a s) =
        IsLocalization.mk' V (a : k[X]) sV := by
      apply (IsLocalization.map_units V sV).mul_left_cancel
      rw [IsLocalization.mk'_spec',
        show algebraMap k[X] V sV.val = monomialCurveOriginAlgHom k S (algebraMap A R s.val) from
          (monomialCurveOriginAlgHom_apply_algebraMap k S s.val).symm,
        ← map_mul, IsLocalization.mk'_spec', monomialCurveOriginAlgHom_apply_algebraMap]
    change (truncQuotLinearEquiv k c (truncQuotAlgHom k c _)) i = 0
    rw [hmkV, truncQuotAlgHom_apply_mk' k c (a : k[X]) sV]
    change ((a : k[X]) * u).coeff i.val = 0
    by_contra hne0
    exact hi (mem_semigroupSubalgebra_iff.mp hau_mem i.val (Polynomial.mem_support_iff.mpr hne0))
  · let p₀ : k[X] := ∑ i : Fin c,
      if i.val ∈ S then C (monomialCurveOriginTrunc k S v i) * X ^ i.val else 0
    have hp₀_mem : p₀ ∈ A := by
      refine A.sum_mem fun i _ ↦ ?_
      split_ifs with hi
      · exact A.mul_mem (A.algebraMap_mem _) (X_pow_mem_semigroupSubalgebra_iff.mpr hi)
      · exact A.zero_mem
    let r₀ : R := algebraMap A R ⟨p₀, hp₀_mem⟩
    have hdiff_ker : v - monomialCurveOriginAlgHom k S r₀ ∈
        LinearMap.ker (monomialCurveOriginTrunc k S) := by
      rw [LinearMap.mem_ker]
      ext i
      rw [map_sub, Pi.sub_apply]
      change _ - _ = (0 : k)
      rw [sub_eq_zero, monomialCurveOriginAlgHom_apply_algebraMap,
        monomialCurveOriginTrunc_algebraMap]
      dsimp [p₀]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · split_ifs with hi
        · simp
        · exact hv_zero i hi
      · intro b _ hb
        split_ifs
        · simp only [Polynomial.coeff_C_mul_X_pow]
          split_ifs with h
          · exact absurd (Fin.ext h.symm) hb
          · rfl
        · simp
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hkerT := ker_monomialCurveOriginTrunc k S
    dsimp only at hkerT
    rw [hkerT, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hdiff_ker
    obtain ⟨w, hw⟩ := hdiff_ker
    obtain ⟨r₁, hr₁⟩ := X_pow_conductor_mul_mem_range_originAlgHom k hS hne w
    refine ⟨r₀ + r₁, ?_⟩
    rw [map_add, hr₁, ← hw]
    ring

/-- Elements of the maximal ideal of `k[S]_o` have constant truncation coefficient `0`. -/
theorem monomialCurveOriginTrunc_zero_of_mem_maximalIdeal (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime]
    {r : Localization.AtPrime (monomialCurveOriginPrime k S)}
    (hr : r ∈ maximalIdeal (Localization.AtPrime (monomialCurveOriginPrime k S))) :
    monomialCurveOriginTrunc k S (monomialCurveOriginAlgHom k S r)
        ⟨0, numericalConductor_pos hS hne⟩ = 0 := by
  have hmem := maximalIdeal_pow_le_comap_originAlgHom k S 1 (by simpa using hr)
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hmem
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hmem
  rw [hv, pow_one, monomialCurveOriginTrunc_mul]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have ha0 : a.val = 0 := Nat.lt_one_iff.mp a.isLt
  rw [show (⟨a.val, lt_of_lt_of_le a.isLt (numericalConductor_pos hS hne)⟩ :
    Fin S.numericalConductor) = ⟨0, numericalConductor_pos hS hne⟩ from Fin.ext ha0]
  rw [monomialCurveOriginTrunc_algebraMap]
  simp

/-- The conductor of `R = k[S]_o` in its normalization equals the contraction of `X^c V`. -/
theorem conductor_monomialCurveOrigin_eq (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    let R := Localization.AtPrime (monomialCurveOriginPrime k S)
    let V := Localization.AtPrime (polynomialOriginPrime k)
    TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) =
      Ideal.comap (monomialCurveOriginAlgHom k S).toRingHom
        (Ideal.span {algebraMap k[X] V (X ^ S.numericalConductor)}) := by
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let c := S.numericalConductor
  have hc_pos : 0 < c := numericalConductor_pos hS hne
  let _ : Algebra R V := (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
  have _ : IsDomain R := Function.Injective.isDomain
    (monomialCurveOriginAlgHom k S).toRingHom (monomialCurveOriginAlgHom_injective k S)
  let _ : IsFractionRing R (FractionRing V) := isFractionRing_monomialCurveOrigin k hS hne
  let eQ : FractionRing R ≃ₐ[R] FractionRing V :=
    IsLocalization.algEquiv R⁰ (FractionRing R) (FractionRing V)
  have heQ_alg : ∀ x : R, eQ (algebraMap R (FractionRing R) x) =
      algebraMap V (FractionRing V) (monomialCurveOriginAlgHom k S x) := fun x ↦ eQ.commutes x
  have heQ_mul : ∀ x y : FractionRing R, eQ (x * y) = eQ x * eQ y := eQ.map_mul'
  have hint_eq := integralClosure_monomialCurveOrigin_eq k hS hne
  dsimp only at hint_eq
  ext r
  rw [TauCeti.Algebra.mem_conductor_iff, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Ideal.mem_span_singleton]
  have hcond_V : (∀ y : ↥(integralClosure R (FractionRing R)), ∃ r' : R,
      algebraMap R ↥(integralClosure R (FractionRing R)) r' =
        algebraMap R ↥(integralClosure R (FractionRing R)) r * y) ↔
      ∀ v : V, ∃ r' : R,
        monomialCurveOriginAlgHom k S r' = monomialCurveOriginAlgHom k S r * v := by
    refine ⟨fun hr v ↦ ?_, fun hv y ↦ ?_⟩
    · let yQ : FractionRing R := eQ.symm (algebraMap V (FractionRing V) v)
      have hy_int : yQ ∈ integralClosure R (FractionRing R) :=
        (hint_eq yQ).mpr ⟨v, (eQ.apply_symm_apply _).symm⟩
      obtain ⟨r', hr'⟩ := hr ⟨yQ, hy_int⟩
      refine ⟨r', IsFractionRing.injective V (FractionRing V) ?_⟩
      have hQ := congrArg (fun z : ↥(integralClosure R (FractionRing R)) ↦ eQ z.val) hr'
      change eQ (algebraMap R (FractionRing R) r') =
        eQ (algebraMap R (FractionRing R) r * yQ) at hQ
      rw [heQ_mul, heQ_alg, heQ_alg, eQ.apply_symm_apply, ← map_mul] at hQ
      exact hQ
    · obtain ⟨v, hv_eq⟩ := (hint_eq y.val).mp y.property
      obtain ⟨r', hr'⟩ := hv v
      refine ⟨r', Subtype.ext (eQ.injective ?_)⟩
      have hQ := congrArg (algebraMap V (FractionRing V)) hr'
      rw [map_mul, ← heQ_alg, ← heQ_alg, hv_eq] at hQ
      change eQ (algebraMap R (FractionRing R) r') =
        eQ (algebraMap R (FractionRing R) r) * eQ y.val at hQ
      rw [← heQ_mul] at hQ
      exact hQ
  rw [hcond_V]
  refine ⟨fun hr ↦ ?_, ?_⟩
  · have hker : monomialCurveOriginAlgHom k S r ∈
        LinearMap.ker (monomialCurveOriginTrunc k S) := by
      rw [LinearMap.mem_ker]
      ext i
      by_contra hi0
      let d := c - 1 - i.val
      have hprod : monomialCurveOriginAlgHom k S r * algebraMap k[X] V (X ^ d) ∈
          Set.range (monomialCurveOriginAlgHom k S) := by
        obtain ⟨r', hr'⟩ := hr (algebraMap k[X] V (X ^ d))
        exact ⟨r', hr'⟩
      have hc1_zero := (mem_range_monomialCurveOriginAlgHom_iff k hS hne _).mp hprod
        ⟨c - 1, Nat.sub_lt hc_pos Nat.one_pos⟩ (numericalConductor_sub_one_notMem hc_pos.ne')
      rw [monomialCurveOriginTrunc_mul] at hc1_zero
      have hsum_eq : (∑ a : Fin (c - 1 + 1),
          monomialCurveOriginTrunc k S (monomialCurveOriginAlgHom k S r)
            ⟨a.val, lt_of_lt_of_le a.isLt (Nat.sub_lt hc_pos Nat.one_pos)⟩ *
          monomialCurveOriginTrunc k S (algebraMap k[X] V (X ^ d))
            ⟨c - 1 - a.val, lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hc_pos Nat.one_pos)⟩) =
          monomialCurveOriginTrunc k S (monomialCurveOriginAlgHom k S r) i := by
        have hi_lt : i.val < c - 1 + 1 := by omega
        rw [Finset.sum_eq_single ⟨i.val, hi_lt⟩]
        · rw [monomialCurveOriginTrunc_algebraMap, Polynomial.coeff_X_pow]
          have hsub : c - 1 - i.val = d := rfl
          simp [hsub]
        · intro a _ ha
          rw [monomialCurveOriginTrunc_algebraMap, Polynomial.coeff_X_pow]
          have ha_ne : a.val ≠ i.val := fun h ↦ ha (Fin.ext h)
          have hne_d : c - 1 - a.val ≠ d := by omega
          simp [hne_d]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      exact hi0 (hsum_eq.symm.trans hc1_zero)
    have hkerT := ker_monomialCurveOriginTrunc k S
    dsimp only at hkerT
    rw [hkerT, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hker
    exact hker
  · rintro ⟨w, hw⟩ v
    obtain ⟨r', hr'⟩ := X_pow_conductor_mul_mem_range_originAlgHom k hS hne (w * v)
    refine ⟨r', ?_⟩
    rw [hr', hw, mul_assoc]

/-- The `R`-module length of `R / 𝔠` equals the sporadic count `n(S)` when `S ≠ ⊤`. -/
theorem length_quotient_conductor_monomialCurveOrigin (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    Module.length (Localization.AtPrime (monomialCurveOriginPrime k S))
      (Localization.AtPrime (monomialCurveOriginPrime k S) ⧸
        TauCeti.Algebra.conductor (Localization.AtPrime (monomialCurveOriginPrime k S))
          ↥(integralClosure (Localization.AtPrime (monomialCurveOriginPrime k S))
            (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S))))) =
      (S.sporadicCount : ℕ∞) := by
  let A := semigroupSubalgebra k S
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let 𝔠 := TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R))
  have _ : Fintype ↥S.sporadicSet := S.finite_sporadicSet.fintype
  let φ : R →ₗ[k] (↥S.sporadicSet → k) :=
    { toFun := fun r s ↦
        monomialCurveOriginTrunc k S (monomialCurveOriginAlgHom k S r) ⟨s.val, s.property.2⟩
      map_add' := fun r₁ r₂ ↦ by ext s; simp
      map_smul' := fun a r ↦ by ext s; simp }
  have hker : LinearMap.ker φ = 𝔠.restrictScalars k := by
    ext r
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem]
    dsimp [𝔠]
    rw [conductor_monomialCurveOrigin_eq k hS hne, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    have hkerT := ker_monomialCurveOriginTrunc k S
    dsimp only at hkerT
    change _ ↔ monomialCurveOriginAlgHom k S r ∈
      (Ideal.span {algebraMap k[X] V (X ^ S.numericalConductor)} : Submodule V V).restrictScalars k
    rw [← hkerT, LinearMap.mem_ker, funext_iff, funext_iff]
    refine ⟨fun h i ↦ ?_, fun h s ↦ h ⟨s.val, s.property.2⟩⟩
    by_cases hi : i.val ∈ S
    · exact h ⟨i.val, hi, i.isLt⟩
    · exact (mem_range_monomialCurveOriginAlgHom_iff k hS hne _).mp ⟨r, rfl⟩ i hi
  have hsurj : Function.Surjective φ := fun f ↦ by
    let p : k[X] := ∑ s : ↥S.sporadicSet, C (f s) * X ^ s.val
    have hp_mem : p ∈ A := A.sum_mem fun s _ ↦
      A.mul_mem (A.algebraMap_mem _) (X_pow_mem_semigroupSubalgebra_iff.mpr s.property.1)
    refine ⟨algebraMap A R ⟨p, hp_mem⟩, funext fun s ↦ ?_⟩
    change monomialCurveOriginTrunc k S (monomialCurveOriginAlgHom k S (algebraMap A R ⟨p, hp_mem⟩))
      ⟨s.val, s.property.2⟩ = f s
    rw [monomialCurveOriginAlgHom_apply_algebraMap, monomialCurveOriginTrunc_algebraMap]
    dsimp [p]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Subtype.ext h.symm) hb
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have heq_quot : (R ⧸ 𝔠) ≃ₗ[k] (↥S.sporadicSet → k) :=
    (Submodule.quotEquivOfEq (LinearMap.ker φ) (𝔠.restrictScalars k) hker).symm.trans
      (φ.quotKerEquivOfSurjective hsurj)
  have _ : Module.Finite k (R ⧸ 𝔠) := Module.Finite.equiv heq_quot.symm
  have hfinrank : Module.finrank k (R ⧸ 𝔠) = S.sporadicCount := by
    rw [heq_quot.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, S.sporadicCount_def]
  exact IsLocalRing.length_eq_finrank_of_residue_surjective k R
    (surjective_residue_monomialCurveOrigin k S) S.sporadicCount (R ⧸ 𝔠) hfinrank

private noncomputable def vEquivIntegralClosure (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    let R := Localization.AtPrime (monomialCurveOriginPrime k S)
    let V := Localization.AtPrime (polynomialOriginPrime k)
    let _ : Algebra R V := (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
    { e : V ≃ₗ[R] ↥(integralClosure R (FractionRing R)) //
      ∀ r : R, e (Algebra.linearMap R V r) =
        algebraMap R ↥(integralClosure R (FractionRing R)) r } := by
  intro R V _
  have _ : IsDomain R := Function.Injective.isDomain
    (monomialCurveOriginAlgHom k S).toRingHom (monomialCurveOriginAlgHom_injective k S)
  let _ : IsFractionRing R (FractionRing V) := isFractionRing_monomialCurveOrigin k hS hne
  let eQ : FractionRing R ≃ₐ[R] FractionRing V :=
    IsLocalization.algEquiv R⁰ (FractionRing R) (FractionRing V)
  have heQ_alg : ∀ x : R, eQ (algebraMap R (FractionRing R) x) =
      algebraMap V (FractionRing V) (monomialCurveOriginAlgHom k S x) := fun x ↦ eQ.commutes x
  have heQ_mul : ∀ x y : FractionRing R, eQ (x * y) = eQ x * eQ y := eQ.map_mul'
  have hint_eq := integralClosure_monomialCurveOrigin_eq k hS hne
  dsimp only at hint_eq
  let eRbarInv : V →ₗ[R] ↥(integralClosure R (FractionRing R)) :=
    { toFun := fun v ↦
        ⟨eQ.symm (algebraMap V (FractionRing V) v),
          (hint_eq _).mpr ⟨v, (eQ.apply_symm_apply _).symm⟩⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (by simp)
      map_smul' := fun r v ↦ Subtype.ext <| eQ.injective <| by
        simp only [RingHom.id_apply, Algebra.smul_def]
        change eQ (eQ.symm (algebraMap V (FractionRing V)
              (monomialCurveOriginAlgHom k S r * v))) =
          eQ (algebraMap R (FractionRing R) r * eQ.symm (algebraMap V (FractionRing V) v))
        rw [eQ.apply_symm_apply, map_mul, heQ_mul, heQ_alg, eQ.apply_symm_apply] }
  have heRbar_bij : Function.Bijective eRbarInv := by
    refine ⟨fun v₁ v₂ h ↦ IsFractionRing.injective V (FractionRing V) <| ?_, fun y ↦ ?_⟩
    · have h1 := congrArg (fun z : ↥(integralClosure R (FractionRing R)) ↦ eQ z.val) h
      change eQ (eQ.symm (algebraMap V (FractionRing V) v₁)) =
        eQ (eQ.symm (algebraMap V (FractionRing V) v₂)) at h1
      rwa [eQ.apply_symm_apply, eQ.apply_symm_apply] at h1
    · obtain ⟨v, hv⟩ := (hint_eq y.val).mp y.property
      refine ⟨v, Subtype.ext ?_⟩
      apply eQ.injective
      change eQ (eQ.symm (algebraMap V (FractionRing V) v)) = eQ y.val
      rw [eQ.apply_symm_apply, hv]
  refine ⟨LinearEquiv.ofBijective eRbarInv heRbar_bij, fun r ↦ ?_⟩
  apply Subtype.ext
  apply eQ.injective
  change eQ (eQ.symm (algebraMap V (FractionRing V) (monomialCurveOriginAlgHom k S r))) =
    eQ (algebraMap R (FractionRing R) r)
  rw [eQ.apply_symm_apply, heQ_alg]

private lemma length_quot_eq_length_integralClosure_abstract
    (R V : Type*) [CommRing R] [CommRing V] [Algebra R V]
    (eRbar : V ≃ₗ[R] ↥(integralClosure R (FractionRing R)))
    (heRbar_alg : ∀ r : R, eRbar (Algebra.linearMap R V r) =
      algebraMap R ↥(integralClosure R (FractionRing R)) r) :
    Module.length R (V ⧸ LinearMap.range (Algebra.linearMap R V)) =
      Module.length R
        (↥(integralClosure R (FractionRing R)) ⧸
          (1 : Submodule R ↥(integralClosure R (FractionRing R)))) := by
  have hmap : (LinearMap.range (Algebra.linearMap R V)).map eRbar.toLinearMap =
      (1 : Submodule R ↥(integralClosure R (FractionRing R))) := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨v, ⟨r, rfl⟩, rfl⟩
      exact Submodule.mem_one.mpr ⟨r, (heRbar_alg r).symm⟩
    · intro y hy
      obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
      exact ⟨Algebra.linearMap R V r, ⟨r, rfl⟩, heRbar_alg r⟩
  exact (Submodule.Quotient.equiv (LinearMap.range (Algebra.linearMap R V))
    (1 : Submodule R ↥(integralClosure R (FractionRing R))) eRbar hmap).length_eq

/-- The `R`-module length of `Rbar / R` equals the genus `g(S)` when `S ≠ ⊤`. -/
theorem length_integralClosure_quot_one_monomialCurveOrigin (k : Type u) [Field k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    [(polynomialOriginPrime k).IsPrime] [(monomialCurveOriginPrime k S).IsPrime] :
    Module.length (Localization.AtPrime (monomialCurveOriginPrime k S))
      (↥(integralClosure (Localization.AtPrime (monomialCurveOriginPrime k S))
          (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))) ⧸
        (1 : Submodule (Localization.AtPrime (monomialCurveOriginPrime k S))
          ↥(integralClosure (Localization.AtPrime (monomialCurveOriginPrime k S))
            (FractionRing (Localization.AtPrime (monomialCurveOriginPrime k S)))))) =
      (S.numericalGenus : ℕ∞) := by
  let R := Localization.AtPrime (monomialCurveOriginPrime k S)
  let V := Localization.AtPrime (polynomialOriginPrime k)
  let _ : Algebra R V := (monomialCurveOriginAlgHom k S).toRingHom.toAlgebra
  obtain ⟨eRbar, heRbar_alg⟩ := vEquivIntegralClosure k hS hne
  rw [← length_quot_eq_length_integralClosure_abstract R V eRbar heRbar_alg]
  have _ : IsScalarTower k R V := IsScalarTower.of_algebraMap_eq fun c ↦
    ((monomialCurveOriginAlgHom k S).commutes c).symm
  have _ : Fintype ↥S.numericalGaps := hS.finite_numericalGaps.fintype
  let ψ : V →ₗ[k] (↥S.numericalGaps → k) :=
    { toFun := fun v g ↦
        monomialCurveOriginTrunc k S v ⟨g.val, numericalGaps_subset_Iio_numericalConductor hS
            g.property⟩
      map_add' := fun v₁ v₂ ↦ by ext g; simp
      map_smul' := fun a v ↦ by ext g; simp }
  have hker : LinearMap.ker ψ = (LinearMap.range (Algebra.linearMap R V)).restrictScalars k := by
    ext v
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, LinearMap.mem_range]
    change _ ↔ v ∈ Set.range (monomialCurveOriginAlgHom k S)
    rw [mem_range_monomialCurveOriginAlgHom_iff k hS hne, funext_iff]
    refine ⟨fun h i hi ↦ h ⟨i.val, (mem_numericalGaps S).mpr hi⟩, fun h g ↦
      h ⟨g.val, numericalGaps_subset_Iio_numericalConductor hS g.property⟩
          ((mem_numericalGaps S).mp g.property)⟩
  have hsurj : Function.Surjective ψ := fun f ↦ by
    let p : k[X] := ∑ g : ↥S.numericalGaps, C (f g) * X ^ g.val
    refine ⟨algebraMap k[X] V p, funext fun g ↦ ?_⟩
    change monomialCurveOriginTrunc k S (algebraMap k[X] V p)
      ⟨g.val, numericalGaps_subset_Iio_numericalConductor hS g.property⟩ = f g
    rw [monomialCurveOriginTrunc_algebraMap]
    dsimp [p]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Subtype.ext h.symm) hb
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have heq_quot : (V ⧸ LinearMap.range (Algebra.linearMap R V)) ≃ₗ[k] (↥S.numericalGaps → k) :=
    (Submodule.quotEquivOfEq (LinearMap.ker ψ)
      ((LinearMap.range (Algebra.linearMap R V)).restrictScalars k) hker).symm.trans
      (ψ.quotKerEquivOfSurjective hsurj)
  have _ : Module.Finite k (V ⧸ LinearMap.range (Algebra.linearMap R V)) :=
    Module.Finite.equiv heq_quot.symm
  have hfinrank : Module.finrank k (V ⧸ LinearMap.range (Algebra.linearMap R V)) =
      S.numericalGenus := by
    rw [heq_quot.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, S.numericalGenus_def]
  exact IsLocalRing.length_eq_finrank_of_residue_surjective k R
    (surjective_residue_monomialCurveOrigin k S) S.numericalGenus
    (V ⧸ LinearMap.range (Algebra.linearMap R V)) hfinrank

end AddSubmonoid
