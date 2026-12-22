module

public import PaperLib.Algebra.OreExtension.Basic
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.Polynomial.Armendariz
public import TauCeti.Algebra.OreExtension.SkewPolynomial

/-!
# `σ`-Rigid Endomorphisms, `σ`-Armendariz Rings, and Idempotent Rigidity in Skew Polynomial Rings

For an associative unital ring `R` and a ring endomorphism `σ : R →+* R`, the pure-twist Ore
extension `TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom)` models
the skew polynomial ring `R[X; σ]` with left-coefficient normal form and commutation law
`X * C a = C (σ a) * X`, canonically isomorphic to Mathlib's `SkewPolynomial R` (under
`σ.powersMulSemiringAction`) via `TauCeti.OreExtension.skewPolynomialEquiv`. This module develops:

1. **Pure-twist coefficient multiplication and central fixed idempotent rigidity**:
   re-exporting the twisted Cauchy formula `TauCeti.OreExtension.coeff_mul_zero_derivation` from
   `PaperLib.Algebra.OreExtension.Basic`, together with its constant-term specialization
   `PaperLib.OreExtension.coeff_mul_zero_derivation_zero`, the canonical ring isomorphism
   `PaperLib.OreExtension.ringEquivPolynomial` identifying `R[X; id, 0]` with `R[X]`, and the
   characteristic-free rigidity theorem
   `PaperLib.OreExtension.isIdempotentElem_eq_C_of_central_fixed` (and its `SkewPolynomial`
   counterpart `PaperLib.SkewPolynomial.isIdempotentElem_eq_C_of_central_fixed`) showing that any
   idempotent skew polynomial whose constant term is a central `σ`-fixed idempotent `e` must equal
   `C e`.
2. **`σ`-rigid endomorphisms (`PaperLib.RingHom.IsRigid`)**:
   the Hong--Kim--Kwak rigidity predicate `∀ a : R, a * σ a = 0 → a = 0`, its equivalence with
   `IsReduced R` when `σ = RingHom.id R`, structural consequences
   (`PaperLib.RingHom.IsRigid.isReduced`, `PaperLib.RingHom.IsRigid.injective`,
   `PaperLib.RingHom.IsRigid.mul_map_eq_zero_iff`,
   `PaperLib.RingHom.IsRigid.mul_iterate_eq_zero_iff`,
   `PaperLib.RingHom.IsRigid.map_mul_eq_zero_iff`,
   `PaperLib.RingHom.IsRigid.iterate_mul_eq_zero_iff`), conjugation invariance
   (`PaperLib.RingEquiv.isRigid_conj_iff`), and direct product closure
   (`PaperLib.RingHom.IsRigid.prodMap`, `PaperLib.RingHom.isRigid_prodMap_iff`).
3. **`σ`-Armendariz endomorphisms (`PaperLib.RingHom.IsSkewArmendariz`) and reversibility**:
   the predicate that `p * q = 0` in `R[X; σ]` forces `p.coeff i * q.coeff j = 0` for all
   `i j : ℕ`, bridged to `SkewPolynomial R`
   (`PaperLib.RingHom.isSkewArmendariz_iff_skewPolynomial`,
   `PaperLib.SkewPolynomial.isSkewArmendariz_phi_iff`) and to `Ring.IsArmendariz R` for
   `σ = RingHom.id R` (`PaperLib.RingHom.isSkewArmendariz_id_iff`), conjugation invariance
   (`PaperLib.RingEquiv.isSkewArmendariz_conj_iff`), the Kim--Kim--Kwak--Lee--Marubayashi theorems
   (`PaperLib.RingHom.IsSkewArmendariz.map_idempotent`,
   `PaperLib.RingHom.IsSkewArmendariz.isIdempotentCentral`,
   `PaperLib.RingHom.IsRigid.isSkewArmendariz`) and resulting idempotent rigidity
   (`PaperLib.RingHom.IsSkewArmendariz.isIdempotentElem_eq_C`,
   `PaperLib.RingHom.IsSkewArmendariz.isIdempotentCentral_oreExtension`,
   `PaperLib.SkewPolynomial.isIdempotentCentral`), and the Pourtaherian--Rakhimov reversibility
   theorem (`PaperLib.RingHom.IsSkewArmendariz.mul_map_eq_zero_of_mul_eq_zero`,
   `PaperLib.RingHom.IsSkewArmendariz.isReversible_oreExtension`,
   `PaperLib.SkewPolynomial.isReversible`).
4. **Concrete `[Nontrivial]` separation and sharpness witnesses**:
   rigidity and skew-Armendariz property of `RingHom.id ℤ`, strictness of
   `IsRigid → IsSkewArmendariz` via `RingHom.id (DualNumber ℤ)`, failure of both properties for the
   swap automorphism `RingEquiv.prodComm` on `ℤ × ℤ` contrasted with
   `(RingHom.id ℤ).prodMap (RingHom.id ℤ)`, and a nonconstant idempotent in `(ℤ × ℤ)[X; swap, 0]`
   showing sharpness of the `σ`-fixedness hypothesis in idempotent rigidity.

## Main declarations

* `PaperLib.OreExtension.coeff_mul_zero_derivation_zero` (alongside re-exported
  `TauCeti.OreExtension.coeff_mul_zero_derivation` from `PaperLib.Algebra.OreExtension.Basic`),
  `PaperLib.OreExtension.ringEquivPolynomial`,
  `PaperLib.OreExtension.isIdempotentElem_eq_C_of_central_fixed`,
  `PaperLib.SkewPolynomial.isIdempotentElem_eq_C_of_central_fixed`.
* `PaperLib.RingHom.IsRigid`, `PaperLib.RingHom.isRigid_def`, `PaperLib.RingHom.isRigid_iff`,
  `PaperLib.RingHom.isRigid_id_iff_isReduced`, `PaperLib.RingHom.IsRigid.isReduced`,
  `PaperLib.RingHom.IsRigid.injective`, `PaperLib.RingHom.IsRigid.mul_map_eq_zero_iff`,
  `PaperLib.RingHom.IsRigid.mul_iterate_eq_zero_iff`,
  `PaperLib.RingHom.IsRigid.map_mul_eq_zero_iff`,
  `PaperLib.RingHom.IsRigid.iterate_mul_eq_zero_iff`, `PaperLib.RingHom.IsRigid.prodMap`,
  `PaperLib.RingHom.isRigid_prodMap_iff`, `PaperLib.RingEquiv.isRigid_conj_iff`.
* `PaperLib.RingHom.IsSkewArmendariz`, `PaperLib.RingHom.isSkewArmendariz_def`,
  `PaperLib.RingHom.isSkewArmendariz_iff`,
  `PaperLib.RingHom.isSkewArmendariz_iff_skewPolynomial`,
  `PaperLib.SkewPolynomial.isSkewArmendariz_phi_iff`, `PaperLib.RingHom.isSkewArmendariz_id_iff`,
  `PaperLib.RingEquiv.isSkewArmendariz_conj_iff`,
  `PaperLib.RingHom.IsSkewArmendariz.map_mul_eq_zero_of_mul_eq_zero`,
  `PaperLib.RingHom.IsSkewArmendariz.map_idempotent`,
  `PaperLib.RingHom.IsSkewArmendariz.isIdempotentCentral`,
  `PaperLib.RingHom.IsSkewArmendariz.isIdempotentElem_eq_C`,
  `PaperLib.SkewPolynomial.isIdempotentElem_eq_C`,
  `PaperLib.RingHom.IsSkewArmendariz.isIdempotentCentral_oreExtension`,
  `PaperLib.SkewPolynomial.isIdempotentCentral`, `PaperLib.RingHom.IsRigid.isSkewArmendariz`,
  `PaperLib.RingHom.IsSkewArmendariz.mul_map_eq_zero_of_mul_eq_zero`,
  `PaperLib.RingHom.IsSkewArmendariz.mul_iterate_eq_zero_of_mul_eq_zero`,
  `PaperLib.RingHom.IsSkewArmendariz.isReversible_oreExtension`,
  `PaperLib.SkewPolynomial.isReversible`.
* `PaperLib.RingHom.isRigid_id_int`, `PaperLib.RingHom.isSkewArmendariz_id_int`,
  `PaperLib.RingHom.isSkewArmendariz_and_not_isRigid_id_dualNumber_int`,
  `PaperLib.RingHom.not_isSkewArmendariz_prodComm_int`,
  `PaperLib.RingHom.not_isRigid_prodComm_int`, `PaperLib.RingHom.isRigid_prodMap_id_int`,
  `PaperLib.OreExtension.exists_nonconstant_idempotent_of_central_not_fixed_prodComm_int`.

## References

* Vivek Bhabani Lama, Suhas B N, Susobhan Mazumdar, Raisa DSouza, *Extensions of I-Reversible
  Rings*, arXiv:2207.07344 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

/-! ### 1. Pure-Twist Coefficient Multiplication and Central Fixed Idempotent Rigidity -/

namespace PaperLib.OreExtension

open TauCeti TauCeti.OreExtension

section ZeroDerivationCoeff

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- Constant-term multiplication formula in a pure-twist Ore extension `OreExtension σ 0`:
`(p * q).coeff 0 = p.coeff 0 * q.coeff 0`. -/
@[simp, grind =]
theorem coeff_mul_zero_derivation_zero (p q : OreExtension σ 0) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [coeff_mul_zero_derivation, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp

end ZeroDerivationCoeff

section RingEquivPolynomial

variable {R : Type*} [Ring R]

/-- Canonical ring isomorphism identifying the untwisted pure-twist Ore extension
`OreExtension (RingHom.id R).toIntAlgHom 0` with the ordinary polynomial ring `R[X]`. -/
noncomputable def ringEquivPolynomial :
    OreExtension (RingHom.id R).toIntAlgHom
      (0 : TauCeti.SigmaDerivation (RingHom.id R).toIntAlgHom) ≃+* R[X] :=
  RingEquiv.ofRingHom
    (lift Polynomial.C Polynomial.X fun a ↦ by
      simp [Polynomial.X_mul_C])
    (Polynomial.eval₂RingHom' CRingHom X fun a ↦ by
      rw [commute_iff_eq, CRingHom_eq_C]
      symm
      simpa using X_mul_C (σ := (RingHom.id R).toIntAlgHom) (δ := 0) a)
    (Polynomial.ringHom_ext' (RingHom.ext fun a ↦ by simp) (by simp))
    (ringHom_ext (fun a ↦ by simp) (by simp))

/-- Explicit evaluation formula for `PaperLib.OreExtension.ringEquivPolynomial`. -/
theorem ringEquivPolynomial_def
    (p : OreExtension (RingHom.id R).toIntAlgHom
      (0 : TauCeti.SigmaDerivation (RingHom.id R).toIntAlgHom)) :
    ringEquivPolynomial p = eval₂ Polynomial.C Polynomial.X p :=
  lift_apply Polynomial.C Polynomial.X _ p

/-- `ringEquivPolynomial` sends constant Ore polynomials `C a` to `Polynomial.C a`. -/
@[simp, grind =]
theorem ringEquivPolynomial_C (a : R) :
    ringEquivPolynomial (C a) = Polynomial.C a := by
  simp [ringEquivPolynomial]

/-- `ringEquivPolynomial` sends the Ore variable `X` to `Polynomial.X`. -/
@[simp, grind =]
theorem ringEquivPolynomial_X :
    ringEquivPolynomial (R := R) X = Polynomial.X := by
  simp [ringEquivPolynomial]

/-- `ringEquivPolynomial` sends left monomials `monomial n a` to `Polynomial.monomial n a`. -/
@[simp, grind =]
theorem ringEquivPolynomial_monomial (n : ℕ) (a : R) :
    ringEquivPolynomial (monomial n a) = Polynomial.monomial n a := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ringEquivPolynomial_C, ringEquivPolynomial_X,
    Polynomial.C_mul_X_pow_eq_monomial]

/-- The inverse of `ringEquivPolynomial` sends `Polynomial.C a` to `C a`. -/
@[simp, grind =]
theorem ringEquivPolynomial_symm_C (a : R) :
    ringEquivPolynomial.symm (Polynomial.C a) = C a := by
  rw [RingEquiv.symm_apply_eq, ringEquivPolynomial_C]

/-- The inverse of `ringEquivPolynomial` sends `Polynomial.X` to `X`. -/
@[simp, grind =]
theorem ringEquivPolynomial_symm_X :
    (ringEquivPolynomial (R := R)).symm Polynomial.X = X := by
  rw [RingEquiv.symm_apply_eq, ringEquivPolynomial_X]

/-- The inverse of `ringEquivPolynomial` sends `Polynomial.monomial n a` to `monomial n a`. -/
@[simp, grind =]
theorem ringEquivPolynomial_symm_monomial (n : ℕ) (a : R) :
    ringEquivPolynomial.symm (Polynomial.monomial n a) = monomial n a := by
  rw [RingEquiv.symm_apply_eq, ringEquivPolynomial_monomial]

/-- `ringEquivPolynomial` preserves every coefficient. -/
@[simp, grind =]
theorem coeff_ringEquivPolynomial
    (p : OreExtension (RingHom.id R).toIntAlgHom
      (0 : TauCeti.SigmaDerivation (RingHom.id R).toIntAlgHom)) (n : ℕ) :
    (ringEquivPolynomial p).coeff n = p.coeff n := by
  induction p using induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    rw [map_add, Polynomial.coeff_add, coeff_add, ih, ringEquivPolynomial_monomial,
      Polynomial.coeff_monomial_apply, coeff_monomial]
    congr 1
    exact if_congr eq_comm rfl rfl

/-- The inverse of `ringEquivPolynomial` preserves every coefficient. -/
@[simp, grind =]
theorem coeff_ringEquivPolynomial_symm (p : R[X]) (n : ℕ) :
    (ringEquivPolynomial.symm p).coeff n = p.coeff n := by
  rw [← coeff_ringEquivPolynomial, RingEquiv.apply_symm_apply]

end RingEquivPolynomial

section IdempotentRigidity

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- **Central Fixed Idempotent Rigidity**: in a pure-twist Ore extension `OreExtension σ 0` over an
associative ring `R` (of arbitrary characteristic), if `p` is idempotent and its constant term
`e = p.coeff 0` is a central `σ`-fixed idempotent of `R`, then `p = C e`. -/
theorem isIdempotentElem_eq_C_of_central_fixed {e : R} (he : IsIdempotentElem e)
    (hcent : e ∈ Subring.center R) (hfix : σ e = e) {p : OreExtension σ 0}
    (hp : IsIdempotentElem p) (hp0 : p.coeff 0 = e) : p = C e := by
  have hvanish : ∀ n : ℕ, 1 ≤ n → p.coeff n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hpp : (p * p).coeff n = p.coeff n := congr_arg (fun q ↦ q.coeff n) hp.eq
      rw [coeff_mul_zero_derivation] at hpp
      have hsum :
          ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * (σ : R → R)^[x.1] (p.coeff x.2) =
            e * p.coeff n + p.coeff n * e := by
        have hsub : ({(0, n), (n, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal n := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [Finset.mem_antidiagonal]
        rw [← Finset.sum_subset hsub]
        · have hne : (0, n) ≠ (n, 0) := fun h ↦ by
            have := congr_arg Prod.fst h
            omega
          rw [Finset.sum_pair hne, Function.iterate_zero_apply, hp0,
            Function.iterate_fixed hfix n]
        · intro x hx hnot
          have hadd : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
          have hx1_ne0 : x.1 ≠ 0 := fun h0 ↦
            hnot (Finset.mem_insert.mpr (Or.inl (Prod.ext h0 (by omega))))
          have hx1_nen : x.1 ≠ n := fun hn' ↦
            hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext hn' (by omega))))
          have hx1_ge1 : 1 ≤ x.1 := by omega
          have hx1_lt : x.1 < n := by omega
          rw [ih x.1 hx1_lt hx1_ge1, zero_mul]
      rw [hsum, Subring.mem_center_iff.mp hcent (p.coeff n)] at hpp
      have hlin : (e + e - 1) * p.coeff n = 0 := by
        rw [sub_mul, add_mul, one_mul, hpp, sub_self]
      have hsq : (e + e - 1) * (e + e - 1) = 1 := by
        rw [mul_sub, mul_add, sub_mul, add_mul, one_mul, mul_one, he.eq]
        abel
      calc p.coeff n = 1 * p.coeff n := (one_mul _).symm
        _ = ((e + e - 1) * (e + e - 1)) * p.coeff n := by rw [hsq]
        _ = (e + e - 1) * ((e + e - 1) * p.coeff n) := mul_assoc _ _ _
        _ = 0 := by rw [hlin, mul_zero]
  ext n
  rcases n with _ | n
  · simpa using hp0
  · rw [hvanish (n + 1) (Nat.succ_pos n), coeff_C]
    simp

end IdempotentRigidity

end PaperLib.OreExtension

namespace PaperLib.SkewPolynomial

/-- **Central Fixed Idempotent Rigidity for `SkewPolynomial`**: if `p : SkewPolynomial R` is
idempotent and its constant coefficient `e = p.coeff 0` is a central idempotent fixed by the twist
action `(Multiplicative.ofAdd 1 : Multiplicative ℕ) • e = e`, then `p = SkewPolynomial.C e`. -/
theorem isIdempotentElem_eq_C_of_central_fixed {R : Type*} [Ring R]
    [MulSemiringAction (Multiplicative ℕ) R] {e : R} (he : IsIdempotentElem e)
    (hcent : e ∈ Subring.center R)
    (hfix : (Multiplicative.ofAdd 1 : Multiplicative ℕ) • e = e)
    {p : _root_.SkewPolynomial R} (hp : IsIdempotentElem p) (hp0 : p.coeff 0 = e) :
    p = _root_.SkewPolynomial.C e := by
  let σ : R →ₐ[ℤ] R := (_root_.SkewPolynomial.φ (R := R)).toIntAlgHom
  have hσ_eq : ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = σ a := fun _ ↦ rfl
  have hq0 : ((TauCeti.OreExtension.skewPolynomialEquiv hσ_eq).symm p).coeff 0 = e := by
    rw [TauCeti.OreExtension.coeff_skewPolynomialEquiv_symm hσ_eq, hp0]
  have hq : (TauCeti.OreExtension.skewPolynomialEquiv hσ_eq).symm p = TauCeti.OreExtension.C e :=
    PaperLib.OreExtension.isIdempotentElem_eq_C_of_central_fixed he hcent hfix
      (hp.map (TauCeti.OreExtension.skewPolynomialEquiv hσ_eq).symm) hq0
  have hp_eq := congr_arg (TauCeti.OreExtension.skewPolynomialEquiv hσ_eq) hq
  rw [RingEquiv.apply_symm_apply, TauCeti.OreExtension.skewPolynomialEquiv_C hσ_eq] at hp_eq
  exact hp_eq

end PaperLib.SkewPolynomial

/-! ### 2. `σ`-Rigid Endomorphisms and Hong--Kim--Kwak Structure Theorems -/

namespace PaperLib.RingHom

section IsRigid

variable {R : Type*} [Ring R]

/-- A ring endomorphism `σ : R →+* R` is *rigid* (Krempa; Hong--Kim--Kwak) if `a * σ a = 0`
implies `a = 0` for every `a : R`. -/
@[expose] def IsRigid (σ : R →+* R) : Prop :=
  ∀ a : R, a * σ a = 0 → a = 0

/-- Definitional unfolding of `PaperLib.RingHom.IsRigid`. -/
theorem isRigid_def (σ : R →+* R) : IsRigid σ = (∀ a : R, a * σ a = 0 → a = 0) :=
  rfl

/-- Characterization of `PaperLib.RingHom.IsRigid`: `a * σ a = 0` implies `a = 0` for all
`a : R`. -/
@[grind =]
theorem isRigid_iff (σ : R →+* R) : IsRigid σ ↔ ∀ a : R, a * σ a = 0 → a = 0 :=
  Iff.rfl

/-- The identity endomorphism `RingHom.id R` is rigid if and only if `R` is reduced. -/
theorem isRigid_id_iff_isReduced : IsRigid (_root_.RingHom.id R) ↔ IsReduced R := by
  rw [isRigid_iff]
  refine ⟨fun h ↦ ⟨fun a ⟨n, hn⟩ ↦ ?_⟩, fun h a ha ↦ h.eq_zero a ⟨2, by simpa [sq] using ha⟩⟩
  have hstep : ∀ m : ℕ, ∀ x : R, x ^ m = 0 → x = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hx
      rcases m with _ | _ | m
      · have h01 : (1 : R) = 0 := by simpa using hx
        calc x = x * 1 := (mul_one x).symm
          _ = 0 := by rw [h01, mul_zero]
      · simpa using hx
      · have hpow : x ^ (m + 1) * x ^ (m + 1) = 0 := by
          rw [← pow_add, show m + 1 + (m + 1) = m + 2 + m by omega, pow_add, hx, zero_mul]
        exact ih (m + 1) (Nat.lt_succ_self _) x (h (x ^ (m + 1)) hpow)
  exact hstep n a hn

/-- **Hong--Kim--Kwak Theorem** (reducedness): if `σ : R →+* R` is rigid, then `R` is reduced. -/
theorem IsRigid.isReduced {σ : R →+* R} (hσ : IsRigid σ) : IsReduced R := by
  rw [← isRigid_id_iff_isReduced, isRigid_iff]
  intro a ha
  simp only [_root_.RingHom.id_apply] at ha
  have hab : a * σ a = 0 := hσ (a * σ a) <| by
    calc (a * σ a) * σ (a * σ a) = a * (σ a * σ a) * σ (σ a) := by
          rw [map_mul]; simp only [mul_assoc]
      _ = a * σ (a * a) * σ (σ a) := by rw [← map_mul]
      _ = 0 := by rw [ha, map_zero, mul_zero, zero_mul]
  exact hσ a hab

/-- **Hong--Kim--Kwak Theorem** (injectivity): every rigid ring endomorphism `σ : R →+* R` is
injective. -/
theorem IsRigid.injective {σ : R →+* R} (hσ : IsRigid σ) : Function.Injective σ :=
  (injective_iff_map_eq_zero σ).mpr fun a ha ↦ hσ a (by rw [ha, mul_zero])

/-- **Hong--Kim--Kwak Zero-Product Equivalence**: for a rigid endomorphism `σ : R →+* R`,
`a * σ b = 0 ↔ a * b = 0` for all `a b : R`. -/
theorem IsRigid.mul_map_eq_zero_iff {σ : R →+* R} (hσ : IsRigid σ) {a b : R} :
    a * σ b = 0 ↔ a * b = 0 := by
  have : IsReduced R := hσ.isReduced
  refine ⟨fun h ↦ Ring.IsReversible.mul_zero_comm (hσ (b * a) ?_), fun h ↦ hσ (a * σ b) ?_⟩
  · calc (b * a) * σ (b * a) = b * (a * σ b) * σ a := by
          rw [map_mul]; simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]
  · have hba : b * a = 0 := Ring.IsReversible.mul_zero_comm h
    calc (a * σ b) * σ (a * σ b) = a * (σ b * σ a) * σ (σ b) := by
          rw [map_mul]; simp only [mul_assoc]
      _ = a * σ (b * a) * σ (σ b) := by rw [← map_mul]
      _ = 0 := by rw [hba, map_zero, mul_zero, zero_mul]

/-- **Iterated Hong--Kim--Kwak Zero-Product Equivalence**: for a rigid endomorphism `σ : R →+* R`
and every `k : ℕ`, `a * σ^[k] b = 0 ↔ a * b = 0`. -/
theorem IsRigid.mul_iterate_eq_zero_iff {σ : R →+* R} (hσ : IsRigid σ) (k : ℕ) {a b : R} :
    a * σ^[k] b = 0 ↔ a * b = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', hσ.mul_map_eq_zero_iff, ih]

/-- Left-twisted zero-product equivalence for a rigid endomorphism `σ : R →+* R`:
`σ a * b = 0 ↔ a * b = 0`. -/
theorem IsRigid.map_mul_eq_zero_iff {σ : R →+* R} (hσ : IsRigid σ) {a b : R} :
    σ a * b = 0 ↔ a * b = 0 := by
  have : IsReduced R := hσ.isReduced
  rw [Ring.mul_eq_zero_comm, hσ.mul_map_eq_zero_iff, Ring.mul_eq_zero_comm]

/-- Iterated left-twisted zero-product equivalence for a rigid endomorphism `σ : R →+* R`:
`σ^[k] a * b = 0 ↔ a * b = 0`. -/
theorem IsRigid.iterate_mul_eq_zero_iff {σ : R →+* R} (hσ : IsRigid σ) (k : ℕ) {a b : R} :
    σ^[k] a * b = 0 ↔ a * b = 0 := by
  have : IsReduced R := hσ.isReduced
  rw [Ring.mul_eq_zero_comm, hσ.mul_iterate_eq_zero_iff k, Ring.mul_eq_zero_comm]

end IsRigid

section IsRigidProd

variable {R S : Type*} [Ring R] [Ring S]

/-- Binary product closure of rigidity: if `α : R →+* R` and `β : S →+* S` are rigid, then
`α.prodMap β` is rigid on `R × S`. -/
theorem IsRigid.prodMap {α : R →+* R} {β : S →+* S} (hα : IsRigid α) (hβ : IsRigid β) :
    IsRigid (α.prodMap β) := fun x hx ↦
  Prod.ext (hα x.1 (congr_arg Prod.fst hx)) (hβ x.2 (congr_arg Prod.snd hx))

/-- A product endomorphism `α.prodMap β` on `R × S` is rigid if and only if both `α` and `β` are
rigid. -/
@[simp, grind =]
theorem isRigid_prodMap_iff {α : R →+* R} {β : S →+* S} :
    IsRigid (α.prodMap β) ↔ IsRigid α ∧ IsRigid β :=
  ⟨fun h ↦
    ⟨fun a ha ↦ congr_arg Prod.fst (h (a, 0) (Prod.ext ha (by simp))),
     fun b hb ↦ congr_arg Prod.snd (h (0, b) (Prod.ext (by simp) hb))⟩,
   fun ⟨hα, hβ⟩ ↦ hα.prodMap hβ⟩

end IsRigidProd

end PaperLib.RingHom

namespace PaperLib.RingEquiv

/-- Rigidity is invariant under conjugation by a ring isomorphism `e : R ≃+* S`. -/
theorem isRigid_conj_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (σ : R →+* R) :
    PaperLib.RingHom.IsRigid (e.toRingHom.comp (σ.comp e.symm.toRingHom)) ↔
      PaperLib.RingHom.IsRigid σ := by
  refine ⟨fun h a ha ↦ e.injective ?_, fun h b hb ↦ e.symm.injective ?_⟩
  · rw [map_zero]
    exact h (e a) (by
      simp only [_root_.RingHom.comp_apply, _root_.RingEquiv.toRingHom_eq_coe,
        _root_.RingHom.coe_coe, _root_.RingEquiv.symm_apply_apply, ← map_mul, ha, map_zero])
  · rw [map_zero]
    exact h (e.symm b) (e.injective (by
      simpa only [map_mul, map_zero, _root_.RingEquiv.apply_symm_apply, _root_.RingHom.comp_apply,
        _root_.RingEquiv.toRingHom_eq_coe, _root_.RingHom.coe_coe] using hb))

end PaperLib.RingEquiv

/-! ### 3. `σ`-Armendariz Endomorphisms, Structure Theorems, and Reversibility -/

namespace PaperLib.RingHom

section IsSkewArmendariz

variable {R : Type*} [Ring R]

/-- A ring endomorphism `σ : R →+* R` is *`σ`-Armendariz* (Hong--Kim--Kwak; Kim et al.) if
whenever `p * q = 0` in the pure-twist skew polynomial ring `R[X; σ]`
(`TauCeti.OreExtension σ.toIntAlgHom 0`), every pair of coefficients satisfies
`p.coeff i * q.coeff j = 0`. -/
@[expose] def IsSkewArmendariz (σ : R →+* R) : Prop :=
  ∀ p q : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom),
    p * q = 0 → ∀ i j : ℕ, p.coeff i * q.coeff j = 0

/-- Definitional unfolding of `PaperLib.RingHom.IsSkewArmendariz`. -/
theorem isSkewArmendariz_def (σ : R →+* R) :
    IsSkewArmendariz σ =
      (∀ p q : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom),
        p * q = 0 → ∀ i j : ℕ, p.coeff i * q.coeff j = 0) :=
  rfl

/-- Characterization of `PaperLib.RingHom.IsSkewArmendariz`. -/
@[grind =]
theorem isSkewArmendariz_iff (σ : R →+* R) :
    IsSkewArmendariz σ ↔
      ∀ p q : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom),
        p * q = 0 → ∀ i j : ℕ, p.coeff i * q.coeff j = 0 :=
  Iff.rfl

private theorem toIntAlgHom_iterate (σ : R →+* R) (n : ℕ) (a : R) :
    (σ.toIntAlgHom : R → R)^[n] a = σ^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, _root_.RingHom.toIntAlgHom_apply,
      ih]

/-- Bridge characterizing `PaperLib.RingHom.IsSkewArmendariz σ` directly inside Mathlib's
`SkewPolynomial R` equipped with `σ.powersMulSemiringAction`. -/
theorem isSkewArmendariz_iff_skewPolynomial (σ : R →+* R) :
    IsSkewArmendariz σ ↔
      let _ := σ.powersMulSemiringAction
      ∀ p q : SkewPolynomial R, p * q = 0 → ∀ i j : ℕ, p.coeff i * q.coeff j = 0 := by
  let _ := σ.powersMulSemiringAction
  let equiv := TauCeti.OreExtension.skewPolynomialEquiv (σ := σ.toIntAlgHom) fun a ↦ by
    rw [_root_.RingHom.toIntAlgHom_apply]
    simpa only [Function.iterate_one] using _root_.RingHom.powersMulSemiringAction_smul σ 1 a
  refine ⟨fun h p q hpq i j ↦ ?_, fun h p q hpq i j ↦ ?_⟩
  · have hsymm : equiv.symm p * equiv.symm q = 0 := by
      rw [← map_mul, hpq, map_zero]
    have hij := h (equiv.symm p) (equiv.symm q) hsymm i j
    rwa [TauCeti.OreExtension.coeff_skewPolynomialEquiv_symm,
      TauCeti.OreExtension.coeff_skewPolynomialEquiv_symm] at hij
  · have hfwd : equiv p * equiv q = 0 := by
      rw [← map_mul, hpq, map_zero]
    have hij := h (equiv p) (equiv q) hfwd i j
    rwa [TauCeti.OreExtension.coeff_skewPolynomialEquiv,
      TauCeti.OreExtension.coeff_skewPolynomialEquiv] at hij

end IsSkewArmendariz

end PaperLib.RingHom

namespace PaperLib.SkewPolynomial

/-- Characterization of `PaperLib.RingHom.IsSkewArmendariz (SkewPolynomial.φ (R := R))` for any
`[MulSemiringAction (Multiplicative ℕ) R]`. -/
theorem isSkewArmendariz_phi_iff {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R] :
    PaperLib.RingHom.IsSkewArmendariz (_root_.SkewPolynomial.φ (R := R)) ↔
      ∀ p q : _root_.SkewPolynomial R, p * q = 0 → ∀ i j : ℕ, p.coeff i * q.coeff j = 0 := by
  have hσ_eq :
      ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a =
        (_root_.SkewPolynomial.φ (R := R)).toIntAlgHom a := fun _ ↦ rfl
  let equiv := TauCeti.OreExtension.skewPolynomialEquiv hσ_eq
  refine ⟨fun h p q hpq i j ↦ ?_, fun h p q hpq i j ↦ ?_⟩
  · have hsymm : equiv.symm p * equiv.symm q = 0 := by
      rw [← map_mul, hpq, map_zero]
    have hij := h (equiv.symm p) (equiv.symm q) hsymm i j
    dsimp only [equiv] at hij
    rwa [TauCeti.OreExtension.coeff_skewPolynomialEquiv_symm hσ_eq,
      TauCeti.OreExtension.coeff_skewPolynomialEquiv_symm hσ_eq] at hij
  · have hfwd : equiv p * equiv q = 0 := by
      rw [← map_mul, hpq, map_zero]
    have hij := h (equiv p) (equiv q) hfwd i j
    dsimp only [equiv] at hij
    rwa [TauCeti.OreExtension.coeff_skewPolynomialEquiv hσ_eq,
      TauCeti.OreExtension.coeff_skewPolynomialEquiv hσ_eq] at hij

end PaperLib.SkewPolynomial

namespace PaperLib.RingHom

/-- For the identity endomorphism `RingHom.id R`, `σ`-Armendariz coincides with
`Ring.IsArmendariz R`. -/
theorem isSkewArmendariz_id_iff {R : Type*} [Ring R] :
    IsSkewArmendariz (_root_.RingHom.id R) ↔ Ring.IsArmendariz R := by
  let equiv := PaperLib.OreExtension.ringEquivPolynomial (R := R)
  rw [isSkewArmendariz_iff, Ring.isArmendariz_iff]
  refine ⟨fun h f g hfg i j ↦ ?_, fun h p q hpq i j ↦ ?_⟩
  · have hsymm : equiv.symm f * equiv.symm g = 0 := by
      rw [← map_mul, hfg, map_zero]
    have hij := h (equiv.symm f) (equiv.symm g) hsymm i j
    dsimp only [equiv] at hij
    rwa [PaperLib.OreExtension.coeff_ringEquivPolynomial_symm,
      PaperLib.OreExtension.coeff_ringEquivPolynomial_symm] at hij
  · have hfwd : equiv p * equiv q = 0 := by
      rw [← map_mul, hpq, map_zero]
    have hij := h (equiv p) (equiv q) hfwd i j
    dsimp only [equiv] at hij
    rwa [PaperLib.OreExtension.coeff_ringEquivPolynomial,
      PaperLib.OreExtension.coeff_ringEquivPolynomial] at hij

end PaperLib.RingHom

namespace PaperLib.RingEquiv

/-- The `σ`-Armendariz property is invariant under conjugation by a ring isomorphism
`e : R ≃+* S`. -/
theorem isSkewArmendariz_conj_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (σ : R →+* R) :
    PaperLib.RingHom.IsSkewArmendariz (e.toRingHom.comp (σ.comp e.symm.toRingHom)) ↔
      PaperLib.RingHom.IsSkewArmendariz σ := by
  let τ : S →+* S := e.toRingHom.comp (σ.comp e.symm.toRingHom)
  have hσ_eq : ∀ a : R, e (σ.toIntAlgHom a) = τ.toIntAlgHom (e a) := fun a ↦ by
    simp [τ]
  have hδ_eq :
      ∀ a : R,
        e ((0 : TauCeti.SigmaDerivation σ.toIntAlgHom) a) =
          (0 : TauCeti.SigmaDerivation τ.toIntAlgHom) (e a) := fun _ ↦ by
    simp
  let equiv := TauCeti.OreExtension.mapRingEquiv e hσ_eq hδ_eq
  refine ⟨fun h p q hpq i j ↦ e.injective ?_, fun h p q hpq i j ↦ e.symm.injective ?_⟩
  · have hfwd : equiv p * equiv q = 0 := by rw [← map_mul, hpq, map_zero]
    have hij := h (equiv p) (equiv q) hfwd i j
    dsimp only [equiv] at hij
    rw [TauCeti.OreExtension.coeff_mapRingEquiv e hσ_eq hδ_eq,
      TauCeti.OreExtension.coeff_mapRingEquiv e hσ_eq hδ_eq] at hij
    simpa only [map_mul, map_zero] using hij
  · have hsymm : equiv.symm p * equiv.symm q = 0 := by rw [← map_mul, hpq, map_zero]
    have hij := h (equiv.symm p) (equiv.symm q) hsymm i j
    dsimp only [equiv] at hij
    rw [TauCeti.OreExtension.coeff_mapRingEquiv_symm e hσ_eq hδ_eq,
      TauCeti.OreExtension.coeff_mapRingEquiv_symm e hσ_eq hδ_eq] at hij
    simpa only [map_mul, map_zero] using hij

end PaperLib.RingEquiv

namespace PaperLib.RingHom

section IsSkewArmendarizStructure

variable {R : Type*} [Ring R]

/-- If `σ : R →+* R` is `σ`-Armendariz and `a * b = 0`, then `σ a * b = 0`. -/
theorem IsSkewArmendariz.map_mul_eq_zero_of_mul_eq_zero {σ : R →+* R}
    (hσ : IsSkewArmendariz σ) {a b : R} (hab : a * b = 0) : σ a * b = 0 := by
  let p : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom) :=
    TauCeti.OreExtension.monomial 1 (σ a)
  let q : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom) :=
    TauCeti.OreExtension.monomial 0 b
  have hpq : p * q = 0 := by
    dsimp only [p, q]
    rw [TauCeti.OreExtension.monomial_mul_monomial_zero]
    change TauCeti.OreExtension.monomial 1 (σ a * σ b) = 0
    rw [← map_mul, hab, map_zero, map_zero]
  simpa [p, q] using hσ p q hpq 1 0

/-- **Kim--Kim--Kwak--Lee--Marubayashi Idempotent Fixedness**: every `σ`-Armendariz endomorphism
fixes every idempotent element of `R`. -/
theorem IsSkewArmendariz.map_idempotent {σ : R →+* R} (hσ : IsSkewArmendariz σ) {e : R}
    (he : IsIdempotentElem e) : σ e = e := by
  have h1 : σ e * (1 - e) = 0 := hσ.map_mul_eq_zero_of_mul_eq_zero he.mul_one_sub_self
  have h2 : (1 - σ e) * e = 0 := by
    simpa only [map_sub, map_one] using hσ.map_mul_eq_zero_of_mul_eq_zero he.one_sub_mul_self
  have h1' : σ e = σ e * e := sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using h1)
  have h2' : e = σ e * e := sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h2)
  exact h1'.trans h2'.symm

/-- **Kim--Kim--Kwak--Lee--Marubayashi Abelianity**: if `R` admits a `σ`-Armendariz endomorphism
`σ : R →+* R`, then every idempotent of `R` is central (`Ring.IsIdempotentCentral R`). -/
theorem IsSkewArmendariz.isIdempotentCentral {σ : R →+* R} (hσ : IsSkewArmendariz σ) :
    Ring.IsIdempotentCentral R := by
  rw [Ring.isIdempotentCentral_iff_mul_mul_one_sub_eq_zero]
  intro e r he
  have hfix : σ e = e := hσ.map_idempotent he
  have hfix' : σ (1 - e) = 1 - e := by rw [map_sub, map_one, hfix]
  let w : R := e * r * (1 - e)
  have hew : e * w = w := by simp only [w, ← mul_assoc, he.eq]
  have hw1e : w * (1 - e) = w := by simp only [w, mul_assoc, he.one_sub.eq]
  have hwσw : w * σ w = 0 := by
    have hσw : σ w = e * σ r * (1 - e) := by simp only [w, map_mul, hfix, hfix']
    calc w * σ w = e * r * ((1 - e) * e) * σ r * (1 - e) := by
          rw [hσw]; simp only [w, mul_assoc]
      _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
  let f : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom) :=
    TauCeti.OreExtension.monomial 0 e - TauCeti.OreExtension.monomial 1 w
  let g : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom) :=
    TauCeti.OreExtension.monomial 0 (1 - e) + TauCeti.OreExtension.monomial 1 w
  have hfg : f * g = 0 := by
    dsimp only [f, g]
    rw [sub_mul, mul_add, mul_add,
      TauCeti.OreExtension.monomial_mul_monomial_zero,
      TauCeti.OreExtension.monomial_mul_monomial_zero,
      TauCeti.OreExtension.monomial_mul_monomial_zero,
      TauCeti.OreExtension.monomial_mul_monomial_zero]
    have h00 : e * (σ.toIntAlgHom : R → R)^[0] (1 - e) = 0 := he.mul_one_sub_self
    have h01 : e * (σ.toIntAlgHom : R → R)^[0] w = w := hew
    have h10 : w * (σ.toIntAlgHom : R → R)^[1] (1 - e) = w := by
      change w * σ (1 - e) = w; rw [hfix', hw1e]
    have h11 : w * (σ.toIntAlgHom : R → R)^[1] w = 0 := hwσw
    rw [h00, h01, h10, h11, map_zero, map_zero, zero_add, add_zero, sub_self]
  have hcoeff := hσ f g hfg 0 1
  have hf0 : f.coeff 0 = e := by
    simp only [f, TauCeti.OreExtension.coeff_sub, TauCeti.OreExtension.coeff_monomial]
    simp
  have hg1 : g.coeff 1 = w := by
    simp only [g, TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_monomial]
    simp
  rw [hf0, hg1, hew] at hcoeff
  exact hcoeff

/-- Over a `σ`-Armendariz endomorphism `σ : R →+* R`, every idempotent in `R[X; σ]` is constant
(`p = C (p.coeff 0)`). -/
theorem IsSkewArmendariz.isIdempotentElem_eq_C {σ : R →+* R} (hσ : IsSkewArmendariz σ)
    {p : TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom)}
    (hp : IsIdempotentElem p) : p = TauCeti.OreExtension.C (p.coeff 0) := by
  have : Ring.IsIdempotentCentral R := hσ.isIdempotentCentral
  have he : IsIdempotentElem (p.coeff 0) := by
    rw [IsIdempotentElem, ← PaperLib.OreExtension.coeff_mul_zero_derivation_zero, hp.eq]
  exact PaperLib.OreExtension.isIdempotentElem_eq_C_of_central_fixed he
    (Ring.IsIdempotentCentral.mem_subring_center he) (hσ.map_idempotent he) hp rfl

end IsSkewArmendarizStructure

end PaperLib.RingHom

namespace PaperLib.SkewPolynomial

/-- Over a ring `R` with `[MulSemiringAction (Multiplicative ℕ) R]`, if `SkewPolynomial.φ` is
`σ`-Armendariz, then every idempotent `p : SkewPolynomial R` is constant
(`p = SkewPolynomial.C (p.coeff 0)`). -/
theorem isIdempotentElem_eq_C {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
    (hφ : PaperLib.RingHom.IsSkewArmendariz (_root_.SkewPolynomial.φ (R := R)))
    {p : _root_.SkewPolynomial R} (hp : IsIdempotentElem p) :
    p = _root_.SkewPolynomial.C (p.coeff 0) := by
  have hσ_eq :
      ∀ a : R, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a =
        (_root_.SkewPolynomial.φ (R := R)).toIntAlgHom a := fun _ ↦ rfl
  let equiv := TauCeti.OreExtension.skewPolynomialEquiv hσ_eq
  have hq : equiv.symm p = TauCeti.OreExtension.C ((equiv.symm p).coeff 0) :=
    hφ.isIdempotentElem_eq_C (hp.map equiv.symm)
  dsimp only [equiv] at hq
  rw [TauCeti.OreExtension.coeff_skewPolynomialEquiv_symm hσ_eq] at hq
  have hp_eq := congr_arg (TauCeti.OreExtension.skewPolynomialEquiv hσ_eq) hq
  rw [RingEquiv.apply_symm_apply, TauCeti.OreExtension.skewPolynomialEquiv_C hσ_eq] at hp_eq
  exact hp_eq

end PaperLib.SkewPolynomial

namespace PaperLib.RingHom

/-- Over a `σ`-Armendariz endomorphism `σ : R →+* R`, the pure-twist Ore extension `R[X; σ]` is
abelian (`Ring.IsIdempotentCentral`). -/
theorem IsSkewArmendariz.isIdempotentCentral_oreExtension {R : Type*} [Ring R] {σ : R →+* R}
    (hσ : IsSkewArmendariz σ) :
    Ring.IsIdempotentCentral
      (TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom)) := by
  have : Ring.IsIdempotentCentral R := hσ.isIdempotentCentral
  refine ⟨fun {p} hp ↦ Subsemiring.mem_center_iff.mpr fun q ↦ ?_⟩
  have he : IsIdempotentElem (p.coeff 0) := by
    rw [IsIdempotentElem, ← PaperLib.OreExtension.coeff_mul_zero_derivation_zero, hp.eq]
  have hpC : p = TauCeti.OreExtension.C (p.coeff 0) := hσ.isIdempotentElem_eq_C hp
  have hfix : σ (p.coeff 0) = p.coeff 0 := hσ.map_idempotent he
  have hcent : ∀ r : R, r * p.coeff 0 = p.coeff 0 * r := fun r ↦
    (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he r).symm.eq
  rw [hpC]
  induction q using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add n a q _ _ ih =>
    rw [add_mul, mul_add, ih]
    congr 1
    rw [← TauCeti.OreExtension.monomial_zero_left,
      TauCeti.OreExtension.monomial_mul_monomial_zero,
      TauCeti.OreExtension.monomial_mul_monomial_zero,
      zero_add, add_zero, Function.iterate_zero_apply, toIntAlgHom_iterate,
      Function.iterate_fixed hfix n, hcent a]

end PaperLib.RingHom

namespace PaperLib.SkewPolynomial

/-- Over a ring `R` with `[MulSemiringAction (Multiplicative ℕ) R]`, if `SkewPolynomial.φ` is
`σ`-Armendariz, then `SkewPolynomial R` is abelian (`Ring.IsIdempotentCentral`). -/
theorem isIdempotentCentral {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]
    (hφ : PaperLib.RingHom.IsSkewArmendariz (_root_.SkewPolynomial.φ (R := R))) :
    Ring.IsIdempotentCentral (_root_.SkewPolynomial R) :=
  (TauCeti.OreExtension.skewPolynomialEquiv
    (σ := (_root_.SkewPolynomial.φ (R := R)).toIntAlgHom) fun _ ↦ rfl).isIdempotentCentral_iff.mp
    hφ.isIdempotentCentral_oreExtension

end PaperLib.SkewPolynomial

namespace PaperLib.RingHom

section Reversibility

variable {R : Type*} [Ring R]

/-- **Hong--Kim--Kwak / Kim--Kim--Kwak--Lee--Marubayashi Theorem**: every rigid ring endomorphism
`σ : R →+* R` is `σ`-Armendariz. -/
theorem IsRigid.isSkewArmendariz {σ : R →+* R} (hσ : IsRigid σ) : IsSkewArmendariz σ := by
  have hred : IsReduced R := hσ.isReduced
  intro p q hpq i
  induction i using Nat.strong_induction_on with
  | ind i ihi =>
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ihj =>
      have hcoeff :
          ∑ x ∈ Finset.antidiagonal (i + j), p.coeff x.1 * σ^[x.1] (q.coeff x.2) = 0 := by
        simpa only [TauCeti.OreExtension.coeff_mul_zero_derivation,
          TauCeti.OreExtension.coeff_zero, toIntAlgHom_iterate] using
          congr_arg (fun r ↦ r.coeff (i + j)) hpq
      have hmul :
          (∑ x ∈ Finset.antidiagonal (i + j), p.coeff x.1 * σ^[x.1] (q.coeff x.2)) * p.coeff i =
            0 := by
        rw [hcoeff, zero_mul]
      rw [Finset.sum_mul, Finset.sum_eq_single (i, j)] at hmul
      · have hsq : (p.coeff i * σ^[i] (q.coeff j)) ^ 2 = 0 := by
          rw [sq, ← mul_assoc, hmul, zero_mul]
        exact (hσ.mul_iterate_eq_zero_iff i).mp (hred.eq_zero _ ⟨2, hsq⟩)
      · intro x hx hne
        have hsum : x.1 + x.2 = i + j := Finset.mem_antidiagonal.mp hx
        rcases lt_trichotomy x.1 i with hlt | heq | hgt
        · rw [(hσ.mul_iterate_eq_zero_iff x.1).mpr (ihi x.1 hlt x.2), zero_mul]
        · exfalso; exact hne (Prod.ext heq (by omega))
        · have hba : σ^[x.1] (q.coeff x.2) * p.coeff i = 0 :=
            Ring.IsReversible.mul_zero_comm
              ((hσ.mul_iterate_eq_zero_iff x.1).mpr (ihj x.2 (by omega)))
          rw [mul_assoc, hba, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : (i, j).1 + (i, j).2 = i + j)) hmem

/-- **Pourtaherian--Rakhimov Zero-Product Twisting Lemma**: over a reversible ring `R`, if
`σ : R →+* R` is `σ`-Armendariz and `a * b = 0`, then `b * σ a = 0`. -/
theorem IsSkewArmendariz.mul_map_eq_zero_of_mul_eq_zero [Ring.IsReversible R] {σ : R →+* R}
    (hσ : IsSkewArmendariz σ) {a b : R} (hab : a * b = 0) : b * σ a = 0 :=
  Ring.IsReversible.mul_zero_comm (hσ.map_mul_eq_zero_of_mul_eq_zero hab)

/-- Iterated Pourtaherian--Rakhimov twisting: over a reversible ring `R`, if `σ : R →+* R` is
`σ`-Armendariz and `a * b = 0`, then `b * σ^[k] a = 0` for every `k : ℕ`. -/
theorem IsSkewArmendariz.mul_iterate_eq_zero_of_mul_eq_zero [Ring.IsReversible R] {σ : R →+* R}
    (hσ : IsSkewArmendariz σ) (k : ℕ) {a b : R} (hab : a * b = 0) : b * σ^[k] a = 0 := by
  induction k with
  | zero => exact Ring.IsReversible.mul_zero_comm hab
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hσ.mul_map_eq_zero_of_mul_eq_zero (Ring.IsReversible.mul_zero_comm ih)

/-- **Pourtaherian--Rakhimov Reversibility Theorem** (for `TauCeti.OreExtension`): if `R` is a
reversible ring and `σ : R →+* R` is `σ`-Armendariz, then the pure-twist Ore extension
`TauCeti.OreExtension σ.toIntAlgHom 0` is reversible. -/
theorem IsSkewArmendariz.isReversible_oreExtension [Ring.IsReversible R] {σ : R →+* R}
    (hσ : IsSkewArmendariz σ) :
    Ring.IsReversible
      (TauCeti.OreExtension σ.toIntAlgHom (0 : TauCeti.SigmaDerivation σ.toIntAlgHom)) where
  mul_zero_comm {p q} hpq := by
    ext n
    rw [TauCeti.OreExtension.coeff_mul_zero_derivation, TauCeti.OreExtension.coeff_zero]
    exact Finset.sum_eq_zero fun x _ ↦
      hσ.mul_iterate_eq_zero_of_mul_eq_zero x.1 (hσ p q hpq x.2 x.1)

end Reversibility

end PaperLib.RingHom

namespace PaperLib.SkewPolynomial

/-- **Pourtaherian--Rakhimov Reversibility Theorem** (for `SkewPolynomial`): if `R` is a reversible
ring with `[MulSemiringAction (Multiplicative ℕ) R]` whose twist `SkewPolynomial.φ` is
`σ`-Armendariz, then `SkewPolynomial R` is reversible. -/
theorem isReversible {R : Type*} [Ring R] [Ring.IsReversible R]
    [MulSemiringAction (Multiplicative ℕ) R]
    (hφ : PaperLib.RingHom.IsSkewArmendariz (_root_.SkewPolynomial.φ (R := R))) :
    Ring.IsReversible (_root_.SkewPolynomial R) :=
  (TauCeti.OreExtension.skewPolynomialEquiv
    (σ := (_root_.SkewPolynomial.φ (R := R)).toIntAlgHom) fun _ ↦ rfl).isReversible_iff.mp
    hφ.isReversible_oreExtension

end PaperLib.SkewPolynomial

/-! ### 4. Concrete `[Nontrivial]` Separation and Sharpness Witnesses -/

namespace PaperLib.RingHom

section Witnesses

/-- The identity endomorphism on `ℤ` is rigid. -/
theorem isRigid_id_int : IsRigid (_root_.RingHom.id ℤ) :=
  isRigid_id_iff_isReduced.mpr inferInstance

/-- The identity endomorphism on `ℤ` is `σ`-Armendariz. -/
theorem isSkewArmendariz_id_int : IsSkewArmendariz (_root_.RingHom.id ℤ) :=
  isRigid_id_int.isSkewArmendariz

/-- Strictness of `IsRigid → IsSkewArmendariz`: on the nontrivial commutative ring `DualNumber ℤ`,
`RingHom.id (DualNumber ℤ)` is `σ`-Armendariz yet not rigid. -/
theorem isSkewArmendariz_and_not_isRigid_id_dualNumber_int :
    IsSkewArmendariz (_root_.RingHom.id (DualNumber ℤ)) ∧
      ¬ IsRigid (_root_.RingHom.id (DualNumber ℤ)) :=
  ⟨isSkewArmendariz_id_iff.mpr inferInstance,
    mt isRigid_id_iff_isReduced.mp DualNumber.not_isReduced_int⟩

/-- The coordinate-swap automorphism `(a, b) ↦ (b, a)` on `ℤ × ℤ` is not `σ`-Armendariz (it moves
the idempotent `(1, 0)` to `(0, 1)`). -/
theorem not_isSkewArmendariz_prodComm_int :
    ¬ IsSkewArmendariz (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom := fun h ↦ by
  have he : IsIdempotentElem ((1, 0) : ℤ × ℤ) := Prod.ext (mul_one 1) (mul_zero 0)
  have hfix := h.map_idempotent he
  exact zero_ne_one (congr_arg Prod.fst hfix)

/-- The coordinate-swap automorphism `(a, b) ↦ (b, a)` on `ℤ × ℤ` is not rigid. -/
theorem not_isRigid_prodComm_int :
    ¬ IsRigid (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom :=
  fun h ↦ not_isSkewArmendariz_prodComm_int h.isSkewArmendariz

/-- In contrast with the swap automorphism on `ℤ × ℤ`, the product identity endomorphism
`(RingHom.id ℤ).prodMap (RingHom.id ℤ)` on `ℤ × ℤ` is rigid (and hence `σ`-Armendariz). -/
theorem isRigid_prodMap_id_int :
    IsRigid ((_root_.RingHom.id ℤ).prodMap (_root_.RingHom.id ℤ)) :=
  isRigid_id_int.prodMap isRigid_id_int

end Witnesses

end PaperLib.RingHom

namespace PaperLib.OreExtension

open TauCeti TauCeti.OreExtension

/-- Sharpness of the `σ`-fixedness hypothesis in
`PaperLib.OreExtension.isIdempotentElem_eq_C_of_central_fixed`: on `ℤ × ℤ` with the swap
automorphism `τ(a, b) = (b, a)`, the central idempotent `e = (1, 0)` lifts to the nonconstant
idempotent `p = C (1, 0) + monomial 1 (1, 0)` in `OreExtension τ.toIntAlgHom 0`. -/
theorem exists_nonconstant_idempotent_of_central_not_fixed_prodComm_int :
    let τ : (ℤ × ℤ) →+* (ℤ × ℤ) := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom
    let e : ℤ × ℤ := (1, 0)
    ∃ p : OreExtension τ.toIntAlgHom (0 : TauCeti.SigmaDerivation τ.toIntAlgHom),
      IsIdempotentElem e ∧ e ∈ Subring.center (ℤ × ℤ) ∧ τ e ≠ e ∧
        IsIdempotentElem p ∧ p.coeff 0 = e ∧ p ≠ C e := by
  intro τ e
  let p : OreExtension τ.toIntAlgHom (0 : TauCeti.SigmaDerivation τ.toIntAlgHom) :=
    monomial 0 e + monomial 1 e
  have he : IsIdempotentElem e := Prod.ext (mul_one 1) (mul_zero 0)
  have heτe : e * τ e = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem]
    dsimp only [p]
    rw [add_mul, mul_add, mul_add,
      monomial_mul_monomial_zero, monomial_mul_monomial_zero,
      monomial_mul_monomial_zero, monomial_mul_monomial_zero]
    have h00 : e * (τ.toIntAlgHom : (ℤ × ℤ) → (ℤ × ℤ))^[0] e = e := he.eq
    have h10 : e * (τ.toIntAlgHom : (ℤ × ℤ) → (ℤ × ℤ))^[1] e = 0 := heτe
    rw [h00, h10, map_zero, map_zero, zero_add, add_zero, add_zero]
  refine ⟨p, he, Subring.mem_center_iff.mpr fun g ↦ mul_comm g e,
    fun h ↦ zero_ne_one (congr_arg Prod.fst h), hp, by simp [p], fun h ↦ ?_⟩
  have h1 := congr_arg (fun q ↦ q.coeff 1) h
  simp only [p, coeff_add, coeff_monomial, coeff_C] at h1
  exact one_ne_zero (congr_arg Prod.fst h1)

end PaperLib.OreExtension
