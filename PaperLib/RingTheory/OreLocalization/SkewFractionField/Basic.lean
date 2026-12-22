module

public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import PaperLib.RingTheory.OreLocalization.SkewPolynomial.Basic
public import Mathlib.Algebra.Field.Opposite
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.Algebra.OreExtension.RightCoeff

import PaperLib.RingTheory.OreLocalization.SkewPolynomial.HilbertBasis
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Skew Polynomial Rings and Skew Fields of Fractions

Given an associative unital ring $R$ and a ring automorphism $\theta : R \simeq+* R$, the skew
polynomial ring $\mathcal{R} = R[X; \theta]$ (with zero derivation) consists of left-coefficient
polynomials $\sum_{i \ge 0} a_i X^i$ subject to the commutation law $X a = \theta(a) X$. When $R$
is a left and right Noetherian domain (in particular, any division ring or field), $\mathcal{R}$ is
both a left and right Noetherian domain and hence a simultaneous left and right Ore domain,
admitting a canonical Goldie division ring of fractions $\mathcal{Q} = R(X; \theta)$ together with
a canonically isomorphic right fraction field.

## Main declarations

* `PaperLib.RingEquiv.toIntAlgHom`, `PaperLib.RingEquiv.opSymm`: $\mathbb{Z}$-algebra endomorphism
  and opposite-ring inverse-twist automorphism attached to `θ : R ≃+* R`.
* `PaperLib.SkewPolynomialRing`: left-coefficient skew polynomial ring $R[X; \theta]$ realized as
  `TauCeti.OreExtension (PaperLib.RingEquiv.toIntAlgHom θ) 0`, with constants
  `PaperLib.SkewPolynomialRing.C`, indeterminate `PaperLib.SkewPolynomialRing.X`, commutation
  `PaperLib.SkewPolynomialRing.X_mul_C`, twisted Cauchy product formula
  `PaperLib.SkewPolynomialRing.coeff_mul`, Mathlib bridge
  `PaperLib.SkewPolynomialRing.equivMathlibSkewPolynomial`, opposite ring equivalence
  `PaperLib.SkewPolynomialRing.opRingEquiv`, left and right Noetherianity, domain structure, and
  left/right Ore conditions on regular elements.
* `PaperLib.SkewFractionField`: Goldie division ring of fractions
  $R(X; \theta) = \mathrm{GoldieQuotient}(R[X; \theta])$ with `DivisionRing` structure, canonical
  embeddings `PaperLib.SkewFractionField.ofPoly` and `PaperLib.SkewFractionField.ofCoeff`,
  indeterminate `PaperLib.SkewFractionField.D`, simultaneous left and right Ore localizations
  `PaperLib.SkewFractionField.isLeftOreLocalization_ofPoly` and
  `PaperLib.SkewFractionField.isRightOreLocalization_ofPoly`, and common left/right denominator
  clearing for vectors and matrices.
* `PaperLib.RightSkewFractionField`, `PaperLib.RightSkewFractionField.equivSkewFractionField`:
  canonical skew field of right fractions and its ring isomorphism onto
  `PaperLib.SkewFractionField R θ` fixing $R[X; \theta]$.
* `PaperLib.gf4FrobeniusEquiv`, `PaperLib.exists_noncomm_skewPolynomialRing`,
  `PaperLib.exists_noncomm_skewFractionField`: concrete non-vacuity witnesses over
  $\mathbb{F}_{2^2}$ with the Frobenius automorphism $a \mapsto a^2$.

## References

* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Encyclopedia of Mathematics and Its
  Applications, Cambridge University Press, 1995.
* T. Y. Lam, *A First Course in Noncommutative Rings*, Graduate Texts in Mathematics **131**,
  Springer-Verlag, New York, 1991. DOI `10.1007/978-1-4684-0406-7`.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics **30**, American Mathematical Society, 2001. DOI `10.1090/gsm/030`.
* Ø. Ore, *Theory of Non-Commutative Polynomials*, Annals of Mathematics **34** (1933), 480–508.
  DOI `10.2307/1968173`.
* Vladimir Sidorenko, Wenhui Li, Onur Günlü, Gerhard Kramer, *On Skew Convolutional and Trellis
  Codes*, arXiv:2102.01510 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open MulOpposite
open scoped nonZeroDivisors

namespace RingEquiv

variable {R : Type*} [Ring R]

/-- View a ring automorphism `θ : R ≃+* R` as a `ℤ`-algebra endomorphism `R →ₐ[ℤ] R`. -/
@[expose] def toIntAlgHom (θ : R ≃+* R) : R →ₐ[ℤ] R where
  toRingHom := θ.toRingHom
  commutes' n := map_intCast θ.toRingHom n

/-- Unfolded evaluation of `PaperLib.RingEquiv.toIntAlgHom`. -/
@[simp, grind =]
theorem toIntAlgHom_apply (θ : R ≃+* R) (a : R) : toIntAlgHom θ a = θ a := rfl

/-- The ring automorphism `Rᵐᵒᵖ ≃+* Rᵐᵒᵖ` sending `op a` to `op (θ.symm a)`. -/
@[expose] def opSymm (θ : R ≃+* R) : Rᵐᵒᵖ ≃+* Rᵐᵒᵖ where
  toFun x := op (θ.symm x.unop)
  invFun y := op (θ y.unop)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by simp [op_mul]
  map_add' x y := by simp [op_add]

/-- Evaluation of `PaperLib.RingEquiv.opSymm` on `MulOpposite.op a`. -/
@[simp, grind =]
theorem opSymm_op (θ : R ≃+* R) (a : R) : opSymm θ (op a) = op (θ.symm a) := rfl

/-- Evaluation of `(PaperLib.RingEquiv.opSymm θ).symm` on `MulOpposite.op b`. -/
@[simp, grind =]
theorem opSymm_symm_op (θ : R ≃+* R) (b : R) : (opSymm θ).symm (op b) = op (θ b) := rfl

/-- Iterated application of a ring automorphism `θ ^ (n + 1)` at `a`. -/
@[simp, grind =]
theorem pow_succ_apply (θ : R ≃+* R) (n : ℕ) (a : R) :
    (θ ^ (n + 1)) a = θ ((θ ^ n) a) := by
  rw [pow_succ']
  exact _root_.RingEquiv.trans_apply (θ ^ n) θ a

end RingEquiv

/-! ### Skew polynomial rings $R[X; \theta]$ -/

/-- The left-coefficient skew polynomial ring $R[X; \theta]$ (with zero derivation) associated to
a ring $R$ and a ring automorphism $\theta : R \simeq+* R$, satisfying $X a = \theta(a) X$. -/
abbrev SkewPolynomialRing (R : Type*) [Ring R] (θ : R ≃+* R) : Type _ :=
  TauCeti.OreExtension (RingEquiv.toIntAlgHom θ) 0

namespace SkewPolynomialRing

section Ring

variable {R : Type*} [Ring R] {θ : R ≃+* R}

/-- Canonical constant embedding $R \to+* R[X; \theta]$. -/
@[expose] noncomputable def C : R →+* SkewPolynomialRing R θ :=
  TauCeti.OreExtension.CRingHom

/-- The skew polynomial indeterminate $X \in R[X; \theta]$. -/
@[expose] noncomputable def X : SkewPolynomialRing R θ :=
  TauCeti.OreExtension.X

/-- The left-coefficient monomial $a X^n \in R[X; \theta]$. -/
@[expose] noncomputable def monomial (n : ℕ) (a : R) : SkewPolynomialRing R θ :=
  TauCeti.OreExtension.monomial n a

/-- The $n$-th left coefficient of $p \in R[X; \theta]$. -/
@[expose] noncomputable def coeff (p : SkewPolynomialRing R θ) (n : ℕ) : R :=
  TauCeti.OreExtension.coeff p n

/-- The natural degree of $p \in R[X; \theta]$ (with $\mathrm{natDegree}(0) = 0$). -/
@[expose] noncomputable def natDegree (p : SkewPolynomialRing R θ) : ℕ :=
  TauCeti.OreExtension.natDegree p

/-- The leading left coefficient of $p \in R[X; \theta]$. -/
@[expose] noncomputable def leadingCoeff (p : SkewPolynomialRing R θ) : R :=
  TauCeti.OreExtension.leadingCoeff p

/-- Unfolded definition of `PaperLib.SkewPolynomialRing.C`. -/
theorem C_def :
    (C (R := R) (θ := θ) : R →+* SkewPolynomialRing R θ) =
      TauCeti.OreExtension.CRingHom :=
  rfl

/-- Unfolded definition of `PaperLib.SkewPolynomialRing.X`. -/
theorem X_def : (X : SkewPolynomialRing R θ) = TauCeti.OreExtension.X := rfl

/-- Unfolded definition of `PaperLib.SkewPolynomialRing.monomial`. -/
theorem monomial_def (n : ℕ) (a : R) :
    (monomial n a : SkewPolynomialRing R θ) = TauCeti.OreExtension.monomial n a :=
  rfl

/-- Unfolded definition of `PaperLib.SkewPolynomialRing.coeff`. -/
theorem coeff_def (p : SkewPolynomialRing R θ) (n : ℕ) :
    p.coeff n = TauCeti.OreExtension.coeff p n :=
  rfl

/-- Unfolded definition of `PaperLib.SkewPolynomialRing.natDegree`. -/
theorem natDegree_def (p : SkewPolynomialRing R θ) :
    p.natDegree = TauCeti.OreExtension.natDegree p :=
  rfl

/-- Unfolded definition of `PaperLib.SkewPolynomialRing.leadingCoeff`. -/
theorem leadingCoeff_def (p : SkewPolynomialRing R θ) :
    p.leadingCoeff = TauCeti.OreExtension.leadingCoeff p :=
  rfl

/-- Two skew polynomials are equal when all their left coefficients agree. -/
@[ext]
theorem ext {p q : SkewPolynomialRing R θ} (h : ∀ n, p.coeff n = q.coeff n) : p = q :=
  TauCeti.OreExtension.ext h

@[simp, grind =]
theorem coeff_zero (n : ℕ) : (0 : SkewPolynomialRing R θ).coeff n = 0 :=
  TauCeti.OreExtension.coeff_zero n

@[simp, grind =]
theorem coeff_add (p q : SkewPolynomialRing R θ) (n : ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n :=
  TauCeti.OreExtension.coeff_add p q n

@[simp, grind =]
theorem coeff_neg (p : SkewPolynomialRing R θ) (n : ℕ) : (-p).coeff n = -p.coeff n :=
  TauCeti.OreExtension.coeff_neg p n

@[simp, grind =]
theorem coeff_sub (p q : SkewPolynomialRing R θ) (n : ℕ) :
    (p - q).coeff n = p.coeff n - q.coeff n :=
  TauCeti.OreExtension.coeff_sub p q n

@[simp, grind =]
theorem coeff_monomial (m : ℕ) (a : R) (n : ℕ) :
    (monomial m a : SkewPolynomialRing R θ).coeff n = if m = n then a else 0 :=
  TauCeti.OreExtension.coeff_monomial m a n

@[simp, grind =]
theorem coeff_C (a : R) (n : ℕ) :
    (C a : SkewPolynomialRing R θ).coeff n = if n = 0 then a else 0 := by
  change TauCeti.OreExtension.coeff (TauCeti.OreExtension.CRingHom a) n = _
  rw [TauCeti.OreExtension.CRingHom_eq_C]
  exact TauCeti.OreExtension.coeff_C a n

@[simp, grind =]
theorem coeff_X (n : ℕ) :
    (X : SkewPolynomialRing R θ).coeff n = if n = 1 then 1 else 0 :=
  TauCeti.OreExtension.coeff_X n

@[simp, grind =]
theorem coeff_C_mul (a : R) (p : SkewPolynomialRing R θ) (n : ℕ) :
    (C a * p).coeff n = a * p.coeff n := by
  change TauCeti.OreExtension.coeff (TauCeti.OreExtension.CRingHom a * p) n = _
  rw [TauCeti.OreExtension.CRingHom_eq_C]
  exact TauCeti.OreExtension.coeff_C_mul a p n

@[simp, grind =]
theorem C_mul_X_pow (a : R) (n : ℕ) :
    (C a : SkewPolynomialRing R θ) * X ^ n = monomial n a := by
  change TauCeti.OreExtension.CRingHom a * TauCeti.OreExtension.X ^ n =
    TauCeti.OreExtension.monomial n a
  rw [TauCeti.OreExtension.CRingHom_eq_C]
  exact TauCeti.OreExtension.C_mul_X_pow_eq_monomial a n

/-- Defining skew commutation relation $X C(a) = C(\theta(a)) X$ in $R[X; \theta]$. -/
theorem X_mul_C (a : R) : (X : SkewPolynomialRing R θ) * C a = C (θ a) * X := by
  change TauCeti.OreExtension.X * TauCeti.OreExtension.CRingHom a =
    TauCeti.OreExtension.CRingHom (θ a) * TauCeti.OreExtension.X
  rw [TauCeti.OreExtension.CRingHom_eq_C, TauCeti.OreExtension.CRingHom_eq_C,
    TauCeti.OreExtension.X_mul_C]
  simp

/-- Iterated skew commutation relation $X^n C(a) = C(\theta^n(a)) X^n$ in $R[X; \theta]$. -/
theorem X_pow_mul_C (n : ℕ) (a : R) :
    (X : SkewPolynomialRing R θ) ^ n * C a = C ((θ ^ n) a) * X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, X_mul_C, mul_assoc, ← pow_succ',
      RingEquiv.pow_succ_apply]

private lemma coeff_X_pow_mul (i : ℕ) (q : SkewPolynomialRing R θ) (k : ℕ) :
    ((X : SkewPolynomialRing R θ) ^ i * q).coeff k =
      if i ≤ k then (θ ^ i) (q.coeff (k - i)) else 0 := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    cases k with
    | zero =>
      rw [pow_succ', mul_assoc]
      exact (TauCeti.OreExtension.coeff_X_mul_zero
        (σ := RingEquiv.toIntAlgHom θ) (δ := 0) (X ^ i * q)).trans (by simp)
    | succ k =>
      rw [pow_succ', mul_assoc]
      have hs := TauCeti.OreExtension.coeff_X_mul_succ
        (σ := RingEquiv.toIntAlgHom θ) (δ := 0) (X ^ i * q) k
      change TauCeti.OreExtension.coeff (TauCeti.OreExtension.X * (X ^ i * q)) (k + 1) = _
      rw [hs]
      change θ ((X ^ i * q).coeff k) + 0 = _
      rw [add_zero, ih k]
      by_cases hik : i ≤ k
      · have hik' : i + 1 ≤ k + 1 := Nat.succ_le_succ hik
        simp [hik, hik', Nat.succ_sub_succ]
      · have hik' : ¬ (i + 1 ≤ k + 1) := by omega
        simp [hik, hik']

private lemma coeff_monomial_mul (i : ℕ) (a : R) (q : SkewPolynomialRing R θ) (k : ℕ) :
    ((monomial i a : SkewPolynomialRing R θ) * q).coeff k =
      if i ≤ k then a * (θ ^ i) (q.coeff (k - i)) else 0 := by
  rw [← C_mul_X_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul]
  split_ifs <;> simp

/-- Exact twisted Cauchy product formula for left coefficients in $R[X; \theta]$:
$(p q)_k = \sum_{i = 0}^k p_i \, \theta^i(q_{k - i})$. -/
theorem coeff_mul (p q : SkewPolynomialRing R θ) (k : ℕ) :
    (p * q).coeff k =
      ∑ i ∈ Finset.range (k + 1), p.coeff i * (θ ^ i) (q.coeff (k - i)) := by
  let N := max p.natDegree k + 1
  have hp_eq : p = ∑ i ∈ Finset.range N, monomial i (p.coeff i) := by
    ext m
    change TauCeti.OreExtension.coeff p m =
      TauCeti.OreExtension.coeff (∑ i ∈ Finset.range N, monomial i (p.coeff i)) m
    rw [TauCeti.OreExtension.finsetSum_coeff]
    by_cases hm : m < N
    · rw [Finset.sum_eq_single m]
      · change p.coeff m = (monomial m (p.coeff m)).coeff m
        simp
      · intro j _ hjm
        change (monomial j (p.coeff j)).coeff m = 0
        simp [hjm]
      · intro hm'
        exact (hm' (Finset.mem_range.mpr hm)).elim
    · have hm_deg : p.natDegree < m := by omega
      have hzero : TauCeti.OreExtension.coeff p m = 0 :=
        TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hm_deg
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjN : j < N := Finset.mem_range.mp hj
      change (monomial j (p.coeff j)).coeff m = 0
      simp [show j ≠ m by omega]
  have hsum_coeff :
      (p * q).coeff k =
        ∑ i ∈ Finset.range N, (monomial i (p.coeff i) * q).coeff k := by
    conv_lhs => rw [hp_eq, Finset.sum_mul]
    change TauCeti.OreExtension.coeff
      (∑ i ∈ Finset.range N, monomial i (p.coeff i) * q) k = _
    rw [TauCeti.OreExtension.finsetSum_coeff]
    rfl
  rw [hsum_coeff]
  have hterm :
      (∑ i ∈ Finset.range N, (monomial i (p.coeff i) * q).coeff k) =
        ∑ i ∈ Finset.range N,
          if i ≤ k then p.coeff i * (θ ^ i) (q.coeff (k - i)) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact coeff_monomial_mul i (p.coeff i) q k
  rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Truncated twisted Cauchy product formula when $\mathrm{natDegree}(p) \le \mu$. -/
theorem coeff_mul_of_natDegree_le {p q : SkewPolynomialRing R θ} {μ : ℕ}
    (hp : p.natDegree ≤ μ) (k : ℕ) :
    (p * q).coeff k =
      ∑ i ∈ Finset.range (min k μ + 1), p.coeff i * (θ ^ i) (q.coeff (k - i)) := by
  rw [coeff_mul]
  refine (Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left k μ))) fun i hi hnot ↦ ?_).symm
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have himin : ¬ (i ≤ min k μ) := fun h ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  have hlt : p.natDegree < i := by omega
  have hpi : p.coeff i = 0 := TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hlt
  rw [hpi, zero_mul]

/-- Canonical ring isomorphism from `PaperLib.SkewPolynomialRing R θ` to Mathlib's
`SkewPolynomial R` equipped with the `Multiplicative ℕ`-action induced by `θ`. -/
noncomputable def equivMathlibSkewPolynomial :
    let _ := θ.toRingHom.powersMulSemiringAction
    SkewPolynomialRing R θ ≃+* SkewPolynomial R :=
  let _ := θ.toRingHom.powersMulSemiringAction
  TauCeti.OreExtension.skewPolynomialEquiv fun a ↦
    RingHom.powersMulSemiringAction_smul θ.toRingHom 1 a

/-- Hilbert basis theorem: if `R` is a left Noetherian ring and `θ : R ≃+* R` is a ring
automorphism, then `PaperLib.SkewPolynomialRing R θ` is a left Noetherian ring. -/
instance instIsNoetherianRing [IsNoetherianRing R] :
    IsNoetherianRing (SkewPolynomialRing R θ) := by
  let _ := θ.toRingHom.powersMulSemiringAction
  have hsurj : Function.Surjective (SkewPolynomial.φ (R := R)) := by
    intro b
    refine ⟨θ.symm b, ?_⟩
    change (Multiplicative.ofAdd 1 : Multiplicative ℕ) • θ.symm b = b
    rw [RingHom.powersMulSemiringAction_smul]
    simp
  have hnoeth : IsNoetherianRing (SkewPolynomial R) :=
    SkewPolynomial.isNoetherianRing_of_surjective_phi hsurj
  exact isNoetherianRing_of_ringEquiv (SkewPolynomial R) equivMathlibSkewPolynomial.symm

private noncomputable def toOpHom :
    SkewPolynomialRing R θ →+* (SkewPolynomialRing Rᵐᵒᵖ (RingEquiv.opSymm θ))ᵐᵒᵖ :=
  TauCeti.OreExtension.lift
    { toFun := fun a ↦ op (C (op a))
      map_zero' := by simp
      map_one' := by simp
      map_add' := fun a b ↦ by simp [op_add]
      map_mul' := fun a b ↦ by simp [op_mul] }
    (op X)
    fun a ↦ by
      simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, RingEquiv.toIntAlgHom_apply]
      rw [← op_mul, ← op_mul]
      congr 1
      have hcomm :
          (X : SkewPolynomialRing Rᵐᵒᵖ (RingEquiv.opSymm θ)) * C (op (θ a)) = C (op a) * X := by
        rw [X_mul_C, RingEquiv.opSymm_op, θ.symm_apply_apply]
      exact hcomm.symm

private noncomputable def invToOpHom :
    SkewPolynomialRing Rᵐᵒᵖ (RingEquiv.opSymm θ) →+* (SkewPolynomialRing R θ)ᵐᵒᵖ :=
  TauCeti.OreExtension.lift
    { toFun := fun u ↦ op (C u.unop)
      map_zero' := by simp
      map_one' := by simp
      map_add' := fun u v ↦ by simp [op_add]
      map_mul' := fun u v ↦ by simp [op_mul] }
    (op X)
    fun u ↦ by
      simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, RingEquiv.toIntAlgHom_apply]
      rw [← op_mul, ← op_mul]
      congr 1
      have hcomm : (X : SkewPolynomialRing R θ) * C (θ.symm u.unop) = C u.unop * X := by
        rw [X_mul_C, θ.apply_symm_apply]
      exact hcomm.symm

/-- Canonical ring isomorphism
`(PaperLib.SkewPolynomialRing R θ)ᵐᵒᵖ ≃+* PaperLib.SkewPolynomialRing Rᵐᵒᵖ (opSymm θ)`. -/
noncomputable def opRingEquiv :
    (SkewPolynomialRing R θ)ᵐᵒᵖ ≃+* SkewPolynomialRing Rᵐᵒᵖ (RingEquiv.opSymm θ) where
  toFun p := (toOpHom p.unop).unop
  invFun q := op (invToOpHom q).unop
  left_inv p := by
    obtain ⟨p⟩ := p
    change op (invToOpHom (toOpHom p).unop).unop = op p
    congr 1
    have hinv : invToOpHom (toOpHom p).unop = op p := by
      induction p using TauCeti.OreExtension.induction_on_mul with
      | C a =>
        rw [← TauCeti.OreExtension.CRingHom_eq_C]
        simp [toOpHom, invToOpHom, C_def]
      | X =>
        rw [← X_def]
        simp [toOpHom, invToOpHom, X_def]
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, unop_add, hp₁, hp₂, op_add]
      | mul p₁ p₂ hp₁ hp₂ =>
        simp only [map_mul, unop_mul, hp₁, hp₂, ← op_mul]
    rw [hinv, unop_op]
  right_inv q := by
    change (toOpHom (invToOpHom q).unop).unop = q
    have hinv : toOpHom (invToOpHom q).unop = op q := by
      induction q using TauCeti.OreExtension.induction_on_mul with
      | C u =>
        rw [← TauCeti.OreExtension.CRingHom_eq_C]
        simp [toOpHom, invToOpHom, C_def]
      | X =>
        rw [← X_def]
        simp [toOpHom, invToOpHom, X_def]
      | add q₁ q₂ hq₁ hq₂ => simp only [map_add, unop_add, hq₁, hq₂, op_add]
      | mul q₁ q₂ hq₁ hq₂ =>
        simp only [map_mul, unop_mul, hq₁, hq₂, ← op_mul]
    rw [hinv, unop_op]
  map_mul' p₁ p₂ := by simp
  map_add' p₁ p₂ := by simp

@[simp, grind =]
theorem opRingEquiv_op_C (a : R) :
    opRingEquiv (op (C a : SkewPolynomialRing R θ)) = C (op a) := by
  change unop (toOpHom (TauCeti.OreExtension.CRingHom a)) = C (op a)
  rw [TauCeti.OreExtension.CRingHom_eq_C, toOpHom, TauCeti.OreExtension.lift_C]
  rfl

@[simp, grind =]
theorem opRingEquiv_op_X :
    opRingEquiv (op (X : SkewPolynomialRing R θ)) = X := by
  change unop (toOpHom X) = X
  rw [X_def, toOpHom, TauCeti.OreExtension.lift_X]
  rfl

/-- When `Rᵐᵒᵖ` is left Noetherian, `(PaperLib.SkewPolynomialRing R θ)ᵐᵒᵖ` is left Noetherian. -/
instance instIsNoetherianRingOp [IsNoetherianRing Rᵐᵒᵖ] :
    IsNoetherianRing (SkewPolynomialRing R θ)ᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv
    (SkewPolynomialRing Rᵐᵒᵖ (RingEquiv.opSymm θ)) (opRingEquiv (R := R) (θ := θ)).symm

/-- When `Rᵐᵒᵖ` is left Noetherian, `PaperLib.SkewPolynomialRing R θ` is right Noetherian. -/
instance instIsNoetherianRight [IsNoetherianRing Rᵐᵒᵖ] :
    IsNoetherian (SkewPolynomialRing R θ)ᵐᵒᵖ (SkewPolynomialRing R θ) :=
  isNoetherianRing_mulOpposite_iff.mp inferInstance

/-- When `R` is a domain, `PaperLib.SkewPolynomialRing R θ` is a domain. -/
instance instIsDomain [IsDomain R] : IsDomain (SkewPolynomialRing R θ) :=
  TauCeti.OreExtension.isDomain θ.injective

/-- When `R` is a left Noetherian domain, `PaperLib.SkewPolynomialRing R θ` is a left Ore
domain. -/
instance instIsLeftOreDomain [IsDomain R] [IsNoetherianRing R] :
    IsLeftOreDomain (SkewPolynomialRing R θ) :=
  IsNoetherianRing.isLeftOreDomain

/-- Canonical `OreLocalization.OreSet` structure on `(PaperLib.SkewPolynomialRing R θ)⁰`. -/
noncomputable instance instOreSetNonZeroDivisors [IsDomain R] [IsNoetherianRing R] :
    OreLocalization.OreSet (SkewPolynomialRing R θ)⁰ :=
  oreSetOfIsNoetherianDomain

/-- Canonical `OreLocalization.OreSet` structure on `(PaperLib.SkewPolynomialRing R θ)ᵐᵒᵖ⁰`. -/
noncomputable instance instOreSetNonZeroDivisorsOp [IsDomain R] [IsNoetherianRing Rᵐᵒᵖ] :
    OreLocalization.OreSet (SkewPolynomialRing R θ)ᵐᵒᵖ⁰ :=
  oreSetOpOfIsRightNoetherianDomain

/-- When `R` is a domain and `Rᵐᵒᵖ` is left Noetherian, `(PaperLib.SkewPolynomialRing R θ)⁰`
satisfies the right Ore condition. -/
theorem satisfiesRightOre_nonZeroDivisors [IsDomain R] [IsNoetherianRing Rᵐᵒᵖ] :
    OreLocalization.SatisfiesRightOre (SkewPolynomialRing R θ)⁰ :=
  satisfiesRightOre_nonZeroDivisors_of_isRightNoetherianDomain

end Ring

end SkewPolynomialRing

/-! ### Skew fields of left and right fractions $R(X; \theta)$ -/

/-- The Goldie division ring of fractions $R(X; \theta) = \mathrm{GoldieQuotient}(R[X; \theta])$
associated to a left Noetherian domain $R$ and ring automorphism $\theta : R \simeq+* R$. -/
abbrev SkewFractionField (R : Type*) [Ring R] [IsDomain R] [IsNoetherianRing R]
    (θ : R ≃+* R) : Type _ :=
  GoldieQuotient (SkewPolynomialRing R θ)

namespace SkewFractionField

variable {R : Type*} [Ring R] [IsDomain R] [IsNoetherianRing R] {θ : R ≃+* R}

/-- Canonical ring embedding $R[X; \theta] \to+* R(X; \theta)$. -/
@[expose] noncomputable def ofPoly : SkewPolynomialRing R θ →+* SkewFractionField R θ :=
  OreLocalization.numeratorRingHom

/-- Canonical coefficient embedding $R \to+* R(X; \theta)$. -/
@[expose] noncomputable def ofCoeff : R →+* SkewFractionField R θ :=
  ofPoly.comp SkewPolynomialRing.C

/-- Canonical indeterminate $D \in R(X; \theta)$. -/
@[expose] noncomputable def D : SkewFractionField R θ :=
  ofPoly SkewPolynomialRing.X

/-- Unfolded definition of `PaperLib.SkewFractionField.ofPoly`. -/
theorem ofPoly_def :
    (ofPoly : SkewPolynomialRing R θ →+* SkewFractionField R θ) =
      OreLocalization.numeratorRingHom := rfl

/-- Unfolded definition of `PaperLib.SkewFractionField.ofCoeff`. -/
theorem ofCoeff_def :
    (ofCoeff : R →+* SkewFractionField R θ) = ofPoly.comp SkewPolynomialRing.C := rfl

/-- Unfolded definition of `PaperLib.SkewFractionField.D`. -/
theorem D_def : (D : SkewFractionField R θ) = ofPoly SkewPolynomialRing.X := rfl

/-- The canonical polynomial embedding `PaperLib.SkewFractionField.ofPoly` is injective. -/
theorem ofPoly_injective :
    Function.Injective (ofPoly : SkewPolynomialRing R θ →+* SkewFractionField R θ) :=
  GoldieQuotient.numeratorRingHom_injective

/-- The canonical coefficient embedding `PaperLib.SkewFractionField.ofCoeff` is injective. -/
theorem ofCoeff_injective : Function.Injective (ofCoeff : R →+* SkewFractionField R θ) :=
  ofPoly_injective.comp TauCeti.OreExtension.CRingHom_injective

@[simp, grind =]
theorem ofPoly_eq_zero_iff {p : SkewPolynomialRing R θ} :
    (ofPoly p : SkewFractionField R θ) = 0 ↔ p = 0 :=
  GoldieQuotient.numeratorRingHom_eq_zero_iff

@[simp, grind =]
theorem ofCoeff_eq_zero_iff {a : R} :
    (ofCoeff a : SkewFractionField R θ) = 0 ↔ a = 0 :=
  map_eq_zero_iff ofCoeff ofCoeff_injective

/-- The indeterminate `PaperLib.SkewFractionField.D` is nonzero. -/
@[simp]
theorem D_ne_zero : (D : SkewFractionField R θ) ≠ 0 := by
  rw [D_def, Ne, ofPoly_eq_zero_iff]
  intro hX
  have hc := congrArg (fun p : SkewPolynomialRing R θ ↦ p.coeff 1) hX
  simp at hc

/-- Defining skew commutation relation
$D \cdot \mathrm{ofCoeff}(a) = \mathrm{ofCoeff}(\theta(a)) \cdot D$ in $R(X; \theta)$. -/
theorem D_mul_ofCoeff (a : R) :
    (D : SkewFractionField R θ) * ofCoeff a = ofCoeff (θ a) * D := by
  rw [D_def, ofCoeff_def, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_mul,
    SkewPolynomialRing.X_mul_C]

/-- `PaperLib.SkewFractionField.ofPoly` is a left Ore localization of $R[X; \theta]$ at regular
elements. -/
theorem isLeftOreLocalization_ofPoly :
    OreLocalization.IsLeftOreLocalization (SkewPolynomialRing R θ)⁰
      (ofPoly : SkewPolynomialRing R θ →+* SkewFractionField R θ) :=
  GoldieQuotient.isLeftOreLocalization_numeratorRingHom

/-- `PaperLib.SkewFractionField.ofPoly` is simultaneously a right Ore localization of $R[X; \theta]$
at regular elements whenever $R^{\mathrm{op}}$ is left Noetherian. -/
theorem isRightOreLocalization_ofPoly [IsNoetherianRing Rᵐᵒᵖ] :
    OreLocalization.IsRightOreLocalization (SkewPolynomialRing R θ)⁰
      (ofPoly : SkewPolynomialRing R θ →+* SkewFractionField R θ) :=
  GoldieQuotient.isRightOreLocalization_numeratorRingHom
    SkewPolynomialRing.satisfiesRightOre_nonZeroDivisors

/-- Common left denominator clearing for finite tuples over `PaperLib.SkewFractionField R θ`. -/
theorem exists_common_left_denom {n : ℕ} (w : Fin n → SkewFractionField R θ) :
    ∃ (s : SkewPolynomialRing R θ) (a : Fin n → SkewPolynomialRing R θ),
      s ≠ 0 ∧ ∀ i, ofPoly s * w i = ofPoly (a i) := by
  obtain ⟨s, a, hs⟩ := isLeftOreLocalization_ofPoly.exists_common_left_denom w
  exact ⟨s.val, a, nonZeroDivisors.coe_ne_zero s, hs⟩

/-- Common right denominator clearing for finite tuples over `PaperLib.SkewFractionField R θ`. -/
theorem exists_common_right_denom [IsNoetherianRing Rᵐᵒᵖ] {n : ℕ}
    (w : Fin n → SkewFractionField R θ) :
    ∃ (s : SkewPolynomialRing R θ) (a : Fin n → SkewPolynomialRing R θ),
      s ≠ 0 ∧ ∀ i, w i * ofPoly s = ofPoly (a i) := by
  obtain ⟨s, a, hs⟩ := isRightOreLocalization_ofPoly.exists_common_right_denom w
  exact ⟨s.val, a, nonZeroDivisors.coe_ne_zero s, hs⟩

/-- Common row-wise left denominator clearing for matrices over
`PaperLib.SkewFractionField R θ`. -/
theorem exists_common_left_denom_matrix {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewFractionField R θ)) :
    ∃ (d : Fin k → SkewPolynomialRing R θ)
      (Gp : Matrix (Fin k) (Fin n) (SkewPolynomialRing R θ)),
      (∀ i, d i ≠ 0) ∧ ∀ i j, ofPoly (d i) * G i j = ofPoly (Gp i j) := by
  have hrow : ∀ i : Fin k, ∃ (s : SkewPolynomialRing R θ) (a : Fin n → SkewPolynomialRing R θ),
      s ≠ 0 ∧ ∀ j, ofPoly s * G i j = ofPoly (a j) :=
    fun i ↦ exists_common_left_denom (G i)
  choose d Gp hd hGp using hrow
  exact ⟨d, Matrix.of Gp, hd, hGp⟩

/-- Common row-wise right denominator clearing for matrices over
`PaperLib.SkewFractionField R θ`. -/
theorem exists_common_right_denom_matrix [IsNoetherianRing Rᵐᵒᵖ] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewFractionField R θ)) :
    ∃ (d : Fin k → SkewPolynomialRing R θ)
      (Gp : Matrix (Fin k) (Fin n) (SkewPolynomialRing R θ)),
      (∀ i, d i ≠ 0) ∧ ∀ i j, G i j * ofPoly (d i) = ofPoly (Gp i j) := by
  have hrow : ∀ i : Fin k, ∃ (s : SkewPolynomialRing R θ) (a : Fin n → SkewPolynomialRing R θ),
      s ≠ 0 ∧ ∀ j, G i j * ofPoly s = ofPoly (a j) :=
    fun i ↦ exists_common_right_denom (G i)
  choose d Gp hd hGp using hrow
  exact ⟨d, Matrix.of Gp, hd, hGp⟩

end SkewFractionField

/-- The canonical skew field of right fractions of $R[X; \theta]$, constructed as the opposite
division ring of the left Goldie quotient of $R[X; \theta]^{\mathrm{op}}$. -/
abbrev RightSkewFractionField (R : Type*) [Ring R] [IsDomain R] [IsNoetherianRing Rᵐᵒᵖ]
    (θ : R ≃+* R) : Type _ :=
  (GoldieQuotient (SkewPolynomialRing R θ)ᵐᵒᵖ)ᵐᵒᵖ

namespace RightSkewFractionField

section PolyEmbed

variable {R : Type*} [Ring R] [IsDomain R] [IsNoetherianRing Rᵐᵒᵖ] {θ : R ≃+* R}

/-- Canonical ring embedding $R[X; \theta] \to+* \mathrm{RightSkewFractionField}(R, \theta)$ sending
$p \mapsto \mathrm{op}(\mathrm{numeratorRingHom}(\mathrm{op}(p)))$. -/
@[expose] noncomputable def ofPoly : SkewPolynomialRing R θ →+* RightSkewFractionField R θ where
  toFun p := op (OreLocalization.numeratorRingHom (op p))
  map_one' := by simp only [op_one, map_one]
  map_mul' p q := by rw [op_mul, map_mul, ← op_mul]
  map_zero' := by simp only [op_zero, map_zero]
  map_add' p q := by rw [op_add, map_add, ← op_add]

theorem ofPoly_apply (p : SkewPolynomialRing R θ) :
    (ofPoly p : RightSkewFractionField R θ) =
      op (OreLocalization.numeratorRingHom (op p) : GoldieQuotient (SkewPolynomialRing R θ)ᵐᵒᵖ) :=
  rfl

end PolyEmbed

variable {R : Type*} [Ring R] [IsDomain R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
  {θ : R ≃+* R}

private lemma isLeftOreLocalization_op :
    OreLocalization.IsLeftOreLocalization ((SkewPolynomialRing R θ)ᵐᵒᵖ)⁰
      (SkewFractionField.ofPoly (R := R) (θ := θ)).op :=
  ⟨MulOpposite.op_injective.comp
      (SkewFractionField.ofPoly_injective.comp MulOpposite.unop_injective),
    fun s ↦ by
      have hs0 : s.val.unop ∈ (SkewPolynomialRing R θ)⁰ :=
        OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mp s.property
      exact (SkewFractionField.isRightOreLocalization_ofPoly.isUnit ⟨s.val.unop, hs0⟩).op,
    fun y ↦ by
      obtain ⟨a, s, has⟩ := SkewFractionField.isRightOreLocalization_ofPoly.exists_mul_eq y.unop
      refine ⟨op a, ⟨op (s : SkewPolynomialRing R θ),
        OreLocalization.mem_nonZeroDivisors_mulOpposite_iff.mpr s.property⟩, ?_⟩
      have hop := congrArg op has
      simpa [op_mul] using hop⟩

/-- Canonical ring isomorphism $\mathrm{RightSkewFractionField}(R, \theta) \simeq+*
\mathrm{SkewFractionField}(R, \theta)$ fixing the skew polynomial ring $R[X; \theta]$. -/
noncomputable def equivSkewFractionField :
    RightSkewFractionField R θ ≃+* SkewFractionField R θ where
  toFun x := ((isLeftOreLocalization_op).ringEquiv x.unop).unop
  invFun y := op ((isLeftOreLocalization_op).ringEquiv.symm (op y))
  left_inv _ := by simp
  right_inv _ := by simp
  map_mul' _ _ := by simp
  map_add' _ _ := by simp

/-- `PaperLib.RightSkewFractionField.equivSkewFractionField` fixes every polynomial in
$R[X; \theta]$. -/
@[simp, grind =]
theorem equivSkewFractionField_ofPoly (p : SkewPolynomialRing R θ) :
    equivSkewFractionField (ofPoly p : RightSkewFractionField R θ) =
      SkewFractionField.ofPoly p := by
  refine MulOpposite.op_injective ?_
  change op (((isLeftOreLocalization_op).ringEquiv
    (OreLocalization.numeratorRingHom (op p))).unop) = op (SkewFractionField.ofPoly p)
  rw [op_unop, OreLocalization.IsLeftOreLocalization.ringEquiv_numeratorRingHom]
  rfl

end RightSkewFractionField

/-! ### Non-vacuity and non-commutativity witnesses -/

section Witnesses

/-- The Frobenius ring automorphism $a \mapsto a^2$ on $\mathbb{F}_{2^2}$. -/
@[expose] noncomputable def gf4FrobeniusEquiv : GaloisField 2 2 ≃+* GaloisField 2 2 :=
  _root_.RingEquiv.ofBijective (frobenius (GaloisField 2 2) 2)
    ⟨RingHom.injective _, (Finite.injective_iff_bijective.mp (RingHom.injective _)).2⟩

private lemma gf4FrobeniusEquiv_ne_refl :
    gf4FrobeniusEquiv ≠ _root_.RingEquiv.refl (GaloisField 2 2) := by
  classical
  cases nonempty_fintype (GaloisField 2 2)
  intro h
  have hall : ∀ x : GaloisField 2 2, x ∈ ({0, 1} : Finset (GaloisField 2 2)) := by
    intro x
    have hx : x ^ 2 = x := by
      have hfx := DFunLike.congr_fun h x
      change frobenius (GaloisField 2 2) 2 x = x at hfx
      simpa [frobenius_def] using hfx
    have hmul : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hx, sub_self]
    rcases mul_eq_zero.mp hmul with rfl | hx1
    · simp
    · simp [sub_eq_zero.mp hx1]
  have hsub : (Finset.univ : Finset (GaloisField 2 2)) ⊆ {0, 1} :=
    fun x _ ↦ hall x
  have hcard : Fintype.card (GaloisField 2 2) ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  have hgf4 : Fintype.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by decide)
  omega

/-- Concrete non-vacuity and non-commutativity witness for `PaperLib.SkewPolynomialRing`: over
$\mathbb{F}_{2^2}$ with the Frobenius automorphism $\theta(a) = a^2$, there exists
$\alpha \in \mathbb{F}_{2^2}$ such that $X C(\alpha) \neq C(\alpha) X$ in
$\mathbb{F}_{2^2}[X; \theta]$. -/
theorem exists_noncomm_skewPolynomialRing :
    ∃ (α : GaloisField 2 2),
      (SkewPolynomialRing.X : SkewPolynomialRing (GaloisField 2 2) gf4FrobeniusEquiv) *
          SkewPolynomialRing.C α ≠
        SkewPolynomialRing.C α * SkewPolynomialRing.X := by
  by_contra h
  push Not at h
  have hrefl : gf4FrobeniusEquiv = _root_.RingEquiv.refl (GaloisField 2 2) := by
    ext α
    have hcomm := h α
    rw [SkewPolynomialRing.X_mul_C] at hcomm
    have hc := congrArg (fun p : SkewPolynomialRing (GaloisField 2 2) gf4FrobeniusEquiv ↦
      p.coeff 1) hcomm
    rw [← pow_one (SkewPolynomialRing.X : SkewPolynomialRing (GaloisField 2 2) gf4FrobeniusEquiv),
      SkewPolynomialRing.C_mul_X_pow, SkewPolynomialRing.C_mul_X_pow] at hc
    simpa using hc
  exact gf4FrobeniusEquiv_ne_refl hrefl

/-- Concrete non-vacuity and non-commutativity witness for `PaperLib.SkewFractionField`:
$\mathbb{F}_{2^2}(X; \theta)$ is a non-commutative division ring in which
$D \cdot \mathrm{ofCoeff}(\alpha) \neq \mathrm{ofCoeff}(\alpha) \cdot D$ for some
$\alpha \in \mathbb{F}_{2^2}$. -/
theorem exists_noncomm_skewFractionField :
    ∃ (α : GaloisField 2 2),
      (SkewFractionField.D : SkewFractionField (GaloisField 2 2) gf4FrobeniusEquiv) *
          SkewFractionField.ofCoeff α ≠
        SkewFractionField.ofCoeff α * SkewFractionField.D := by
  obtain ⟨α, hα⟩ := exists_noncomm_skewPolynomialRing
  refine ⟨α, fun hcomm ↦ hα (SkewFractionField.ofPoly_injective ?_)⟩
  simpa [SkewFractionField.D_def, SkewFractionField.ofCoeff_def] using hcomm

end Witnesses

end PaperLib
