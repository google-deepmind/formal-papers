module

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Operator

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Askey–Wilson Polynomials and Homogeneous Second-Order Operator

Algebraic theory of the four-parameter Askey–Wilson polynomials `Polynomial.awPoly` and
`Polynomial.monicAWPoly` (bridged to `Polynomial.askeyWilsonPoly`) together with the homogeneous
five-parameter second-order operator `Polynomial.awDiffOp` over a field `K` of characteristic `0`,
parameterized by `r : K` representing `q^{1/2}` (`q = r ^ 2`).

We bridge `Polynomial.awBasis` and `Polynomial.awPoly` to `Polynomial.askeyWilsonMonomial` and
`Polynomial.askeyWilsonPoly`, derive the degree and monic normalization formulas for `awPoly` and
`monicAWPoly`, establish the linear isomorphism `Polynomial.awDiffOpQuinticEquiv` between
`Polynomial.AWQuintic K` and pairs `(f, g)` of polynomials with `deg f ≤ 2` and `deg g ≤ 1`, and
prove base-inversion symmetry `r ↔ r⁻¹`, upper-triangular action on `K[X]`, and the exact
intertwining identities for `awDeriv r` and `(awDeriv r)^[k]` acting on `awDiffOp r A`.

## Main declarations

* Basis & polynomials: `Polynomial.awBasis`, `awBasis_eq_askeyWilsonMonomial`, `Polynomial.awPoly`,
  `awPoly_eq_askeyWilsonPoly`, `Polynomial.monicAWPoly`, `awBasis_zero`, `awBasis_one`,
  `awBasis_succ_right`, `awBasis_succ_left`, `map_awBasis`, `eval_awBasis_awCoord`,
  `eval_awBasis_awCoord_self`, `natDegree_awBasis`, `leadingCoeff_awBasis`, `awPoly_zero`,
  `monicAWPoly_zero`, `coeff_awPoly_natDegree`, `natDegree_awPoly`, `leadingCoeff_awPoly`,
  `monic_monicAWPoly`, `natDegree_monicAWPoly`.
* Five-parameter operator & intertwining: `Polynomial.AWQuintic`, `AWQuintic.rev`,
  `AWQuintic.shift`, `AWQuintic.quartic`, `AWQuintic.phiPoly`, `AWQuintic.eigenval`,
  `AWQuintic.ofRoots`, `Polynomial.awDiffOpPolyF`, `Polynomial.awDiffOpPolyG`,
  `Polynomial.awDiffOp`, `Polynomial.awDiffOpQuinticEquiv`, `awDiffOp_rev_inv`, `eigenval_rev_inv`,
  `natDegree_awDiffOp_le`, `coeff_awDiffOp_natDegree`, `eigenval_sub`, `awDeriv_awDiffOp`,
  `awDeriv_iterate_awDiffOp`.

## Formalization notes

None.

## References

* K. Castillo, D. Mbouna, *Proof of two conjectures on Askey-Wilson polynomials*,
  arXiv:2202.02637 (2022) (source licensed under CC0 1.0).
-/

public section

namespace Polynomial

open scoped Polynomial

/-! ### Section 1: Askey–Wilson Product Basis and Four-Parameter Polynomials -/

section AskeyWilsonPoly

section FieldSection

variable {K : Type*} [Field K]

/-- The Askey–Wilson product basis `φ_k(x; a, q) = ∏_{j=0}^{k-1} (1 - 2 a q^j x + a^2 q^{2j})`.
Definitional alias of `Polynomial.askeyWilsonMonomial`. -/
noncomputable def awBasis (a q : K) (k : ℕ) : K[X] :=
  askeyWilsonMonomial a q k

/-- Identification of `Polynomial.awBasis` with `Polynomial.askeyWilsonMonomial`. -/
theorem awBasis_eq_askeyWilsonMonomial (a q : K) (k : ℕ) :
    awBasis a q k = askeyWilsonMonomial a q k := by rfl

theorem awBasis_def (a q : K) (k : ℕ) :
    awBasis a q k =
      ∏ j ∈ Finset.range k, (1 - C (2 * a * q ^ j) * X + C (a ^ 2 * q ^ (2 * j))) := by
  rw [awBasis_eq_askeyWilsonMonomial, askeyWilsonMonomial_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_add, map_one]
  ring

@[simp, grind =] theorem awBasis_zero (a q : K) : awBasis a q 0 = 1 :=
  askeyWilsonMonomial_zero a q

@[simp, grind =] theorem awBasis_one (a q : K) :
    awBasis a q 1 = 1 - C (2 * a) * X + C (a ^ 2) := by
  rw [awBasis_eq_askeyWilsonMonomial, askeyWilsonMonomial_one, map_add, map_one]
  ring

@[grind =] theorem awBasis_succ_right (a q : K) (k : ℕ) :
    awBasis a q (k + 1) =
      awBasis a q k * (1 - C (2 * a * q ^ k) * X + C (a ^ 2 * q ^ (2 * k))) := by
  rw [awBasis_eq_askeyWilsonMonomial, askeyWilsonMonomial_succ]
  congr 1
  rw [map_add, map_one]
  ring

/-- Left-step recurrence `φ_{k+1}(x; a, q) = (1 - 2 a x + a^2) φ_k(x; a q, q)`. -/
theorem awBasis_succ_left (a q : K) (k : ℕ) :
    awBasis a q (k + 1) = (1 - C (2 * a) * X + C (a ^ 2)) * awBasis (a * q) q k := by
  rw [awBasis_eq_askeyWilsonMonomial, askeyWilsonMonomial_succ_left]
  congr 1
  rw [map_add, map_one]
  ring

/-- Ring homomorphisms commute with `awBasis`. -/
theorem map_awBasis {L : Type*} [Field L] (φ : K →+* L) (a q : K) (k : ℕ) :
    (awBasis a q k).map φ = awBasis (φ a) (φ q) k :=
  map_askeyWilsonMonomial φ a q k

/-- Laurent coordinate evaluation `(awBasis a q k).eval (awCoord z) = (a z; q)_k (a z⁻¹; q)_k`. -/
theorem eval_awBasis_awCoord [CharZero K] {a q z : K} (hz : z ≠ 0) (k : ℕ) :
    (awBasis a q k).eval (awCoord z) =
      TauCeti.qPochhammer (a * z) q k * TauCeti.qPochhammer (a * z⁻¹) q k := by
  simpa [awBasis_eq_askeyWilsonMonomial, awCoord_def] using
    eval_askeyWilsonMonomial_joukowsky a q k hz

/-- Vanishing of `awBasis a q k` at `awCoord a` for `a ≠ 0` and `1 ≤ k`. -/
theorem eval_awBasis_awCoord_self [CharZero K] {a q : K} (ha : a ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (awBasis a q k).eval (awCoord a) = 0 := by
  simpa [awBasis_eq_askeyWilsonMonomial, awCoord_def, Nat.ne_of_gt hk] using
    eval_askeyWilsonMonomial_anchor ha q k

/-- The four-parameter Askey–Wilson polynomial `p_n(x; a, b, c, d | q)` defined via the
pole-free terminating balanced `₄φ₃` expansion in `awBasis a q k`.
Definitional alias of `Polynomial.askeyWilsonPoly`. -/
noncomputable def awPoly (a b c d q : K) (n : ℕ) : K[X] :=
  askeyWilsonPoly a b c d q n

/-- Identification of `Polynomial.awPoly` with `Polynomial.askeyWilsonPoly`. -/
theorem awPoly_eq_askeyWilsonPoly (a b c d q : K) (n : ℕ) :
    awPoly a b c d q n = askeyWilsonPoly a b c d q n := by rfl

theorem awPoly_def (a b c d q : K) (n : ℕ) :
    awPoly a b c d q n = C (a⁻¹ ^ n) * ∑ k ∈ Finset.range (n + 1),
      C ((TauCeti.qPochhammer (q⁻¹ ^ n) q k *
        TauCeti.qPochhammer (a * b * c * d * q ^ (n - 1)) q k / TauCeti.qPochhammer q q k) *
        TauCeti.qPochhammer (a * b * q ^ k) q (n - k) *
        TauCeti.qPochhammer (a * c * q ^ k) q (n - k) *
        TauCeti.qPochhammer (a * d * q ^ k) q (n - k) * q ^ k) * awBasis a q k := by
  rw [awPoly_eq_askeyWilsonPoly, askeyWilsonPoly_def, smul_eq_C_mul, zpow_neg, zpow_natCast,
    inv_pow]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [awBasis_eq_askeyWilsonMonomial]
  congr 2
  rw [zpow_neg, zpow_natCast, inv_pow]
  rcases n with _ | m
  · have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  · rw [Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, zpow_natCast]
    ring

/-- Monic normalization of the Askey–Wilson polynomial `awPoly a b c d q n`. -/
noncomputable def monicAWPoly (a b c d q : K) (n : ℕ) : K[X] :=
  C ((2 : K) ^ n * TauCeti.qPochhammer (a * b * c * d * q ^ (n - 1)) q n)⁻¹ *
    awPoly a b c d q n

theorem monicAWPoly_def (a b c d q : K) (n : ℕ) :
    monicAWPoly a b c d q n =
      C ((2 : K) ^ n * TauCeti.qPochhammer (a * b * c * d * q ^ (n - 1)) q n)⁻¹ *
        awPoly a b c d q n := by rfl

@[simp, grind =] theorem awPoly_zero (a b c d q : K) : awPoly a b c d q 0 = 1 :=
  askeyWilsonPoly_zero a b c d q

@[simp, grind =] theorem monicAWPoly_zero (a b c d q : K) : monicAWPoly a b c d q 0 = 1 := by
  simp [monicAWPoly_def]

end FieldSection

section CharZeroPoly

variable {K : Type*} [Field K] [CharZero K]

/-- Natural degree `(awBasis a q k).natDegree = k` when `a ≠ 0` and `q ≠ 0`. -/
theorem natDegree_awBasis {a q : K} (ha : a ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    (awBasis a q k).natDegree = k :=
  natDegree_askeyWilsonMonomial ha hq k

/-- Leading coefficient of `awBasis a q k` when `a ≠ 0` and `q ≠ 0`. -/
theorem leadingCoeff_awBasis {a q : K} (ha : a ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    (awBasis a q k).leadingCoeff = (-2 * a) ^ k * q ^ (k * (k - 1) / 2) := by
  rw [awBasis_eq_askeyWilsonMonomial]
  simpa [Nat.choose_two_right] using leadingCoeff_askeyWilsonMonomial ha hq k

/-- Coefficient of `X ^ n` in `awPoly a b c d q n` whenever `a ≠ 0`, `q ≠ 0`, and `(q; q)_n ≠ 0`. -/
theorem coeff_awPoly_natDegree {a b c d q : K} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ)
    (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    (awPoly a b c d q n).coeff n =
      (2 : K) ^ n * TauCeti.qPochhammer (a * b * c * d * q ^ (n - 1)) q n := by
  have _ : (2 : K) ≠ 0 := two_ne_zero
  rw [awPoly_eq_askeyWilsonPoly, coeff_askeyWilsonPoly_self ha b c d hq n hqn]
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, zpow_natCast]

/-- Natural degree `(awPoly a b c d q n).natDegree = n` under nondegeneracy. -/
theorem natDegree_awPoly {a b c d q : K} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ)
    (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (habcd : TauCeti.qPochhammer (a * b * c * d * q ^ (n - 1)) q n ≠ 0) :
    (awPoly a b c d q n).natDegree = n := by
  refine natDegree_askeyWilsonPoly ha b c d hq n hqn ?_
  rcases n with _ | m
  · simp
  · simpa [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring] using habcd

/-- Leading coefficient of `awPoly a b c d q n` under nondegeneracy. -/
theorem leadingCoeff_awPoly {a b c d q : K} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ)
    (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (habcd : TauCeti.qPochhammer (a * b * c * d * q ^ (n - 1)) q n ≠ 0) :
    (awPoly a b c d q n).leadingCoeff =
      (2 : K) ^ n * TauCeti.qPochhammer (a * b * c * d * q ^ (n - 1)) q n := by
  rw [leadingCoeff, natDegree_awPoly ha hq n hqn habcd, coeff_awPoly_natDegree ha hq n hqn]

/-- Monicness of `monicAWPoly a b c d q n` under nondegeneracy. -/
theorem monic_monicAWPoly {a b c d q : K} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ)
    (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (habcd : TauCeti.qPochhammer (a * b * c * d * q ^ (n - 1)) q n ≠ 0) :
    (monicAWPoly a b c d q n).Monic := by
  have hlc : (2 : K) ^ n * TauCeti.qPochhammer (a * b * c * d * q ^ (n - 1)) q n ≠ 0 :=
    mul_ne_zero (pow_ne_zero n two_ne_zero) habcd
  rw [monicAWPoly_def, Monic, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_awPoly ha hq n hqn habcd, inv_mul_cancel₀ hlc]

/-- Natural degree `(monicAWPoly a b c d q n).natDegree = n` under nondegeneracy. -/
theorem natDegree_monicAWPoly {a b c d q : K} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ)
    (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (habcd : TauCeti.qPochhammer (a * b * c * d * q ^ (n - 1)) q n ≠ 0) :
    (monicAWPoly a b c d q n).natDegree = n := by
  have hlc : (2 : K) ^ n * TauCeti.qPochhammer (a * b * c * d * q ^ (n - 1)) q n ≠ 0 :=
    mul_ne_zero (pow_ne_zero n two_ne_zero) habcd
  rw [monicAWPoly_def, natDegree_C_mul (inv_ne_zero hlc), natDegree_awPoly ha hq n hqn habcd]

end CharZeroPoly

end AskeyWilsonPoly

/-! ### Section 2: Homogeneous Five-Parameter Askey–Wilson Operator and Intertwining -/

section DiffOpSection

section DiffOpBase

variable {K : Type*} [Field K]

/-- Homogeneous five-parameter quintuple `(a0, a1, a2, a3, a4)` defining the quartic
`P_A(z) = a0 - a1 z + a2 z^2 - a3 z^3 + a4 z^4` and the second-order Askey–Wilson operator. -/
@[ext] structure AWQuintic (K : Type*) where
  /-- Constant coefficient `A_0`. -/
  a0 : K
  /-- Linear coefficient `A_1`. -/
  a1 : K
  /-- Quadratic coefficient `A_2`. -/
  a2 : K
  /-- Cubic coefficient `A_3`. -/
  a3 : K
  /-- Quartic coefficient `A_4`. -/
  a4 : K

omit [Field K] in
/-- Reversed quintuple `A^{rev} = (A_4, A_3, A_2, A_1, A_0)` for `q ↔ q⁻¹` duality. -/
@[expose] def AWQuintic.rev (A : AWQuintic K) : AWQuintic K := ⟨A.a4, A.a3, A.a2, A.a1, A.a0⟩

omit [Field K] in
@[simp, grind =] theorem AWQuintic.rev_rev (A : AWQuintic K) : A.rev.rev = A := by rfl

instance : Zero (AWQuintic K) := ⟨⟨0, 0, 0, 0, 0⟩⟩

instance : Add (AWQuintic K) := ⟨fun A B ↦
  ⟨A.a0 + B.a0, A.a1 + B.a1, A.a2 + B.a2, A.a3 + B.a3, A.a4 + B.a4⟩⟩

instance : Neg (AWQuintic K) := ⟨fun A ↦ ⟨-A.a0, -A.a1, -A.a2, -A.a3, -A.a4⟩⟩

instance : Sub (AWQuintic K) := ⟨fun A B ↦
  ⟨A.a0 - B.a0, A.a1 - B.a1, A.a2 - B.a2, A.a3 - B.a3, A.a4 - B.a4⟩⟩

instance : SMul K (AWQuintic K) := ⟨fun c A ↦
  ⟨c * A.a0, c * A.a1, c * A.a2, c * A.a3, c * A.a4⟩⟩

instance : AddCommGroup (AWQuintic K) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

instance : Module K (AWQuintic K) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

/-- Parameter shift `shift(A, s) = (A_0, r^s A_1, r^{2s} A_2, r^{3s} A_3, r^{4s} A_4)`. -/
@[expose] def AWQuintic.shift (r : K) (A : AWQuintic K) (s : ℤ) : AWQuintic K :=
  ⟨A.a0, r ^ s * A.a1, r ^ (2 * s) * A.a2, r ^ (3 * s) * A.a3, r ^ (4 * s) * A.a4⟩

theorem AWQuintic.shift_def (r : K) (A : AWQuintic K) (s : ℤ) :
    A.shift r s =
      ⟨A.a0, r ^ s * A.a1, r ^ (2 * s) * A.a2, r ^ (3 * s) * A.a3, r ^ (4 * s) * A.a4⟩ := by rfl

/-- Characteristic quartic `P_A(z) = A_0 - A_1 z + A_2 z^2 - A_3 z^3 + A_4 z^4`. -/
@[expose] def AWQuintic.quartic (A : AWQuintic K) (z : K) : K :=
  A.a0 - A.a1 * z + A.a2 * z ^ 2 - A.a3 * z ^ 3 + A.a4 * z ^ 4

/-- Symmetric degree-`6` discriminant polynomial `Φ(A; t)`. -/
@[expose] def AWQuintic.phiPoly (A : AWQuintic K) (t : K) : K :=
  A.a0 ^ 3 - A.a0 ^ 2 * A.a2 * t + A.a0 * (A.a1 * A.a3 - A.a0 * A.a4) * t ^ 2 -
    (A.a1 ^ 2 * A.a4 + A.a0 * A.a3 ^ 2 - 2 * A.a0 * A.a2 * A.a4) * t ^ 3 +
    A.a4 * (A.a1 * A.a3 - A.a0 * A.a4) * t ^ 4 - A.a2 * A.a4 ^ 2 * t ^ 5 + A.a4 ^ 3 * t ^ 6

theorem AWQuintic.phiPoly_def (A : AWQuintic K) (t : K) :
    A.phiPoly t = A.a0 ^ 3 - A.a0 ^ 2 * A.a2 * t + A.a0 * (A.a1 * A.a3 - A.a0 * A.a4) * t ^ 2 -
      (A.a1 ^ 2 * A.a4 + A.a0 * A.a3 ^ 2 - 2 * A.a0 * A.a2 * A.a4) * t ^ 3 +
      A.a4 * (A.a1 * A.a3 - A.a0 * A.a4) * t ^ 4 - A.a2 * A.a4 ^ 2 * t ^ 5 + A.a4 ^ 3 * t ^ 6 :=
  rfl

/-- Homogeneous eigenvalue `μ_n(A) = (4 q / (1 - q)^2) (1 - q^{-n}) (A_0 - A_4 q^{n-1})`. -/
@[expose] def AWQuintic.eigenval (r : K) (A : AWQuintic K) (n : ℕ) : K :=
  let q := r ^ 2
  4 * q / (1 - q) ^ 2 * (1 - q⁻¹ ^ n) * (A.a0 - A.a4 * q ^ (n - 1))

theorem AWQuintic.eigenval_def (r : K) (A : AWQuintic K) (n : ℕ) :
    A.eigenval r n =
      4 * r ^ 2 / (1 - r ^ 2) ^ 2 * (1 - (r ^ 2)⁻¹ ^ n) *
        (A.a0 - A.a4 * (r ^ 2) ^ (n - 1)) := by rfl

/-- Quintuple `a0 * (1, e_1, e_2, e_3, e_4)` associated to roots `(a, b, c, d)`. -/
@[expose] def AWQuintic.ofRoots (a0 a b c d : K) : AWQuintic K :=
  ⟨a0,
   a0 * (a + b + c + d),
   a0 * (a * b + a * c + a * d + b * c + b * d + c * d),
   a0 * (a * b * c + a * b * d + a * c * d + b * c * d),
   a0 * (a * b * c * d)⟩

theorem AWQuintic.ofRoots_def (a0 a b c d : K) :
    AWQuintic.ofRoots a0 a b c d =
      ⟨a0,
       a0 * (a + b + c + d),
       a0 * (a * b + a * c + a * d + b * c + b * d + c * d),
       a0 * (a * b * c + a * b * d + a * c * d + b * c * d),
       a0 * (a * b * c * d)⟩ := by rfl

@[simp, grind =] theorem AWQuintic.eigenval_zero (r : K) (A : AWQuintic K) :
    A.eigenval r 0 = 0 := by simp [AWQuintic.eigenval]

/-- Quadratic leading coefficient polynomial `f_A(x)` of the second-order Askey–Wilson operator. -/
noncomputable def awDiffOpPolyF (r : K) (A : AWQuintic K) : K[X] :=
  C (r⁻¹ * (-2 * (A.a0 + A.a4))) * X ^ 2 + C (r⁻¹ * (A.a1 + A.a3)) * X +
    C (r⁻¹ * (A.a0 - A.a2 + A.a4))

theorem awDiffOpPolyF_def (r : K) (A : AWQuintic K) :
    awDiffOpPolyF r A = C (r⁻¹ * (-2 * (A.a0 + A.a4))) * X ^ 2 + C (r⁻¹ * (A.a1 + A.a3)) * X +
      C (r⁻¹ * (A.a0 - A.a2 + A.a4)) := by rfl

/-- Linear first-order coefficient polynomial `g_A(x)` of the second-order Askey–Wilson operator. -/
noncomputable def awDiffOpPolyG (r : K) (A : AWQuintic K) : K[X] :=
  C (2 / (1 - r ^ 2) * (2 * (A.a4 - A.a0))) * X + C (2 / (1 - r ^ 2) * (A.a1 - A.a3))

theorem awDiffOpPolyG_def (r : K) (A : AWQuintic K) :
    awDiffOpPolyG r A =
      C (2 / (1 - r ^ 2) * (2 * (A.a4 - A.a0))) * X + C (2 / (1 - r ^ 2) * (A.a1 - A.a3)) := by rfl

theorem natDegree_awDiffOpPolyF_le (r : K) (A : AWQuintic K) :
    (awDiffOpPolyF r A).natDegree ≤ 2 := by
  rw [awDiffOpPolyF_def]
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (by simp)) ((natDegree_C_mul_le _ _).trans (by simp))))
    ((natDegree_C _).trans_le (Nat.zero_le 2)))

theorem natDegree_awDiffOpPolyG_le (r : K) (A : AWQuintic K) :
    (awDiffOpPolyG r A).natDegree ≤ 1 := by
  rw [awDiffOpPolyG_def]
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
    ((natDegree_C _).trans_le (Nat.zero_le 1)))

@[simp] theorem AWQuintic.add_a0 (A B : AWQuintic K) : (A + B).a0 = A.a0 + B.a0 := by rfl

@[simp] theorem AWQuintic.add_a1 (A B : AWQuintic K) : (A + B).a1 = A.a1 + B.a1 := by rfl

@[simp] theorem AWQuintic.add_a2 (A B : AWQuintic K) : (A + B).a2 = A.a2 + B.a2 := by rfl

@[simp] theorem AWQuintic.add_a3 (A B : AWQuintic K) : (A + B).a3 = A.a3 + B.a3 := by rfl

@[simp] theorem AWQuintic.add_a4 (A B : AWQuintic K) : (A + B).a4 = A.a4 + B.a4 := by rfl

@[simp] theorem AWQuintic.smul_a0 (c : K) (A : AWQuintic K) : (c • A).a0 = c * A.a0 := by rfl

@[simp] theorem AWQuintic.smul_a1 (c : K) (A : AWQuintic K) : (c • A).a1 = c * A.a1 := by rfl

@[simp] theorem AWQuintic.smul_a2 (c : K) (A : AWQuintic K) : (c • A).a2 = c * A.a2 := by rfl

@[simp] theorem AWQuintic.smul_a3 (c : K) (A : AWQuintic K) : (c • A).a3 = c * A.a3 := by rfl

@[simp] theorem AWQuintic.smul_a4 (c : K) (A : AWQuintic K) : (c • A).a4 = c * A.a4 := by rfl

end DiffOpBase

section DiffOpCharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Homogeneous second-order Askey–Wilson operator `L_A y = f_A D_q^2 y + g_A S_q D_q y`. -/
noncomputable def awDiffOp (r : K) (A : AWQuintic K) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (awDiffOpPolyF r A) ∘ₗ awDeriv r ∘ₗ awDeriv r +
    LinearMap.mulLeft K (awDiffOpPolyG r A) ∘ₗ awAvg r ∘ₗ awDeriv r

theorem awDiffOp_apply (r : K) (A : AWQuintic K) (y : K[X]) :
    awDiffOp r A y =
      awDiffOpPolyF r A * awDeriv r (awDeriv r y) +
        awDiffOpPolyG r A * awAvg r (awDeriv r y) := by rfl

@[simp] theorem awDiffOp_add (r : K) (A B : AWQuintic K) (y : K[X]) :
    awDiffOp r (A + B) y = awDiffOp r A y + awDiffOp r B y := by
  have hF : awDiffOpPolyF r (A + B) = awDiffOpPolyF r A + awDiffOpPolyF r B := by
    ext i
    simp only [awDiffOpPolyF_def, AWQuintic.add_a0, AWQuintic.add_a1, AWQuintic.add_a2,
      AWQuintic.add_a3, AWQuintic.add_a4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    split_ifs <;> simp <;> ring
  have hG : awDiffOpPolyG r (A + B) = awDiffOpPolyG r A + awDiffOpPolyG r B := by
    ext i
    simp only [awDiffOpPolyG_def, AWQuintic.add_a0, AWQuintic.add_a1, AWQuintic.add_a3,
      AWQuintic.add_a4, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp <;> ring
  rw [awDiffOp_apply, awDiffOp_apply, awDiffOp_apply, hF, hG]; ring

@[simp] theorem awDiffOp_smul (r c : K) (A : AWQuintic K) (y : K[X]) :
    awDiffOp r (c • A) y = C c * awDiffOp r A y := by
  have hF : awDiffOpPolyF r (c • A) = C c * awDiffOpPolyF r A := by
    ext i
    simp only [awDiffOpPolyF_def, AWQuintic.smul_a0, AWQuintic.smul_a1, AWQuintic.smul_a2,
      AWQuintic.smul_a3, AWQuintic.smul_a4, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    split_ifs <;> simp <;> ring
  have hG : awDiffOpPolyG r (c • A) = C c * awDiffOpPolyG r A := by
    ext i
    simp only [awDiffOpPolyG_def, AWQuintic.smul_a0, AWQuintic.smul_a1, AWQuintic.smul_a3,
      AWQuintic.smul_a4, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp <;> ring
  rw [awDiffOp_apply, awDiffOp_apply, hF, hG]; ring

/-- Canonical bijection between `AWQuintic K` and pairs `(f, g)` with `deg f ≤ 2` and
`deg g ≤ 1`. -/
@[expose] noncomputable def awDiffOpQuinticEquiv (r : K) (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) :
    AWQuintic K ≃ {fg : K[X] × K[X] // fg.1.natDegree ≤ 2 ∧ fg.2.natDegree ≤ 1} where
  toFun A := ⟨(awDiffOpPolyF r A, awDiffOpPolyG r A),
    natDegree_awDiffOpPolyF_le r A, natDegree_awDiffOpPolyG_le r A⟩
  invFun fg :=
    let f := fg.val.1; let g := fg.val.2; let q := r ^ 2
    ⟨-(r / 4) * f.coeff 2 - (1 - q) / 8 * g.coeff 1,
     (r / 2) * f.coeff 1 + (1 - q) / 4 * g.coeff 0,
     -(r / 2) * f.coeff 2 - r * f.coeff 0,
     (r / 2) * f.coeff 1 - (1 - q) / 4 * g.coeff 0,
     -(r / 4) * f.coeff 2 + (1 - q) / 8 * g.coeff 1⟩
  left_inv A := by
    have hq1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
    have hF2 : (awDiffOpPolyF r A).coeff 2 = r⁻¹ * (-2 * (A.a0 + A.a4)) := by
      rw [awDiffOpPolyF_def]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
    have hF1 : (awDiffOpPolyF r A).coeff 1 = r⁻¹ * (A.a1 + A.a3) := by
      rw [awDiffOpPolyF_def]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
    have hF0 : (awDiffOpPolyF r A).coeff 0 = r⁻¹ * (A.a0 - A.a2 + A.a4) := by
      rw [awDiffOpPolyF_def]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp
    have hG1 : (awDiffOpPolyG r A).coeff 1 = 2 / (1 - r ^ 2) * (2 * (A.a4 - A.a0)) := by
      rw [awDiffOpPolyG_def]; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]; simp
    have hG0 : (awDiffOpPolyG r A).coeff 0 = 2 / (1 - r ^ 2) * (A.a1 - A.a3) := by
      rw [awDiffOpPolyG_def]; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]; simp
    ext <;> dsimp only
    · rw [hF2, hG1]; field_simp [hr0, hq1]; ring
    · rw [hF1, hG0]; field_simp [hr0, hq1]; ring
    · rw [hF2, hF0]; field_simp [hr0]; ring
    · rw [hF1, hG0]; field_simp [hr0, hq1]; ring
    · rw [hF2, hG1]; field_simp [hr0, hq1]; ring
  right_inv fg := by
    have hq1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
    rcases fg with ⟨⟨f, g⟩, hf, hg⟩
    dsimp only at hf hg
    refine Subtype.ext (Prod.ext ?_ ?_)
    · dsimp only
      ext i
      conv_rhs => rw [eq_C_of_natDegree_le_two hf]
      simp only [awDiffOpPolyF_def, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      rcases eq_or_ne i 2 with rfl | hi2; · simp; field_simp [hr0]; ring
      rcases eq_or_ne i 1 with rfl | hi1; · simp [hi2]; field_simp [hr0]; ring
      rcases eq_or_ne i 0 with rfl | hi0; · simp [hi2]; field_simp [hr0]; ring
      simp [hi2, hi1, hi0]
    · dsimp only
      ext i
      conv_rhs => rw [eq_C_of_natDegree_le_one hg]
      simp only [awDiffOpPolyG_def, coeff_add, coeff_C_mul, coeff_X, coeff_C]
      rcases eq_or_ne i 1 with rfl | hi1; · simp; field_simp [hq1]; ring
      rcases eq_or_ne i 0 with rfl | hi0; · simp; field_simp [hq1]; ring
      simp [hi1, hi0]
where
  eq_C_of_natDegree_le_one {p : K[X]} (hp : p.natDegree ≤ 1) :
      p = C (p.coeff 1) * X + C (p.coeff 0) := by
    ext i; rcases eq_or_ne i 1 with rfl | hi1; · simp
    rcases eq_or_ne i 0 with rfl | hi0; · simp
    simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i), coeff_X, coeff_C,
      hi1, hi0]
  eq_C_of_natDegree_le_two {p : K[X]} (hp : p.natDegree ≤ 2) :
      p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
    ext i; rcases eq_or_ne i 2 with rfl | hi2; · simp
    rcases eq_or_ne i 1 with rfl | hi1; · simp
    rcases eq_or_ne i 0 with rfl | hi0; · simp
    simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i), coeff_X_pow, coeff_X,
      coeff_C, hi2, hi1, hi0]

/-- Base-inversion symmetry `awDiffOp r⁻¹ A.rev = (r ^ 2) • awDiffOp r A`. -/
theorem awDiffOp_rev_inv {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (A : AWQuintic K) (y : K[X]) :
    awDiffOp r⁻¹ A.rev y = C (r ^ 2) * awDiffOp r A y := by
  have hq1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
  have hq1' : 1 - r⁻¹ ^ 2 ≠ 0 := by
    rw [ne_eq, sub_eq_zero, inv_pow, eq_comm, inv_eq_one]; exact hr2
  have hF : awDiffOpPolyF r⁻¹ A.rev = C (r ^ 2) * awDiffOpPolyF r A := by
    ext i
    simp only [awDiffOpPolyF_def, AWQuintic.rev, inv_inv, coeff_add, coeff_C_mul, coeff_X_pow,
      coeff_X, coeff_C]
    split_ifs <;> simp <;> field_simp [hr0] <;> ring
  have hG : awDiffOpPolyG r⁻¹ A.rev = C (r ^ 2) * awDiffOpPolyG r A := by
    ext i
    simp only [awDiffOpPolyG_def, AWQuintic.rev, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp <;> field_simp [hr0, hq1, hq1'] <;> ring
  rw [awDiffOp_apply, awDiffOp_apply, awDeriv_inv, awAvg_inv, hF, hG]; ring

/-- Base-inversion symmetry for eigenvalues: `A.rev.eigenval r⁻¹ n = r ^ 2 * A.eigenval r n`. -/
theorem eigenval_rev_inv {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (A : AWQuintic K) (n : ℕ) :
    A.rev.eigenval r⁻¹ n = r ^ 2 * A.eigenval r n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hq0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hq1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
  simp only [AWQuintic.eigenval, AWQuintic.rev]
  have hq_inv : (r⁻¹ ^ 2)⁻¹ = r ^ 2 := by rw [inv_pow, inv_inv]
  have hq_split : (r ^ 2) ^ n = r ^ 2 * (r ^ 2) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [hq_inv,
    show (1 - r⁻¹ ^ 2) = -(1 - r ^ 2) * (r ^ 2)⁻¹ by rw [inv_pow]; field_simp [hq0]; ring,
    show r⁻¹ ^ 2 = (r ^ 2)⁻¹ by rw [inv_pow]]
  have hpow1 : (r ^ 2)⁻¹ ^ (n - 1) = ((r ^ 2) ^ (n - 1))⁻¹ := inv_pow _ _
  have hpow_n : (r ^ 2)⁻¹ ^ n = ((r ^ 2) ^ n)⁻¹ := inv_pow _ _
  have hqn0 : (r ^ 2) ^ n ≠ 0 := pow_ne_zero n hq0
  have hqn1_0 : (r ^ 2) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hq0
  rw [hpow1, hpow_n]
  field_simp [hq0, hq1, hqn0, hqn1_0]
  rw [hq_split]
  ring

/-- Degree bound `(awDiffOp r A y).natDegree ≤ y.natDegree` for every polynomial `y`. -/
theorem natDegree_awDiffOp_le (r : K) (A : AWQuintic K) (y : K[X]) :
    (awDiffOp r A y).natDegree ≤ y.natDegree := by
  rw [awDiffOp_apply]
  have hD1 : (awDeriv r y).natDegree ≤ y.natDegree - 1 := natDegree_awDeriv_le r y
  have hD2 : (awDeriv r (awDeriv r y)).natDegree ≤ y.natDegree - 2 :=
    (natDegree_awDeriv_le r _).trans (by omega)
  have hSD1 : (awAvg r (awDeriv r y)).natDegree ≤ y.natDegree - 1 :=
    (natDegree_awAvg_le r _).trans hD1
  have h1 : (awDiffOpPolyF r A * awDeriv r (awDeriv r y)).natDegree ≤ y.natDegree := by
    by_cases h0 : awDeriv r (awDeriv r y) = 0; · simp [h0]
    have hy2 : 2 ≤ y.natDegree := by
      have hd2_ne : 1 ≤ (awDeriv r y).natDegree := by
        by_contra hlt; push Not at hlt
        exact h0 (by rw [eq_C_of_natDegree_eq_zero (p := awDeriv r y) (by omega), awDeriv_C])
      omega
    exact (natDegree_mul_le.trans (add_le_add (natDegree_awDiffOpPolyF_le r A) hD2)).trans
      (by omega)
  have h2 : (awDiffOpPolyG r A * awAvg r (awDeriv r y)).natDegree ≤ y.natDegree := by
    by_cases h0 : awAvg r (awDeriv r y) = 0; · simp [h0]
    have hy1 : 1 ≤ y.natDegree := by
      by_contra hlt; push Not at hlt
      exact h0 (by rw [eq_C_of_natDegree_eq_zero (p := y) (by omega), awDeriv_C, map_zero])
    exact (natDegree_mul_le.trans (add_le_add (natDegree_awDiffOpPolyG_le r A) hSD1)).trans
      (by omega)
  exact (natDegree_add_le _ _).trans (max_le h1 h2)

/-- Top-degree coefficient `(awDiffOp r A y).coeff y.natDegree =
A.eigenval r y.natDegree * y.coeff y.natDegree` when `q` is not a root of unity. -/
theorem coeff_awDiffOp_natDegree {r : K} (hr0 : r ≠ 0)
    (hr_pow : ∀ m : ℕ, 1 ≤ m → (r ^ 2) ^ m ≠ 1) (A : AWQuintic K) (y : K[X]) :
    (awDiffOp r A y).coeff y.natDegree = A.eigenval r y.natDegree * y.coeff y.natDegree := by
  have hr2 : r ^ 2 ≠ 1 := by simpa using hr_pow 1 le_rfl
  have hq0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hq1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
  have hsub : r - r⁻¹ ≠ 0 := by
    intro h; apply hr2
    have hm := congrArg (fun t ↦ r * t) h
    simp only [mul_sub, mul_inv_cancel₀ hr0, mul_zero] at hm; rw [sq]; exact sub_eq_zero.mp hm
  have hγ : ∀ m, 1 ≤ m → awGamma r m ≠ 0 := fun _ hm ↦
    awGamma_ne_zero hr0 hr2 (by rw [pow_mul]; exact hr_pow _ hm)
  by_cases hy0 : y = 0; · simp [hy0]
  rcases eq_or_ne y.natDegree 0 with hd0 | hd1
  · rw [eq_C_of_natDegree_eq_zero hd0]; simp [awDiffOp_apply]
  rcases eq_or_ne y.natDegree 1 with hd1' | hd2
  · have hy1 : y = C (y.coeff 1) * X + C (y.coeff 0) := by
      ext i; rcases eq_or_ne i 1 with rfl | hi1; · simp
      rcases eq_or_ne i 0 with rfl | hi0; · simp
      simp [coeff_eq_zero_of_natDegree_lt (by omega : y.natDegree < i), coeff_X, coeff_C,
        hi1, hi0]
    have hD : awDeriv r y = C (y.coeff 1) := by
      conv_lhs => rw [hy1]
      simp [awDeriv_X hr0 hr2]
    rw [awDiffOp_apply, hD, awDeriv_C, mul_zero, zero_add, awAvg_C, awDiffOpPolyG_def]
    conv_lhs => rw [hd1', hy1]
    rw [hd1']
    simp only [coeff_add, coeff_mul_X, coeff_mul_C, coeff_C, one_ne_zero, ↓reduceIte,
      add_zero, AWQuintic.eigenval, pow_one, tsub_self, pow_zero, mul_one]
    field_simp [hq0, hq1]; ring
  set n := y.natDegree
  have hn2 : 2 ≤ n := by omega
  have hD1_ne : awDeriv r y ≠ 0 := awDeriv_ne_zero hy0 (by omega) (hγ n (by omega))
  have hD1_deg : (awDeriv r y).natDegree = n - 1 :=
    natDegree_awDeriv hy0 (by omega) (hγ n (by omega))
  have hD1_c : (awDeriv r y).coeff (n - 1) = awGamma r n * y.coeff n := by
    rw [← hD1_deg, coeff_natDegree, leadingCoeff_awDeriv hy0 (by omega) (hγ n (by omega)),
      leadingCoeff]
  have hD2_le : (awDeriv r (awDeriv r y)).natDegree ≤ n - 2 :=
    (natDegree_awDeriv_le r _).trans (by omega)
  have hSD1_le : (awAvg r (awDeriv r y)).natDegree ≤ n - 1 :=
    (natDegree_awAvg_le r _).trans hD1_deg.le
  have hD2_deg : (awDeriv r (awDeriv r y)).natDegree = n - 2 := by
    rw [natDegree_awDeriv hD1_ne (by omega) (by rw [hD1_deg]; exact hγ (n - 1) (by omega)), hD1_deg]
    omega
  have hD2_c : (awDeriv r (awDeriv r y)).coeff (n - 2) =
      awGamma r (n - 1) * (awGamma r n * y.coeff n) := by
    rw [← hD2_deg, coeff_natDegree,
      leadingCoeff_awDeriv hD1_ne (by omega) (by rw [hD1_deg]; exact hγ (n - 1) (by omega)),
      leadingCoeff, hD1_deg, hD1_c]
  have hδ : awDelta r (n - 1) ≠ 0 := by
    refine awDelta_ne_zero hr0 fun h ↦ hr_pow (2 * (n - 1)) (by omega) ?_
    calc (r ^ 2) ^ (2 * (n - 1)) = (r ^ (2 * (n - 1))) ^ 2 := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ = 1 := by rw [h]; ring
  have hSD1_c : (awAvg r (awDeriv r y)).coeff (n - 1) =
      awDelta r (n - 1) * (awGamma r n * y.coeff n) := by
    have hSdeg : (awAvg r (awDeriv r y)).natDegree = n - 1 := by
      rw [natDegree_awAvg hD1_ne (by rw [hD1_deg]; exact hδ), hD1_deg]
    rw [← hSdeg, coeff_natDegree, leadingCoeff_awAvg hD1_ne (by rw [hD1_deg]; exact hδ),
      hSdeg, leadingCoeff, hD1_deg, hD1_c]
  have hF_coeff : ∀ (p : K[X]), p.natDegree ≤ n - 2 →
      (awDiffOpPolyF r A * p).coeff n = r⁻¹ * (-2 * (A.a0 + A.a4)) * p.coeff (n - 2) := by
    intro p hp
    have hrew : awDiffOpPolyF r A =
        C (r⁻¹ * (-2 * (A.a0 + A.a4))) * X ^ 2 +
          (C (r⁻¹ * (A.a1 + A.a3)) * X + C (r⁻¹ * (A.a0 - A.a2 + A.a4))) := by
      rw [awDiffOpPolyF_def]; ring
    have hn_eq : n = (n - 2) + 2 := by omega
    have hlin : (C (r⁻¹ * (A.a1 + A.a3)) * X + C (r⁻¹ * (A.a0 - A.a2 + A.a4))).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
        ((natDegree_C _).trans_le (Nat.zero_le 1)))
    have hdeg_lt :
        ((C (r⁻¹ * (A.a1 + A.a3)) * X + C (r⁻¹ * (A.a0 - A.a2 + A.a4))) * p).natDegree < n :=
      (natDegree_mul_le.trans (add_le_add hlin hp)).trans_lt (by omega)
    rw [hrew, add_mul, coeff_add, mul_assoc, coeff_C_mul, hn_eq, coeff_X_pow_mul,
      Nat.add_sub_cancel, ← hn_eq]
    exact add_eq_left.mpr (coeff_eq_zero_of_natDegree_lt hdeg_lt)
  have hG_coeff : ∀ (p : K[X]), p.natDegree ≤ n - 1 →
      (awDiffOpPolyG r A * p).coeff n =
        2 / (1 - r ^ 2) * (2 * (A.a4 - A.a0)) * p.coeff (n - 1) := by
    intro p hp
    have hn_eq : n = (n - 1) + 1 := by omega
    have hdeg_lt : (C (2 / (1 - r ^ 2) * (A.a1 - A.a3)) * p).natDegree < n :=
      ((natDegree_C_mul_le _ _).trans hp).trans_lt (by omega)
    rw [awDiffOpPolyG_def, add_mul, coeff_add, mul_assoc, coeff_C_mul, hn_eq, coeff_X_mul,
      Nat.add_sub_cancel, ← hn_eq]
    exact add_eq_left.mpr (coeff_eq_zero_of_natDegree_lt hdeg_lt)
  rw [awDiffOp_apply, coeff_add, hF_coeff _ hD2_le, hG_coeff _ hSD1_le, hD2_c, hSD1_c,
    awGamma_def, awGamma_def, awDelta_def, AWQuintic.eigenval]
  have hq_eq : (r ^ 2) ^ n = r ^ (n * 2) ∧ (r ^ 2) ^ (n - 1) = r ^ ((n - 1) * 2) :=
    ⟨by rw [← pow_mul, mul_comm 2 n], by rw [← pow_mul, mul_comm 2 (n - 1)]⟩
  have hqn2 : r ^ (n * 2) = (r ^ n) ^ 2 := by rw [pow_mul]
  have hrn : r ^ n = r ^ (n - 1) * r := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  simp only [inv_pow]
  rw [hq_eq.1, hq_eq.2, show r - r⁻¹ = -(1 - r ^ 2) * r⁻¹ by field_simp [hr0]; ring]
  field_simp [hr0, hq1]
  rw [hqn2, hrn]
  ring

/-- Eigenvalue difference formula `μ_n(A) - μ_k(A)` for `k ≤ n`. -/
theorem eigenval_sub {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (A : AWQuintic K) {k n : ℕ}
    (hkn : k ≤ n) :
    A.eigenval r n - A.eigenval r k =
      let q := r ^ 2
      4 * q / (1 - q) ^ 2 * q⁻¹ ^ n * (q ^ (n - k) - 1) * (A.a0 - A.a4 * q ^ (n + k - 1)) := by
  have hq0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hq1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
  dsimp only [AWQuintic.eigenval]
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp
  have hk_or : k = 0 ∨ 1 ≤ k := by omega
  rcases hk_or with rfl | hk1
  · simp only [pow_zero, sub_self, mul_zero, zero_mul, sub_zero, Nat.sub_zero, Nat.add_zero]
    rw [inv_pow]
    field_simp [hq0, hq1]
  · have hn_split : (r ^ 2) ^ n = (r ^ 2) ^ (n - k) * (r ^ 2) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have hnk_split : (r ^ 2) ^ (n + k - 1) =
        ((r ^ 2) ^ (n - 1) * (r ^ 2) ^ (k - 1)) * r ^ 2 := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have hnk2 : (r ^ 2) ^ (n - 1) = (r ^ 2) ^ (n - k) * (r ^ 2) ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have hk_split : (r ^ 2) ^ k = (r ^ 2) ^ (k - 1) * r ^ 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [inv_pow, inv_pow]
    field_simp [hq0, hq1]
    rw [hnk_split, hn_split, hnk2, hk_split]
    ring

/-- Exact first-order intertwining identity for `awDeriv r` and `awDiffOp r A`:
`D_q (L_A y) = (r ^ 2)⁻¹ • L_{shift(A, 1)} (D_q y) + A.eigenval r 1 • D_q y`. -/
theorem awDeriv_awDiffOp {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (A : AWQuintic K) (y : K[X]) :
    awDeriv r (awDiffOp r A y) =
      C ((r ^ 2)⁻¹) * awDiffOp r (A.shift r 1) (awDeriv r y) +
        C (A.eigenval r 1) * awDeriv r y := by
  have hq0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hq1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
  have hg_deriv : awDeriv r (awDiffOpPolyG r A) = C (A.eigenval r 1) := by
    rw [awDiffOpPolyG_def]
    simp only [map_add, awDeriv_C_mul, awDeriv_X hr0 hr2, awDeriv_C, mul_one, add_zero,
      AWQuintic.eigenval, pow_one, tsub_self, pow_zero, mul_one]
    congr 1; field_simp [hq0, hq1]; ring
  have hF_shift : awAvg r (awDiffOpPolyF r A) +
      C (A.eigenval r 1 * awAlpha r) * awU2 r + awAvg r (awDiffOpPolyG r A) * awU1 r =
      C ((r ^ 2)⁻¹) * awDiffOpPolyF r (A.shift r 1) := by
    refine eq_of_eval_awCoord fun z hz0 _ ↦ ?_
    simp only [eval_add, eval_mul, eval_C]
    rw [eval_awAvg_awCoord hr0 hz0, eval_awAvg_awCoord hr0 hz0]
    simp only [awU1_def, awU2_def, eval_sub, eval_pow, eval_X, eval_one, awDiffOpPolyF_def,
      awDiffOpPolyG_def, AWQuintic.shift, zpow_ofNat, AWQuintic.eigenval, pow_one,
      tsub_self, pow_zero, mul_one, awAlpha_def, awCoord_def, eval_add, eval_mul, eval_C]
    field_simp [hr0, hz0, hq1]; ring
  have hG_shift : awDeriv r (awDiffOpPolyF r A) + C (A.eigenval r 1) * awU1 r +
      C (awAlpha r) * awAvg r (awDiffOpPolyG r A) =
      C ((r ^ 2)⁻¹) * awDiffOpPolyG r (A.shift r 1) := by
    refine eq_of_eval_awCoord fun z hz0 hz2 ↦ ?_
    have hdiff := awCoord_mul_ne_awCoord_inv_mul hr0 hr2 hz0 hz2
    have hsub : awCoord (r * z) - awCoord (r⁻¹ * z) ≠ 0 := sub_ne_zero.mpr hdiff
    have hnum : (awDiffOpPolyF r A).eval (awCoord (r * z)) -
        (awDiffOpPolyF r A).eval (awCoord (r⁻¹ * z)) =
        (awCoord (r * z) - awCoord (r⁻¹ * z)) *
          (r⁻¹ * (-2 * (A.a0 + A.a4)) * (awCoord (r * z) + awCoord (r⁻¹ * z)) +
            r⁻¹ * (A.a1 + A.a3)) := by
      simp only [awDiffOpPolyF_def, eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring
    simp only [eval_add, eval_mul, eval_C]
    rw [eval_awDeriv_awCoord hr0 hr2 hz0 hdiff, hnum, mul_div_cancel_left₀ _ hsub,
      eval_awAvg_awCoord hr0 hz0]
    simp only [awU1_def, eval_X, awDiffOpPolyG_def, AWQuintic.shift,
      zpow_ofNat, AWQuintic.eigenval, pow_one, tsub_self, pow_zero, mul_one,
      awAlpha_def, awCoord_def, eval_add, eval_mul, eval_C]
    field_simp [hr0, hz0, hq1]; ring
  rw [awDiffOp_apply, map_add, awDeriv_mul hr0 hr2, awDeriv_mul hr0 hr2,
    awAvg_awAvg hr0 hr2, awDeriv_awAvg hr0 hr2, hg_deriv, awDiffOp_apply]
  have hC : C (A.eigenval r 1) * (C (awAlpha r) * awU2 r * awDeriv r (awDeriv r (awDeriv r y))) =
      C (A.eigenval r 1 * awAlpha r) * awU2 r * awDeriv r (awDeriv r (awDeriv r y)) := by
    rw [map_mul]; ring
  linear_combination hC + hF_shift * awDeriv r (awDeriv r (awDeriv r y)) +
    hG_shift * awAvg r (awDeriv r (awDeriv r y))

/-- Iterated intertwining identity for `(awDeriv r)^[k]` and `awDiffOp r A`:
`D_q^k (L_A y) = (r ^ 2)⁻¹ ^ k • L_{shift(A, k)} (D_q^k y) + A.eigenval r k • D_q^k y`. -/
theorem awDeriv_iterate_awDiffOp {r : K} (hr0 : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (A : AWQuintic K)
    (k : ℕ) (y : K[X]) :
    (awDeriv r)^[k] (awDiffOp r A y) =
      C ((r ^ 2)⁻¹ ^ k) * awDiffOp r (A.shift r k) ((awDeriv r)^[k] y) +
        C (A.eigenval r k) * (awDeriv r)^[k] y := by
  induction k generalizing A with
  | zero => simp [AWQuintic.shift]
  | succ k ih =>
    have hq0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
    have hq1 : 1 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hr2.symm
    rw [Function.iterate_succ_apply', ih, map_add, awDeriv_C_mul, awDeriv_C_mul,
      awDeriv_awDiffOp hr0 hr2, Function.iterate_succ_apply']
    have hshift : (A.shift r (k : ℤ)).shift r 1 = A.shift r ((k + 1 : ℕ) : ℤ) := by
      ext
      · rfl
      · simp only [AWQuintic.shift]
        rw [Nat.cast_add, Nat.cast_one, zpow_add₀ hr0, zpow_one]; ring
      · simp only [AWQuintic.shift]
        rw [show 2 * ((k + 1 : ℕ) : ℤ) = ((2 + 2 * k : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, pow_add,
          show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        simp only [mul_one, zpow_ofNat]; ring
      · simp only [AWQuintic.shift]
        rw [show 3 * ((k + 1 : ℕ) : ℤ) = ((3 + 3 * k : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, pow_add,
          show (3 : ℤ) * (k : ℤ) = ((3 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        simp only [mul_one, zpow_ofNat]; ring
      · simp only [AWQuintic.shift]
        rw [show 4 * ((k + 1 : ℕ) : ℤ) = ((4 + 4 * k : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, pow_add,
          show (4 : ℤ) * (k : ℤ) = ((4 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
        simp only [mul_one, zpow_ofNat]; ring
    have heig : A.eigenval r k + (r ^ 2)⁻¹ ^ k * (A.shift r k).eigenval r 1 =
        A.eigenval r (k + 1) := by
      dsimp only [AWQuintic.eigenval, AWQuintic.shift]
      simp only [pow_one, tsub_self, pow_zero, mul_one]
      have hq4 : r ^ (4 * (k : ℤ)) = (r ^ 2) ^ (k * 2) := by
        rw [show (4 * (k : ℤ)) = ((k * 4 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          show k * 4 = 2 * (k * 2) by omega, pow_mul]
      have hq_pow : (r ^ 2) ^ (k * 2) = (r ^ 2) ^ k * (r ^ 2) ^ k := by
        rw [mul_two, pow_add]
      rw [hq4, hq_pow, inv_pow, inv_pow, pow_succ (r ^ 2) k, show k + 1 - 1 = k by omega]
      field_simp [hq0, hq1]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk2 : (r ^ 2) ^ k = r ^ 2 * (r ^ 2) ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
        rw [hk2]; ring
    have hpowC : C ((r ^ 2)⁻¹ ^ (k + 1)) = C ((r ^ 2)⁻¹ ^ k) * C ((r ^ 2)⁻¹) := by
      rw [pow_succ, map_mul]
    rw [hshift, ← heig, hpowC, map_add, map_mul]; ring

end DiffOpCharZero

end DiffOpSection

end Polynomial

