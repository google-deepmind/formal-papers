module

public import Mathlib.Algebra.DualNumber
public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Basic
public import PaperLib.RingTheory.PowerSeries.OperatorLift

import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Umbral Calculus: Delta Series, Sheffer Sequences, and Appell Polynomials

This module develops Sheffer sequences, associated sequences of binomial type, and Appell
sequences over commutative `ℚ`-algebras `K` under standard Lean axioms: delta series
`PaperLib.PowerSeries.IsDeltaSeries` and their compositional inverses, existence and uniqueness of
Sheffer sequences via exponential generating series `PaperLib.Polynomial.shefferGen`, polynomial
and power-series Sheffer expansion theorems, the binomial addition formula for associated
sequences, the operator characterization and Pincherle recurrence for Appell sequences, an
explicit Euler--Appell witness over `ℚ`, and sharpness obstructions including a non-unit
dual-number witness over `DualNumber ℚ`.

## Main declarations

* `PaperLib.PowerSeries.IsDeltaSeries`, `PaperLib.PowerSeries.isDeltaSeries_X`,
  `PaperLib.PowerSeries.IsDeltaSeries.substInv`,
  `PaperLib.PowerSeries.isDeltaSeries_iff_order_eq_one`.
* `PaperLib.Polynomial.IsShefferSequence`, `PaperLib.Polynomial.IsAssociatedSequence`,
  `PaperLib.Polynomial.IsAppellSequence`, `PaperLib.Polynomial.shefferGen`,
  `PaperLib.Polynomial.shefferSeq`, `PaperLib.Polynomial.isShefferSequence_shefferSeq`,
  `PaperLib.Polynomial.IsShefferSequence.eq_shefferSeq`,
  `PaperLib.Polynomial.existsUnique_isShefferSequence`,
  `PaperLib.Polynomial.IsShefferSequence.generating_function`,
  `PaperLib.Polynomial.IsShefferSequence.generating_function_eval`,
  `PaperLib.Polynomial.IsShefferSequence.iff_generating_function`.
* `PaperLib.Polynomial.IsShefferSequence.poly_expansion`,
  `PaperLib.Polynomial.IsShefferSequence.eq_coeff_umbralPair_of_sum_eq`,
  `PaperLib.Polynomial.IsShefferSequence.powerSeries_expansion_coeff`,
  `PaperLib.Polynomial.IsShefferSequence.hasSum_powerSeries_expansion`,
  `PaperLib.Polynomial.IsShefferSequence.umbralAct_eq`,
  `PaperLib.Polynomial.IsAssociatedSequence.binomial_eval`.
* `PaperLib.Polynomial.appellSeq`, `PaperLib.Polynomial.appellSeq_eq_shefferSeq`,
  `PaperLib.Polynomial.isAppellSequence_appellSeq`,
  `PaperLib.Polynomial.umbralAct_inv_X_pow_eq_iff`,
  `PaperLib.Polynomial.isAppellSequence_iff_umbralAct_inv`,
  `PaperLib.Polynomial.isAppellSequence_iff_umbralAct_eq`,
  `PaperLib.Polynomial.IsAppellSequence.derivative_eq`,
  `PaperLib.Polynomial.IsAppellSequence.succ_eq_X_mul_sub`,
  `PaperLib.Polynomial.IsAppellSequence.comp_X_add_C`,
  `PaperLib.Polynomial.IsAppellSequence.expansion_of_degree_le`,
  `PaperLib.Polynomial.IsAppellSequence.coeff_expansion`.
* `PaperLib.Polynomial.isAppellSequence_euler`, `PaperLib.Polynomial.euler_shift_add`,
  `PaperLib.Polynomial.euler_zero`, `PaperLib.Polynomial.euler_one`,
  `PaperLib.Polynomial.euler_two`, `PaperLib.Polynomial.not_exists_subst_X_sq_eq_X`,
  `PaperLib.Polynomial.not_exists_isShefferSequence_of_constantCoeff_eq_zero`,
  `PaperLib.Polynomial.not_exists_isShefferSequence_of_coeff_one_eq_zero`,
  `PaperLib.Polynomial.not_exists_isShefferSequence_of_constantCoeff_ne_zero`,
  `PaperLib.Polynomial.not_exists_isShefferSequence_dualNumber_eps`.

## References

* G.-C. Rota, D. Kahaner, and A. Odlyzko, *On the foundations of combinatorial theory. VIII.
  Finite operator calculus*, J. Math. Anal. Appl. **42** (1973), 684–760.
  `doi:10.1016/0022-247X(73)90172-8`
* S. Roman, *The theory of the umbral calculus. I*, J. Math. Anal. Appl. **87** (1982), 58–115.
  `doi:10.1016/0022-247X(82)90154-8`
* S. Roman, *The theory of the umbral calculus. II*, J. Math. Anal. Appl. **89** (1982), 290–314.
  `doi:10.1016/0022-247X(82)90103-2`
* G.-C. Rota and B. D. Taylor, *The Classical Umbral Calculus*, SIAM J. Math. Anal. **25** (1994),
  694–711. `doi:10.1137/S0036141093245616`
* F. A. Costabile, *Modern Umbral Calculus*, De Gruyter, 2019.
  `doi:10.1515/9783110652925`
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge Studies in Advanced Mathematics
  **62**, Cambridge University Press, 1999. `doi:10.1017/CBO9780511609589`
* Serkan Araci, Xiangxing Kong, Mehmet Acikgoz, Erdoğan Şen, *A New Approach to Multivariate
  q-Euler polynomials by using Umbral calculus*, arXiv:1211.4062 (2012) (source licensed under
  CC BY 3.0).
-/

public section

open PaperLib.Polynomial

noncomputable section

open scoped Nat Polynomial PowerSeries

namespace PaperLib.PowerSeries

open _root_.PowerSeries

/-! ### 1. Delta Series and Compositional Inverses -/

section DeltaBasic
variable {K : Type*} [Semiring K]

/-- A formal power series `f ∈ K⟦X⟧` is a *delta series* if `constantCoeff f = 0` and
`IsUnit (coeff 1 f)`. -/
def IsDeltaSeries (f : K⟦X⟧) : Prop := constantCoeff f = 0 ∧ IsUnit (coeff 1 f)

theorem isDeltaSeries_def (f : K⟦X⟧) :
    IsDeltaSeries f = (constantCoeff f = 0 ∧ IsUnit (coeff 1 f)) := by rfl

@[simp, grind =] theorem isDeltaSeries_iff (f : K⟦X⟧) :
    IsDeltaSeries f ↔ constantCoeff f = 0 ∧ IsUnit (coeff 1 f) := by exact Iff.rfl

/-- Constant-term vanishing of a delta series. -/
theorem IsDeltaSeries.constantCoeff_eq_zero {f : K⟦X⟧} (hf : IsDeltaSeries f) :
    constantCoeff f = 0 := by exact hf.1

/-- Linear-coefficient invertibility of a delta series. -/
theorem IsDeltaSeries.isUnit_coeff_one {f : K⟦X⟧} (hf : IsDeltaSeries f) :
    IsUnit (coeff 1 f) := by exact hf.2

/-- The indeterminate `X` is a delta series over every semiring. -/
theorem isDeltaSeries_X : IsDeltaSeries (X : K⟦X⟧) := by simp [isDeltaSeries_iff]

end DeltaBasic

section DeltaCommRing
variable {K : Type*} [CommRing K]

/-- Every delta series is substitutable. -/
theorem IsDeltaSeries.hasSubst {f : K⟦X⟧} (hf : IsDeltaSeries f) : HasSubst f := by
  exact HasSubst.of_constantCoeff_zero' hf.1

/-- The unique compositional inverse `f̄` of a delta series `f ∈ K⟦X⟧`. -/
def IsDeltaSeries.substInv {f : K⟦X⟧} (hf : IsDeltaSeries f) : K⟦X⟧ :=
  f.substInvOfIsUnit hf.isUnit_coeff_one

theorem IsDeltaSeries.substInv_def {f : K⟦X⟧} (hf : IsDeltaSeries f) :
    hf.substInv = f.substInvOfIsUnit hf.isUnit_coeff_one := by rfl

@[simp] theorem IsDeltaSeries.constantCoeff_substInv {f : K⟦X⟧} (hf : IsDeltaSeries f) :
    constantCoeff hf.substInv = 0 := by
  rw [substInv_def]
  exact _root_.PowerSeries.constantCoeff_substInvOfIsUnit f hf.isUnit_coeff_one

@[simp] theorem IsDeltaSeries.coeff_one_substInv {f : K⟦X⟧} (hf : IsDeltaSeries f) :
    coeff 1 hf.substInv = hf.isUnit_coeff_one.unit⁻¹ := by
  rw [substInv_def]
  exact _root_.PowerSeries.coeff_one_substInvOfIsUnit f hf.isUnit_coeff_one

/-- Right compositional inverse law `f(f̄(X)) = X`. -/
@[simp] theorem IsDeltaSeries.subst_substInv {f : K⟦X⟧} (hf : IsDeltaSeries f) :
    _root_.PowerSeries.subst hf.substInv f = X := by
  rw [substInv_def]
  exact _root_.PowerSeries.subst_substInvOfIsUnit_right f hf.1 hf.2

/-- Left compositional inverse law `f̄(f(X)) = X`. -/
@[simp] theorem IsDeltaSeries.substInv_subst {f : K⟦X⟧} (hf : IsDeltaSeries f) :
    _root_.PowerSeries.subst f hf.substInv = X := by
  rw [substInv_def]
  exact _root_.PowerSeries.subst_substInvOfIsUnit_left f hf.1 hf.2

/-- The compositional inverse `hf.substInv` of a delta series is a delta series. -/
theorem IsDeltaSeries.isDeltaSeries_substInv {f : K⟦X⟧} (hf : IsDeltaSeries f) :
    IsDeltaSeries hf.substInv := by
  exact ⟨hf.constantCoeff_substInv, by rw [hf.coeff_one_substInv]; exact Units.isUnit _⟩

/-- Uniqueness of a right compositional inverse of a delta series `f`. -/
theorem IsDeltaSeries.eq_substInv_of_subst_eq_X_right {f g : K⟦X⟧} (hf : IsDeltaSeries f)
    (hg : HasSubst g) (h : _root_.PowerSeries.subst g f = X) : g = hf.substInv := by
  rw [substInv_def]
  exact _root_.PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X f hf.1 hf.2 hg h

/-- Uniqueness of a left compositional inverse `g` of a delta series `f`. -/
theorem IsDeltaSeries.eq_substInv_of_subst_eq_X_left {f g : K⟦X⟧} (hf : IsDeltaSeries f)
    (h : _root_.PowerSeries.subst f g = X) : g = hf.substInv := by
  rw [substInv_def]
  exact ((_root_.PowerSeries.subst_eq_iff_eq_subst_substInvOfIsUnit hf.1 hf.2).mp h).trans
    (subst_X hf.isDeltaSeries_substInv.hasSubst)

/-- `constantCoeff` commutes with `Ring.inverse` on `K⟦X⟧`. -/
theorem constantCoeff_ring_inverse (g : K⟦X⟧) :
    constantCoeff (Ring.inverse g) = Ring.inverse (constantCoeff g) := by
  by_cases hg : IsUnit (constantCoeff g)
  · have hu : IsUnit g := isUnit_iff_constantCoeff.mpr hg
    rw [← one_mul (Ring.inverse (constantCoeff g))]
    exact (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ hg).mpr
      (by rw [← map_mul, Ring.inverse_mul_cancel g hu, map_one])
  · rw [Ring.inverse_non_unit g (mt isUnit_iff_constantCoeff.mp hg),
      Ring.inverse_non_unit _ hg, map_zero]

/-- Substitution by `q` with `constantCoeff q = 0` commutes with `Ring.inverse`. -/
theorem ring_inverse_subst {q : K⟦X⟧} (hq : constantCoeff q = 0) (g : K⟦X⟧) :
    Ring.inverse (_root_.PowerSeries.subst q g) = _root_.PowerSeries.subst q (Ring.inverse g) := by
  rw [← scalarSubst_eq_subst hq, ← scalarSubst_eq_subst hq, scalarSubst_ring_inverse hq]

end DeltaCommRing

section DeltaField
variable {K : Type*} [Field K]

/-- Over a field `K`, `f` is a delta series iff `f.order = 1`. -/
theorem isDeltaSeries_iff_order_eq_one (f : K⟦X⟧) : IsDeltaSeries f ↔ f.order = 1 := by
  rw [isDeltaSeries_iff, show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, order_eq_nat,
    isUnit_iff_ne_zero, and_comm]
  refine and_congr Iff.rfl ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · rw [Nat.lt_one_iff.mp hi, coeff_zero_eq_constantCoeff]; exact h
  · simpa [coeff_zero_eq_constantCoeff] using h 0 Nat.zero_lt_one

end DeltaField

end PaperLib.PowerSeries

namespace PaperLib.Polynomial

open _root_.Polynomial

private lemma algebraMap_inv_factorial_mul {K : Type*} [CommSemiring K] [Algebra ℚ K] (n : ℕ) :
    algebraMap ℚ K (1 / n !) * (n ! : K) = 1 := by
  have hcast : (n ! : K) = algebraMap ℚ K (n ! : ℚ) := (map_natCast (algebraMap ℚ K) (n !)).symm
  rw [hcast, ← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    map_one]

private lemma mul_algebraMap_inv_factorial {K : Type*} [CommSemiring K] [Algebra ℚ K] (n : ℕ) :
    (n ! : K) * algebraMap ℚ K (1 / n !) = 1 := by rw [mul_comm, algebraMap_inv_factorial_mul]

private lemma coeff_pow_self_of_constantCoeff_eq_zero {K : Type*} [CommRing K]
    {q : K⟦X⟧} (hq : _root_.PowerSeries.constantCoeff q = 0) (n : ℕ) :
    _root_.PowerSeries.coeff n (q ^ n) = (_root_.PowerSeries.coeff 1 q) ^ n := by
  obtain ⟨b, rfl⟩ := _root_.PowerSeries.X_dvd_iff.mpr hq
  rw [mul_pow, _root_.PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    _root_.PowerSeries.coeff_zero_eq_constantCoeff, map_pow, _root_.PowerSeries.coeff_succ_X_mul,
    _root_.PowerSeries.coeff_zero_eq_constantCoeff]

private lemma coeff_lt_order_mul_pow {K : Type*} [CommRing K] (g : K⟦X⟧) {f : K⟦X⟧}
    (hf : _root_.PowerSeries.constantCoeff f = 0) {i k : ℕ} (hik : i < k) :
    _root_.PowerSeries.coeff i (g * f ^ k) = 0 :=
  _root_.PowerSeries.coeff_of_lt_order i <| (Nat.cast_lt.mpr hik).trans_le <|
    (_root_.PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hf).trans <|
      le_add_self.trans (_root_.PowerSeries.le_order_mul g (f ^ k))

private lemma coeff_mul_pow_self {K : Type*} [CommRing K] (g : K⟦X⟧) {f : K⟦X⟧}
    (hf : _root_.PowerSeries.constantCoeff f = 0) (k : ℕ) :
    _root_.PowerSeries.coeff k (g * f ^ k) =
      _root_.PowerSeries.constantCoeff g * (_root_.PowerSeries.coeff 1 f) ^ k := by
  rw [_root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ _root_.PowerSeries.coeff i g * _root_.PowerSeries.coeff j (f ^ k)),
    Finset.sum_eq_single 0]
  · rw [_root_.PowerSeries.coeff_zero_eq_constantCoeff, Nat.sub_zero,
      coeff_pow_self_of_constantCoeff_eq_zero hf k]
  · intro i hi _
    have hik : k - i < k := by have := Finset.mem_range.mp hi; omega
    rw [_root_.PowerSeries.coeff_of_lt_order (k - i) ((Nat.cast_lt.mpr hik).trans_le
      (_root_.PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hf)), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot

/-! ### 2. Sheffer, Associated, and Appell Sequences -/

section Defs
variable {K : Type*} [CommRing K]

/-- `S : ℕ → K[X]` is a *Sheffer sequence* for `(g, f)` if `deg (S n) = n` and
`⟨g * f ^ k | S n⟩ = n ! * δ_{n,k}` for all `n, k`. -/
def IsShefferSequence (g f : K⟦X⟧) (S : ℕ → K[X]) : Prop :=
  (∀ n, (S n).degree = n) ∧
    ∀ n k, PaperLib.PowerSeries.umbralPair (g * f ^ k) (S n) =
      (n ! : K) * if n = k then 1 else 0

theorem isShefferSequence_def (g f : K⟦X⟧) (S : ℕ → K[X]) :
    IsShefferSequence g f S = ((∀ n, (S n).degree = n) ∧
      ∀ n k, PaperLib.PowerSeries.umbralPair (g * f ^ k) (S n) =
        (n ! : K) * if n = k then 1 else 0) := by rfl

theorem isShefferSequence_iff (g f : K⟦X⟧) (S : ℕ → K[X]) :
    IsShefferSequence g f S ↔ (∀ n, (S n).degree = n) ∧
      ∀ n k, PaperLib.PowerSeries.umbralPair (g * f ^ k) (S n) =
        (n ! : K) * if n = k then 1 else 0 := by exact Iff.rfl

/-- An *associated sequence* (of binomial type) for `f` is a Sheffer sequence for `(1, f)`. -/
def IsAssociatedSequence (f : K⟦X⟧) (S : ℕ → K[X]) : Prop := IsShefferSequence 1 f S

theorem isAssociatedSequence_def (f : K⟦X⟧) (S : ℕ → K[X]) :
    IsAssociatedSequence f S = IsShefferSequence 1 f S := by rfl

@[simp, grind =] theorem isAssociatedSequence_iff (f : K⟦X⟧) (S : ℕ → K[X]) :
    IsAssociatedSequence f S ↔ IsShefferSequence 1 f S := by exact Iff.rfl

/-- An *Appell sequence* for `g` is a Sheffer sequence for `(g, X)`. -/
def IsAppellSequence (g : K⟦X⟧) (S : ℕ → K[X]) : Prop :=
  IsShefferSequence g _root_.PowerSeries.X S

theorem isAppellSequence_def (g : K⟦X⟧) (S : ℕ → K[X]) :
    IsAppellSequence g S = IsShefferSequence g _root_.PowerSeries.X S := by rfl

@[simp, grind =] theorem isAppellSequence_iff (g : K⟦X⟧) (S : ℕ → K[X]) :
    IsAppellSequence g S ↔ IsShefferSequence g _root_.PowerSeries.X S := by exact Iff.rfl

/-- Viewing an associated sequence for `f` as a Sheffer sequence for `(1, f)`. -/
theorem IsAssociatedSequence.isShefferSequence {f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsAssociatedSequence f S) : IsShefferSequence 1 f S := by exact hS

/-- Viewing an Appell sequence for `g` as a Sheffer sequence for `(g, X)`. -/
theorem IsAppellSequence.isShefferSequence {g : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsAppellSequence g S) : IsShefferSequence g _root_.PowerSeries.X S := by exact hS

/-- Degree condition of a Sheffer sequence. -/
theorem IsShefferSequence.degree_eq {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) (n : ℕ) : (S n).degree = n := by exact hS.1 n

/-- Orthogonality condition of a Sheffer sequence. -/
theorem IsShefferSequence.umbralPair_eq {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) (n k : ℕ) :
    PaperLib.PowerSeries.umbralPair (g * f ^ k) (S n) =
      (n ! : K) * if n = k then 1 else 0 := by exact hS.2 n k

/-- Every Sheffer sequence forces `K` to be nontrivial. -/
theorem IsShefferSequence.nontrivial {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) : Nontrivial K := by
  have hne : S 0 ≠ 0 := fun h0 ↦ by have h := hS.1 0; simp [h0] at h
  exact ⟨⟨0, 1, fun h01 ↦ hne (by rw [← one_smul K (S 0), ← h01, zero_smul])⟩⟩

private lemma umbralPair_const_seq_zero {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) (k : ℕ) :
    PaperLib.PowerSeries.umbralPair (g * f ^ k) (S 0) =
      (S 0).coeff 0 * _root_.PowerSeries.constantCoeff (g * f ^ k) := by
  have hS0 : S 0 = (S 0).coeff 0 • (X ^ 0 : K[X]) := by
    rw [eq_C_of_degree_le_zero (hS.1 0).le]; simp [smul_eq_C_mul]
  nth_rw 1 [hS0]
  rw [PaperLib.PowerSeries.umbralPair_smul_right, PaperLib.PowerSeries.umbralPair_X_pow_right,
    Nat.factorial_zero, Nat.cast_one, one_mul, _root_.PowerSeries.coeff_zero_eq_constantCoeff]

/-- Every Sheffer sequence for `(g, f)` forces `constantCoeff g` to be a unit. -/
theorem IsShefferSequence.isUnit_constantCoeff {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) : IsUnit (_root_.PowerSeries.constantCoeff g) := by
  have h00 := hS.2 0 0
  rw [umbralPair_const_seq_zero hS 0] at h00
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, ite_true] at h00
  rw [mul_comm] at h00; exact IsUnit.of_mul_eq_one _ h00

/-- Every Sheffer sequence for `(g, f)` forces `f` to be a delta series. -/
theorem IsShefferSequence.isDeltaSeries {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) : PaperLib.PowerSeries.IsDeltaSeries f := by
  have h00 := hS.2 0 0; rw [umbralPair_const_seq_zero hS 0] at h00
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, ite_true] at h00
  have h01 := hS.2 0 1; rw [umbralPair_const_seq_zero hS 1] at h01
  simp only [pow_one, Nat.factorial_zero, Nat.cast_one, zero_ne_one, ite_false, mul_zero,
    map_mul, ← mul_assoc, h00, one_mul] at h01
  have hS1_coeff : ∀ j, 2 ≤ j → (S 1).coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_degree_lt ((hS.1 1).trans_lt (WithBot.coe_lt_coe.mpr hj))
  have hS1 : S 1 = (S 1).coeff 0 • (X ^ 0 : K[X]) + (S 1).coeff 1 • (X ^ 1 : K[X]) := by
    ext j; rcases j with _ | _ | j <;> simp [coeff_one, coeff_X, hS1_coeff]
  have h11 := hS.2 1 1
  rw [hS1, pow_one, PaperLib.PowerSeries.umbralPair_add_right,
    PaperLib.PowerSeries.umbralPair_smul_right, PaperLib.PowerSeries.umbralPair_smul_right,
    PaperLib.PowerSeries.umbralPair_X_pow_right, PaperLib.PowerSeries.umbralPair_X_pow_right,
    _root_.PowerSeries.coeff_zero_eq_constantCoeff, map_mul, h01, mul_zero,
    _root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ _root_.PowerSeries.coeff i g * _root_.PowerSeries.coeff j f),
    Finset.sum_range_succ, Finset.sum_range_one] at h11
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, ite_true, mul_zero,
    zero_add, Nat.sub_self, Nat.sub_zero, _root_.PowerSeries.coeff_zero_eq_constantCoeff, h01,
    add_zero] at h11
  rw [PaperLib.PowerSeries.isDeltaSeries_iff]
  refine ⟨h01, IsUnit.of_mul_eq_one ((S 1).coeff 1 * _root_.PowerSeries.constantCoeff g) ?_⟩
  linear_combination h11

private lemma liftLinear_map_C_mul (L : K[X] →ₗ[K] K) (h : K⟦X⟧) (F : K[X]⟦X⟧) :
    _root_.PowerSeries.liftLinear L (_root_.PowerSeries.map C h * F) =
      h * _root_.PowerSeries.liftLinear L F := by
  ext n
  rw [_root_.PowerSeries.coeff_liftLinear, _root_.PowerSeries.coeff_mul,
    _root_.PowerSeries.coeff_mul, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [_root_.PowerSeries.coeff_map, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      _root_.PowerSeries.coeff_liftLinear]

private lemma subst_map_C_eq_scalarSubst {q : K⟦X⟧}
    (hq : _root_.PowerSeries.constantCoeff q = 0) (F : K[X]⟦X⟧) :
    _root_.PowerSeries.subst (_root_.PowerSeries.map C q) F =
      _root_.PowerSeries.scalarSubst q F := by
  refine _root_.PowerSeries.ext fun n ↦ ?_
  have hmq : _root_.PowerSeries.constantCoeff (_root_.PowerSeries.map (C : K →+* K[X]) q) = 0 := by
    rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, _root_.PowerSeries.coeff_map,
      _root_.PowerSeries.coeff_zero_eq_constantCoeff, hq, map_zero]
  rw [_root_.PowerSeries.coeff_subst_eq_sum_range F hmq n, _root_.PowerSeries.coeff_scalarSubst]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← map_pow, _root_.PowerSeries.coeff_map, smul_eq_mul, smul_eq_C_mul, mul_comm]

private lemma umbralPair_sum_right (f : K⟦X⟧) (s : Finset ℕ) (F : ℕ → K[X]) :
    PaperLib.PowerSeries.umbralPair f (∑ k ∈ s, F k) =
      ∑ k ∈ s, PaperLib.PowerSeries.umbralPair f (F k) := by
  simpa only [PaperLib.PowerSeries.umbralPairBilin_apply] using
    map_sum (PaperLib.PowerSeries.umbralPairBilin f) F s

private lemma umbralPair_sum_left (s : Finset ℕ) (F : ℕ → K⟦X⟧) (p : K[X]) :
    PaperLib.PowerSeries.umbralPair (∑ k ∈ s, F k) p =
      ∑ k ∈ s, PaperLib.PowerSeries.umbralPair (F k) p := by
  simpa only [LinearMap.flip_apply, PaperLib.PowerSeries.umbralPairBilin_apply] using
    map_sum (PaperLib.PowerSeries.umbralPairBilin.flip p) F s

end Defs

/-! ### 3. Generating Series, Existence, and Uniqueness -/

section ShefferGen
variable {K : Type*} [CommRing K] [Algebra ℚ K]

private lemma liftLinear_umbralPairBilin_rescale_X_exp (A : K⟦X⟧) :
    _root_.PowerSeries.liftLinear (PaperLib.PowerSeries.umbralPairBilin A)
      (_root_.PowerSeries.rescale (X : K[X]) (_root_.PowerSeries.exp K[X])) = A := by
  ext m
  rw [_root_.PowerSeries.coeff_liftLinear, PaperLib.PowerSeries.umbralPairBilin_apply,
    _root_.PowerSeries.coeff_rescale, _root_.PowerSeries.coeff_exp,
    IsScalarTower.algebraMap_apply ℚ K K[X], algebraMap_eq, mul_comm (X ^ m), ← smul_eq_C_mul,
    PaperLib.PowerSeries.umbralPair_smul_right,
    ← PaperLib.PowerSeries.eq_coeff_umbralPair_div_factorial]

private lemma umbral_vanishing_of_degree_le {g f : K⟦X⟧}
    (hg : IsUnit (_root_.PowerSeries.constantCoeff g))
    (hf : PaperLib.PowerSeries.IsDeltaSeries f) {r : K[X]} {N : ℕ} (hr : r.degree ≤ N)
    (hpair : ∀ k ≤ N, PaperLib.PowerSeries.umbralPair (g * f ^ k) r = 0) : r = 0 := by
  have hcoeff : ∀ m ≤ N + 1, ∀ j, N + 1 - m ≤ j → r.coeff j = 0 := by
    intro m; induction m with
    | zero =>
      exact fun _ j hj ↦ coeff_eq_zero_of_degree_lt (hr.trans_lt (Nat.cast_lt.mpr (by omega)))
    | succ m ih =>
      intro hm j hj; let k := N - m
      rcases eq_or_lt_of_le (show k ≤ j by omega) with rfl | hgt
      · have h0 := hpair k (by omega)
        rw [PaperLib.PowerSeries.umbralPair_def, momentFunctional_apply] at h0
        have hterm : ∀ i ∈ r.support, i ≠ k →
            r.coeff i * ((i ! : K) * _root_.PowerSeries.coeff i (g * f ^ k)) = 0 :=
          fun i _ hik ↦ by
            rcases lt_or_gt_of_ne hik with hlt | _
            · rw [coeff_lt_order_mul_pow g hf.constantCoeff_eq_zero hlt, mul_zero, mul_zero]
            · rw [ih (by omega) i (by omega), zero_mul]
        have hsingle : r.coeff k * ((k ! : K) * _root_.PowerSeries.coeff k (g * f ^ k)) = 0 := by
          by_cases hk_mem : k ∈ r.support
          · exact Finset.sum_eq_single k (fun i hi hik ↦ hterm i hi hik)
              (fun h ↦ absurd hk_mem h) ▸ h0
          · rw [notMem_support_iff.mp hk_mem, zero_mul]
        rw [coeff_mul_pow_self g hf.constantCoeff_eq_zero k] at hsingle
        have hunit : IsUnit ((k ! : K) * (_root_.PowerSeries.constantCoeff g *
            (_root_.PowerSeries.coeff 1 f) ^ k)) :=
          (IsUnit.of_mul_eq_one (algebraMap ℚ K (1 / k !)) (mul_algebraMap_inv_factorial k)).mul
            (hg.mul (hf.isUnit_coeff_one.pow k))
        exact hunit.mul_left_eq_zero.mp hsingle
      · exact ih (by omega) j (by omega)
  ext j; exact hcoeff (N + 1) le_rfl j (by omega)

/-- The exponential generating series `(1 / g(f̄(t))) * exp(X * f̄(t)) ∈ (K[X])⟦X⟧`. -/
def shefferGen (g f : K⟦X⟧) (hf : PaperLib.PowerSeries.IsDeltaSeries f) : K[X]⟦X⟧ :=
  _root_.PowerSeries.map C (Ring.inverse (_root_.PowerSeries.subst hf.substInv g)) *
    _root_.PowerSeries.subst (_root_.PowerSeries.map C hf.substInv)
      (_root_.PowerSeries.rescale (X : K[X]) (_root_.PowerSeries.exp K[X]))

theorem shefferGen_def (g f : K⟦X⟧) (hf : PaperLib.PowerSeries.IsDeltaSeries f) :
    shefferGen g f hf =
      _root_.PowerSeries.map C (Ring.inverse (_root_.PowerSeries.subst hf.substInv g)) *
        _root_.PowerSeries.subst (_root_.PowerSeries.map C hf.substInv)
          (_root_.PowerSeries.rescale (X : K[X]) (_root_.PowerSeries.exp K[X])) := by rfl

/-- Reparametrizing `shefferGen` via `_root_.PowerSeries.scalarSubst` on `(K[X])⟦X⟧`. -/
theorem shefferGen_eq_scalarSubst (g f : K⟦X⟧) (hf : PaperLib.PowerSeries.IsDeltaSeries f) :
    shefferGen g f hf = _root_.PowerSeries.scalarSubst hf.substInv
      (_root_.PowerSeries.map C (Ring.inverse g) *
        _root_.PowerSeries.rescale (X : K[X]) (_root_.PowerSeries.exp K[X])) := by
  rw [shefferGen_def, PaperLib.PowerSeries.ring_inverse_subst hf.constantCoeff_substInv,
    subst_map_C_eq_scalarSubst hf.constantCoeff_substInv, ← algebraMap_eq (R := K),
    ← _root_.PowerSeries.scalarSubst_map_algebraMap hf.constantCoeff_substInv,
    ← _root_.PowerSeries.scalarSubst_mul hf.constantCoeff_substInv]

/-- The explicit Sheffer polynomial sequence `S_n(x) = n ! * [t^n] shefferGen g f hf`. -/
def shefferSeq (g f : K⟦X⟧) (hf : PaperLib.PowerSeries.IsDeltaSeries f) (n : ℕ) : K[X] :=
  (n ! : K) • _root_.PowerSeries.coeff n (shefferGen g f hf)

theorem shefferSeq_def (g f : K⟦X⟧) (hf : PaperLib.PowerSeries.IsDeltaSeries f) (n : ℕ) :
    shefferSeq g f hf n = (n ! : K) • _root_.PowerSeries.coeff n (shefferGen g f hf) := by rfl

@[simp, grind =] theorem coeff_shefferGen (g f : K⟦X⟧)
    (hf : PaperLib.PowerSeries.IsDeltaSeries f) (n : ℕ) :
    _root_.PowerSeries.coeff n (shefferGen g f hf) =
      algebraMap ℚ K (1 / n !) • shefferSeq g f hf n := by
  rw [shefferSeq_def, smul_smul, algebraMap_inv_factorial_mul, one_smul]

/-- Recovering `shefferGen g f hf` from `shefferSeq g f hf`. -/
theorem shefferGen_eq_mk (g f : K⟦X⟧) (hf : PaperLib.PowerSeries.IsDeltaSeries f) :
    shefferGen g f hf =
      _root_.PowerSeries.mk fun n ↦ algebraMap ℚ K (1 / n !) • shefferSeq g f hf n := by
  ext n; simp

/-- Applying `_root_.PowerSeries.liftLinear (umbralPairBilin A)` to `shefferGen g f hf` yields
`subst f̄ (g⁻¹ * A)`. -/
theorem liftLinear_umbralPairBilin_shefferGen (A g f : K⟦X⟧)
    (hf : PaperLib.PowerSeries.IsDeltaSeries f) :
    _root_.PowerSeries.liftLinear (PaperLib.PowerSeries.umbralPairBilin A) (shefferGen g f hf) =
      _root_.PowerSeries.subst hf.substInv (Ring.inverse g * A) := by
  rw [shefferGen_eq_scalarSubst, _root_.PowerSeries.liftLinear_scalarSubst,
    liftLinear_map_C_mul, liftLinear_umbralPairBilin_rescale_X_exp,
    _root_.PowerSeries.scalarSubst_eq_subst hf.constantCoeff_substInv]

/-- Explicit monomial expansion of `shefferSeq g f hf n`. -/
theorem shefferSeq_eq_sum (g f : K⟦X⟧) (hf : PaperLib.PowerSeries.IsDeltaSeries f) (n : ℕ) :
    shefferSeq g f hf n = ∑ m ∈ Finset.range (n + 1), ((n ! : K) * algebraMap ℚ K (1 / m !) *
      _root_.PowerSeries.coeff n (Ring.inverse (_root_.PowerSeries.subst hf.substInv g) *
        hf.substInv ^ m)) • X ^ m := by
  let h := Ring.inverse (_root_.PowerSeries.subst hf.substInv g)
  let E := _root_.PowerSeries.rescale (X : K[X]) (_root_.PowerSeries.exp K[X])
  have hgen : _root_.PowerSeries.coeff n (shefferGen g f hf) = ∑ m ∈ Finset.range (n + 1),
      (algebraMap ℚ K (1 / m !) * _root_.PowerSeries.coeff n (h * hf.substInv ^ m)) • X ^ m := by
    rw [shefferGen_def, subst_map_C_eq_scalarSubst hf.constantCoeff_substInv,
      _root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        _root_.PowerSeries.coeff i (_root_.PowerSeries.map C h) *
          _root_.PowerSeries.coeff j (_root_.PowerSeries.scalarSubst hf.substInv E))]
    have hexp : ∀ i ∈ Finset.range (n + 1),
        _root_.PowerSeries.coeff i (_root_.PowerSeries.map C h) *
          _root_.PowerSeries.coeff (n - i) (_root_.PowerSeries.scalarSubst hf.substInv E) =
        ∑ m ∈ Finset.range (n + 1), (_root_.PowerSeries.coeff i h *
          _root_.PowerSeries.coeff (n - i) (hf.substInv ^ m) *
            algebraMap ℚ K (1 / m !)) • X ^ m := by
      intro i hi; rw [Finset.mem_range] at hi
      rw [_root_.PowerSeries.coeff_map, _root_.PowerSeries.coeff_scalarSubst, Finset.mul_sum,
        Finset.sum_subset (Finset.range_mono (by omega : n - i + 1 ≤ n + 1))]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [_root_.PowerSeries.coeff_rescale, _root_.PowerSeries.coeff_exp,
          IsScalarTower.algebraMap_apply ℚ K K[X], algebraMap_eq, mul_comm (X ^ m),
          ← smul_eq_C_mul, ← smul_eq_C_mul, smul_smul, smul_smul, mul_assoc]
      · intro m _ hm; rw [Finset.mem_range, not_lt] at hm
        rw [_root_.PowerSeries.coeff_of_lt_order (n - i) ((Nat.cast_lt.mpr hm).trans_le
          (_root_.PowerSeries.le_order_pow_of_constantCoeff_eq_zero m hf.constantCoeff_substInv)),
          zero_smul, mul_zero]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_smul, ← Finset.sum_mul, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ _root_.PowerSeries.coeff i h * _root_.PowerSeries.coeff j (hf.substInv ^ m)),
      ← _root_.PowerSeries.coeff_mul, mul_comm]
  rw [shefferSeq_def, hgen, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul, mul_assoc]

/-- The degree of `shefferSeq g f hf n` is at most `n`. -/
theorem degree_shefferSeq_le (g f : K⟦X⟧) (hf : PaperLib.PowerSeries.IsDeltaSeries f) (n : ℕ) :
    (shefferSeq g f hf n).degree ≤ n := by
  rw [shefferSeq_eq_sum]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ (degree_smul_le _ _).trans ?_)
  exact (degree_X_pow_le m).trans
    (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))

/-- Existence of the Sheffer sequence: `shefferSeq g f hf` is Sheffer for `(g, f)`. -/
theorem isShefferSequence_shefferSeq [Nontrivial K] {g f : K⟦X⟧}
    (hg : IsUnit (_root_.PowerSeries.constantCoeff g))
    (hf : PaperLib.PowerSeries.IsDeltaSeries f) :
    IsShefferSequence g f (shefferSeq g f hf) := by
  rw [isShefferSequence_iff]
  refine ⟨fun n ↦ ?_, fun n k ↦ ?_⟩
  · have hcoeff_n : (shefferSeq g f hf n).coeff n =
        _root_.PowerSeries.coeff n
          (Ring.inverse (_root_.PowerSeries.subst hf.substInv g) * hf.substInv ^ n) := by
      rw [shefferSeq_eq_sum, finsetSum_coeff, Finset.sum_eq_single n]
      · simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, ite_true, smul_eq_mul, mul_one]
        rw [mul_algebraMap_inv_factorial, one_mul]
      · intro m hm hmn
        exact by simp [coeff_X_pow,
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmn).ne']
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
    rw [coeff_mul_pow_self _ hf.constantCoeff_substInv n] at hcoeff_n
    have hsubst_unit : IsUnit (_root_.PowerSeries.subst hf.substInv g) := by
      rw [_root_.PowerSeries.isUnit_iff_constantCoeff,
        ← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
        _root_.PowerSeries.coeff_subst_eq_sum_range g hf.constantCoeff_substInv 0]
      simpa [_root_.PowerSeries.coeff_zero_eq_constantCoeff] using hg
    have hcc_inv_unit := _root_.PowerSeries.isUnit_iff_constantCoeff.mp
      (IsUnit.of_mul_eq_one _ (Ring.inverse_mul_cancel _ hsubst_unit))
    exact le_antisymm (degree_shefferSeq_le g f hf n) (le_degree_of_ne_zero
      (hcoeff_n ▸ (hcc_inv_unit.mul (hf.isDeltaSeries_substInv.isUnit_coeff_one.pow n)).ne_zero))
  · have hlift := liftLinear_umbralPairBilin_shefferGen (g * f ^ k) g f hf
    rw [show Ring.inverse g * (g * f ^ k) = f ^ k by
        rw [← mul_assoc,
          Ring.inverse_mul_cancel g (_root_.PowerSeries.isUnit_iff_constantCoeff.mpr hg),
          one_mul],
      _root_.PowerSeries.subst_pow hf.isDeltaSeries_substInv.hasSubst, hf.subst_substInv] at hlift
    have hn := congrArg (_root_.PowerSeries.coeff n) hlift
    rw [_root_.PowerSeries.coeff_liftLinear, PaperLib.PowerSeries.umbralPairBilin_apply,
      coeff_shefferGen, PaperLib.PowerSeries.umbralPair_smul_right,
      _root_.PowerSeries.coeff_X_pow] at hn
    simpa only [← mul_assoc, mul_algebraMap_inv_factorial, one_mul, @eq_comm ℕ n k]
      using congrArg ((n ! : K) * ·) hn

/-- Uniqueness of Sheffer sequences: any Sheffer sequence agrees with `shefferSeq`. -/
theorem IsShefferSequence.eq_shefferSeq {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) : S = shefferSeq g f hS.isDeltaSeries := by
  have : Nontrivial K := hS.nontrivial
  have hshef := isShefferSequence_shefferSeq hS.isUnit_constantCoeff hS.isDeltaSeries
  ext1 n
  refine sub_eq_zero.mp (umbral_vanishing_of_degree_le hS.isUnit_constantCoeff hS.isDeltaSeries
    (N := n) ((degree_sub_le _ _).trans (max_le (hS.1 n).le (hshef.1 n).le)) fun k _ ↦ ?_)
  rw [PaperLib.PowerSeries.umbralPair_sub_right, hS.2 n k, hshef.2 n k, sub_self]

/-- **Existence and uniqueness of Sheffer sequences** over a nontrivial commutative
`ℚ`-algebra `K`. -/
theorem existsUnique_isShefferSequence [Nontrivial K] {g f : K⟦X⟧}
    (hg : IsUnit (_root_.PowerSeries.constantCoeff g))
    (hf : PaperLib.PowerSeries.IsDeltaSeries f) :
    ∃! S : ℕ → K[X], IsShefferSequence g f S :=
  ⟨shefferSeq g f hf, isShefferSequence_shefferSeq hg hf, fun _ hS ↦ hS.eq_shefferSeq⟩

/-- Generating series identity for a Sheffer sequence in `(K[X])⟦X⟧`. -/
theorem IsShefferSequence.generating_function {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) :
    _root_.PowerSeries.mk (fun n ↦ algebraMap ℚ K (1 / n !) • S n) =
      shefferGen g f hS.isDeltaSeries := by
  conv_lhs => rw [hS.eq_shefferSeq]
  exact (shefferGen_eq_mk g f hS.isDeltaSeries).symm

/-- Evaluated generating series identity for a Sheffer sequence at `y ∈ K`. -/
theorem IsShefferSequence.generating_function_eval {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) (y : K) :
    _root_.PowerSeries.mk (fun n ↦ algebraMap ℚ K (1 / n !) * (S n).eval y) =
      _root_.PowerSeries.subst (f.substInvOfIsUnit hS.isDeltaSeries.isUnit_coeff_one)
        (Ring.inverse g * _root_.PowerSeries.rescale y (_root_.PowerSeries.exp K)) := by
  have hgen := liftLinear_umbralPairBilin_shefferGen
    (_root_.PowerSeries.rescale y (_root_.PowerSeries.exp K)) g f hS.isDeltaSeries
  rw [← hS.generating_function, PaperLib.PowerSeries.IsDeltaSeries.substInv_def] at hgen
  rw [← hgen]; ext n
  rw [_root_.PowerSeries.coeff_mk, _root_.PowerSeries.coeff_liftLinear,
    _root_.PowerSeries.coeff_mk, PaperLib.PowerSeries.umbralPairBilin_apply,
    PaperLib.PowerSeries.umbralPair_smul_right, PaperLib.PowerSeries.umbralPair_rescale_exp]

/-- Generating-function characterization of Sheffer sequences. -/
theorem IsShefferSequence.iff_generating_function [Nontrivial K] {g f : K⟦X⟧}
    (hg : IsUnit (_root_.PowerSeries.constantCoeff g))
    (hf : PaperLib.PowerSeries.IsDeltaSeries f) (S : ℕ → K[X]) :
    IsShefferSequence g f S ↔
      _root_.PowerSeries.mk (fun n ↦ algebraMap ℚ K (1 / n !) • S n) = shefferGen g f hf := by
  refine ⟨fun hS ↦ hS.generating_function, fun hgen ↦ ?_⟩
  have hS : S = shefferSeq g f hf := by
    ext1 n
    have hn := congrArg (_root_.PowerSeries.coeff n) hgen
    rw [_root_.PowerSeries.coeff_mk, coeff_shefferGen] at hn
    simpa only [smul_smul, mul_algebraMap_inv_factorial, one_smul]
      using congrArg ((n ! : K) • ·) hn
  rw [hS]; exact isShefferSequence_shefferSeq hg hf

/-! ### 4. Sheffer Expansion Theorems, Lowering, and Binomial Type -/

/-- **Polynomial Sheffer Expansion Theorem**:
`p = ∑ k ≤ p.natDegree, ((1 / k !) * ⟨g * f ^ k | p⟩) • S k`. -/
theorem IsShefferSequence.poly_expansion {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) (p : K[X]) :
    p = ∑ k ∈ Finset.range (p.natDegree + 1),
      (algebraMap ℚ K (1 / k !) * PaperLib.PowerSeries.umbralPair (g * f ^ k) p) • S k := by
  let q := ∑ k ∈ Finset.range (p.natDegree + 1),
    (algebraMap ℚ K (1 / k !) * PaperLib.PowerSeries.umbralPair (g * f ^ k) p) • S k
  refine sub_eq_zero.mp (umbral_vanishing_of_degree_le hS.isUnit_constantCoeff hS.isDeltaSeries
    (N := p.natDegree) ?_ fun m hm ↦ ?_)
  · refine (degree_sub_le _ _).trans (max_le degree_le_natDegree ((degree_sum_le _ _).trans ?_))
    refine Finset.sup_le fun k hk ↦ (degree_smul_le _ _).trans ?_
    rw [hS.1 k]; exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  · rw [PaperLib.PowerSeries.umbralPair_sub_right]
    have hq : PaperLib.PowerSeries.umbralPair (g * f ^ m) q =
        PaperLib.PowerSeries.umbralPair (g * f ^ m) p := by
      dsimp only [q]; rw [umbralPair_sum_right, Finset.sum_eq_single m]
      · rw [PaperLib.PowerSeries.umbralPair_smul_right, hS.2 m m, ite_eq_left rfl, mul_one,
          mul_comm (algebraMap ℚ K (1 / m !) * _), ← mul_assoc, mul_algebraMap_inv_factorial,
          one_mul]
      · intro k _ hkm; simp [hS.2 k m, hkm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
    rw [hq, sub_self]

/-- Uniqueness of expansion coefficients along a Sheffer sequence. -/
theorem IsShefferSequence.eq_coeff_umbralPair_of_sum_eq {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) {p : K[X]} {N : ℕ} {c : ℕ → K}
    (hp : p = ∑ k ∈ Finset.range (N + 1), c k • S k) {k : ℕ} (hk : k ≤ N) :
    c k = algebraMap ℚ K (1 / k !) * PaperLib.PowerSeries.umbralPair (g * f ^ k) p := by
  have hpair : PaperLib.PowerSeries.umbralPair (g * f ^ k) p = (k ! : K) * c k := by
    rw [hp, umbralPair_sum_right, Finset.sum_eq_single k]
    · simp [hS.2 k k, mul_comm]
    · intro j _ hjk; simp [hS.2 j k, hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  rw [hpair, ← mul_assoc, algebraMap_inv_factorial_mul, one_mul]

/-- **Coefficientwise Power-Series Sheffer Expansion**: for every `h ∈ K⟦X⟧`,
`coeff m h = ∑ k ≤ m, ((1 / k !) * ⟨h | S k⟩) * coeff m (g * f ^ k)`. -/
theorem IsShefferSequence.powerSeries_expansion_coeff {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) (h : K⟦X⟧) (m : ℕ) :
    _root_.PowerSeries.coeff m h =
      ∑ k ∈ Finset.range (m + 1),
        (algebraMap ℚ K (1 / k !) * PaperLib.PowerSeries.umbralPair h (S k)) *
          _root_.PowerSeries.coeff m (g * f ^ k) := by
  let R : K⟦X⟧ := _root_.PowerSeries.mk fun r ↦ ∑ k ∈ Finset.range (r + 1),
    (algebraMap ℚ K (1 / k !) * PaperLib.PowerSeries.umbralPair h (S k)) *
      _root_.PowerSeries.coeff r (g * f ^ k)
  suffices hRh : R = h from
    (congrArg (_root_.PowerSeries.coeff m) hRh).symm.trans (_root_.PowerSeries.coeff_mk m _)
  refine PaperLib.PowerSeries.umbralPair_ext fun r ↦ ?_
  have hpair_S : ∀ n, PaperLib.PowerSeries.umbralPair R (S n) =
      PaperLib.PowerSeries.umbralPair h (S n) := by
    intro n
    let Rtrunc : K⟦X⟧ := ∑ k ∈ Finset.range (n + 1),
      (algebraMap ℚ K (1 / k !) * PaperLib.PowerSeries.umbralPair h (S k)) • (g * f ^ k)
    have hRtrunc_eq : ∀ i ≤ n,
        _root_.PowerSeries.coeff i R = _root_.PowerSeries.coeff i Rtrunc := by
      intro i hi
      rw [_root_.PowerSeries.coeff_mk, map_sum]
      simp only [_root_.PowerSeries.coeff_smul, smul_eq_mul]
      refine Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ n + 1)) fun k _ hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [coeff_lt_order_mul_pow g hS.isDeltaSeries.constantCoeff_eq_zero hk, mul_zero]
    have hpair_trunc : PaperLib.PowerSeries.umbralPair R (S n) =
        PaperLib.PowerSeries.umbralPair Rtrunc (S n) := by
      rw [PaperLib.PowerSeries.umbralPair_def, PaperLib.PowerSeries.umbralPair_def,
        momentFunctional_apply, momentFunctional_apply]
      exact Finset.sum_congr rfl fun i hi ↦ congrArg (fun x ↦ (S n).coeff i * ((i ! : K) * x))
        (hRtrunc_eq i ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans
          (natDegree_le_of_degree_le (hS.1 n).le)))
    rw [hpair_trunc, umbralPair_sum_left]; simp_rw [PaperLib.PowerSeries.umbralPair_smul_left]
    rw [Finset.sum_eq_single n]
    · rw [hS.2 n n, ite_eq_left rfl, mul_one, mul_comm (algebraMap ℚ K (1 / n !) * _),
        ← mul_assoc, mul_algebraMap_inv_factorial, one_mul]
    · intro k _ hkn; rw [hS.2 n k, ite_eq_right hkn.symm, mul_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have hXr := hS.poly_expansion (X ^ r : K[X])
  conv_lhs => rw [hXr]
  conv_rhs => rw [hXr]
  simp_rw [umbralPair_sum_right, PaperLib.PowerSeries.umbralPair_smul_right]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hpair_S k]

section Topology
open scoped _root_.PowerSeries.WithPiTopology

/-- **Topological Power-Series Sheffer Expansion**: in `WithPiTopology` on `K⟦X⟧`, every `h`
is the infinite sum of `((1 / k !) * ⟨h | S k⟩) • (g * f ^ k)`. -/
theorem IsShefferSequence.hasSum_powerSeries_expansion [TopologicalSpace K]
    {g f : K⟦X⟧} {S : ℕ → K[X]} (hS : IsShefferSequence g f S) (h : K⟦X⟧) :
    HasSum (fun k ↦
      (algebraMap ℚ K (1 / k !) * PaperLib.PowerSeries.umbralPair h (S k)) • (g * f ^ k)) h := by
  rw [_root_.PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro m; rw [hS.powerSeries_expansion_coeff h m]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [_root_.PowerSeries.coeff_smul, smul_eq_mul,
    coeff_lt_order_mul_pow g hS.isDeltaSeries.constantCoeff_eq_zero hk, mul_zero]

end Topology

/-- **Lowering Identity**: `f(D) S_n = n • S_{n-1}` (and `0` for `n = 0`). -/
theorem IsShefferSequence.umbralAct_eq {g f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsShefferSequence g f S) (n : ℕ) :
    PaperLib.PowerSeries.umbralAct f (S n) = (n : K) • S (n - 1) := by
  cases n with
  | zero =>
    have hS0 : S 0 = C ((S 0).coeff 0) := eq_C_of_degree_le_zero (hS.1 0).le
    rw [hS0, PaperLib.PowerSeries.umbralAct_def, natDegree_C, zero_add, Finset.range_one,
      Finset.sum_singleton, Function.iterate_zero_apply,
      _root_.PowerSeries.coeff_zero_eq_constantCoeff, hS.isDeltaSeries.constantCoeff_eq_zero,
      zero_smul, Nat.cast_zero, zero_smul]
  | succ m =>
    refine sub_eq_zero.mp (umbral_vanishing_of_degree_le hS.isUnit_constantCoeff hS.isDeltaSeries
      (N := m + 1) ?_ fun k _ ↦ ?_)
    · refine (degree_sub_le _ _).trans (max_le
        ((PaperLib.PowerSeries.degree_umbralAct_le f (S (m + 1))).trans (hS.1 (m + 1)).le)
        ((degree_smul_le _ _).trans ?_))
      rw [Nat.succ_sub_one, hS.1 m]; exact WithBot.coe_le_coe.mpr (Nat.le_succ m)
    · rw [PaperLib.PowerSeries.umbralPair_sub_right, ← PaperLib.PowerSeries.umbralPair_mul_left,
        mul_assoc, ← pow_succ, hS.2 (m + 1) (k + 1), Nat.succ_sub_one,
        PaperLib.PowerSeries.umbralPair_smul_right, hS.2 m k]
      by_cases hkm : m = k
      · subst hkm; simp [Nat.factorial_succ]
      · simp [hkm]

/-- **Binomial Addition Identity**: every associated sequence `(S_n)` satisfies
`S_n(x + y) = ∑ k ≤ n, (n.choose k) * S_k(x) * S_{n-k}(y)`. -/
theorem IsAssociatedSequence.binomial_eval {f : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsAssociatedSequence f S) (n : ℕ) (x y : K) :
    (S n).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * (S k).eval x * (S (n - k)).eval y := by
  have hf := hS.isShefferSequence.isDeltaSeries
  have hgen := fun z : K ↦ hS.isShefferSequence.generating_function_eval z
  simp only [Ring.inverse_one, one_mul] at hgen
  have hmul : _root_.PowerSeries.mk (fun k ↦ algebraMap ℚ K (1 / k !) * (S k).eval (x + y)) =
      _root_.PowerSeries.mk (fun k ↦ algebraMap ℚ K (1 / k !) * (S k).eval x) *
        _root_.PowerSeries.mk (fun k ↦ algebraMap ℚ K (1 / k !) * (S k).eval y) := by
    rw [hgen (x + y), hgen x, hgen y, ← _root_.PowerSeries.exp_mul_exp_eq_exp_add x y,
      _root_.PowerSeries.subst_mul
        (_root_.PowerSeries.HasSubst.substInvOfIsUnit f hf.isUnit_coeff_one)]
  have hn := congrArg ((n ! : K) * _root_.PowerSeries.coeff n ·) hmul
  rw [_root_.PowerSeries.coeff_mk, ← mul_assoc, mul_algebraMap_inv_factorial, one_mul,
    _root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ _root_.PowerSeries.coeff i _ * _root_.PowerSeries.coeff j _),
    Finset.mul_sum] at hn
  rw [hn]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n ! : K) * (algebraMap ℚ K (1 / k !) * algebraMap ℚ K (1 / (n - k)!)) =
      (n.choose k : K) := by
    have hq : (n ! : ℚ) * ((1 / (k ! : ℚ)) * (1 / ((n - k)! : ℚ))) = (n.choose k : ℚ) := by
      rw [Nat.choose_eq_factorial_div_factorial hkn,
        Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hkn) (by positivity)]
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
    simpa only [map_mul, map_natCast] using congrArg (algebraMap ℚ K) hq
  simp only [_root_.PowerSeries.coeff_mk]
  calc (n ! : K) * (algebraMap ℚ K (1 / k !) * (S k).eval x *
      (algebraMap ℚ K (1 / (n - k)!) * (S (n - k)).eval y))
      = (n ! : K) * (algebraMap ℚ K (1 / k !) * algebraMap ℚ K (1 / (n - k)!)) *
          (S k).eval x * (S (n - k)).eval y := by ring
    _ = (n.choose k : K) * (S k).eval x * (S (n - k)).eval y := by rw [hchoose]

end ShefferGen

/-! ### 5. Appell Sequence Theory -/

section Appell
variable {K : Type*} [CommRing K]

/-- The explicit Appell sequence `appellSeq g n = g(D)⁻¹ X ^ n` defined using `Ring.inverse g`. -/
def appellSeq (g : K⟦X⟧) (n : ℕ) : K[X] :=
  PaperLib.PowerSeries.umbralAct (Ring.inverse g) (X ^ n : K[X])

theorem appellSeq_def (g : K⟦X⟧) (n : ℕ) :
    appellSeq g n = PaperLib.PowerSeries.umbralAct (Ring.inverse g) (X ^ n : K[X]) := by rfl

/-- Characterization of `p = g(D)⁻¹ X ^ n` as `g(D) p = X ^ n` when `constantCoeff g` is a
unit. -/
theorem umbralAct_inv_X_pow_eq_iff {g : K⟦X⟧}
    (hg : IsUnit (_root_.PowerSeries.constantCoeff g)) (p : K[X]) (n : ℕ) :
    p = PaperLib.PowerSeries.umbralAct (Ring.inverse g) (X ^ n : K[X]) ↔
      PaperLib.PowerSeries.umbralAct g p = X ^ n := by
  have hg' : IsUnit g := _root_.PowerSeries.isUnit_iff_constantCoeff.mpr hg
  constructor <;> intro hp
  · rw [hp, ← PaperLib.PowerSeries.umbralAct_mul, Ring.mul_inverse_cancel g hg',
      PaperLib.PowerSeries.umbralAct_one]
  · rw [← PaperLib.PowerSeries.umbralAct_one p, ← Ring.inverse_mul_cancel g hg',
      PaperLib.PowerSeries.umbralAct_mul, hp]

/-- Over a nontrivial commutative ring, `appellSeq g` is an Appell sequence whenever
`constantCoeff g` is a unit. -/
theorem isAppellSequence_appellSeq [Nontrivial K] {g : K⟦X⟧}
    (hg : IsUnit (_root_.PowerSeries.constantCoeff g)) :
    IsAppellSequence g (appellSeq g) := by
  have hg' : IsUnit g := _root_.PowerSeries.isUnit_iff_constantCoeff.mpr hg
  have hinv_cc : IsUnit (_root_.PowerSeries.constantCoeff (Ring.inverse g)) :=
    _root_.PowerSeries.isUnit_iff_constantCoeff.mp
      (IsUnit.of_mul_eq_one _ (Ring.inverse_mul_cancel g hg'))
  rw [isAppellSequence_iff, isShefferSequence_iff]
  refine ⟨fun n ↦ ?_, fun n k ↦ ?_⟩
  · rw [appellSeq_def, PaperLib.PowerSeries.degree_umbralAct_of_constantCoeff_isUnit hinv_cc,
      degree_X_pow]
  · rw [appellSeq_def, mul_comm g (_root_.PowerSeries.X ^ k),
      PaperLib.PowerSeries.umbralPair_mul_left, ← PaperLib.PowerSeries.umbralAct_mul,
      Ring.mul_inverse_cancel g hg', PaperLib.PowerSeries.umbralAct_one,
      PaperLib.PowerSeries.umbralPair_X_pow_X_pow]
    by_cases hnk : n = k
    · subst hnk; simp
    · rw [ite_eq_right hnk, ite_eq_right (Ne.symm hnk), mul_zero, mul_zero]

section AppellAlgebra
variable [Algebra ℚ K]

/-- Agreement of `appellSeq g` with `shefferSeq g X _`. -/
theorem appellSeq_eq_shefferSeq {g : K⟦X⟧}
    (hg : IsUnit (_root_.PowerSeries.constantCoeff g)) (n : ℕ) :
    appellSeq g n =
      shefferSeq g _root_.PowerSeries.X PaperLib.PowerSeries.isDeltaSeries_X n := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Subsingleton.elim _ _
  · exact congrFun (isAppellSequence_appellSeq hg).isShefferSequence.eq_shefferSeq n

/-- Operator-inverse characterization: `S` is Appell for `g` iff `S n = g(D)⁻¹ X ^ n`. -/
theorem isAppellSequence_iff_umbralAct_inv [Nontrivial K] {g : K⟦X⟧}
    (hg : IsUnit (_root_.PowerSeries.constantCoeff g)) (S : ℕ → K[X]) :
    IsAppellSequence g S ↔
      ∀ n, S n = PaperLib.PowerSeries.umbralAct (Ring.inverse g) (X ^ n : K[X]) := by
  refine ⟨fun hS n ↦ ?_, fun h ↦ ?_⟩
  · rw [← appellSeq_def, appellSeq_eq_shefferSeq hg n]
    exact congrFun hS.isShefferSequence.eq_shefferSeq n
  · have hS : S = appellSeq g := _root_.funext fun n ↦ (h n).trans (appellSeq_def g n).symm
    rw [hS]; exact isAppellSequence_appellSeq hg

/-- Operator characterization: `S` is Appell for `g` iff `g(D) S n = X ^ n`. -/
theorem isAppellSequence_iff_umbralAct_eq [Nontrivial K] {g : K⟦X⟧}
    (hg : IsUnit (_root_.PowerSeries.constantCoeff g)) (S : ℕ → K[X]) :
    IsAppellSequence g S ↔ ∀ n, PaperLib.PowerSeries.umbralAct g (S n) = X ^ n := by
  rw [isAppellSequence_iff_umbralAct_inv hg]
  exact forall_congr' fun n ↦ umbralAct_inv_X_pow_eq_iff hg (S n) n

/-- **Appell Derivative Identity**: `(S n).derivative = n • S (n - 1)`. -/
theorem IsAppellSequence.derivative_eq {g : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsAppellSequence g S) (n : ℕ) : (S n).derivative = (n : K) • S (n - 1) := by
  rw [← PaperLib.PowerSeries.umbralAct_X]; exact hS.isShefferSequence.umbralAct_eq n

/-- **Pincherle Recurrence**: `S (n + 1) = X * S n - umbralAct (d⁄dX g * Ring.inverse g) (S n)`. -/
theorem IsAppellSequence.succ_eq_X_mul_sub {g : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsAppellSequence g S) (n : ℕ) :
    S (n + 1) = X * S n - PaperLib.PowerSeries.umbralAct (d⁄dX g * Ring.inverse g) (S n) := by
  have : Nontrivial K := hS.isShefferSequence.nontrivial
  have hg := hS.isShefferSequence.isUnit_constantCoeff
  have hg' : IsUnit g := _root_.PowerSeries.isUnit_iff_constantCoeff.mpr hg
  have hS_inv := (isAppellSequence_iff_umbralAct_inv hg S).mp hS
  have hleib : d⁄dX (g * Ring.inverse g) = 0 := by
    rw [Ring.mul_inverse_cancel g hg', _root_.PowerSeries.derivative_one]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hleib
  have hd_inv : d⁄dX (Ring.inverse g) = -(d⁄dX g * Ring.inverse g) * Ring.inverse g := by
    have hmul := congrArg (Ring.inverse g * ·) hleib
    rw [mul_add, ← mul_assoc, Ring.inverse_mul_cancel g hg', one_mul, mul_zero] at hmul
    linear_combination hmul
  rw [hS_inv (n + 1), pow_succ', PaperLib.PowerSeries.umbralAct_X_mul, ← hS_inv n, hd_inv,
    neg_mul, PaperLib.PowerSeries.umbralAct_neg_left, PaperLib.PowerSeries.umbralAct_mul,
    ← hS_inv n, sub_eq_add_neg]

/-- **Appell Translation Identity**:
`(S n).comp (X + C y) = ∑ k ≤ n, n.choose k • (y ^ k • S (n - k))`. -/
theorem IsAppellSequence.comp_X_add_C {g : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsAppellSequence g S) (n : ℕ) (y : K) :
    (S n).comp (X + C y) = ∑ k ∈ Finset.range (n + 1), n.choose k • (y ^ k • S (n - k)) := by
  have : Nontrivial K := hS.isShefferSequence.nontrivial
  have hg := hS.isShefferSequence.isUnit_constantCoeff
  have hS_inv := (isAppellSequence_iff_umbralAct_inv hg S).mp hS
  rw [← taylor_apply, ← PaperLib.PowerSeries.umbralAct_rescale_exp, hS_inv n,
    ← PaperLib.PowerSeries.umbralAct_mul, mul_comm, PaperLib.PowerSeries.umbralAct_mul,
    PaperLib.PowerSeries.umbralAct_rescale_exp, taylor_X_pow, add_comm X (C y),
    add_pow (C y) X n]
  have hterm : ∀ k,
      C y ^ k * X ^ (n - k) * (n.choose k : K[X]) = n.choose k • (y ^ k • X ^ (n - k)) :=
    fun k ↦ by simp [smul_eq_C_mul, mul_comm]
  simp_rw [hterm]; rw [← PaperLib.PowerSeries.umbralOp_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_nsmul, map_smul, PaperLib.PowerSeries.umbralOp_apply, ← hS_inv (n - k)]

/-- **Appell Expansion Existence**: any `p` with `p.degree ≤ n` expands along `S 0, ..., S n`. -/
theorem IsAppellSequence.expansion_of_degree_le {g : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsAppellSequence g S) {p : K[X]} {n : ℕ} (hp : p.degree ≤ n) :
    p = ∑ k ∈ Finset.range (n + 1),
      (algebraMap ℚ K (1 / k !) * PaperLib.PowerSeries.umbralPair g (derivative^[k] p)) • S k := by
  refine (hS.isShefferSequence.poly_expansion p).trans ?_
  rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (natDegree_le_of_degree_le hp)))]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [PaperLib.PowerSeries.umbralPair_mul_left, PaperLib.PowerSeries.umbralAct_X_pow]
  · intro k _ hk; rw [Finset.mem_range, not_lt] at hk
    rw [PaperLib.PowerSeries.umbralPair_mul_left, PaperLib.PowerSeries.umbralAct_X_pow,
      iterate_derivative_eq_zero hk, PaperLib.PowerSeries.umbralPair_zero_right, mul_zero,
      zero_smul]

/-- **Appell Expansion Uniqueness**: if `p.degree ≤ n` and `p = ∑ k ≤ n, c k • S k`, then
`c k = (1 / k !) * ⟨g | p^(k)⟩` for all `k ≤ n`. -/
theorem IsAppellSequence.coeff_expansion {g : K⟦X⟧} {S : ℕ → K[X]}
    (hS : IsAppellSequence g S) {p : K[X]} {n : ℕ} (hpdeg : p.degree ≤ n) {c : ℕ → K}
    (hp : p = ∑ k ∈ Finset.range (n + 1), c k • S k) {k : ℕ} (hk : k ≤ n) :
    c k = algebraMap ℚ K (1 / k !) * PaperLib.PowerSeries.umbralPair g (derivative^[k] p) := by
  have hexp := hS.expansion_of_degree_le hpdeg
  have hdiff : (0 : K[X]) = ∑ j ∈ Finset.range (n + 1),
      (c j - algebraMap ℚ K (1 / j !) *
        PaperLib.PowerSeries.umbralPair g (derivative^[j] p)) • S j := by
    rw [← sub_self p]; nth_rw 1 [hp, hexp]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
  have h0 := hS.isShefferSequence.eq_coeff_umbralPair_of_sum_eq hdiff hk
  rw [PaperLib.PowerSeries.umbralPair_zero_right, mul_zero] at h0; exact sub_eq_zero.mp h0

end AppellAlgebra
end Appell

/-! ### 6. Euler--Appell Witness and Sharpness Obstructions -/

section Witnesses

private lemma euler_gen_isUnit_constantCoeff :
    IsUnit (_root_.PowerSeries.constantCoeff ((1 / 2 : ℚ) • (_root_.PowerSeries.exp ℚ + 1))) := by
  have hcc : _root_.PowerSeries.constantCoeff ((1 / 2 : ℚ) • (_root_.PowerSeries.exp ℚ + 1)) =
      1 := by
    rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [map_add, _root_.PowerSeries.coeff_smul, _root_.PowerSeries.coeff_exp,
      Nat.factorial_zero, Nat.cast_one, div_one, map_one, _root_.PowerSeries.coeff_one,
      smul_eq_mul]
    norm_num
  rw [hcc]; exact isUnit_one

private lemma umbralAct_euler_eq (p : ℚ[X]) :
    PaperLib.PowerSeries.umbralAct ((1 / 2 : ℚ) • (_root_.PowerSeries.exp ℚ + 1)) p =
      (1 / 2 : ℚ) • (p.comp (X + 1) + p) := by
  have h1 : _root_.PowerSeries.rescale (1 : ℚ) (_root_.PowerSeries.exp ℚ) =
      _root_.PowerSeries.exp ℚ := by simp
  rw [PaperLib.PowerSeries.umbralAct_smul_left, PaperLib.PowerSeries.umbralAct_add_left,
    ← h1, PaperLib.PowerSeries.umbralAct_rescale_exp, PaperLib.PowerSeries.umbralAct_one,
    taylor_apply, map_one]

/-- Non-vacuity witness: `(1 / 2) • (exp ℚ + 1)` defines the Euler--Appell sequence over `ℚ`. -/
theorem isAppellSequence_euler :
    IsAppellSequence ((1 / 2 : ℚ) • (_root_.PowerSeries.exp ℚ + 1))
      (appellSeq ((1 / 2 : ℚ) • (_root_.PowerSeries.exp ℚ + 1))) :=
  isAppellSequence_appellSeq euler_gen_isUnit_constantCoeff

private lemma appellSeq_euler_eq_iff (n : ℕ) (p : ℚ[X]) :
    appellSeq ((1 / 2 : ℚ) • (_root_.PowerSeries.exp ℚ + 1)) n = p ↔
      p.comp (X + 1) + p = 2 • X ^ n := by
  rw [appellSeq_def, eq_comm, umbralAct_inv_X_pow_eq_iff euler_gen_isUnit_constantCoeff,
    umbralAct_euler_eq]
  constructor <;> intro h
  · simpa only [smul_smul, show (2 : ℚ) * (1 / 2 : ℚ) = 1 by norm_num, one_smul,
      ← Nat.cast_smul_eq_nsmul ℚ 2, Nat.cast_ofNat] using congrArg ((2 : ℚ) • ·) h
  · simpa only [smul_smul, ← Nat.cast_smul_eq_nsmul ℚ 2, Nat.cast_ofNat,
      show (1 / 2 : ℚ) * (2 : ℚ) = 1 by norm_num, one_smul] using congrArg ((1 / 2 : ℚ) • ·) h

/-- Shift-difference identity for the Euler polynomials: `E_n(x + 1) + E_n(x) = 2 • x^n`. -/
theorem euler_shift_add (n : ℕ) :
    (appellSeq ((1 / 2 : ℚ) • (_root_.PowerSeries.exp ℚ + 1)) n).comp (X + 1) +
      appellSeq ((1 / 2 : ℚ) • (_root_.PowerSeries.exp ℚ + 1)) n = 2 • X ^ n :=
  (appellSeq_euler_eq_iff n _).mp rfl

/-- Zeroth Euler polynomial: `E_0(x) = 1`. -/
theorem euler_zero : appellSeq ((1 / 2 : ℚ) • (_root_.PowerSeries.exp ℚ + 1)) 0 = 1 := by
  rw [appellSeq_euler_eq_iff]; simp; norm_num

/-- First Euler polynomial: `E_1(x) = x - 1/2`. -/
theorem euler_one : appellSeq ((1 / 2 : ℚ) • (_root_.PowerSeries.exp ℚ + 1)) 1 = X - C (1 / 2) := by
  rw [appellSeq_euler_eq_iff]
  ext i; rcases i with _ | _ | i <;> simp [coeff_one, coeff_X] <;> norm_num

/-- Second Euler polynomial: `E_2(x) = x^2 - x`. -/
theorem euler_two : appellSeq ((1 / 2 : ℚ) • (_root_.PowerSeries.exp ℚ + 1)) 2 = X ^ 2 - X := by
  rw [appellSeq_euler_eq_iff]
  simp only [sub_comp, pow_comp, X_comp, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Obstruction when `constantCoeff g = 0`: no Sheffer sequence exists for `(g, f)`. -/
theorem not_exists_isShefferSequence_of_constantCoeff_eq_zero {K : Type*} [CommRing K]
    [Nontrivial K] {g : K⟦X⟧} (hg0 : _root_.PowerSeries.constantCoeff g = 0) (f : K⟦X⟧) :
    ¬ ∃ S : ℕ → K[X], IsShefferSequence g f S := fun ⟨_, hS⟩ ↦
  not_isUnit_zero (hg0 ▸ hS.isUnit_constantCoeff)

/-- Obstruction when `coeff 1 f = 0`: no Sheffer sequence exists for `(g, f)`. -/
theorem not_exists_isShefferSequence_of_coeff_one_eq_zero {K : Type*} [CommRing K]
    [Nontrivial K] (g : K⟦X⟧) {f : K⟦X⟧} (hf1 : _root_.PowerSeries.coeff 1 f = 0) :
    ¬ ∃ S : ℕ → K[X], IsShefferSequence g f S := fun ⟨_, hS⟩ ↦
  not_isUnit_zero (hf1 ▸ hS.isDeltaSeries.isUnit_coeff_one)

/-- Obstruction for compositional inversion: `X^2` has no right inverse `h` with
`constantCoeff h = 0`. -/
theorem not_exists_subst_X_sq_eq_X {K : Type*} [CommRing K] [Nontrivial K] :
    ¬ ∃ h : K⟦X⟧, _root_.PowerSeries.constantCoeff h = 0 ∧
      _root_.PowerSeries.subst h (_root_.PowerSeries.X ^ 2 : K⟦X⟧) = _root_.PowerSeries.X := by
  rintro ⟨h, hh0, hsub⟩
  have h1 := congrArg (_root_.PowerSeries.coeff 1) hsub
  rw [_root_.PowerSeries.subst_pow (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hh0),
    _root_.PowerSeries.subst_X (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hh0), sq,
    _root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ _root_.PowerSeries.coeff i h * _root_.PowerSeries.coeff j h),
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp [_root_.PowerSeries.coeff_zero_eq_constantCoeff, hh0] at h1

/-- Obstruction when `constantCoeff f ≠ 0`: no Sheffer sequence exists for `(g, f)`. -/
theorem not_exists_isShefferSequence_of_constantCoeff_ne_zero {K : Type*} [CommRing K]
    (g : K⟦X⟧) {f : K⟦X⟧} (hf0 : _root_.PowerSeries.constantCoeff f ≠ 0) :
    ¬ ∃ S : ℕ → K[X], IsShefferSequence g f S :=
  fun ⟨_, hS⟩ ↦ hf0 hS.isDeltaSeries.constantCoeff_eq_zero

/-- Sharpness obstruction over `DualNumber ℚ`: `DualNumber.eps` is nonzero yet non-invertible, so
neither `(C DualNumber.eps, X)` nor `(1, C DualNumber.eps * X)` admits a Sheffer sequence. -/
theorem not_exists_isShefferSequence_dualNumber_eps :
    (DualNumber.eps : DualNumber ℚ) ≠ 0 ∧
      (¬ ∃ S : ℕ → (DualNumber ℚ)[X],
        IsShefferSequence (_root_.PowerSeries.C DualNumber.eps) _root_.PowerSeries.X S) ∧
      (¬ ∃ S : ℕ → (DualNumber ℚ)[X],
        IsShefferSequence 1 (_root_.PowerSeries.C DualNumber.eps * _root_.PowerSeries.X) S) := by
  have heps_ne : (DualNumber.eps : DualNumber ℚ) ≠ 0 :=
    fun h ↦ by simpa using congrArg TrivSqZeroExt.snd h
  have heps_not_unit : ¬ IsUnit (DualNumber.eps : DualNumber ℚ) := by
    rw [DualNumber.eps, TrivSqZeroExt.isUnit_inr_iff]
    exact not_subsingleton_iff_nontrivial.mpr inferInstance
  refine ⟨heps_ne, fun ⟨_, hS⟩ ↦ heps_not_unit ?_, fun ⟨_, hS⟩ ↦ heps_not_unit ?_⟩
  · exact _root_.PowerSeries.constantCoeff_C (R := DualNumber ℚ) DualNumber.eps ▸
      hS.isUnit_constantCoeff
  · have hunit := hS.isDeltaSeries.isUnit_coeff_one
    rwa [_root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_X, ite_eq_left rfl,
      mul_one] at hunit

end Witnesses
end PaperLib.Polynomial
end
