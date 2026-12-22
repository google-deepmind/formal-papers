module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Order.Basic
public import TauCeti.Algebra.Polynomial.Sturm.OneSided

import PaperLib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Coeff.SignVariations
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.Algebra.Polynomial.Sturm.Infinity
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Data.Finset.Jumps

/-!
# The Budan–Fourier Theorem on Derivative Sign Variations

This module develops the Budan–Fourier theorem for univariate polynomials over ordered rings and
ordered real closed fields, extending `Mathlib.Algebra.Polynomial.RuleOfSigns`,
`TauCeti.Algebra.Polynomial.Taylor`, `TauCeti.Algebra.Polynomial.Sturm.OneSided`, and
`PaperLib.Algebra.Polynomial.RuleOfSigns`.

## Main declarations

* `Polynomial.budanSeq`: the list `[P, P', …, P^{(deg P)}]` of iterated formal derivatives.
* `Polynomial.budanVariations`: the number of sign variations of `Polynomial.budanSeq P` evaluated
  at `x`.
* `Polynomial.budanVariations_eq_signVariations_taylor`, `Polynomial.budanVariations_zero_right`,
  `Polynomial.budanVariations_taylor`, `Polynomial.budanVariations_comp_C_mul_X_add_C`,
  `Polynomial.budanVariations_add_budanVariations_comp_neg_X_le`: Taylor-shift identification,
  evaluation at `0` recovering Descartes' `Polynomial.signVariations`, affine scaling, and the
  variation–reflection bound at any base point.
* `Polynomial.signVariationsRight_budanSeq_eq`,
  `Polynomial.exists_even_jump_signVariationsLeft_budanSeq`,
  `Polynomial.exists_Ioo_budanVariations_eq_right`,
  `Polynomial.exists_Ioo_budanVariations_eq_left`,
  `Polynomial.eventually_nhdsWithin_Ioi_budanVariations_eq`,
  `Polynomial.exists_even_jump_budanVariations_left`: local right-continuity and left-hand
  multiplicity-plus-even-defect jumps over any ordered field.
* `Polynomial.exists_add_two_mul_add_eq_budanVariations`,
  `Polynomial.exists_add_two_mul_eq_budanVariations_sub`, `Polynomial.budanVariations_antitone`,
  `Polynomial.exists_even_roots_countP_Ioc_eq_budanVariations_sub_int`,
  `Polynomial.roots_countP_Ioc_le_budanVariations_sub`,
  `Polynomial.even_budanVariations_sub_roots_countP_Ioc`,
  `Polynomial.exists_add_two_mul_add_eq_budanVariations_Ioo`,
  `Polynomial.exists_add_two_mul_eq_budanVariations_sub_Ioo`,
  `Polynomial.exists_even_roots_countP_Ioo_eq_budanVariations_sub_int`,
  `Polynomial.roots_countP_Ioo_le_budanVariations_sub`,
  `Polynomial.even_budanVariations_sub_roots_countP_Ioo`,
  `Polynomial.exists_add_two_mul_add_eq_budanVariations_Icc`,
  `Polynomial.exists_add_two_mul_eq_budanVariations_sub_Icc`,
  `Polynomial.roots_countP_Icc_le_budanVariations_sub`,
  `Polynomial.even_budanVariations_sub_roots_countP_Icc`,
  `Polynomial.exists_atTop_budanVariations_eq_zero`,
  `Polynomial.exists_add_two_mul_eq_budanVariations_gt`,
  `Polynomial.even_budanVariations_sub_roots_countP_gt`,
  `Polynomial.exists_add_two_mul_eq_signVariations_of_isRealClosed`,
  `Polynomial.even_signVariations_sub_roots_countP_pos_of_isRealClosed`,
  `Polynomial.not_isRoot_of_mem_Ioc_of_budanVariations_eq`,
  `Polynomial.not_isRoot_of_mem_Icc_of_budanVariations_eq`,
  `Polynomial.eval_pos_of_mem_Icc_of_budanVariations_eq`,
  `Polynomial.existsUnique_root_Ioc_of_budanVariations_eq_succ`: the Budan–Fourier theorem with
  exact multiplicity parity on half-open, open, and closed intervals, Descartes parity,
  monotonicity, interval nonvanishing and positivity certificates, and unique simple root isolation
  over any ordered real closed field (in particular `ℝ`).
* `Polynomial.budan_quartic_real_certificate`: real isolation and positivity certificates for a
  degree-`4` polynomial with positive even defect.

## References

* Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, *Koebe's theorem for trinomials with fold
  symmetry*, arXiv:2206.01697 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open Set Topology
open scoped Filter

/-! ### 1. The Budan Sequence and Derivative Sign Variations -/

section Definitions

section Semiring

variable {R : Type*} [Semiring R]

/-- The Budan sequence of iterated formal derivatives `[P, P', …, P^{(P.natDegree)}]`. -/
@[expose] noncomputable def budanSeq (P : R[X]) : List R[X] :=
  (List.range (P.natDegree + 1)).map (fun k ↦ derivative^[k] P)

/-- Definitional formula for `Polynomial.budanSeq`. -/
theorem budanSeq_def (P : R[X]) :
    budanSeq P = (List.range (P.natDegree + 1)).map (fun k ↦ derivative^[k] P) :=
  rfl

@[simp, grind =]
theorem length_budanSeq (P : R[X]) : (budanSeq P).length = P.natDegree + 1 := by
  simp [budanSeq_def]

@[simp, grind =]
theorem getElem_budanSeq (P : R[X]) (k : ℕ) (hk : k < (budanSeq P).length) :
    (budanSeq P)[k] = derivative^[k] P := by
  simp only [budanSeq_def, List.getElem_map, List.getElem_range]

/-- Option-valued indexing into `Polynomial.budanSeq`. -/
theorem budanSeq_getElem? (P : R[X]) (k : ℕ) :
    (budanSeq P)[k]? = if k ≤ P.natDegree then some (derivative^[k] P) else none := by
  split_ifs with hk
  · have hlt : k < (budanSeq P).length := by simp [hk]
    exact (List.getElem?_eq_getElem hlt).trans (by rw [getElem_budanSeq])
  · have hge : (budanSeq P).length ≤ k := by simp; omega
    exact List.getElem?_eq_none hge

@[simp]
theorem mem_budanSeq {P q : R[X]} :
    q ∈ budanSeq P ↔ ∃ k ≤ P.natDegree, derivative^[k] P = q := by
  simp only [budanSeq_def, List.mem_map, List.mem_range, Nat.lt_succ_iff]

theorem mem_budanSeq_self (P : R[X]) : P ∈ budanSeq P :=
  mem_budanSeq.mpr ⟨0, Nat.zero_le _, rfl⟩

@[simp, grind =]
theorem budanSeq_head? (P : R[X]) : (budanSeq P).head? = some P := by
  rw [List.head?_eq_getElem?, budanSeq_getElem?]
  simp

@[simp, grind =]
theorem budanSeq_zero : budanSeq (0 : R[X]) = [0] := by
  simp [budanSeq_def]

@[simp, grind =]
theorem budanSeq_C (c : R) : budanSeq (C c) = [C c] := by
  simp [budanSeq_def]

/-- Fixed-degree `List.ofFn` representation of `Polynomial.budanSeq`. -/
theorem budanSeq_eq_of_natDegree_eq {P : R[X]} {m : ℕ} (hm : P.natDegree = m) :
    budanSeq P = List.ofFn fun k : Fin (m + 1) ↦ derivative^[k.val] P := by
  refine List.ext_getElem (by simp [hm]) fun k hk₁ hk₂ ↦ ?_
  rw [getElem_budanSeq, List.getElem_ofFn]

/-- Strictly injective coefficient ring homomorphisms commute with `Polynomial.budanSeq`. -/
theorem budanSeq_map {S : Type*} [Semiring S] (P : R[X]) (f : R →+* S)
    (hf : Function.Injective f) :
    budanSeq (P.map f) = (budanSeq P).map (Polynomial.map f) := by
  rw [budanSeq_def, budanSeq_def, natDegree_map_eq_of_injective hf, List.map_map]
  refine List.map_congr_left fun k _ ↦ ?_
  exact iterate_derivative_map P f k

end Semiring

section RingAndNoZeroDivisors

@[simp]
theorem budanSeq_neg {R : Type*} [Ring R] (P : R[X]) :
    budanSeq (-P) = (budanSeq P).map Neg.neg := by
  rw [budanSeq_def, budanSeq_def, natDegree_neg, List.map_map]
  refine List.map_congr_left fun k _ ↦ ?_
  simp

/-- Scaling by a nonzero constant scales every entry of `Polynomial.budanSeq`. -/
theorem budanSeq_C_mul {R : Type*} [Semiring R] [NoZeroDivisors R] {c : R} (hc : c ≠ 0)
    (P : R[X]) :
    budanSeq (C c * P) = (budanSeq P).map (C c * ·) := by
  rw [budanSeq_def, budanSeq_def, natDegree_C_mul hc, List.map_map]
  refine List.map_congr_left fun k _ ↦ ?_
  exact iterate_derivative_C_mul c P k

/-- Every entry of `Polynomial.budanSeq P` is nonzero when `P ≠ 0` over a characteristic-zero
domain. -/
theorem ne_zero_of_mem_budanSeq {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {P : R[X]} (hP : P ≠ 0) {q : R[X]} (hq : q ∈ budanSeq P) : q ≠ 0 := by
  obtain ⟨k, hk, rfl⟩ := mem_budanSeq.mp hq
  have hhasse := congrFun (factorial_smul_hasseDeriv (R := R) (k := k)) P
  have hcoeff : (derivative^[k] P).coeff (P.natDegree - k) ≠ 0 := by
    rw [← hhasse, LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul,
      hasseDeriv_coeff, Nat.sub_add_cancel hk]
    have hfac : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hchoose : (P.natDegree.choose k : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    exact mul_ne_zero hfac (mul_ne_zero hchoose (leadingCoeff_ne_zero.mpr hP))
  intro hz
  rw [hz, coeff_zero] at hcoeff
  exact hcoeff rfl

/-- Over a characteristic-zero integral domain, the top entry `(derivative^[P.natDegree] P)` of
`Polynomial.budanSeq P` is a nonzero constant, hence evaluates nonzero everywhere. -/
theorem eval_iterate_derivative_natDegree_ne_zero {R : Type*} [Semiring R] [NoZeroDivisors R]
    [CharZero R] {P : R[X]} (hP : P ≠ 0) (x : R) :
    (derivative^[P.natDegree] P).eval x ≠ 0 := by
  have hhasse := congrFun (factorial_smul_hasseDeriv (R := R) (k := P.natDegree)) P
  rw [← hhasse, LinearMap.smul_apply, eval_smul, nsmul_eq_mul, hasseDeriv_natDegree_eq_C, eval_C]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (leadingCoeff_ne_zero.mpr hP)

end RingAndNoZeroDivisors

section VariationsBasic

variable {R : Type*} [Semiring R] [LinearOrder R]

/-- The Budan variation count `V_P(x)` of a polynomial `P` at `x`: the number of sign variations
in the evaluated sequence `[P(x), P'(x), …, P^{(P.natDegree)}(x)]`. -/
@[expose] noncomputable def budanVariations (P : R[X]) (x : R) : ℕ :=
  ((budanSeq P).map (fun q ↦ q.eval x)).signVariations

/-- Definitional formula for `Polynomial.budanVariations`. -/
theorem budanVariations_def (P : R[X]) (x : R) :
    budanVariations P x = ((budanSeq P).map (fun q ↦ q.eval x)).signVariations :=
  rfl

/-- `Polynomial.budanVariations` agrees with `TauCeti.Sturm.signVariationsAt` on
`Polynomial.budanSeq P`. -/
theorem budanVariations_eq_signVariationsAt (P : R[X]) (x : R) :
    budanVariations P x = TauCeti.Sturm.signVariationsAt (budanSeq P) x := by
  rw [budanVariations_def, TauCeti.Sturm.signVariationsAt_def]

@[simp, grind =]
theorem budanVariations_zero (x : R) : budanVariations (0 : R[X]) x = 0 := by
  simp [budanVariations_def]

@[simp, grind =]
theorem budanVariations_C (c x : R) : budanVariations (C c) x = 0 := by
  simp [budanVariations_def]

@[simp]
theorem budanVariations_map {S : Type*} [Semiring S] [LinearOrder S] (P : R[X]) (f : R →+* S)
    (hf : StrictMono f) (x : R) :
    budanVariations (P.map f) (f x) = budanVariations P x := by
  rw [budanVariations_def, budanVariations_def, budanSeq_map P f hf.injective, List.map_map]
  apply List.signVariations_congr
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun q _ ↦ q.sign_eval_map f hf x

private theorem list_signVariations_append_replicate_zero {α : Type*} [Zero α] [LinearOrder α]
    (l : List α) (n : ℕ) :
    List.signVariations (l ++ List.replicate n 0) = List.signVariations l := by
  rw [← List.signVariations_reverse, List.reverse_append, List.reverse_replicate]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.signVariations_zero_cons, ih]

/-- Evaluating `Polynomial.budanVariations P x` using `List.ofFn` when `P.natDegree = m`. -/
theorem budanVariations_eq_of_natDegree_eq {P : R[X]} {m : ℕ} (hm : P.natDegree = m) (x : R) :
    budanVariations P x =
      List.signVariations (List.ofFn fun k : Fin (m + 1) ↦ (derivative^[k.val] P).eval x) := by
  rw [budanVariations_def, budanSeq_eq_of_natDegree_eq hm, List.map_ofFn]
  rfl

/-- Evaluating `Polynomial.budanVariations P x` using `List.ofFn` for any upper degree bound
`P.natDegree ≤ m`. -/
theorem budanVariations_eq_of_natDegree_le {P : R[X]} {m : ℕ} (hm : P.natDegree ≤ m) (x : R) :
    budanVariations P x =
      List.signVariations (List.ofFn fun k : Fin (m + 1) ↦ (derivative^[k.val] P).eval x) := by
  have hsplit :
      (List.ofFn fun k : Fin (m + 1) ↦ (derivative^[k.val] P).eval x) =
        ((budanSeq P).map (fun q ↦ q.eval x)) ++ List.replicate (m - P.natDegree) 0 := by
    refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
    simp only [List.length_ofFn] at hk₁
    by_cases hkp : k ≤ P.natDegree
    · have hk_lt : k < ((budanSeq P).map (fun q ↦ q.eval x)).length := by simp; omega
      rw [List.getElem_append_left hk_lt, List.getElem_ofFn, List.getElem_map,
        getElem_budanSeq]
    · have hk_lt : ¬ k < ((budanSeq P).map (fun q ↦ q.eval x)).length := by simp; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hk_lt), List.getElem_ofFn,
        List.getElem_replicate]
      have hgt : P.natDegree < k := Nat.lt_of_not_ge hkp
      rw [iterate_derivative_eq_zero hgt, eval_zero]
  rw [hsplit, list_signVariations_append_replicate_zero, budanVariations_def]

end VariationsBasic

section VariationsRing

@[simp, grind =]
theorem budanVariations_neg {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (P : R[X]) (x : R) :
    budanVariations (-P) x = budanVariations P x := by
  have hmap :
      (budanSeq (-P)).map (fun q ↦ q.eval x) =
        ((budanSeq P).map (fun q ↦ q.eval x)).map Neg.neg := by
    rw [budanSeq_neg, List.map_map, List.map_map]
    exact List.map_congr_left fun q _ ↦ by simp
  rw [budanVariations_def, budanVariations_def, hmap]
  exact List.signVariations_map_of_sign_eq_neg (fun y ↦ Left.sign_neg y) _

@[simp]
theorem budanVariations_C_mul {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {c : R} (hc : c ≠ 0) (P : R[X]) (x : R) :
    budanVariations (C c * P) x = budanVariations P x := by
  rw [budanVariations_def, budanVariations_def, budanSeq_C_mul hc, List.map_map]
  simpa [Function.comp_def, List.map_map] using
    List.signVariations_map_mul_left ((budanSeq P).map (fun q ↦ q.eval x)) hc

end VariationsRing

end Definitions

/-! ### 2. Taylor Shift Bridge, Reflection Bound, and Descartes' Rule -/

section TaylorBridge

/-- **Budan–Taylor identity**: over any linearly ordered strict ordered semiring,
`budanVariations P x` equals the Descartes coefficient sign variations of the Taylor shift
`Polynomial.taylor x P`. -/
theorem budanVariations_eq_signVariations_taylor {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : R[X]) (x : R) :
    budanVariations P x = (taylor x P).signVariations := by
  rw [budanVariations_def,
    signVariations_eq_signVariations_map_coeff_range (natDegree_taylor P x).le]
  apply List.signVariations_congr
  simp only [budanSeq_def, List.map_map, Function.comp_def]
  refine List.map_congr_left fun k _ ↦ ?_
  have hderiv : derivative^[k] P = (Nat.factorial k) • hasseDeriv k P :=
    (congrFun (factorial_smul_hasseDeriv (R := R) (k := k)) P).symm
  have heval : (derivative^[k] P).eval x = (Nat.factorial k : R) * (hasseDeriv k P).eval x := by
    rw [hderiv]
    simp [nsmul_eq_mul]
  have hfac_pos : (0 : R) < (Nat.factorial k : R) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsign_pos : ∀ {c y : R}, 0 < c → SignType.sign (c * y) = SignType.sign y := by
    intro c y hc
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [sign_neg (by simpa using mul_lt_mul_of_pos_left hy hc), sign_neg hy]
    · simp
    · rw [sign_pos (mul_pos hc hy), sign_pos hy]
  rw [heval, hsign_pos hfac_pos, taylor_coeff]

/-- At `x = 0`, `Polynomial.budanVariations` recovers Descartes' coefficient sign variations
`P.signVariations`. -/
theorem budanVariations_zero_right {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (P : R[X]) :
    budanVariations P 0 = P.signVariations := by
  rw [budanVariations_eq_signVariations_taylor, taylor_zero]

/-- Evaluating `budanVariations` of a Taylor shift `taylor a P` at `b` equals evaluating
`budanVariations P` at `b + a`. -/
theorem budanVariations_taylor {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    (P : R[X]) (a b : R) :
    budanVariations (taylor a P) b = budanVariations P (b + a) := by
  rw [budanVariations_eq_signVariations_taylor, taylor_taylor,
    budanVariations_eq_signVariations_taylor]

/-- Positive affine reparametrization `X ↦ a X + b` (`a > 0`) transports `budanVariations` at `x`
to `a * x + b`. -/
theorem budanVariations_comp_C_mul_X_add_C {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : R[X]) {a : R} (ha : 0 < a) (b x : R) :
    budanVariations (P.comp (C a * X + C b)) x = budanVariations P (a * x + b) := by
  have hdeg : (P.comp (C a * X + C b)).natDegree = P.natDegree :=
    natDegree_comp_C_mul_X_add_C ha.ne' b P
  rw [budanVariations_eq_of_natDegree_eq hdeg x,
    budanVariations_eq_of_natDegree_eq (m := P.natDegree) rfl (a * x + b)]
  apply List.signVariations_congr
  rw [List.map_ofFn, List.map_ofFn]
  congr 1
  funext k
  dsimp only [Function.comp_def]
  rw [iterate_derivative_comp_C_mul_X_add_C, eval_mul, eval_C, eval_comp, eval_add, eval_mul,
    eval_C, eval_X, eval_C, sign_mul, sign_pos (pow_pos ha k.val), one_mul]

/-- **Pointwise variation–reflection bound**: at every point `x`, the sum of `budanVariations P x`
and the reflected count `budanVariations (P.comp (-X)) (-x)` is at most
`P.natDegree - P.rootMultiplicity x`. -/
theorem budanVariations_add_budanVariations_comp_neg_X_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : R[X]) (x : R) :
    budanVariations P x + budanVariations (P.comp (-X)) (-x) ≤
      P.natDegree - P.rootMultiplicity x := by
  have hcomp : taylor (-x) (P.comp (-X)) = (taylor x P).comp (-X) := by
    rw [taylor_apply, taylor_apply, comp_assoc, comp_assoc]
    congr 1
    simp only [neg_comp, add_comp, X_comp, C_comp, C_neg]
    abel
  rw [budanVariations_eq_signVariations_taylor, budanVariations_eq_signVariations_taylor, hcomp,
    ← natDegree_taylor P x, ← natTrailingDegree_taylor P x]
  exact signVariations_add_signVariations_comp_neg_X_le (taylor x P)

/-- `budanVariations P x` never exceeds `P.natDegree`. -/
theorem budanVariations_le_natDegree {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : R[X]) (x : R) :
    budanVariations P x ≤ P.natDegree :=
  (Nat.le_add_right _ _).trans
    ((budanVariations_add_budanVariations_comp_neg_X_le P x).trans (Nat.sub_le _ _))

/-- Shifted Descartes' upper bound: the number of roots of `P` strictly greater than `x` (counted
with multiplicity) is at most `budanVariations P x`. -/
theorem roots_countP_gt_le_budanVariations {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : R[X]) (x : R) :
    P.roots.countP (x < ·) ≤ budanVariations P x := by
  rw [budanVariations_eq_signVariations_taylor]
  have hdes := (taylor x P).roots_countP_pos_le_signVariations
  have hcnt : (taylor x P).roots.countP (0 < ·) = P.roots.countP (x < ·) := by
    rw [roots_taylor, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    exact Multiset.countP_congr rfl fun r _ ↦ propext sub_pos
  rwa [← hcnt]

end TaylorBridge

/-! ### 3. Local Right-Continuity and Left-Hand Multiplicity Jumps -/

section LocalJumps

open TauCeti.Sturm

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private noncomputable def derivChain (p : R[X]) : ℕ → List R[X]
  | 0 => []
  | m + 1 => p :: derivChain p.derivative m

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma derivChain_eq_range (p : R[X]) (m : ℕ) :
    derivChain p m = (List.range m).map (fun k ↦ derivative^[k] p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [derivChain, ih p.derivative, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def, Function.iterate_succ_apply]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma budanSeq_eq_derivChain (P : R[X]) :
    budanSeq P = derivChain P (P.natDegree + 1) :=
  (derivChain_eq_range P (P.natDegree + 1)).symm

private lemma sign_odd_jump_arith (s₀ s₁ : SignType) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) :
    (if s₀ * -s₁ = -1 then 1 else 0) + 1 = (if s₀ * s₁ = -1 then 1 else 0) ∨
      (if s₀ * -s₁ = -1 then 1 else 0) = (if s₀ * s₁ = -1 then 1 else 0) + 1 := by
  revert hs₀ hs₁
  cases s₀ <;> cases s₁ <;> decide

private lemma sign_even_jump_arith (s₀ s₁ : SignType) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (r : ℕ) :
    ∃ δ : ℕ,
      r + (if s₀ * ((-1 : SignType) ^ r * s₁) = -1 then 1 else 0) =
        (if s₀ * s₁ = -1 then 1 else 0) + 2 * δ := by
  rcases Nat.even_or_odd r with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hp : (-1 : SignType) ^ (q + q) = 1 := Even.neg_one_pow ⟨q, rfl⟩
    rw [hp, one_mul]
    exact ⟨q, by omega⟩
  · have hp : (-1 : SignType) ^ (2 * q + 1) = -1 := Odd.neg_one_pow ⟨q, rfl⟩
    rw [hp, neg_one_mul]
    rcases sign_odd_jump_arith s₀ s₁ hs₀ hs₁ with h | h
    · exact ⟨q, by omega⟩
    · exact ⟨q + 1, by omega⟩

private lemma local_budan_jumps (x : R) :
    ∀ (m : ℕ) (p : R[X]), (derivative^[m] p).eval x ≠ 0 →
      List.firstSign ((derivChain p (m + 1)).map (fun q ↦ q.eval x)) = p.derivSignRight x ∧
        signVariationsRight (derivChain p (m + 1)) x =
          signVariationsAt (derivChain p (m + 1)) x ∧
        ∃ d : ℕ,
          signVariationsLeft (derivChain p (m + 1)) x =
            signVariationsAt (derivChain p (m + 1)) x + p.rootMultiplicity x + 2 * d
  | 0, p, hx => by
    have hx0 : p.eval x ≠ 0 := by simpa using hx
    refine ⟨?_, ?_, 0, ?_⟩
    · simp [derivChain, List.firstSign_singleton, signRight_of_eval_ne_zero hx0]
    · simp [derivChain]
    · simp [derivChain, rootMultiplicity_eq_zero hx0]
  | k + 1, p, hx => by
    have hkx : (derivative^[k] p.derivative).eval x ≠ 0 := by
      simpa only [Function.iterate_succ_apply] using hx
    have hp : p ≠ 0 := by
      intro h0
      subst h0
      simp at hx
    have hpd : p.derivative ≠ 0 := by
      intro h0
      rw [h0] at hkx
      simp at hkx
    obtain ⟨ih_first, ih_right, d, ih_left⟩ := local_budan_jumps x k p.derivative hkx
    have hfirst_R :
        List.firstSign ((derivChain p.derivative (k + 1)).map (·.derivSignRight x)) =
          p.derivative.derivSignRight x := by
      rw [derivChain, List.map_cons,
        List.firstSign_cons_of_ne_zero _
          (derivSignRight_eq_signRight p.derivative x ▸ signRight_eq_zero_iff.not.mpr hpd)]
      cases p.derivative.derivSignRight x <;> decide
    have hfirst_L :
        List.firstSign ((derivChain p.derivative (k + 1)).map (·.derivSignLeft x)) =
          p.derivative.derivSignLeft x := by
      rw [derivChain, List.map_cons,
        List.firstSign_cons_of_ne_zero _ ((derivSignLeft_eq_zero_iff _ _).not.mpr hpd)]
      cases p.derivative.derivSignLeft x <;> decide
    have hR_step :
        signVariationsRight (derivChain p (k + 2)) x =
          (if p.derivSignRight x * p.derivative.derivSignRight x = -1 then 1 else 0) +
            signVariationsRight (derivChain p.derivative (k + 1)) x := by
      rw [derivChain, signVariationsRight_def, List.map_cons, List.signVariations_cons,
        ← signVariationsRight_def, hfirst_R]
      have hs : SignType.sign (p.derivSignRight x) = p.derivSignRight x := by
        cases p.derivSignRight x <;> decide
      rw [hs]
    have hL_step :
        signVariationsLeft (derivChain p (k + 2)) x =
          (if p.derivSignLeft x * p.derivative.derivSignLeft x = -1 then 1 else 0) +
            signVariationsLeft (derivChain p.derivative (k + 1)) x := by
      rw [derivChain, signVariationsLeft_def, List.map_cons, List.signVariations_cons,
        ← signVariationsLeft_def, hfirst_L]
      have hs : SignType.sign (p.derivSignLeft x) = p.derivSignLeft x := by
        cases p.derivSignLeft x <;> decide
      rw [hs]
    have hAt_step :
        signVariationsAt (derivChain p (k + 2)) x =
          (if SignType.sign (p.eval x) * p.derivative.derivSignRight x = -1 then 1 else 0) +
            signVariationsAt (derivChain p.derivative (k + 1)) x := by
      rw [derivChain, signVariationsAt_cons, ih_first]
    by_cases hpx : p.eval x = 0
    · have hR_deriv : p.derivative.derivSignRight x = p.derivSignRight x :=
        derivSignRight_derivative_of_isRoot hpx
      have hL_deriv : p.derivative.derivSignLeft x = -p.derivSignLeft x :=
        derivSignLeft_derivative_of_isRoot hpx
      have hfirst_out :
          List.firstSign ((derivChain p (k + 2)).map (fun q ↦ q.eval x)) = p.derivSignRight x := by
        rw [derivChain, List.map_cons, hpx, List.firstSign_zero_cons, ih_first, hR_deriv]
      have hself_ne : p.derivSignRight x * p.derivSignRight x ≠ -1 := by
        cases p.derivSignRight x <;> decide
      have hR_out :
          signVariationsRight (derivChain p (k + 2)) x =
            signVariationsAt (derivChain p (k + 2)) x := by
        rw [hR_step, hAt_step, hpx, sign_zero, zero_mul, hR_deriv, ite_eq_right hself_ne, ih_right]
        simp
      have hL_ne : p.derivSignLeft x ≠ 0 := (derivSignLeft_eq_zero_iff _ _).not.mpr hp
      have hL_opp : p.derivSignLeft x * -p.derivSignLeft x = -1 := by
        cases h : p.derivSignLeft x
        · exact absurd h hL_ne
        · decide
        · decide
      have hm_pos : 1 ≤ p.rootMultiplicity x := (rootMultiplicity_pos hp).mpr hpx
      have hm_deriv : p.derivative.rootMultiplicity x = p.rootMultiplicity x - 1 :=
        derivative_rootMultiplicity_of_root hpx
      refine ⟨hfirst_out, hR_out, d, ?_⟩
      rw [hL_step, hAt_step, hpx, sign_zero, zero_mul, hL_deriv, ite_eq_left hL_opp, ih_left]
      simp [hm_deriv]
      omega
    · have hm0 : p.rootMultiplicity x = 0 := rootMultiplicity_eq_zero hpx
      have hR_eq : p.derivSignRight x = SignType.sign (p.eval x) :=
        derivSignRight_eq_sign_eval p hpx
      have hL_eq : p.derivSignLeft x = SignType.sign (p.eval x) :=
        derivSignLeft_eq_sign_eval p hpx
      have hfirst_out :
          List.firstSign ((derivChain p (k + 2)).map (fun q ↦ q.eval x)) = p.derivSignRight x := by
        rw [derivChain, List.map_cons, List.firstSign_cons_of_ne_zero _ hpx, hR_eq]
      have hR_out :
          signVariationsRight (derivChain p (k + 2)) x =
            signVariationsAt (derivChain p (k + 2)) x := by
        rw [hR_step, hAt_step, hR_eq, ih_right]
      have hs0 : SignType.sign (p.eval x) ≠ 0 := sign_ne_zero.mpr hpx
      have hs1 : p.derivative.derivSignRight x ≠ 0 :=
        derivSignRight_eq_signRight p.derivative x ▸ signRight_eq_zero_iff.not.mpr hpd
      obtain ⟨δ, hδ⟩ := sign_even_jump_arith (SignType.sign (p.eval x))
        (p.derivative.derivSignRight x) hs0 hs1 (p.derivative.rootMultiplicity x)
      refine ⟨hfirst_out, hR_out, δ + d, ?_⟩
      rw [hL_step, hAt_step, hL_eq, derivSignLeft_def, hm0, ih_left]
      omega

/-- **Right-hand equality**: at every `x`, the right-hand sign variations of `Polynomial.budanSeq P`
equal `budanVariations P x`. -/
theorem signVariationsRight_budanSeq_eq (P : R[X]) (x : R) :
    signVariationsRight (budanSeq P) x = budanVariations P x := by
  by_cases hP : P = 0
  · subst hP; simp
  have htop : (derivative^[P.natDegree] P).eval x ≠ 0 :=
    eval_iterate_derivative_natDegree_ne_zero hP x
  rw [budanVariations_eq_signVariationsAt, budanSeq_eq_derivChain]
  exact (local_budan_jumps x P.natDegree P htop).2.1

/-- **Left-hand jump identity**: at every `x`, the left-hand sign variations of
`Polynomial.budanSeq P` equal `budanVariations P x + P.rootMultiplicity x + 2 * d` for some
`d : ℕ`. -/
theorem exists_even_jump_signVariationsLeft_budanSeq (P : R[X]) (x : R) :
    ∃ d : ℕ,
      signVariationsLeft (budanSeq P) x = budanVariations P x + P.rootMultiplicity x + 2 * d := by
  by_cases hP : P = 0
  · subst hP; exact ⟨0, by simp⟩
  have htop : (derivative^[P.natDegree] P).eval x ≠ 0 :=
    eval_iterate_derivative_natDegree_ne_zero hP x
  rw [budanVariations_eq_signVariationsAt, budanSeq_eq_derivChain]
  exact (local_budan_jumps x P.natDegree P htop).2.2

/-- Just to the right of any point `x`, `budanVariations P` is constant and equal to
`budanVariations P x`. -/
theorem exists_Ioo_budanVariations_eq_right (P : R[X]) (x : R) :
    ∃ u, x < u ∧ ∀ y ∈ Set.Ioo x u, budanVariations P y = budanVariations P x := by
  obtain ⟨u, hxu, hu⟩ := exists_signVariationsRight (budanSeq P) x
  exact ⟨u, hxu, fun y hy ↦
    (budanVariations_eq_signVariationsAt P y).trans
      ((hu y hy).trans (signVariationsRight_budanSeq_eq P x))⟩

/-- Metric-style right-continuity of `budanVariations P`: for every `x`, there is `ε > 0` such that
`budanVariations P y = budanVariations P x` for all `y ∈ (x, x + ε)`. -/
theorem exists_pos_forall_Ioo_budanVariations_eq_right (P : R[X]) (x : R) :
    ∃ ε > 0, ∀ y ∈ Set.Ioo x (x + ε), budanVariations P y = budanVariations P x := by
  obtain ⟨u, hxu, hu⟩ := exists_Ioo_budanVariations_eq_right P x
  refine ⟨u - x, sub_pos.mpr hxu, fun y hy ↦ hu y ⟨hy.1, ?_⟩⟩
  simpa only [add_sub_cancel] using hy.2

/-- Just to the left of any point `x`, `budanVariations P` equals
`budanVariations P x + P.rootMultiplicity x + 2 * d` for some `d : ℕ`. -/
theorem exists_Ioo_budanVariations_eq_left (P : R[X]) (x : R) :
    ∃ l < x, ∃ d : ℕ, ∀ y ∈ Set.Ioo l x,
      budanVariations P y = budanVariations P x + P.rootMultiplicity x + 2 * d := by
  obtain ⟨l, hlx, hl⟩ := exists_signVariationsLeft (budanSeq P) x
  obtain ⟨d, hd⟩ := exists_even_jump_signVariationsLeft_budanSeq P x
  exact ⟨l, hlx, d, fun y hy ↦
    (budanVariations_eq_signVariationsAt P y).trans ((hl y hy).trans hd)⟩

/-- Topological right-limit constancy of `budanVariations P` along `𝓝[>] x`. -/
theorem eventually_nhdsWithin_Ioi_budanVariations_eq [TopologicalSpace R] [OrderTopology R]
    (P : R[X]) (x : R) :
    ∀ᶠ y in 𝓝[>] x, budanVariations P y = budanVariations P x := by
  obtain ⟨u, hxu, hu⟩ := exists_Ioo_budanVariations_eq_right P x
  exact Filter.mem_of_superset (Ioo_mem_nhdsGT hxu) hu

/-- Topological left-limit jump of `budanVariations P` along `𝓝[<] x`. -/
theorem exists_even_jump_budanVariations_left [TopologicalSpace R] [OrderTopology R]
    (P : R[X]) (x : R) :
    ∃ d : ℕ,
      ∀ᶠ y in 𝓝[<] x, budanVariations P y = budanVariations P x + P.rootMultiplicity x + 2 * d := by
  obtain ⟨l, hlx, d, hl⟩ := exists_Ioo_budanVariations_eq_left P x
  exact ⟨d, Filter.mem_of_superset (Ioo_mem_nhdsLT hlx) hl⟩

end LocalJumps

/-! ### 4. The Budan–Fourier Theorem and Corollaries -/

section BudanFourier

open TauCeti.Sturm

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private noncomputable def budanRootsFinset (P : R[X]) : Finset R :=
  (budanSeq P).toFinset.biUnion (fun q ↦ q.roots.toFinset)

omit [IsRealClosed R] in
private lemma mem_budanRootsFinset {P : R[X]} (hP : P ≠ 0) {x : R} :
    x ∈ budanRootsFinset P ↔ ∃ q ∈ budanSeq P, q.eval x = 0 := by
  classical
  simp only [budanRootsFinset, Finset.mem_biUnion, List.mem_toFinset, Multiset.mem_toFinset]
  exact exists_congr fun q ↦ and_congr_right fun hq ↦
    mem_roots (ne_zero_of_mem_budanSeq hP hq)

private lemma budanVariations_const_of_no_roots {P : R[X]} {a b : R} (hab : a ≤ b)
    (hz : ∀ q ∈ budanSeq P, ∀ x ∈ Set.Icc a b, q.eval x ≠ 0) :
    budanVariations P a = budanVariations P b := by
  rw [budanVariations_eq_signVariationsAt, budanVariations_eq_signVariationsAt]
  exact signVariationsAt_const (budanSeq P) hab hz

private noncomputable def budanJump (P : R[X]) (r : R) : ℤ :=
  (signVariationsLeft (budanSeq P) r : ℤ) - (budanVariations P r : ℤ)

omit [IsRealClosed R] in
private lemma budanJump_eq_add_two_mul (P : R[X]) (r : R) :
    ∃ d : ℕ, budanJump P r = (P.rootMultiplicity r : ℤ) + 2 * (d : ℤ) := by
  obtain ⟨d, hd⟩ := exists_even_jump_signVariationsLeft_budanSeq P r
  refine ⟨d, ?_⟩
  rw [budanJump, hd]
  omega

private lemma budanVariations_sub_eq_budanJump {P : R[X]} (hP : P ≠ 0) {c r d : R}
    (hcr : c < r) (hrd : r < d)
    (hsingle : ∀ x ∈ budanRootsFinset P, x ∈ Set.Icc c d → x = r) :
    (budanVariations P c : ℤ) - (budanVariations P d : ℤ) = budanJump P r := by
  obtain ⟨l, hlr, hl⟩ := exists_signVariationsLeft (budanSeq P) r
  obtain ⟨u, hru, hu⟩ := exists_signVariationsRight (budanSeq P) r
  obtain ⟨c', hcc', hc'r⟩ := exists_between (max_lt hcr hlr)
  obtain ⟨d', hrd', hd'd⟩ := exists_between (lt_min hrd hru)
  have hc'c : c < c' := (le_max_left _ _).trans_lt hcc'
  have hlc' : l < c' := (le_max_right _ _).trans_lt hcc'
  have hd'u : d' < u := hd'd.trans_le (min_le_right _ _)
  have hd'd_lt : d' < d := hd'd.trans_le (min_le_left _ _)
  have hc_const : budanVariations P c = budanVariations P c' := by
    refine budanVariations_const_of_no_roots hc'c.le fun q hq x hx hqx ↦ ?_
    have hxr : x = r := hsingle x ((mem_budanRootsFinset hP).mpr ⟨q, hq, hqx⟩)
      ⟨hx.1, hx.2.trans (hc'r.le.trans hrd.le)⟩
    exact hc'r.not_ge (hxr ▸ hx.2)
  have hd_const : budanVariations P d' = budanVariations P d := by
    refine budanVariations_const_of_no_roots hd'd_lt.le fun q hq x hx hqx ↦ ?_
    have hxr : x = r := hsingle x ((mem_budanRootsFinset hP).mpr ⟨q, hq, hqx⟩)
      ⟨(hcr.trans hrd').le.trans hx.1, hx.2⟩
    exact hrd'.not_ge (hxr.symm ▸ hx.1)
  have hc'V : budanVariations P c' = signVariationsLeft (budanSeq P) r :=
    (budanVariations_eq_signVariationsAt P c').trans (hl c' ⟨hlc', hc'r⟩)
  have hd'V : budanVariations P d' = budanVariations P r := by
    rw [budanVariations_eq_signVariationsAt, hu d' ⟨hrd', hd'u⟩,
      signVariationsRight_budanSeq_eq]
  rw [hc_const, hc'V, ← hd_const, hd'V, budanJump]

/-- **Budan–Fourier Theorem (additive parity form)**: for every polynomial `P` over an ordered
real closed field and every `a ≤ b`, there exists `d : ℕ` such that
`P.roots.countP (fun r ↦ a < r ∧ r ≤ b) + 2 * d + budanVariations P b = budanVariations P a`. -/
theorem exists_add_two_mul_add_eq_budanVariations (P : R[X]) {a b : R} (hab : a ≤ b) :
    ∃ d : ℕ,
      P.roots.countP (fun r ↦ a < r ∧ r ≤ b) + 2 * d + budanVariations P b =
        budanVariations P a := by
  classical
  by_cases hP : P = 0
  · subst hP
    exact ⟨0, by simp⟩
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hzero : P.roots.countP (fun r ↦ a < r ∧ r ≤ a) = 0 := by
      rw [Multiset.countP_eq_zero]
      intro r _ ⟨h1, h2⟩
      exact h1.not_ge h2
    exact ⟨0, by simp [hzero]⟩
  set S := budanRootsFinset P
  obtain ⟨u, hau, hu⟩ := exists_Ioo_budanVariations_eq_right P a
  obtain ⟨a', haa', ha'min, ha'gap⟩ := Finset.exists_right_gap S (lt_min hau hab_lt)
  have ha'u : a' < u := ha'min.trans_le (min_le_left _ _)
  have ha'b : a' < b := ha'min.trans_le (min_le_right _ _)
  have ha'V : budanVariations P a' = budanVariations P a := hu a' ⟨haa', ha'u⟩
  have ha'S : a' ∉ S := fun ha'mem ↦ (ha'gap a' ha'mem haa').false
  obtain ⟨l, hlb, db, hl⟩ := exists_Ioo_budanVariations_eq_left P b
  obtain ⟨b', hb'max, hb'b, hb'gap⟩ := Finset.exists_left_gap S (max_lt hlb ha'b)
  have hlb' : l < b' := (le_max_left _ _).trans_lt hb'max
  have ha'b' : a' < b' := (le_max_right _ _).trans_lt hb'max
  have hb'S : b' ∉ S := fun hb'mem ↦ (hb'gap b' hb'mem hb'b).false
  have hb'V :
      budanVariations P b' = budanVariations P b + P.rootMultiplicity b + 2 * db :=
    hl b' ⟨hlb', hb'b⟩
  have hsum := Finset.sum_jumps (a₀ := a') (b₀ := b') S
    (fun x ↦ (budanVariations P x : ℤ)) (budanJump P)
    (fun c d _ _ hcd hn ↦ by
      congr 1
      exact budanVariations_const_of_no_roots hcd.le fun q hq x hx hqx ↦
        hn x ((mem_budanRootsFinset hP).mpr ⟨q, hq, hqx⟩) hx)
    (fun c r d _ _ hcr hrd _ hsingle ↦
      budanVariations_sub_eq_budanJump hP hcr hrd hsingle)
    ha'b' ha'S hb'S
  choose df hdf using budanJump_eq_add_two_mul P
  let T := S.filter (fun r ↦ a' < r ∧ r < b')
  have hT_sum :
      ∑ r ∈ T, budanJump P r =
        (∑ r ∈ T, (P.rootMultiplicity r : ℤ)) + 2 * (∑ r ∈ T, (df r : ℤ)) := by
    simp_rw [hdf, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsub : P.roots.toFinset.filter (fun r ↦ a' < r ∧ r < b') ⊆ T := by
    intro r hr
    obtain ⟨hrP, hrI⟩ := Finset.mem_filter.mp hr
    have hreval : P.eval r = 0 := (mem_roots hP).mp (Multiset.mem_toFinset.mp hrP)
    exact Finset.mem_filter.mpr
      ⟨(mem_budanRootsFinset hP).mpr ⟨P, mem_budanSeq_self P, hreval⟩, hrI⟩
  have hmult_sum :
      ∑ r ∈ T, P.rootMultiplicity r = P.roots.countP (fun r ↦ a' < r ∧ r < b') := by
    have hrestrict :
        ∑ r ∈ T, P.rootMultiplicity r =
          ∑ r ∈ P.roots.toFinset.filter (fun r ↦ a' < r ∧ r < b'), P.rootMultiplicity r := by
      refine (Finset.sum_subset hsub fun r hrT hnr ↦ ?_).symm
      rw [← count_roots]
      exact Multiset.count_eq_zero.mpr fun hrP ↦
        hnr (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrP, (Finset.mem_filter.mp hrT).2⟩)
    rw [hrestrict, Multiset.countP_eq_card_filter,
      ← Multiset.toFinset_sum_count_eq (P.roots.filter (fun r ↦ a' < r ∧ r < b')),
      Multiset.toFinset_filter]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hpr : a' < r ∧ r < b' := (Finset.mem_filter.mp hr).2
    rw [← count_roots, Multiset.count_filter]
    simp [hpr]
  have hpart :
      P.roots.countP (fun r ↦ a < r ∧ r ≤ b) =
        P.roots.countP (fun r ↦ a' < r ∧ r < b') + P.rootMultiplicity b := by
    have hsplit :
        ∀ r ∈ P.roots,
          (a < r ∧ r ≤ b) ↔ (a' < r ∧ r < b') ∨ r = b := by
      intro r hrP
      have hrS : r ∈ S := (mem_budanRootsFinset hP).mpr
        ⟨P, mem_budanSeq_self P, (mem_roots hP).mp hrP⟩
      constructor
      · rintro ⟨har, hrb⟩
        rcases hrb.eq_or_lt with rfl | hrb_lt
        · exact Or.inr rfl
        · exact Or.inl ⟨ha'gap r hrS har, hb'gap r hrS hrb_lt⟩
      · rintro (⟨ha'r, hrb'⟩ | rfl)
        · exact ⟨haa'.trans ha'r, (hrb'.trans hb'b).le⟩
        · exact ⟨hab_lt, le_rfl⟩
    have hdisj :
        ∀ r, ¬ ((a' < r ∧ r < b') ∧ r = b) := by
      intro r ⟨⟨_, hrb'⟩, hrb⟩
      exact ((hrb ▸ hrb').trans hb'b).false
    calc P.roots.countP (fun r ↦ a < r ∧ r ≤ b)
        = P.roots.countP (fun r ↦ (a' < r ∧ r < b') ∨ r = b) := by
          rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
          congr 1
          exact Multiset.filter_congr hsplit
      _ = P.roots.countP (fun r ↦ a' < r ∧ r < b') + P.roots.countP (· = b) := by
          rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter,
            Multiset.countP_eq_card_filter, ← Multiset.card_add]
          congr 1
          refine Multiset.ext.mpr fun r ↦ ?_
          rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter,
            Multiset.count_filter]
          by_cases h1 : a' < r ∧ r < b' <;> by_cases h2 : r = b
          · exact absurd ⟨h1, h2⟩ (hdisj r)
          · simp only [h1, h2, or_false, ↓reduceIte, add_zero]
          · have hb1 : ¬ (a' < b ∧ b < b') := fun ⟨_, hbb'⟩ ↦ (hbb'.trans hb'b).false
            simp only [h2, hb1, or_true, ↓reduceIte, zero_add]
          · simp only [h1, h2, or_self, ↓reduceIte, add_zero]
      _ = P.roots.countP (fun r ↦ a' < r ∧ r < b') + P.rootMultiplicity b := by
          congr 1
          rw [← count_roots, Multiset.count_eq_card_filter_eq, Multiset.countP_eq_card_filter]
          congr 1
          exact Multiset.filter_congr fun r _ ↦ eq_comm
  refine ⟨db + ∑ r ∈ T, df r, ?_⟩
  zify
  rw [hpart]
  push_cast
  have hsum' : (budanVariations P a : ℤ) - (budanVariations P b' : ℤ) =
      (∑ r ∈ T, (P.rootMultiplicity r : ℤ)) + 2 * (∑ r ∈ T, (df r : ℤ)) := by
    rw [← ha'V, hsum, hT_sum]
  have hmult_int : (∑ r ∈ T, (P.rootMultiplicity r : ℤ)) =
      (P.roots.countP (fun r ↦ a' < r ∧ r < b') : ℤ) := by
    exact_mod_cast hmult_sum
  have hb'_int : (budanVariations P b' : ℤ) =
      (budanVariations P b : ℤ) + (P.rootMultiplicity b : ℤ) + 2 * (db : ℤ) := by
    exact_mod_cast hb'V
  linarith

/-- Monotonicity of derivative sign variations: `budanVariations P` is antitone on any ordered real
closed field. -/
theorem budanVariations_antitone (P : R[X]) : Antitone (budanVariations P) := by
  intro a b hab
  obtain ⟨d, hd⟩ := exists_add_two_mul_add_eq_budanVariations P hab
  omega

/-- **Budan–Fourier Theorem (exact multiplicity parity on `(a, b]`)**: for every `P : R[X]` and
`a ≤ b`, there exists `d : ℕ` with
`P.roots.countP (fun r ↦ a < r ∧ r ≤ b) + 2 * d = budanVariations P a - budanVariations P b`. -/
theorem exists_add_two_mul_eq_budanVariations_sub (P : R[X]) {a b : R} (hab : a ≤ b) :
    ∃ d : ℕ,
      P.roots.countP (fun r ↦ a < r ∧ r ≤ b) + 2 * d =
        budanVariations P a - budanVariations P b := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_add_eq_budanVariations P hab
  exact ⟨d, by omega⟩

/-- **Budan–Fourier upper bound**: for `a ≤ b`, the number of roots of `P` in `(a, b]` (counted
with multiplicity) is at most `budanVariations P a - budanVariations P b`. -/
theorem roots_countP_Ioc_le_budanVariations_sub (P : R[X]) {a b : R} (hab : a ≤ b) :
    P.roots.countP (fun r ↦ a < r ∧ r ≤ b) ≤ budanVariations P a - budanVariations P b := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_eq_budanVariations_sub P hab
  omega

/-- **Budan–Fourier parity**: the defect
`(budanVariations P a - budanVariations P b) - P.roots.countP (fun r ↦ a < r ∧ r ≤ b)` is even. -/
theorem even_budanVariations_sub_roots_countP_Ioc (P : R[X]) {a b : R} (hab : a ≤ b) :
    Even (budanVariations P a - budanVariations P b -
      P.roots.countP (fun r ↦ a < r ∧ r ≤ b)) := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_eq_budanVariations_sub P hab
  refine ⟨d, ?_⟩
  omega

/-- **Budan–Fourier Theorem (`ℤ` subtraction form on `(a, b]`)**: for every `P : R[X]` and
`a ≤ b`, there exists an even `ν : ℕ` with
`(P.roots.countP (fun r ↦ a < r ∧ r ≤ b) : ℤ) =`
`(budanVariations P a : ℤ) - (budanVariations P b : ℤ) - (ν : ℤ)`. -/
theorem exists_even_roots_countP_Ioc_eq_budanVariations_sub_int (P : R[X]) {a b : R} (hab : a ≤ b) :
    ∃ ν : ℕ, Even ν ∧
      (P.roots.countP (fun r ↦ a < r ∧ r ≤ b) : ℤ) =
        (budanVariations P a : ℤ) - (budanVariations P b : ℤ) - (ν : ℤ) := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_add_eq_budanVariations P hab
  exact ⟨2 * d, even_two_mul d, by omega⟩

omit [IsStrictOrderedRing R] [IsRealClosed R] in
private lemma roots_countP_Ioo_eq_Ioc {P : R[X]} (a b : R) (hb : P.eval b ≠ 0) :
    P.roots.countP (fun r ↦ a < r ∧ r < b) = P.roots.countP (fun r ↦ a < r ∧ r ≤ b) := by
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  congr 1
  refine Multiset.filter_congr fun r hrP ↦ ?_
  have hne : r ≠ b := fun hrb ↦ hb (hrb ▸ isRoot_of_mem_roots hrP)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.lt_of_ne hne⟩⟩

/-- **Budan–Fourier Theorem (open interval `(a, b)`, additive form)**: when `a ≤ b` and
`P.eval b ≠ 0`, there exists `d : ℕ` such that
`P.roots.countP (fun r ↦ a < r ∧ r < b) + 2 * d + budanVariations P b = budanVariations P a`. -/
theorem exists_add_two_mul_add_eq_budanVariations_Ioo (P : R[X]) {a b : R} (hab : a ≤ b)
    (hb : P.eval b ≠ 0) :
    ∃ d : ℕ,
      P.roots.countP (fun r ↦ a < r ∧ r < b) + 2 * d + budanVariations P b =
        budanVariations P a := by
  rw [roots_countP_Ioo_eq_Ioc a b hb]
  exact exists_add_two_mul_add_eq_budanVariations P hab

/-- **Budan–Fourier Theorem (open interval `(a, b)`, subtraction form)**: when `a ≤ b` and
`P.eval b ≠ 0`, there exists `d : ℕ` with
`P.roots.countP (fun r ↦ a < r ∧ r < b) + 2 * d = budanVariations P a - budanVariations P b`. -/
theorem exists_add_two_mul_eq_budanVariations_sub_Ioo (P : R[X]) {a b : R} (hab : a ≤ b)
    (hb : P.eval b ≠ 0) :
    ∃ d : ℕ,
      P.roots.countP (fun r ↦ a < r ∧ r < b) + 2 * d =
        budanVariations P a - budanVariations P b := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_add_eq_budanVariations_Ioo P hab hb
  exact ⟨d, by omega⟩

/-- **Budan–Fourier Theorem (open interval `(a, b)`, `ℤ` form)**: when `a ≤ b` and
`P.eval b ≠ 0`, there exists an even `ν : ℕ` such that
`Z_P(a, b) = V_P(a) - V_P(b) - ν` in `ℤ`. -/
theorem exists_even_roots_countP_Ioo_eq_budanVariations_sub_int (P : R[X]) {a b : R} (hab : a ≤ b)
    (hb : P.eval b ≠ 0) :
    ∃ ν : ℕ, Even ν ∧
      (P.roots.countP (fun r ↦ a < r ∧ r < b) : ℤ) =
        (budanVariations P a : ℤ) - (budanVariations P b : ℤ) - (ν : ℤ) := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_add_eq_budanVariations_Ioo P hab hb
  exact ⟨2 * d, even_two_mul d, by omega⟩

/-- Open-interval Budan–Fourier upper bound when `P.eval b ≠ 0`. -/
theorem roots_countP_Ioo_le_budanVariations_sub (P : R[X]) {a b : R} (hab : a ≤ b)
    (hb : P.eval b ≠ 0) :
    P.roots.countP (fun r ↦ a < r ∧ r < b) ≤ budanVariations P a - budanVariations P b := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_eq_budanVariations_sub_Ioo P hab hb
  omega

/-- Open-interval Budan–Fourier parity when `P.eval b ≠ 0`. -/
theorem even_budanVariations_sub_roots_countP_Ioo (P : R[X]) {a b : R} (hab : a ≤ b)
    (hb : P.eval b ≠ 0) :
    Even (budanVariations P a - budanVariations P b -
      P.roots.countP (fun r ↦ a < r ∧ r < b)) := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_eq_budanVariations_sub_Ioo P hab hb
  exact ⟨d, by omega⟩

omit [IsStrictOrderedRing R] [IsRealClosed R] in
private lemma roots_countP_Icc_eq_Ioc {P : R[X]} (a b : R) (ha : P.eval a ≠ 0) :
    P.roots.countP (fun r ↦ a ≤ r ∧ r ≤ b) = P.roots.countP (fun r ↦ a < r ∧ r ≤ b) := by
  have hP : P ≠ 0 := fun h0 ↦ ha (by simp [h0])
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  congr 1
  refine Multiset.filter_congr fun r hrP ↦ ?_
  have hrne : r ≠ a := fun h ↦ ha (h ▸ (mem_roots hP).mp hrP)
  exact ⟨fun ⟨har, hrb⟩ ↦ ⟨har.lt_of_ne hrne.symm, hrb⟩, fun ⟨har, hrb⟩ ↦ ⟨har.le, hrb⟩⟩

/-- Closed-interval Budan–Fourier additive parity identity when `P.eval a ≠ 0`. -/
theorem exists_add_two_mul_add_eq_budanVariations_Icc {P : R[X]} {a b : R} (hab : a ≤ b)
    (ha : P.eval a ≠ 0) :
    ∃ d : ℕ,
      P.roots.countP (fun r ↦ a ≤ r ∧ r ≤ b) + 2 * d + budanVariations P b =
        budanVariations P a := by
  rw [roots_countP_Icc_eq_Ioc a b ha]
  exact exists_add_two_mul_add_eq_budanVariations P hab

/-- Closed-interval Budan–Fourier subtraction parity identity when `P.eval a ≠ 0`. -/
theorem exists_add_two_mul_eq_budanVariations_sub_Icc {P : R[X]} {a b : R} (hab : a ≤ b)
    (ha : P.eval a ≠ 0) :
    ∃ d : ℕ,
      P.roots.countP (fun r ↦ a ≤ r ∧ r ≤ b) + 2 * d =
        budanVariations P a - budanVariations P b := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_add_eq_budanVariations_Icc hab ha
  exact ⟨d, by omega⟩

/-- Closed-interval Budan–Fourier upper bound when the left endpoint is not a root (`P.eval a ≠ 0`).
-/
theorem roots_countP_Icc_le_budanVariations_sub {P : R[X]} {a b : R} (hab : a ≤ b)
    (ha : P.eval a ≠ 0) :
    P.roots.countP (fun r ↦ a ≤ r ∧ r ≤ b) ≤ budanVariations P a - budanVariations P b := by
  rw [roots_countP_Icc_eq_Ioc a b ha]
  exact roots_countP_Ioc_le_budanVariations_sub P hab

/-- Closed-interval Budan–Fourier parity when the left endpoint is not a root (`P.eval a ≠ 0`). -/
theorem even_budanVariations_sub_roots_countP_Icc {P : R[X]} {a b : R} (hab : a ≤ b)
    (ha : P.eval a ≠ 0) :
    Even (budanVariations P a - budanVariations P b -
      P.roots.countP (fun r ↦ a ≤ r ∧ r ≤ b)) := by
  rw [roots_countP_Icc_eq_Ioc a b ha]
  exact even_budanVariations_sub_roots_countP_Ioc P hab

end BudanFourier

section BudanAtTop

open TauCeti.Sturm

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma list_signVariations_replicate {α : Type*} [Zero α] [LinearOrder α]
    (n : ℕ) (a : α) :
    List.signVariations (List.replicate n a) = 0 := by
  by_cases ha : a = 0
  · subst ha
    exact List.signVariations_eq_zero_of_forall_eq_zero (by simp)
  · induction n with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => simp
      | succ n =>
        rw [List.replicate_succ, List.replicate_succ,
          List.signVariations_cons_cons_of_ne_zero _ ha ha]
        simp only [ite_true, add_zero]
        exact ih

/-- Far enough to the right, all derivatives of `P` share the sign of `P.leadingCoeff`, so
`budanVariations P` stabilizes at `0`. -/
theorem exists_atTop_budanVariations_eq_zero (P : R[X]) :
    ∃ B : R, ∀ x, B < x → budanVariations P x = 0 := by
  by_cases hP : P = 0
  · subst hP; exact ⟨0, fun _ _ ↦ by simp⟩
  obtain ⟨B, hB, _⟩ := exists_atTop (budanSeq P) (fun q hq ↦ ne_zero_of_mem_budanSeq hP hq)
  refine ⟨B, fun x hx ↦ ?_⟩
  rw [budanVariations_eq_signVariationsAt, hB x hx, signVariationsAtTop_def]
  have hsame : ∀ q ∈ budanSeq P, SignType.sign q.leadingCoeff = SignType.sign P.leadingCoeff := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := mem_budanSeq.mp hq
    have hcoeff :
        (derivative^[k] P).coeff (P.natDegree - k) =
          (Nat.factorial k : R) * ((P.natDegree.choose k : R) * P.leadingCoeff) := by
      have hhasse := congrFun (factorial_smul_hasseDeriv (R := R) (k := k)) P
      rw [← hhasse, LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul_apply, nsmul_eq_mul,
        hasseDeriv_coeff, Nat.sub_add_cancel hk, leadingCoeff]
    have hdeg : (derivative^[k] P).natDegree = P.natDegree - k := by
      have hne : (derivative^[k] P).coeff (P.natDegree - k) ≠ 0 := by
        rw [hcoeff]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
            (leadingCoeff_ne_zero.mpr hP))
      exact le_antisymm (natDegree_iterate_derivative P k) (le_natDegree_of_ne_zero hne)
    rw [leadingCoeff, hdeg, hcoeff]
    have hfac_pos : (0 : R) < (Nat.factorial k : R) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hch_pos : (0 : R) < (P.natDegree.choose k : R) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    rw [sign_mul, sign_mul, sign_pos hfac_pos, sign_pos hch_pos, one_mul, one_mul]
  have hconst :
      ((budanSeq P).map leadingCoeff).map SignType.sign =
        List.replicate (budanSeq P).length (SignType.sign P.leadingCoeff) := by
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_map] at hi₁
    rw [List.getElem_map, List.getElem_replicate]
    exact hsame _ (List.getElem_mem hi₁)
  rw [← List.signVariations_map_sign, hconst, list_signVariations_replicate]

end BudanAtTop

section BudanFourier

open TauCeti.Sturm

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- **Shifted Descartes parity theorem**: over any ordered real closed field, there exists `d : ℕ`
with `P.roots.countP (a < ·) + 2 * d = budanVariations P a`. -/
theorem exists_add_two_mul_eq_budanVariations_gt (P : R[X]) (a : R) :
    ∃ d : ℕ, P.roots.countP (a < ·) + 2 * d = budanVariations P a := by
  by_cases hP : P = 0
  · subst hP; exact ⟨0, by simp⟩
  obtain ⟨B₁, hB₁⟩ := exists_atTop_budanVariations_eq_zero P
  obtain ⟨B₂, _, hR⟩ := exists_atTop (budanSeq P) (fun q hq ↦ ne_zero_of_mem_budanSeq hP hq)
  let b := max (max a B₁) B₂ + 1
  have hab : a ≤ b := (le_max_left _ _ |>.trans (le_max_left _ _)).trans (lt_add_one _).le
  have hB₁b : B₁ < b := (le_max_right _ _ |>.trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hB₂b : B₂ < b := (le_max_right _ _).trans_lt (lt_add_one _)
  have hVb : budanVariations P b = 0 := hB₁ b hB₁b
  have hcnt : P.roots.countP (a < ·) = P.roots.countP (fun r ↦ a < r ∧ r ≤ b) := by
    rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
    congr 1
    refine Multiset.filter_congr fun r hrP ↦ ?_
    have hrb : r ≤ b :=
      (hR P (mem_budanSeq_self P) r ((mem_roots hP).mp hrP)).trans hB₂b.le
    exact ⟨fun har ↦ ⟨har, hrb⟩, And.left⟩
  obtain ⟨d, hd⟩ := exists_add_two_mul_eq_budanVariations_sub P hab
  rw [hVb, Nat.sub_zero, ← hcnt] at hd
  exact ⟨d, hd⟩

/-- Over any ordered real closed field, `budanVariations P a - P.roots.countP (a < ·)` is even. -/
theorem even_budanVariations_sub_roots_countP_gt (P : R[X]) (a : R) :
    Even (budanVariations P a - P.roots.countP (a < ·)) := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_eq_budanVariations_gt P a
  exact ⟨d, by omega⟩

/-- **Descartes' rule of signs (parity form)** over any ordered real closed field: there exists
`d : ℕ` such that `P.roots.countP (0 < ·) + 2 * d = P.signVariations`. -/
theorem exists_add_two_mul_eq_signVariations_of_isRealClosed (P : R[X]) :
    ∃ d : ℕ, P.roots.countP (0 < ·) + 2 * d = P.signVariations := by
  simpa only [budanVariations_zero_right] using exists_add_two_mul_eq_budanVariations_gt P 0

/-- Over any ordered real closed field, `P.signVariations - P.roots.countP (0 < ·)` is even. -/
theorem even_signVariations_sub_roots_countP_pos_of_isRealClosed (P : R[X]) :
    Even (P.signVariations - P.roots.countP (0 < ·)) := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_eq_signVariations_of_isRealClosed P
  exact ⟨d, by omega⟩

/-- If `P ≠ 0`, `a ≤ b`, and `budanVariations P a = budanVariations P b`, then `P` has no root in
`(a, b]`. -/
theorem not_isRoot_of_mem_Ioc_of_budanVariations_eq {P : R[X]} (hP : P ≠ 0) {a b : R}
    (hab : a ≤ b) (heq : budanVariations P a = budanVariations P b) :
    ∀ x ∈ Set.Ioc a b, ¬ P.IsRoot x := by
  intro x hx hroot
  have hle := roots_countP_Ioc_le_budanVariations_sub P hab
  rw [heq, Nat.sub_self, Nat.le_zero, Multiset.countP_eq_zero] at hle
  exact hle x ((mem_roots hP).mpr hroot) hx

/-- If `a ≤ b`, `P.eval a ≠ 0`, and `budanVariations P a = budanVariations P b`, then `P` has no
root on the closed interval `[a, b]`. -/
theorem not_isRoot_of_mem_Icc_of_budanVariations_eq {P : R[X]} {a b : R} (hab : a ≤ b)
    (ha : P.eval a ≠ 0) (heq : budanVariations P a = budanVariations P b) :
    ∀ x ∈ Set.Icc a b, P.eval x ≠ 0 := by
  have hP : P ≠ 0 := fun h0 ↦ ha (by simp [h0])
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hax
  · exact ha
  · exact not_isRoot_of_mem_Ioc_of_budanVariations_eq hP hab heq x ⟨hax, hx.2⟩

/-- **Interval positivity certificate**: if `a ≤ b`, `0 < P.eval a`, and
`budanVariations P a = budanVariations P b`, then `0 < P.eval x` for all `x ∈ [a, b]`. -/
theorem eval_pos_of_mem_Icc_of_budanVariations_eq {P : R[X]} {a b : R} (hab : a ≤ b)
    (ha : 0 < P.eval a) (heq : budanVariations P a = budanVariations P b) :
    ∀ x ∈ Set.Icc a b, 0 < P.eval x := by
  have hno := not_isRoot_of_mem_Icc_of_budanVariations_eq hab ha.ne' heq
  intro x hx
  have hsign := sign_eval_const P hx.1 fun y hy ↦ hno y ⟨hy.1, hy.2.trans hx.2⟩
  rw [sign_pos ha] at hsign
  exact sign_eq_one_iff.mp hsign.symm

/-- **Interval negativity certificate**: if `a ≤ b`, `P.eval a < 0`, and
`budanVariations P a = budanVariations P b`, then `P.eval x < 0` for all `x ∈ [a, b]`. -/
theorem eval_neg_of_mem_Icc_of_budanVariations_eq {P : R[X]} {a b : R} (hab : a ≤ b)
    (ha : P.eval a < 0) (heq : budanVariations P a = budanVariations P b) :
    ∀ x ∈ Set.Icc a b, P.eval x < 0 := by
  have hno := not_isRoot_of_mem_Icc_of_budanVariations_eq hab ha.ne heq
  intro x hx
  have hsign := sign_eval_const P hx.1 fun y hy ↦ hno y ⟨hy.1, hy.2.trans hx.2⟩
  rw [sign_neg ha] at hsign
  exact sign_eq_neg_one_iff.mp hsign.symm

/-- If `a ≤ b` and `budanVariations P a = budanVariations P b + 1`, then
`P.roots.countP (fun r ↦ a < r ∧ r ≤ b) = 1`. -/
theorem roots_countP_Ioc_eq_one_of_budanVariations_eq_succ {P : R[X]} {a b : R} (hab : a ≤ b)
    (heq : budanVariations P a = budanVariations P b + 1) :
    P.roots.countP (fun r ↦ a < r ∧ r ≤ b) = 1 := by
  obtain ⟨d, hd⟩ := exists_add_two_mul_eq_budanVariations_sub P hab
  rw [heq, Nat.add_sub_cancel_left] at hd
  omega

/-- **Unique simple root isolation**: if `a ≤ b` and
`budanVariations P a = budanVariations P b + 1`, then `P` has root count `1` on `(a, b]`, hence a
unique root `r ∈ (a, b]`, and its root multiplicity at `r` is `1`. -/
theorem existsUnique_root_Ioc_of_budanVariations_eq_succ {P : R[X]} {a b : R} (hab : a ≤ b)
    (heq : budanVariations P a = budanVariations P b + 1) :
    P.roots.countP (fun r ↦ a < r ∧ r ≤ b) = 1 ∧
      (∃! r, r ∈ Set.Ioc a b ∧ P.IsRoot r) ∧
      ∀ r ∈ Set.Ioc a b, P.IsRoot r → P.rootMultiplicity r = 1 := by
  classical
  have hcnt := roots_countP_Ioc_eq_one_of_budanVariations_eq_succ hab heq
  have hP : P ≠ 0 := by
    intro h0
    subst h0
    simp at heq
  have hcard : (P.roots.filter (fun r ↦ a < r ∧ r ≤ b)).card = 1 := by
    rwa [← Multiset.countP_eq_card_filter]
  obtain ⟨r, hr_eq⟩ := Multiset.card_eq_one.mp hcard
  have hr_mem : r ∈ P.roots.filter (fun r ↦ a < r ∧ r ≤ b) := by
    rw [hr_eq]
    exact Multiset.mem_singleton_self r
  obtain ⟨hrP, hrIoc⟩ := Multiset.mem_filter.mp hr_mem
  have hr_root : P.IsRoot r := (mem_roots hP).mp hrP
  have huniq : ∃! s, s ∈ Set.Ioc a b ∧ P.IsRoot s := by
    refine ⟨r, ⟨hrIoc, hr_root⟩, fun s ⟨hsIoc, hs_root⟩ ↦ ?_⟩
    have hs_mem : s ∈ P.roots.filter (fun r ↦ a < r ∧ r ≤ b) :=
      Multiset.mem_filter.mpr ⟨(mem_roots hP).mpr hs_root, hsIoc⟩
    rw [hr_eq, Multiset.mem_singleton] at hs_mem
    exact hs_mem
  have hmult : ∀ s ∈ Set.Ioc a b, P.IsRoot s → P.rootMultiplicity s = 1 := by
    intro s hsIoc hs_root
    have hsr : s = r := by
      have hs_mem : s ∈ P.roots.filter (fun r ↦ a < r ∧ r ≤ b) :=
        Multiset.mem_filter.mpr ⟨(mem_roots hP).mpr hs_root, hsIoc⟩
      rw [hr_eq, Multiset.mem_singleton] at hs_mem
      exact hs_mem
    subst hsr
    have hcount_eq :
        (P.roots.filter (fun r ↦ a < r ∧ r ≤ b)).count s = P.roots.count s := by
      have hmem : a < s ∧ s ≤ b := hsIoc
      rw [Multiset.count_filter]
      simp only [hmem.1, hmem.2, and_self, ↓reduceIte]
    rw [← count_roots, ← hcount_eq, hr_eq, Multiset.count_singleton_self]
  exact ⟨hcnt, huniq, hmult⟩

end BudanFourier

/-! ### 5. Domain-Authentic Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma natDegree_quartic_witness {R : Type*} [CommRing R] [Nontrivial R] :
    ((X - 1) * (X - 2) * (X ^ 2 + 1) : R[X]).natDegree = 4 := by
  have hexp :
      ((X - 1) * (X - 2) * (X ^ 2 + 1) : R[X]) =
        X ^ 4 + (-3 * X ^ 3 + 3 * X ^ 2 - 3 * X + 2) := by
    ring
  have h3 : (-3 * X ^ 3 : R[X]).natDegree ≤ 3 :=
    natDegree_mul_le.trans (by rw [natDegree_neg, natDegree_ofNat, natDegree_X_pow])
  have h2 : (3 * X ^ 2 : R[X]).natDegree ≤ 2 :=
    natDegree_mul_le.trans (by rw [natDegree_ofNat, natDegree_X_pow])
  have h1 : (3 * X : R[X]).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by rw [natDegree_ofNat, natDegree_X])
  have h0 : (2 : R[X]).natDegree ≤ 0 := by rw [natDegree_ofNat]
  have hlow : (-3 * X ^ 3 + 3 * X ^ 2 - 3 * X + 2 : R[X]).natDegree < 4 := by
    have ha : (-3 * X ^ 3 + 3 * X ^ 2 : R[X]).natDegree ≤ 3 :=
      (natDegree_add_le _ _).trans (max_le h3 (h2.trans (by omega)))
    have hb : (-3 * X ^ 3 + 3 * X ^ 2 - 3 * X : R[X]).natDegree ≤ 3 :=
      (natDegree_sub_le _ _).trans (max_le ha (h1.trans (by omega)))
    have hc : (-3 * X ^ 3 + 3 * X ^ 2 - 3 * X + 2 : R[X]).natDegree ≤ 3 :=
      (natDegree_add_le _ _).trans (max_le hb (h0.trans (by omega)))
    omega
  rw [hexp, natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_X_pow] using hlow),
    natDegree_X_pow]

private lemma deriv_eval_quartic_witness {R : Type*} [CommRing R] (x : R) :
    let P : R[X] := (X - 1) * (X - 2) * (X ^ 2 + 1)
    (derivative^[0] P).eval x = x ^ 4 - 3 * x ^ 3 + 3 * x ^ 2 - 3 * x + 2 ∧
      (derivative^[1] P).eval x = 4 * x ^ 3 - 9 * x ^ 2 + 6 * x - 3 ∧
      (derivative^[2] P).eval x = 12 * x ^ 2 - 18 * x + 6 ∧
      (derivative^[3] P).eval x = 24 * x - 18 ∧
      (derivative^[4] P).eval x = 24 := by
  intro P
  have h0 : P = X ^ 4 - 3 * X ^ 3 + 3 * X ^ 2 - 3 * X + 2 := by dsimp [P]; ring
  have h1 : derivative P = 4 * X ^ 3 - 9 * X ^ 2 + 6 * X - 3 := by
    rw [h0]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
      derivative_ofNat, Nat.cast_ofNat, C_ofNat]
    ring
  have h2 : derivative^[2] P = 12 * X ^ 2 - 18 * X + 6 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
      derivative_ofNat, Nat.cast_ofNat, C_ofNat]
    ring
  have h3 : derivative^[3] P = 24 * X - 18 := by
    rw [Function.iterate_succ_apply', h2]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
      derivative_ofNat, Nat.cast_ofNat, C_ofNat]
    ring
  have h4 : derivative^[4] P = 24 := by
    rw [Function.iterate_succ_apply', h3]
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_ofNat]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_zero_apply, h0]; simp
  · rw [Function.iterate_one, h1]; simp
  · rw [h2]; simp
  · rw [h3]; simp
  · rw [h4]; simp

private lemma budanVariations_quartic_of_signs {R : Type*} [CommRing R] [LinearOrder R]
    {P : R[X]} (hdeg : P.natDegree = 4) (x : R) (s₀ s₁ s₂ s₃ s₄ : SignType)
    (h0 : SignType.sign ((derivative^[0] P).eval x) = s₀)
    (h1 : SignType.sign ((derivative^[1] P).eval x) = s₁)
    (h2 : SignType.sign ((derivative^[2] P).eval x) = s₂)
    (h3 : SignType.sign ((derivative^[3] P).eval x) = s₃)
    (h4 : SignType.sign ((derivative^[4] P).eval x) = s₄) :
    budanVariations P x = List.signVariations [s₀, s₁, s₂, s₃, s₄] := by
  rw [budanVariations_eq_of_natDegree_eq hdeg x, ← List.signVariations_map_sign]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_map, List.length_ofFn] at hi₁
  rcases i with _ | _ | _ | _ | _ | i
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · omega

-- Degree-`4` Budan–Fourier witness over any ordered field `R`:
-- `P = (X - 1) * (X - 2) * (X^2 + 1)` has `natDegree = 4`, roots `{1, 2}` (`countP = 2` on
-- `(0, 3]`), `budanVariations P 0 = 4`, `budanVariations P 3 = 0` (even defect `2`),
-- `budanVariations P (3 / 2) = 1`, and `budanVariations P 4 = 0`.
private theorem budan_quartic_witness {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let P : R[X] := (X - 1) * (X - 2) * (X ^ 2 + 1)
    P.natDegree = 4 ∧
      P.roots = ({1, 2} : Multiset R) ∧
      P.roots.countP (fun r ↦ (0 : R) < r ∧ r ≤ 3) = 2 ∧
      budanVariations P 0 = 4 ∧
      budanVariations P (3 / 2 : R) = 1 ∧
      budanVariations P 3 = 0 ∧
      budanVariations P 4 = 0 := by
  intro P
  have hdeg : P.natDegree = 4 := natDegree_quartic_witness
  have hroots : P.roots = ({1, 2} : Multiset R) := by
    have h1 : (X - 1 : R[X]) ≠ 0 := by simpa [C_1] using X_sub_C_ne_zero (1 : R)
    have h2 : (X - 2 : R[X]) ≠ 0 := by
      rw [← C_ofNat (n := 2)]
      exact X_sub_C_ne_zero (2 : R)
    have h3 : (X ^ 2 + 1 : R[X]) ≠ 0 := by
      intro h0
      have he := congrArg (eval 0) h0
      simp at he
    have h12 : (X - 1 : R[X]) * (X - 2) ≠ 0 := mul_ne_zero h1 h2
    have hP0 : P ≠ 0 := mul_ne_zero h12 h3
    have hr3 : (X ^ 2 + 1 : R[X]).roots = 0 := by
      rw [roots_eq_zero_iff_not_isRoot h3]
      intro x hx
      have hpos : (0 : R) < x ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg x) zero_lt_one
      simp [IsRoot] at hx
      linarith
    dsimp [P]
    rw [roots_mul hP0, roots_mul h12, hr3, add_zero,
      show (X - 1 : R[X]) = X - C 1 by simp, roots_X_sub_C,
      show (X - 2 : R[X]) = X - C 2 by rw [C_ofNat], roots_X_sub_C]
    rfl
  have hcnt : P.roots.countP (fun r ↦ (0 : R) < r ∧ r ≤ 3) = 2 := by
    rw [hroots, Multiset.insert_eq_cons, Multiset.countP_cons, ← Multiset.cons_zero (2 : R),
      Multiset.countP_cons, Multiset.countP_zero]
    have h1 : (0 : R) < 1 ∧ (1 : R) ≤ 3 := ⟨zero_lt_one, by norm_num⟩
    have h2 : (0 : R) < 2 ∧ (2 : R) ≤ 3 := ⟨two_pos, by norm_num⟩
    simp [h1, h2]
  have hV0 : budanVariations P 0 = 4 := by
    obtain ⟨e0, e1, e2, e3, e4⟩ := deriv_eval_quartic_witness (0 : R)
    rw [budanVariations_quartic_of_signs hdeg 0 1 (-1) 1 (-1) 1
      (by rw [e0]; exact sign_pos (by norm_num))
      (by rw [e1]; exact sign_neg (by norm_num))
      (by rw [e2]; exact sign_pos (by norm_num))
      (by rw [e3]; exact sign_neg (by norm_num))
      (by rw [e4]; exact sign_pos (by norm_num))]
    decide
  have hV32 : budanVariations P (3 / 2 : R) = 1 := by
    obtain ⟨e0, e1, e2, e3, e4⟩ := deriv_eval_quartic_witness (3 / 2 : R)
    rw [budanVariations_quartic_of_signs hdeg (3 / 2 : R) (-1) (-1) 1 1 1
      (by rw [e0]; exact sign_neg (by norm_num))
      (by rw [e1]; exact sign_neg (by norm_num))
      (by rw [e2]; exact sign_pos (by norm_num))
      (by rw [e3]; exact sign_pos (by norm_num))
      (by rw [e4]; exact sign_pos (by norm_num))]
    decide
  have hV3 : budanVariations P 3 = 0 := by
    obtain ⟨e0, e1, e2, e3, e4⟩ := deriv_eval_quartic_witness (3 : R)
    rw [budanVariations_quartic_of_signs hdeg 3 1 1 1 1 1
      (by rw [e0]; exact sign_pos (by norm_num))
      (by rw [e1]; exact sign_pos (by norm_num))
      (by rw [e2]; exact sign_pos (by norm_num))
      (by rw [e3]; exact sign_pos (by norm_num))
      (by rw [e4]; exact sign_pos (by norm_num))]
    decide
  have hV4 : budanVariations P 4 = 0 := by
    obtain ⟨e0, e1, e2, e3, e4⟩ := deriv_eval_quartic_witness (4 : R)
    rw [budanVariations_quartic_of_signs hdeg 4 1 1 1 1 1
      (by rw [e0]; exact sign_pos (by norm_num))
      (by rw [e1]; exact sign_pos (by norm_num))
      (by rw [e2]; exact sign_pos (by norm_num))
      (by rw [e3]; exact sign_pos (by norm_num))
      (by rw [e4]; exact sign_pos (by norm_num))]
    decide
  exact ⟨hdeg, hroots, hcnt, hV0, hV32, hV3, hV4⟩

/-- Specialization of the Budan–Fourier isolation and positivity certificates to `ℝ`: for
`P = (X - 1) * (X - 2) * (X^2 + 1) : ℝ[X]`, `V_P(3/2) = V_P(3) + 1` isolates the unique simple root
`2 ∈ (3/2, 3]`, and `V_P(3) = V_P(4)` with `0 < P(3)` certifies `0 < P(x)` on `[3, 4]`. -/
theorem budan_quartic_real_certificate :
    let P : ℝ[X] := (X - 1) * (X - 2) * (X ^ 2 + 1)
    (∃! r : ℝ, r ∈ Set.Ioc (3 / 2 : ℝ) 3 ∧ P.IsRoot r) ∧
      (∀ x ∈ Set.Icc (3 : ℝ) 4, 0 < P.eval x) := by
  intro P
  obtain ⟨-, -, -, -, hV32, hV3, hV4⟩ := budan_quartic_witness (R := ℝ)
  have huniq := (existsUnique_root_Ioc_of_budanVariations_eq_succ (P := P)
    (by norm_num : (3 / 2 : ℝ) ≤ 3) (by rw [hV32, hV3])).2.1
  have hP3 : 0 < P.eval 3 := by
    dsimp [P]
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]
    norm_num
  have hpos := eval_pos_of_mem_Icc_of_budanVariations_eq (P := P)
    (by norm_num : (3 : ℝ) ≤ 4) hP3 (hV3.trans hV4.symm)
  exact ⟨huniq, hpos⟩

-- Left-endpoint sharpness witness: over any ordered field `R`, `X` satisfies
-- `budanVariations X 0 = 0 = budanVariations X 1`, yet `0 ∈ [0, 1]` is a root of `X`.
private theorem budan_left_endpoint_sharpness_witness {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    budanVariations (X : R[X]) 0 = 0 ∧
      budanVariations (X : R[X]) 1 = 0 ∧
      (0 : R) ∈ Set.Icc 0 1 ∧
      (X : R[X]).IsRoot 0 := by
  have h0 : budanVariations (X : R[X]) 0 = 0 := by
    rw [budanVariations_eq_of_natDegree_eq (natDegree_X (R := R)) 0, ← List.signVariations_map_sign]
    have hs :
        ((List.ofFn fun k : Fin 2 ↦ (derivative^[k.val] (X : R[X])).eval 0).map SignType.sign) =
          [0, 1] := by
      rw [List.map_ofFn, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp
    rw [hs]
    decide
  have h1 : budanVariations (X : R[X]) 1 = 0 := by
    rw [budanVariations_eq_of_natDegree_eq (natDegree_X (R := R)) 1, ← List.signVariations_map_sign]
    have hs :
        ((List.ofFn fun k : Fin 2 ↦ (derivative^[k.val] (X : R[X])).eval 1).map SignType.sign) =
          [1, 1] := by
      rw [List.map_ofFn, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp
    rw [hs]
    decide
  exact ⟨h0, h1, ⟨le_rfl, zero_le_one⟩, by simp⟩

-- Real-closedness sharpness witness: over `ℚ` (not real closed), `P = X^2 - 2 : ℚ[X]`
-- satisfies `budanVariations P 1 = 1` and `budanVariations P 2 = 0` with no rational roots.
private theorem budan_rational_non_realClosed_sharpness_witness :
    let P : ℚ[X] := X ^ 2 - 2
    budanVariations P 1 = 1 ∧
      budanVariations P 2 = 0 ∧
      P.roots.countP (fun r ↦ (1 : ℚ) < r ∧ r ≤ 2) = 0 ∧
      ¬ Even (budanVariations P 1 - budanVariations P 2 -
        P.roots.countP (fun r ↦ (1 : ℚ) < r ∧ r ≤ 2)) := by
  intro P
  have hdeg : P.natDegree = 2 := by
    have hlow : (-2 : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
      rw [natDegree_neg, natDegree_ofNat, natDegree_X_pow]
      decide
    rw [show P = X ^ 2 + (-2 : ℚ[X]) by dsimp [P]; ring,
      natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]
  have hder1 : derivative P = 2 * X := by
    dsimp [P]
    rw [derivative_sub, derivative_X_pow, derivative_ofNat, sub_zero, C_eq_natCast, Nat.cast_ofNat]
    ring
  have hder2 : derivative (derivative P) = 2 := by
    rw [hder1, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X, mul_one]
  have hV1 : budanVariations P 1 = 1 := by
    rw [budanVariations_eq_of_natDegree_eq hdeg 1, ← List.signVariations_map_sign]
    have hs :
        ((List.ofFn fun k : Fin 3 ↦ (derivative^[k.val] P).eval 1).map SignType.sign) =
          [-1, 1, 1] := by
      rw [List.map_ofFn, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      have e0 : (derivative^[0] P).eval 1 = -1 := by dsimp [P]; norm_num
      have e1 : (derivative^[1] P).eval 1 = 2 := by
        rw [Function.iterate_one, hder1]; norm_num
      have e2 : (derivative^[2] P).eval 1 = 2 := by
        rw [Function.iterate_succ_apply', Function.iterate_one, hder2]; norm_num
      change [SignType.sign ((derivative^[0] P).eval 1),
        SignType.sign ((derivative^[1] P).eval 1),
        SignType.sign ((derivative^[2] P).eval 1)] = [-1, 1, 1]
      rw [e0, e1, e2, sign_neg (by norm_num), sign_pos (by norm_num)]
    rw [hs]
    decide
  have hV2 : budanVariations P 2 = 0 := by
    rw [budanVariations_eq_of_natDegree_eq hdeg 2, ← List.signVariations_map_sign]
    have hs :
        ((List.ofFn fun k : Fin 3 ↦ (derivative^[k.val] P).eval 2).map SignType.sign) =
          [1, 1, 1] := by
      rw [List.map_ofFn, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      have e0 : (derivative^[0] P).eval 2 = 2 := by dsimp [P]; norm_num
      have e1 : (derivative^[1] P).eval 2 = 4 := by
        rw [Function.iterate_one, hder1]; norm_num
      have e2 : (derivative^[2] P).eval 2 = 2 := by
        rw [Function.iterate_succ_apply', Function.iterate_one, hder2]; norm_num
      change [SignType.sign ((derivative^[0] P).eval 2),
        SignType.sign ((derivative^[1] P).eval 2),
        SignType.sign ((derivative^[2] P).eval 2)] = [1, 1, 1]
      rw [e0, e1, e2, sign_pos (by norm_num), sign_pos (by norm_num)]
    rw [hs]
    decide
  have hno_rat : ∀ r : ℚ, r ^ 2 ≠ 2 := by
    intro r hr
    have hnum_den : (r.num ^ 2 : ℤ) = 2 * (r.den : ℤ) ^ 2 := by
      have hmul : (r.num : ℚ) = r * (r.den : ℚ) := r.mul_den_eq_num.symm
      have hq : ((r.num ^ 2 : ℤ) : ℚ) = ((2 * (r.den : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast
        rw [hmul, mul_pow, hr]
      exact Int.cast_injective hq
    have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
    have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
      zify
      simpa [Int.natAbs_sq] using hnum_den
    have heven_num : 2 ∣ r.num.natAbs :=
      Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨r.den ^ 2, hnat⟩
    obtain ⟨k, hk⟩ := heven_num
    have hden_sq : 2 * k ^ 2 = r.den ^ 2 := by
      have h4 : 2 * (2 * k ^ 2) = 2 * r.den ^ 2 := by
        calc 2 * (2 * k ^ 2) = (2 * k) ^ 2 := by ring
          _ = r.num.natAbs ^ 2 := by rw [hk]
          _ = 2 * r.den ^ 2 := hnat
      linarith
    have heven_den : 2 ∣ r.den :=
      Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hden_sq.symm⟩
    have hdvd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨k, hk⟩ heven_den
    rw [hcop] at hdvd
    omega
  have hP0 : P ≠ 0 := by
    intro h0
    have h2 : P.natDegree = 0 := by rw [h0, natDegree_zero]
    omega
  have hroots : P.roots = 0 := by
    rw [roots_eq_zero_iff_not_isRoot hP0]
    intro r hr
    apply hno_rat r
    dsimp [P, IsRoot] at hr
    simpa [sub_eq_zero] using hr
  have hcnt : P.roots.countP (fun r ↦ (1 : ℚ) < r ∧ r ≤ 2) = 0 := by
    simp [hroots]
  refine ⟨hV1, hV2, hcnt, ?_⟩
  rw [hV1, hV2, hcnt]
  decide

end Witnesses

end Polynomial
