module

public import PaperLib.GroupTheory.Semigroup.Monogenic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Ring.Hom.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Abel

/-!
# Adjoint Endomorphisms and Non-Unital Polynomial Evaluation for Ring Commutativity

This module provides reusable non-unital ring infrastructure for commutator calculations and
polynomial identities without constant term:

- **Adjoint endomorphism** (`PaperLib.Ring.ad`): for any `x` in a `NonUnitalRing R`, the additive
  endomorphism `PaperLib.Ring.ad x : AddMonoid.End R` given by `y ↦ ⁅x, y⁆ = x * y - y * x`,
  bundled as an additive homomorphism `PaperLib.Ring.adHom : R →+ AddMonoid.End R`, satisfying
  the Lie-ring adjoint law `PaperLib.Ring.ad_lie : ad ⁅x, y⁆ = ad x * ad y - ad y * ad x`.
- **Non-unital evaluation of zero-constant integer polynomials** (`PaperLib.Ring.evalZeroConst`):
  for any `p : Polynomial ℤ` (evaluating only positive-degree terms $\sum_{k \ge 1} c_k x^k$,
  which equals the full polynomial evaluation when `p.coeff 0 = 0`), with full additive and
  multiplicative evaluation API (`evalZeroConst_add`, `evalZeroConst_X_pow`,
  `evalZeroConst_comp_X_sq_mul_X_sq_neg`, `evalZeroConst_eq_aeval` on unital rings).
- **Even-polynomial Herstein condition `(E)`**: for a polynomial $q \in \mathbb{Z}[t]$ with
  $p(t) = q(t^2) t^2$, the condition $[p(x) - x, y] = 0$ for all $x, y \in R$. We prove:
  - $2\,\mathrm{ad}(x) = 0$ for all $x \in R$
    (`PaperLib.Ring.two_nsmul_ad_eq_zero_of_evenPolyCentral`).
  - $\mathrm{ad}(x)^{2^n} = \mathrm{ad}(x^{2^n})$ whenever $2\,\mathrm{ad}(x) = 0$ for all $x$
    (`PaperLib.Ring.ad_pow_two_pow_eq_ad_ppow`).
  - $\mathrm{ad}(x)^2(y) = 0 \implies \mathrm{ad}(x)(y) = 0$
    (`PaperLib.Ring.ad_eq_zero_of_ad_sq_eq_zero_of_evenPolyCentral`).
  - $\mathrm{ad}(x)^2(y) = \mathrm{ad}(x)(y) \implies \mathrm{ad}(x)(y) = 0$
    (`PaperLib.Ring.ad_eq_zero_of_ad_sq_eq_ad_of_evenPolyCentral`).
  - Power-of-two reduction (`PaperLib.Ring.ad_sum_two_pow_eq_zero_of_ppow_sub_central`): if
    $[x^{2^n} - x, y] = 0$ for all $x, y \in R$ ($n \ge 1$), then
    $[x^{2^{n-1}} + \cdots + x^2 + x, y] = 0$ for all $x, y \in R$.

## Main declarations

- `PaperLib.Ring.ad`, `PaperLib.Ring.ad_apply`, `PaperLib.Ring.ad_add`, `PaperLib.Ring.ad_neg`,
  `PaperLib.Ring.ad_zero`, `PaperLib.Ring.ad_zsmul`, `PaperLib.Ring.ad_lie`,
  `PaperLib.Ring.adHom`, `PaperLib.Ring.ad_eq_zero_iff_forall_comm`,
  `PaperLib.Ring.mul_comm_of_forall_ad_eq_zero`.
- `PaperLib.Ring.evalZeroConst`, `PaperLib.Ring.evalZeroConst_zero`,
  `PaperLib.Ring.evalZeroConst_add`, `PaperLib.Ring.evalZeroConst_X_pow`,
  `PaperLib.Ring.evalZeroConst_comp_X_sq_mul_X_sq_neg`, `PaperLib.Ring.evalZeroConst_eq_aeval`.
- `PaperLib.Ring.two_nsmul_ad_eq_zero_of_evenPolyCentral`,
  `PaperLib.Ring.lie_comm_of_two_nsmul_ad_eq_zero`,
  `PaperLib.Ring.two_nsmul_ad_eq_zero_iff_lie_comm`,
  `PaperLib.Ring.ad_pow_two_pow_eq_ad_ppow`,
  `PaperLib.Ring.ad_eq_zero_of_ad_sq_eq_zero_of_evenPolyCentral`,
  `PaperLib.Ring.ad_eq_zero_of_ad_sq_eq_ad_of_evenPolyCentral`,
  `PaperLib.Ring.ad_sum_two_pow_eq_zero_of_ppow_sub_central`.

## References

* Michael Kinyon, Desmond MacHale, *Elementary proofs of ring commutativity theorems*,
  arXiv:2601.12599 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Semigroup Polynomial

namespace Ring

/-! ### Adjoint Endomorphism `ad` on Non-Unital Rings -/

section Adjoint

variable {R : Type*} [NonUnitalRing R]

/-- The adjoint endomorphism `ad x : AddMonoid.End R` of an element `x` in a non-unital ring `R`,
sending `y` to the ring commutator `⁅x, y⁆ = x * y - y * x`. -/
@[expose] def ad (x : R) : AddMonoid.End R where
  toFun y := ⁅x, y⁆
  map_zero' := by simp [_root_.Ring.lie_def]
  map_add' y z := by
    simp only [_root_.Ring.lie_def, mul_add, add_mul, add_sub_add_comm]

/-- Definitional unfolding of `PaperLib.Ring.ad`. -/
theorem ad_def (x : R) : ad x =
    { toFun := fun y ↦ ⁅x, y⁆
      map_zero' := by simp [_root_.Ring.lie_def]
      map_add' := fun y z ↦ by
        simp only [_root_.Ring.lie_def, mul_add, add_mul, add_sub_add_comm] } := rfl

/-- Evaluation of `PaperLib.Ring.ad x` on `y`. -/
@[simp, grind =] theorem ad_apply (x y : R) : ad x y = ⁅x, y⁆ := rfl

/-- `ad x x = 0` for all `x : R`. -/
theorem ad_self (x : R) : ad x x = 0 := by
  simp [_root_.Ring.lie_def]

/-- `⁅x, x⁆ = 0` for all `x : R`. -/
@[simp, grind =] theorem lie_self_ring (x : R) : ⁅x, x⁆ = 0 := by
  simp [_root_.Ring.lie_def]

/-- `ad 0 = 0`. -/
@[simp, grind =] theorem ad_zero : ad (0 : R) = 0 := by
  ext y; simp [_root_.Ring.lie_def]

/-- `ad (x + y) = ad x + ad y`. -/
@[simp, grind =] theorem ad_add (x y : R) : ad (x + y) = ad x + ad y := by
  ext z
  change ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
  simp only [_root_.Ring.lie_def, add_mul, mul_add]
  abel

/-- `ad (-x) = -ad x`. -/
@[simp, grind =] theorem ad_neg (x : R) : ad (-x) = -ad x := by
  ext y
  change ⁅-x, y⁆ = -⁅x, y⁆
  simp only [_root_.Ring.lie_def, neg_mul, mul_neg]
  abel

/-- `ad (x - y) = ad x - ad y`. -/
@[simp, grind =] theorem ad_sub (x y : R) : ad (x - y) = ad x - ad y := by
  rw [sub_eq_add_neg, ad_add, ad_neg, ← sub_eq_add_neg]

/-- `ad (n • x) = n • ad x` for `n : ℕ`. -/
@[simp] theorem ad_nsmul (n : ℕ) (x : R) : ad (n • x) = n • ad x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ad_add, ih, succ_nsmul]

/-- `ad (k • x) = k • ad x` for `k : ℤ`. -/
@[simp] theorem ad_zsmul (k : ℤ) (x : R) : ad (k • x) = k • ad x := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    rw [negSucc_zsmul, ad_neg, ad_nsmul, negSucc_zsmul]

/-- `ad` preserves finite sums. -/
theorem ad_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    ad (∑ i ∈ s, f i) = ∑ i ∈ s, ad (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ad_add, ih]

/-- Bundled additive homomorphism `adHom : R →+ AddMonoid.End R`. -/
@[expose] def adHom : R →+ AddMonoid.End R where
  toFun := ad
  map_zero' := ad_zero
  map_add' := ad_add

/-- Evaluation of `PaperLib.Ring.adHom`. -/
@[simp, grind =] theorem adHom_apply (x : R) : adHom x = ad x := rfl

/-- The Lie-ring adjoint representation identity:
`ad ⁅x, y⁆ = ad x * ad y - ad y * ad x`. -/
theorem ad_lie (x y : R) : ad ⁅x, y⁆ = ad x * ad y - ad y * ad x := by
  ext z
  change ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆
  simp only [_root_.Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- Antisymmetry of the ring commutator in adjoint form: `ad x y = -ad y x`. -/
theorem ad_skew (x y : R) : ad x y = -ad y x := by
  simp only [ad_apply, _root_.Ring.lie_def]; abel

/-- `ad x = 0` if and only if `x` is central. -/
theorem ad_eq_zero_iff_forall_comm (x : R) : ad x = 0 ↔ ∀ y : R, x * y = y * x := by
  constructor
  · intro h y
    have hy : ⁅x, y⁆ = 0 := congrArg (fun f : AddMonoid.End R ↦ f y) h
    exact sub_eq_zero.mp hy
  · intro h
    ext y
    exact sub_eq_zero.mpr (h y)

/-- If `ad x = 0` for all `x : R`, then `R` is commutative. -/
theorem mul_comm_of_forall_ad_eq_zero (h : ∀ x : R, ad x = 0) (x y : R) : x * y = y * x :=
  (ad_eq_zero_iff_forall_comm x).mp (h x) y

end Adjoint

/-! ### Non-Unital Evaluation of Zero-Constant Integer Polynomials -/

section EvalZeroConst

variable {R : Type*} [NonUnitalRing R]

/-- Non-unital evaluation of an integer polynomial `p : Polynomial ℤ` at `x : R`, summing the
positive-degree terms `∑ k ∈ p.support.erase 0, (p.coeff k) • ppow x ⟨k, _⟩`. When `p.coeff 0 = 0`,
this is the canonical evaluation of `p(x)` in any non-unital ring `R`. -/
@[expose] noncomputable def evalZeroConst (p : Polynomial ℤ) (x : R) : R :=
  ∑ k ∈ p.support, if hk : 0 < k then (p.coeff k) • ppow x ⟨k, hk⟩ else 0

/-- Definitional unfolding of `PaperLib.Ring.evalZeroConst`. -/
theorem evalZeroConst_def (p : Polynomial ℤ) (x : R) :
    evalZeroConst p x =
      ∑ k ∈ p.support, if hk : 0 < k then (p.coeff k) • ppow x ⟨k, hk⟩ else 0 := rfl

/-- Helper expressing `evalZeroConst p x` as a sum over any finset containing `p.support`. -/
theorem evalZeroConst_eq_sum_of_subset {p : Polynomial ℤ} {s : Finset ℕ} (hs : p.support ⊆ s)
    (x : R) :
    evalZeroConst p x = ∑ k ∈ s, if hk : 0 < k then (p.coeff k) • ppow x ⟨k, hk⟩ else 0 := by
  rw [evalZeroConst_def]
  refine Finset.sum_subset hs fun k _ hk ↦ ?_
  have h0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
  split_ifs <;> simp [h0]

/-- `evalZeroConst 0 x = 0`. -/
@[simp, grind =] theorem evalZeroConst_zero (x : R) : evalZeroConst (0 : Polynomial ℤ) x = 0 := by
  simp [evalZeroConst_def]

/-- `evalZeroConst` is additive in the polynomial argument. -/
@[simp] theorem evalZeroConst_add (p q : Polynomial ℤ) (x : R) :
    evalZeroConst (p + q) x = evalZeroConst p x + evalZeroConst q x := by
  classical
  rw [evalZeroConst_eq_sum_of_subset (Polynomial.support_add.trans Finset.Subset.rfl) x,
    evalZeroConst_eq_sum_of_subset Finset.subset_union_left x,
    evalZeroConst_eq_sum_of_subset Finset.subset_union_right x, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [Polynomial.coeff_add, add_zsmul]
  · simp

/-- `evalZeroConst` on a monomial `c * X^n` with `n > 0`. -/
theorem evalZeroConst_monomial (n : ℕ) (hn : 0 < n) (c : ℤ) (x : R) :
    evalZeroConst (Polynomial.monomial n c) x = c • ppow x (⟨n, hn⟩ : ℕ+) := by
  rw [evalZeroConst_eq_sum_of_subset (Polynomial.support_monomial_subset n c)]
  simp [hn]

/-- `evalZeroConst` on `X^n` with `n > 0`. -/
theorem evalZeroConst_X_pow (n : ℕ) (hn : 0 < n) (x : R) :
    evalZeroConst ((X : Polynomial ℤ) ^ n) x = ppow x (⟨n, hn⟩ : ℕ+) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, evalZeroConst_monomial n hn 1 x, one_zsmul]

/-- `evalZeroConst` on `C c * X^n` with `n > 0`. -/
theorem evalZeroConst_C_mul_X_pow (c : ℤ) (n : ℕ) (hn : 0 < n) (x : R) :
    evalZeroConst (C c * X ^ n) x = c • ppow x (⟨n, hn⟩ : ℕ+) := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, evalZeroConst_monomial n hn c x]

private lemma monomial_comp_X_sq_mul_X_sq (n : ℕ) (c : ℤ) :
    (Polynomial.monomial n c).comp (X ^ 2) * X ^ 2 = Polynomial.monomial (2 * n + 2) c := by
  rw [Polynomial.monomial_comp, ← pow_mul, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc,
    ← pow_add, Polynomial.C_mul_X_pow_eq_monomial]

/-- For any polynomial `q : Polynomial ℤ`, the even-degree polynomial
`p(t) = q(t^2) * t^2` satisfies `evalZeroConst p (-x) = evalZeroConst p x`. -/
theorem evalZeroConst_comp_X_sq_mul_X_sq_neg (q : Polynomial ℤ) (x : R) :
    evalZeroConst (q.comp (X ^ 2) * X ^ 2) (-x) = evalZeroConst (q.comp (X ^ 2) * X ^ 2) x := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, add_mul, evalZeroConst_add, evalZeroConst_add, ih₁, ih₂]
  | monomial n c =>
    rw [monomial_comp_X_sq_mul_X_sq, evalZeroConst_monomial (2 * n + 2) (Nat.succ_pos _) c (-x),
      evalZeroConst_monomial (2 * n + 2) (Nat.succ_pos _) c x]
    congr 1
    let kp : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    let p2 : ℕ+ := ⟨2 * n + 2, Nat.succ_pos _⟩
    have hmul : p2 = 2 * kp := PNat.eq (by
      rw [PNat.mul_coe]; change 2 * n + 2 = 2 * (n + 1); omega)
    change ppow (-x) p2 = ppow x p2
    rw [hmul, ppow_mul, ppow_mul, show ppow (-x) 2 = (-x) * (-x) from by
      simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ], neg_mul_neg,
      show x * x = ppow x 2 from by simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ]]

/-- On any unital ring `S`, `evalZeroConst p x` agrees with `Polynomial.aeval x p` whenever
`p.coeff 0 = 0`. -/
theorem evalZeroConst_eq_aeval {S : Type*} [Ring S] {p : Polynomial ℤ} (h0 : p.coeff 0 = 0)
    (x : S) : evalZeroConst p x = Polynomial.aeval x p := by
  rw [evalZeroConst_def, Polynomial.aeval_eq_sum_range]
  have hsub : p.support ⊆ Finset.range (p.natDegree + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [h0]
    · let kp : ℕ+ := ⟨k, hk⟩
      have hpp : ppow x kp = x ^ k := ppow_eq_pow x kp
      simp only [hk, ↓reduceDIte, zsmul_eq_mul]
      change (p.coeff k : S) * ppow x kp = (algebraMap ℤ S (p.coeff k)) * x ^ k
      rw [hpp]
      rfl
  · intro k _ hk
    have hc : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    split_ifs <;> simp [hc]

end EvalZeroConst

/-! ### Adjoint Commutator Lemmas for Even-Polynomial Herstein Condition `(E)` -/

section EvenPolyHerstein

variable {R : Type*} [NonUnitalRing R]

/-- If a non-unital ring `R` satisfies condition `(E)`, i.e.
`⁅evalZeroConst (q.comp (X^2) * X^2) x - x, y⁆ = 0` for all `x, y : R` and some
`q : Polynomial ℤ`, then `2 • ad x = 0` for all `x : R`. -/
theorem two_nsmul_ad_eq_zero_of_evenPolyCentral (q : Polynomial ℤ)
    (hE : ∀ x y : R, ⁅evalZeroConst (q.comp (X ^ 2) * X ^ 2) x - x, y⁆ = 0) (x : R) :
    2 • ad x = 0 := by
  have had_eq : ∀ z : R, ad (evalZeroConst (q.comp (X ^ 2) * X ^ 2) z) = ad z := by
    intro z
    have h0 : ad (evalZeroConst (q.comp (X ^ 2) * X ^ 2) z - z) = 0 := by
      ext y; exact hE z y
    rw [ad_sub] at h0
    exact sub_eq_zero.mp h0
  have hneg : -ad x = ad x := by
    calc -ad x = ad (-x) := (ad_neg x).symm
      _ = ad (evalZeroConst (q.comp (X ^ 2) * X ^ 2) (-x)) := (had_eq (-x)).symm
      _ = ad (evalZeroConst (q.comp (X ^ 2) * X ^ 2) x) := by
          rw [evalZeroConst_comp_X_sq_mul_X_sq_neg]
      _ = ad x := had_eq x
  rw [two_nsmul]
  calc ad x + ad x = -ad x + ad x := by rw [hneg]
    _ = 0 := neg_add_cancel (ad x)

/-- Equivalent form of `2 • ad x = 0`: `⁅x, y⁆ = ⁅y, x⁆`. -/
theorem lie_comm_of_two_nsmul_ad_eq_zero (h2 : ∀ x : R, 2 • ad x = 0) (x y : R) :
    ⁅x, y⁆ = ⁅y, x⁆ := by
  have h0 : ad x y + ad x y = 0 := by
    have := congrArg (fun f : AddMonoid.End R ↦ f y) (h2 x)
    simpa [two_nsmul] using this
  have hneg : -ad x y = ad x y := (eq_neg_of_add_eq_zero_left h0).symm
  rw [← ad_apply, ← hneg, ad_skew, neg_neg]; rfl

/-- `2 • ad x = 0` for all `x : R` if and only if `⁅x, y⁆ = ⁅y, x⁆` for all `x, y : R`. -/
theorem two_nsmul_ad_eq_zero_iff_lie_comm :
    (∀ x : R, 2 • ad x = 0) ↔ ∀ x y : R, ⁅x, y⁆ = ⁅y, x⁆ := by
  refine ⟨lie_comm_of_two_nsmul_ad_eq_zero, fun h x ↦ ?_⟩
  ext y
  rw [two_nsmul]
  calc (ad x + ad x) y = ⁅x, y⁆ + ⁅x, y⁆ := rfl
    _ = ⁅x, y⁆ + ⁅y, x⁆ := by rw [h x y]
    _ = ⁅x, y⁆ + -⁅x, y⁆ := by rw [← ad_apply y x, ← ad_apply x y, ad_skew, neg_neg]
    _ = 0 := add_neg_cancel _

/-- If `2 • ad x = 0` for all `x : R` in a non-unital ring, then
`(ad x) ^ (2 ^ n) = ad (ppow x ⟨2 ^ n, _⟩)` for every `n : ℕ`. -/
theorem ad_pow_two_pow_eq_ad_ppow (h2 : ∀ x : R, 2 • ad x = 0) (x : R) (n : ℕ) :
    (ad x) ^ (2 ^ n) = ad (ppow x (⟨2 ^ n, Nat.two_pow_pos n⟩ : ℕ+)) := by
  have hsq : ∀ u : R, ad (u * u) = ad u * ad u := by
    intro u
    ext y
    have h2u : ∀ z : R, ad u z + ad u z = 0 := fun z ↦ by
      simpa [two_nsmul] using congrArg (fun f : AddMonoid.End R ↦ f z) (h2 u)
    have hneg : ∀ z : R, ad u z = -ad u z := fun z ↦ eq_neg_of_add_eq_zero_left (h2u z)
    calc ad (u * u) y = u * u * y - y * (u * u) := rfl
      _ = (u * (u * y) - (u * y) * u) + (u * (y * u) - (y * u) * u) := by
          simp only [mul_assoc]; abel
      _ = ad u (u * y) + ad u (y * u) := rfl
      _ = ad u (u * y) + (-ad u (y * u)) := by rw [← hneg (y * u)]
      _ = ad u (u * y) - ad u (y * u) := (sub_eq_add_neg _ _).symm
      _ = ad u (u * y - y * u) := (map_sub (ad u) _ _).symm
      _ = (ad u * ad u) y := rfl
  induction n with
  | zero =>
    change (ad x) ^ 1 = ad (ppow x 1)
    simp
  | succ n ih =>
    let pn : ℕ+ := ⟨2 ^ n, Nat.two_pow_pos n⟩
    let pn1 : ℕ+ := ⟨2 ^ (n + 1), Nat.two_pow_pos (n + 1)⟩
    have hpow : pn1 = pn + pn := PNat.eq (by
      rw [PNat.add_coe]; change 2 ^ (n + 1) = 2 ^ n + 2 ^ n; rw [pow_succ, mul_two])
    change (ad x) ^ (2 ^ (n + 1)) = ad (ppow x pn1)
    rw [pow_succ, pow_mul, ih, hpow, ppow_add, hsq, sq]

private theorem ad_evalZeroConst_comp_X_sq_mul_X_sq_apply_eq_zero
    (h2 : ∀ x : R, 2 • ad x = 0) (q : Polynomial ℤ) {x y : R} (hy : ((ad x) ^ 2) y = 0) :
    ad (evalZeroConst (q.comp (X ^ 2) * X ^ 2) x) y = 0 := by
  have hx2y : x * x * y = y * (x * x) := by
    have h1 : ad (ppow x (⟨2 ^ 1, Nat.two_pow_pos 1⟩ : ℕ+)) y = 0 := by
      rw [← ad_pow_two_pow_eq_ad_ppow h2 x 1]
      simpa using hy
    have h2' : ppow x (⟨2 ^ 1, Nat.two_pow_pos 1⟩ : ℕ+) = x * x := by
      change ppow x 2 = x * x
      simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ]
    rw [h2'] at h1
    exact sub_eq_zero.mp h1
  have hcomm_even : ∀ k : ℕ+, ppow x (2 * k) * y = y * ppow x (2 * k) := by
    intro k
    rw [ppow_mul, show ppow x 2 = x * x from by
      simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ]]
    induction k using PNat.recOn with
    | one => simpa using hx2y
    | succ k ih => rw [ppow_succ, mul_assoc, hx2y, ← mul_assoc, ih, mul_assoc]
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, add_mul, evalZeroConst_add, ad_add]
    change ad (evalZeroConst (q₁.comp (X ^ 2) * X ^ 2) x) y +
      ad (evalZeroConst (q₂.comp (X ^ 2) * X ^ 2) x) y = 0
    rw [ih₁, ih₂, add_zero]
  | monomial n c =>
    rw [monomial_comp_X_sq_mul_X_sq, evalZeroConst_monomial (2 * n + 2) (Nat.succ_pos _) c x,
      ad_zsmul]
    let kp : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    let p2 : ℕ+ := ⟨2 * n + 2, Nat.succ_pos _⟩
    have hidx : p2 = 2 * kp := PNat.eq (by
      rw [PNat.mul_coe]; change 2 * n + 2 = 2 * (n + 1); omega)
    change c • ad (ppow x p2) y = 0
    rw [hidx]
    have h0 : ad (ppow x (2 * kp)) y = 0 := sub_eq_zero.mpr (hcomm_even kp)
    rw [h0, smul_zero]

/-- In a non-unital ring `R` satisfying condition `(E)` for
`q : Polynomial ℤ`, `⁅x, ⁅x, y⁆⁆ = 0` implies `⁅x, y⁆ = 0` for all `x, y : R`. -/
theorem ad_eq_zero_of_ad_sq_eq_zero_of_evenPolyCentral (q : Polynomial ℤ)
    (hE : ∀ x y : R, ⁅evalZeroConst (q.comp (X ^ 2) * X ^ 2) x - x, y⁆ = 0)
    {x y : R} (hy : ⁅x, ⁅x, y⁆⁆ = 0) : ⁅x, y⁆ = 0 := by
  have h2 := two_nsmul_ad_eq_zero_of_evenPolyCentral q hE
  have hy' : ((ad x) ^ 2) y = 0 := by
    rw [sq]
    exact hy
  have hp0 := ad_evalZeroConst_comp_X_sq_mul_X_sq_apply_eq_zero h2 q hy'
  have hdiff : ad (evalZeroConst (q.comp (X ^ 2) * X ^ 2) x) y - ad x y = 0 := by
    have h1 := congrArg (fun f : AddMonoid.End R ↦ f y)
      (ad_sub (evalZeroConst (q.comp (X ^ 2) * X ^ 2) x) x)
    exact h1.symm.trans (hE x y)
  rw [hp0, zero_sub, neg_eq_zero] at hdiff
  exact hdiff

/-- In a non-unital ring `R` satisfying condition `(E)` for
`q : Polynomial ℤ`, `⁅x, ⁅x, y⁆⁆ = ⁅x, y⁆` implies `⁅x, y⁆ = 0` for all `x, y : R`. -/
theorem ad_eq_zero_of_ad_sq_eq_ad_of_evenPolyCentral (q : Polynomial ℤ)
    (hE : ∀ x y : R, ⁅evalZeroConst (q.comp (X ^ 2) * X ^ 2) x - x, y⁆ = 0)
    {x y : R} (hy : ⁅x, ⁅x, y⁆⁆ = ⁅x, y⁆) : ⁅x, y⁆ = 0 := by
  have hnest : ⁅⁅x, y⁆, ⁅⁅x, y⁆, x⁆⁆ = 0 := by
    calc ⁅⁅x, y⁆, ⁅⁅x, y⁆, x⁆⁆ = ⁅⁅x, y⁆, -⁅x, ⁅x, y⁆⁆⁆ := by
          rw [← ad_apply ⁅x, y⁆ x, ad_skew]; rfl
      _ = -⁅⁅x, y⁆, ⁅x, ⁅x, y⁆⁆⁆ := map_neg (ad ⁅x, y⁆) ⁅x, ⁅x, y⁆⁆
      _ = -⁅⁅x, y⁆, ⁅x, y⁆⁆ := by rw [hy]
      _ = 0 := by rw [lie_self_ring, neg_zero]
  have h1 : ⁅⁅x, y⁆, x⁆ = 0 := ad_eq_zero_of_ad_sq_eq_zero_of_evenPolyCentral q hE hnest
  have h2 : ⁅x, ⁅x, y⁆⁆ = 0 := by
    rw [← ad_apply, ad_skew, ad_apply, h1, neg_zero]
  exact hy.symm.trans h2

/-- If `n ≥ 1` and `⁅ppow x ⟨2 ^ n, _⟩ - x, y⁆ = 0` for all `x, y : R`
in a non-unital ring `R`, then `⁅∑ i ∈ Finset.range n, ppow x ⟨2 ^ i, _⟩, y⁆ = 0` for all
`x, y : R`. -/
theorem ad_sum_two_pow_eq_zero_of_ppow_sub_central (n : ℕ) (hn : 0 < n)
    (h : ∀ x y : R, ⁅ppow x (⟨2 ^ n, Nat.two_pow_pos n⟩ : ℕ+) - x, y⁆ = 0) (x y : R) :
    ⁅∑ i ∈ Finset.range n, ppow x (⟨2 ^ i, Nat.two_pow_pos i⟩ : ℕ+), y⁆ = 0 := by
  have h2m : 2 * (2 ^ (n - 1) - 1) + 2 = 2 ^ n := by
    have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  let q : Polynomial ℤ := X ^ (2 ^ (n - 1) - 1)
  have hE : ∀ a b : R, ⁅evalZeroConst (q.comp (X ^ 2) * X ^ 2) a - a, b⁆ = 0 := by
    intro a b
    have hpoly : q.comp (X ^ 2) * X ^ 2 = (X : Polynomial ℤ) ^ (2 ^ n) := by
      simp only [q, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, ← pow_add]
      congr 1
    rw [hpoly, evalZeroConst_X_pow (2 ^ n) (Nat.two_pow_pos n) a]
    exact h a b
  have h2 := two_nsmul_ad_eq_zero_of_evenPolyCentral q hE
  set s : R := ∑ i ∈ Finset.range n, ppow x (⟨2 ^ i, Nat.two_pow_pos i⟩ : ℕ+)
  have had_pow_eq : (ad x) ^ (2 ^ n) = ad x := by
    rw [ad_pow_two_pow_eq_ad_ppow h2 x n]
    have h0 : ad (ppow x (⟨2 ^ n, Nat.two_pow_pos n⟩ : ℕ+) - x) = 0 := by ext z; exact h x z
    rw [ad_sub] at h0
    exact sub_eq_zero.mp h0
  have had_s : ad s = ∑ i ∈ Finset.range n, (ad x) ^ (2 ^ i) := by
    rw [ad_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (ad_pow_two_pow_eq_ad_ppow h2 x i).symm
  have h2_ad_pos : ∀ k : ℕ, 0 < k → 2 • ((ad x) ^ k) = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ', ← smul_mul_assoc, h2 x, zero_mul]
  have hsq_sum : ∀ m : ℕ,
      (∑ i ∈ Finset.range m, (ad x) ^ (2 ^ i)) * (∑ i ∈ Finset.range m, (ad x) ^ (2 ^ i)) =
        ∑ i ∈ Finset.range m, (ad x) ^ (2 ^ (i + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, mul_add, mul_add, ihm]
      set A := ∑ i ∈ Finset.range m, (ad x) ^ (2 ^ i)
      set B := (ad x) ^ (2 ^ m)
      have hAB : A * B = B * A := by
        simp only [A, B, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [← pow_add, ← pow_add, add_comm]
      have h2B : 2 • B = 0 := h2_ad_pos (2 ^ m) (Nat.two_pow_pos m)
      have hcross : A * B + B * A = 0 := by
        rw [hAB, ← two_nsmul, ← smul_mul_assoc, h2B, zero_mul]
      have hBB : B * B = (ad x) ^ (2 ^ (m + 1)) := by
        simp only [B, ← pow_add, pow_succ, mul_two]
      calc (∑ i ∈ Finset.range m, (ad x) ^ (2 ^ (i + 1))) + A * B + (B * A + B * B)
          = (∑ i ∈ Finset.range m, (ad x) ^ (2 ^ (i + 1))) + (A * B + B * A) + B * B := by abel
        _ = (∑ i ∈ Finset.range m, (ad x) ^ (2 ^ (i + 1))) + (ad x) ^ (2 ^ (m + 1)) := by
            rw [hcross, add_zero, hBB]
  have hidem : ad s * ad s = ad s := by
    rw [had_s, hsq_sum n]
    rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
    rw [Finset.sum_range_succ, had_pow_eq, Finset.sum_range_succ', pow_zero, pow_one, add_comm]
  have hsq_apply : ⁅s, ⁅s, y⁆⁆ = ⁅s, y⁆ := congrArg (fun f : AddMonoid.End R ↦ f y) hidem
  exact ad_eq_zero_of_ad_sq_eq_ad_of_evenPolyCentral q hE hsq_apply

end EvenPolyHerstein

end Ring

end PaperLib
