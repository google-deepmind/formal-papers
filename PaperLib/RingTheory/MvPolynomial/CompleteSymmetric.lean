module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import TauCeti.Data.Sym.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Subst

/-!
# Multiset Complete Homogeneous Symmetric Functions

This module develops the commutative-semiring and commutative-ring theory of multiset complete
homogeneous symmetric functions `PaperLib.Multiset.hsymm`, their generating functions,
alphabet-addition convolutions, alphabet-difference identities, and the Gauss--Waring formulas
expressing `PaperLib.Multiset.hsymm` in terms of `Multiset.esymm`.

For a finite multiset `s : Multiset R` over a commutative semiring `R`, we define
`PaperLib.Multiset.hsymm s n` as the coefficient of `X ^ n` in the formal power series product
`∏ x ∈ s, ∑ k, x ^ k X ^ k`. When `s` is the multiset of values of a family `f : σ → R` on a
finite index type `σ`, this coincides with the evaluation of `MvPolynomial.hsymm σ R n` at `f`,
and over `Fin d` equals the sum of `∏ i, f (j i)` over all monotone `j : Fin k → Fin d`.

Over a commutative ring `R`, the generating series `H(t; s) = ∑ n, hsymm s n * t ^ n` and
`E(t; s) = ∑ n, s.esymm n * t ^ n` satisfy `H(t; s) * E(-t; s) = 1` and `E(t; s) * H(-t; s) = 1`.
These identities yield:
- additive convolution identities for `hsymm` and `esymm` on sums of multisets;
- difference-of-alphabet formulas expressing `hsymm` and `esymm` of a submultiset `J ≤ Y` and its
  complement `Y - J` in terms of `Y`;
- the Gauss--Waring formulas expressing `PaperLib.Multiset.hsymm s m` both as a signed sum over
  ordered compositions of `m` into parts in `[1, s.card]` and as a signed multinomial sum over
  exponent vectors of weight `m`, implying subring integrality whenever all `s.esymm k` lie in a
  subring `A`.

## Main declarations

- `PaperLib.Multiset.hsymm`: the `n`-th complete homogeneous symmetric function of a multiset,
  together with its basic API (`hsymm_def`, `hsymm_zero_degree`, `zero_hsymm`, `hsymm_singleton`,
  `hsymm_cons`, `hsymm_cons_zero`, `hsymm_one_degree`, `map_hsymm`, `pow_smul_hsymm`).
- `PaperLib.MvPolynomial.aeval_hsymm_eq_multiset_hsymm`,
  `PaperLib.MvPolynomial.eval_hsymm_eq_multiset_hsymm`,
  `PaperLib.Multiset.hsymm_map_univ_eq_sum_sym`,
  `PaperLib.Multiset.hsymm_map_fin_eq_sum_monotone`: bridges to `MvPolynomial.hsymm`, `Sym σ n`,
  and monotone tuples `Fin k → Fin d`.
- `PaperLib.Multiset.mk_hsymm_eq_prod_mk_pow`, `PaperLib.Multiset.mk_esymm_eq_prod_one_add_X`,
  `PaperLib.Multiset.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X`,
  `PaperLib.Multiset.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one`,
  `PaperLib.Multiset.mk_esymm_mul_mk_neg_one_pow_mul_hsymm_eq_one`,
  `PaperLib.Multiset.sum_range_neg_one_pow_mul_esymm_mul_hsymm`: generating functions and the
  `h`--`e` convolution.
- `PaperLib.Multiset.hsymm_add`, `PaperLib.Multiset.hsymm_add_eq_sum_range`,
  `PaperLib.Multiset.esymm_add`, `PaperLib.Multiset.esymm_add_eq_sum_range`,
  `PaperLib.Multiset.hsymm_sum_eq_sum_finsuppAntidiag`,
  `PaperLib.Multiset.esymm_sum_eq_sum_finsuppAntidiag`: alphabet-addition convolution identities.
- `PaperLib.Multiset.mk_hsymm_eq_mk_neg_one_pow_mul_esymm_mul_mk_hsymm_add`,
  `PaperLib.Multiset.mk_esymm_eq_mk_neg_one_pow_mul_hsymm_mul_mk_esymm_add`,
  `PaperLib.Multiset.hsymm_eq_sum_neg_one_pow_mul_esymm_mul_hsymm_add`,
  `PaperLib.Multiset.esymm_eq_sum_neg_one_pow_mul_hsymm_mul_esymm_add`,
  `PaperLib.Multiset.hsymm_le_eq_sum`, `PaperLib.Multiset.esymm_le_eq_sum`,
  `PaperLib.Multiset.esymm_sub_eq_sum`,
  `PaperLib.Multiset.sum_neg_one_pow_mul_hsymm_mul_esymm_eq_zero_of_lt`: alphabet-difference and
  submultiset-complement identities.
- `PaperLib.Multiset.hsymm_eq_sum_composition`, `PaperLib.Multiset.hsymm_eq_sum_multinomial`,
  `PaperLib.Multiset.hsymm_mem_subring_of_esymm_mem`,
  `PaperLib.Multiset.exists_int_eq_hsymm_of_esymm`: Gauss--Waring formulas and subring
  integrality.

## References

- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, Chapter I, §§2, 5.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, §7.5--7.6.
* Laura De Carli, Maurizio Laporta, *Novel properties of polynomials*, arXiv:2610.37743 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Multiset

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The `n`-th complete homogeneous symmetric function evaluated at the elements of a multiset `s`,
defined as the coefficient of `X ^ n` in the generating series `∏ x ∈ s, ∑ k, x ^ k X ^ k`. -/
noncomputable def hsymm (s : Multiset R) (n : ℕ) : R :=
  (s.map fun x ↦ PowerSeries.mk (fun k ↦ x ^ k)).prod.coeff n

theorem hsymm_def (s : Multiset R) (n : ℕ) :
    hsymm s n = (s.map fun x ↦ PowerSeries.mk (fun k ↦ x ^ k)).prod.coeff n := by
  rfl

/-- The generating function of `PaperLib.Multiset.hsymm`:
`∑ n, hsymm s n * X ^ n = ∏ x ∈ s, ∑ k, x ^ k X ^ k`. -/
theorem mk_hsymm_eq_prod_mk_pow (s : Multiset R) :
    PowerSeries.mk (fun n ↦ hsymm s n) =
      (s.map fun x ↦ PowerSeries.mk (fun k ↦ x ^ k)).prod :=
  PowerSeries.ext fun n ↦ by rw [PowerSeries.coeff_mk, hsymm_def]

@[simp]
theorem hsymm_zero_degree (s : Multiset R) : hsymm s 0 = 1 := by
  rw [hsymm_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_multiset_prod]
  refine Multiset.prod_eq_one fun y hy ↦ ?_
  rcases Multiset.mem_map.mp hy with ⟨p, hp, rfl⟩
  rcases Multiset.mem_map.mp hp with ⟨x, _, rfl⟩
  simp

@[simp]
theorem zero_hsymm (n : ℕ) : hsymm (0 : Multiset R) n = if n = 0 then 1 else 0 := by
  simp [hsymm_def, PowerSeries.coeff_one]

@[simp]
theorem hsymm_singleton (x : R) (n : ℕ) : hsymm ({x} : Multiset R) n = x ^ n := by
  simp [hsymm_def]

private theorem powerSeries_mk_pow_eq_one_add_mul (a : R) :
    PowerSeries.mk (fun k ↦ a ^ k) =
      1 + PowerSeries.C a * PowerSeries.X * PowerSeries.mk (fun k ↦ a ^ k) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [_root_.map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, pow_succ']

/-- Adjoining an element `a` to a multiset `s` satisfies the recurrence
`h_{n + 1}(a, s) = h_{n + 1}(s) + a * h_n(a, s)`. -/
theorem hsymm_cons (a : R) (s : Multiset R) (n : ℕ) :
    hsymm (a ::ₘ s) (n + 1) = hsymm s (n + 1) + a * hsymm (a ::ₘ s) n := by
  have hprod :
      ((a ::ₘ s).map fun x ↦ PowerSeries.mk (fun k ↦ x ^ k)).prod =
        (s.map fun x ↦ PowerSeries.mk (fun k ↦ x ^ k)).prod +
          PowerSeries.C a * PowerSeries.X *
            ((a ::ₘ s).map fun x ↦ PowerSeries.mk (fun k ↦ x ^ k)).prod := by
    rw [Multiset.map_cons, Multiset.prod_cons]
    conv_lhs => rw [powerSeries_mk_pow_eq_one_add_mul a]
    rw [add_mul, one_mul, mul_assoc]
  have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hprod
  rw [_root_.map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at hcoeff
  simpa only [hsymm_def] using hcoeff

@[simp]
theorem hsymm_cons_zero (s : Multiset R) (n : ℕ) : hsymm (0 ::ₘ s) n = hsymm s n := by
  cases n with
  | zero => simp
  | succ n => simp [hsymm_cons]

@[simp]
theorem hsymm_one_degree (s : Multiset R) : hsymm s 1 = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [hsymm_cons a s 0, ih, hsymm_zero_degree, mul_one, Multiset.sum_cons, add_comm]

/-- Ring homomorphisms commute with `PaperLib.Multiset.hsymm`. -/
theorem map_hsymm {S : Type*} [CommSemiring S] (φ : R →+* S) (s : Multiset R) (n : ℕ) :
    hsymm (s.map φ) n = φ (hsymm s n) := by
  rw [hsymm_def, hsymm_def, ← PowerSeries.coeff_map, map_multiset_prod (PowerSeries.map φ),
    Multiset.map_map, Multiset.map_map]
  refine congrArg (PowerSeries.coeff n) (congrArg Multiset.prod ?_)
  refine Multiset.map_congr rfl fun x _ ↦ ?_
  ext k
  simp

/-- Scaling every element of a multiset by `c` scales `hsymm s n` by `c ^ n`. -/
theorem pow_smul_hsymm {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    (c : S) (s : Multiset R) (n : ℕ) :
    hsymm (s.map (c • ·)) n = c ^ n • hsymm s n := by
  have hsmul_one : ∀ k : ℕ, c ^ k • (1 : R) = (c • (1 : R)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, pow_succ', ← smul_eq_mul, smul_assoc, one_smul]
  have hmul : ∀ x : R, c • x = (c • (1 : R)) * x := fun x ↦ by
    rw [smul_mul_assoc, one_mul]
  have hseries :
      ((s.map (c • ·)).map fun x ↦ PowerSeries.mk (fun k ↦ x ^ k)).prod =
        PowerSeries.rescale (c • (1 : R))
          ((s.map fun x ↦ PowerSeries.mk (fun k ↦ x ^ k)).prod) := by
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ ↦ ?_
    ext k
    simp only [Function.comp_apply, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, hmul x,
      mul_pow]
  rw [hsymm_def, hseries, PowerSeries.coeff_rescale, ← hsymm_def, ← hsmul_one, smul_mul_assoc,
    one_mul]

/-- The generating function of `Multiset.esymm`:
`∑ n, s.esymm n * X ^ n = ∏ x ∈ s, (1 + x * X)`. -/
theorem mk_esymm_eq_prod_one_add_X (s : Multiset R) :
    PowerSeries.mk (fun n ↦ s.esymm n) =
      (s.map fun x ↦ 1 + PowerSeries.C x * PowerSeries.X).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [Multiset.map_zero, Multiset.prod_zero, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n), Multiset.esymm_of_card_lt (by simp)]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ← ih]
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_mk, Multiset.esymm_cons, add_mul, one_mul, _root_.map_add, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]

private theorem mk_hsymm_add_eq_mul (s t : Multiset R) :
    PowerSeries.mk (fun n ↦ hsymm (s + t) n) =
      PowerSeries.mk (fun n ↦ hsymm s n) * PowerSeries.mk (fun n ↦ hsymm t n) := by
  rw [mk_hsymm_eq_prod_mk_pow, mk_hsymm_eq_prod_mk_pow, mk_hsymm_eq_prod_mk_pow,
    Multiset.map_add, Multiset.prod_add]

private theorem mk_esymm_add_eq_mul (s t : Multiset R) :
    PowerSeries.mk (fun n ↦ (s + t).esymm n) =
      PowerSeries.mk (fun n ↦ s.esymm n) * PowerSeries.mk (fun n ↦ t.esymm n) := by
  rw [mk_esymm_eq_prod_one_add_X, mk_esymm_eq_prod_one_add_X, mk_esymm_eq_prod_one_add_X,
    Multiset.map_add, Multiset.prod_add]

/-- Alphabet-addition convolution for `PaperLib.Multiset.hsymm` over `Finset.antidiagonal`. -/
theorem hsymm_add (s t : Multiset R) (m : ℕ) :
    hsymm (s + t) m = ∑ p ∈ Finset.antidiagonal m, hsymm s p.1 * hsymm t p.2 := by
  have h := congrArg (PowerSeries.coeff m) (mk_hsymm_add_eq_mul s t)
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_mul] using h

/-- Alphabet-addition convolution for `PaperLib.Multiset.hsymm` summed over `Finset.range (m + 1)`.
-/
theorem hsymm_add_eq_sum_range (s t : Multiset R) (m : ℕ) :
    hsymm (s + t) m = ∑ j ∈ Finset.range (m + 1), hsymm s j * hsymm t (m - j) := by
  rw [hsymm_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Alphabet-addition convolution for `Multiset.esymm` over `Finset.antidiagonal`. -/
theorem esymm_add (s t : Multiset R) (m : ℕ) :
    (s + t).esymm m = ∑ p ∈ Finset.antidiagonal m, s.esymm p.1 * t.esymm p.2 := by
  have h := congrArg (PowerSeries.coeff m) (mk_esymm_add_eq_mul s t)
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_mul] using h

/-- Alphabet-addition convolution for `Multiset.esymm` summed over `Finset.range (m + 1)`. -/
theorem esymm_add_eq_sum_range (s t : Multiset R) (m : ℕ) :
    (s + t).esymm m = ∑ j ∈ Finset.range (m + 1), s.esymm j * t.esymm (m - j) := by
  rw [esymm_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Multi-alphabet convolution identity for `PaperLib.Multiset.hsymm`:
`h_m(∑ i ∈ u, v i) = ∑ l ∈ finsuppAntidiag u m, ∏ i ∈ u, h_{l i}(v i)`. -/
theorem hsymm_sum_eq_sum_finsuppAntidiag {ι : Type*} [DecidableEq ι]
    (u : Finset ι) (v : ι → Multiset R) (m : ℕ) :
    hsymm (∑ i ∈ u, v i) m =
      ∑ l ∈ Finset.finsuppAntidiag u m, ∏ i ∈ u, hsymm (v i) (l i) := by
  have hmk : PowerSeries.mk (fun n ↦ hsymm (∑ i ∈ u, v i) n) =
      ∏ i ∈ u, PowerSeries.mk (fun n ↦ hsymm (v i) n) := by
    induction u using Finset.induction_on with
    | empty =>
      ext n
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, mk_hsymm_add_eq_mul, ih]
  have h := congrArg (PowerSeries.coeff m) hmk
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_prod] using h

/-- Multi-alphabet convolution identity for `Multiset.esymm`:
`e_m(∑ i ∈ u, v i) = ∑ l ∈ finsuppAntidiag u m, ∏ i ∈ u, e_{l i}(v i)`. -/
theorem esymm_sum_eq_sum_finsuppAntidiag {ι : Type*} [DecidableEq ι]
    (u : Finset ι) (v : ι → Multiset R) (m : ℕ) :
    (∑ i ∈ u, v i).esymm m =
      ∑ l ∈ Finset.finsuppAntidiag u m, ∏ i ∈ u, (v i).esymm (l i) := by
  have hmk : PowerSeries.mk (fun n ↦ (∑ i ∈ u, v i).esymm n) =
      ∏ i ∈ u, PowerSeries.mk (fun n ↦ (v i).esymm n) := by
    induction u using Finset.induction_on with
    | empty =>
      ext n
      cases n with
      | zero => simp
      | succ n =>
        rw [Finset.sum_empty, Finset.prod_empty, PowerSeries.coeff_mk, PowerSeries.coeff_one,
          ite_eq_right (Nat.succ_ne_zero n), Multiset.esymm_of_card_lt (by simp)]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, mk_esymm_add_eq_mul, ih]
  have h := congrArg (PowerSeries.coeff m) hmk
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_prod] using h

end CommSemiring

end Multiset

namespace MvPolynomial

/-- Evaluating `MvPolynomial.hsymm σ R n` via `MvPolynomial.aeval f` gives
`PaperLib.Multiset.hsymm` on the multiset of values `Finset.univ.val.map f`. -/
theorem aeval_hsymm_eq_multiset_hsymm {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] (f : σ → S) (n : ℕ) :
    MvPolynomial.aeval f (MvPolynomial.hsymm σ R n) =
      Multiset.hsymm (Finset.univ.val.map f) n := by
  have h := congrArg (PowerSeries.coeff n) (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := R) f)
  rw [PowerSeries.coeff_mk] at h
  rw [h, Multiset.hsymm_def, Multiset.map_map]
  rfl

/-- Evaluating `MvPolynomial.hsymm σ R n` via `MvPolynomial.eval f` gives
`PaperLib.Multiset.hsymm` on the multiset of values `Finset.univ.val.map f`. -/
theorem eval_hsymm_eq_multiset_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (f : σ → R) (n : ℕ) :
    MvPolynomial.eval f (MvPolynomial.hsymm σ R n) =
      Multiset.hsymm (Finset.univ.val.map f) n := by
  simpa only [MvPolynomial.aeval_eq_eval] using aeval_hsymm_eq_multiset_hsymm (R := R) f n

end MvPolynomial

namespace Multiset

section Bridges

variable {R : Type*} [CommSemiring R]

/-- `PaperLib.Multiset.hsymm` on the image of `Finset.univ` equals the sum over unordered
`n`-tuples `u : Sym σ n` of the product `(u.1.map f).prod`. -/
theorem hsymm_map_univ_eq_sum_sym {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → R) (n : ℕ) :
    hsymm (Finset.univ.val.map f) n = ∑ u : Sym σ n, (u.val.map f).prod := by
  rw [← MvPolynomial.eval_hsymm_eq_multiset_hsymm]
  exact TauCeti.eval_hsymm f n

private def symFinEquivMonotone (d k : ℕ) :
    Sym (Fin d) k ≃ { j : Fin k → Fin d // Monotone j } where
  toFun u :=
    ⟨fun i ↦ (u.val.sort (· ≤ ·)).get (i.cast (by rw [Multiset.length_sort, u.property])), by
      intro a b hab
      have hpair : (u.val.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort u.val (· ≤ ·)
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_get.mp hpair _ _ hlt⟩
  invFun j := Sym.ofFn j.val
  left_inv u := by
    apply Sym.coe_injective
    rw [Sym.coe_ofFn]
    have hlist : List.ofFn
        (fun i : Fin k ↦ (u.val.sort (· ≤
          ·)).get (i.cast (by rw [Multiset.length_sort, u.property]))) =
        u.val.sort (· ≤ ·) := by
      refine List.ext_get (by simp [Multiset.length_sort]) fun i h1 h2 ↦ ?_
      simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast]
    rw [hlist, Multiset.sort_eq]
    rfl
  right_inv j := by
    refine Subtype.ext (funext fun i ↦ ?_)
    have hpair : (List.ofFn j.val).Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_get]
      intro a b hab
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact j.property (le_of_lt hab)
    have hsort : ((Sym.ofFn j.val : Multiset (Fin d)).sort (· ≤ ·)) = List.ofFn j.val := by
      rw [Sym.coe_ofFn]
      have hperm :
          ((↑(List.ofFn j.val) : Multiset (Fin d)).sort (· ≤ ·)).Perm (List.ofFn j.val) :=
        Multiset.coe_eq_coe.mp (Multiset.sort_eq (↑(List.ofFn j.val) : Multiset (Fin d)) (· ≤ ·))
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
        (Multiset.pairwise_sort _ _) hpair
    have hcard : ((Sym.ofFn j.val : Multiset (Fin d)).sort (· ≤ ·)).length = k := by
      rw [hsort, List.length_ofFn]
    have helem :
        ((Sym.ofFn j.val : Multiset (Fin d)).sort (· ≤ ·))[i.val]'(by omega) =
          (List.ofFn j.val)[i.val]'(by simp) := by
      grind
    simp only [List.get_eq_getElem, Fin.val_cast]
    exact helem.trans (by simp)

/-- `PaperLib.Multiset.hsymm` on the image of `f : Fin d → R` equals the sum of `∏ i, f (j i)` over
all monotone index tuples `j : Fin k → Fin d`. -/
theorem hsymm_map_fin_eq_sum_monotone {d : ℕ} (f : Fin d → R) (k : ℕ) :
    hsymm (Finset.univ.val.map f) k =
      ∑ j : { j : Fin k → Fin d // Monotone j }, ∏ i : Fin k, f (j.val i) := by
  rw [hsymm_map_univ_eq_sum_sym]
  refine Fintype.sum_equiv (symFinEquivMonotone d k) _ _ fun u ↦ ?_
  have hcoe : (Sym.ofFn ((symFinEquivMonotone d k) u).val : Multiset (Fin d)) = u.val :=
    congrArg Subtype.val ((symFinEquivMonotone d k).left_inv u)
  rw [← hcoe, Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_comp',
    List.prod_ofFn]

end Bridges

section CommRing

variable {R : Type*} [CommRing R]

/-- The signed generating function of `Multiset.esymm`:
`∑ n, (-1) ^ n * s.esymm n * X ^ n = ∏ x ∈ s, (1 - x * X)`. -/
theorem mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X (s : Multiset R) :
    PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n) =
      (s.map fun x ↦ 1 - PowerSeries.C x * PowerSeries.X).prod := by
  rw [← PowerSeries.rescale_mk, mk_esymm_eq_prod_one_add_X, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ ↦ ?_
  simp only [Function.comp_apply, _root_.map_add, _root_.map_mul, _root_.map_one, _root_.map_neg,
    PowerSeries.rescale_X, PowerSeries.rescale_C]
  ring

/-- The generating functions of `hsymm` and signed `esymm` are multiplicative inverses:
`(∑ n, hsymm s n * X ^ n) * (∑ n, (-1) ^ n * s.esymm n * X ^ n) = 1`. -/
theorem mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one (s : Multiset R) :
    PowerSeries.mk (fun n ↦ hsymm s n) *
      PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n) = 1 := by
  rw [mk_hsymm_eq_prod_mk_pow, mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      mul_mul_mul_comm, TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a, one_mul, ih]

/-- The generating functions of `esymm` and signed `hsymm` are multiplicative inverses:
`(∑ n, s.esymm n * X ^ n) * (∑ n, (-1) ^ n * hsymm s n * X ^ n) = 1`. -/
theorem mk_esymm_mul_mk_neg_one_pow_mul_hsymm_eq_one (s : Multiset R) :
    PowerSeries.mk (fun n ↦ s.esymm n) *
      PowerSeries.mk (fun n ↦ (-1 : R) ^ n * hsymm s n) = 1 := by
  have h := congrArg (PowerSeries.rescale (-1 : R))
    (mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one s)
  rw [_root_.map_mul, _root_.map_one, PowerSeries.rescale_mk, PowerSeries.rescale_mk, mul_comm] at h
  have hcancel :
      (fun n : ℕ ↦ (-1 : R) ^ n * ((-1 : R) ^ n * s.esymm n)) = fun n ↦ s.esymm n := by
    funext n
    rw [← mul_assoc, ← mul_pow]
    simp
  simpa only [hcancel] using h

/-- The fundamental `h`--`e` convolution identity: for `1 ≤ k`,
`∑ j ∈ range (k + 1), (-1) ^ j * s.esymm j * hsymm s (k - j) = 0`. -/
theorem sum_range_neg_one_pow_mul_esymm_mul_hsymm (s : Multiset R) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1), (-1 : R) ^ j * s.esymm j * hsymm s (k - j) = 0 := by
  have hprod :
      PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n) *
        PowerSeries.mk (fun n ↦ hsymm s n) = 1 := by
    rw [mul_comm]
    exact mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one s
  have h := congrArg (PowerSeries.coeff k) hprod
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right (by omega),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [PowerSeries.coeff_mk] using h

/-! ### Difference of alphabets -/

/-- Generating-function identity for a difference of alphabets:
`H(t; s) = E(-t; t') * H(t; s + t')`. -/
theorem mk_hsymm_eq_mk_neg_one_pow_mul_esymm_mul_mk_hsymm_add (s t : Multiset R) :
    PowerSeries.mk (fun n ↦ hsymm s n) =
      PowerSeries.mk (fun n ↦ (-1 : R) ^ n * t.esymm n) *
        PowerSeries.mk (fun n ↦ hsymm (s + t) n) := by
  rw [mk_hsymm_add_eq_mul, mul_left_comm,
    mul_comm (PowerSeries.mk fun n ↦ (-1 : R) ^ n * t.esymm n),
    mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one, mul_one]

/-- Generating-function identity for a difference of alphabets:
`E(t; s) = H(-t; t') * E(t; s + t')`. -/
theorem mk_esymm_eq_mk_neg_one_pow_mul_hsymm_mul_mk_esymm_add (s t : Multiset R) :
    PowerSeries.mk (fun n ↦ s.esymm n) =
      PowerSeries.mk (fun n ↦ (-1 : R) ^ n * hsymm t n) *
        PowerSeries.mk (fun n ↦ (s + t).esymm n) := by
  rw [mk_esymm_add_eq_mul, mul_left_comm,
    mul_comm (PowerSeries.mk fun n ↦ (-1 : R) ^ n * hsymm t n),
    mk_esymm_mul_mk_neg_one_pow_mul_hsymm_eq_one, mul_one]

/-- Alphabet-difference formula for `PaperLib.Multiset.hsymm`:
`hsymm s m = ∑ j ∈ range (m + 1), (-1) ^ j * t.esymm j * hsymm (s + t) (m - j)`. -/
theorem hsymm_eq_sum_neg_one_pow_mul_esymm_mul_hsymm_add (s t : Multiset R) (m : ℕ) :
    hsymm s m =
      ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * t.esymm j * hsymm (s + t) (m - j) := by
  have h := congrArg (PowerSeries.coeff m)
    (mk_hsymm_eq_mk_neg_one_pow_mul_esymm_mul_mk_hsymm_add s t)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [PowerSeries.coeff_mk] using h

/-- Alphabet-difference formula for `Multiset.esymm`:
`s.esymm m = ∑ j ∈ range (m + 1), (-1) ^ (m - j) * hsymm t (m - j) * (s + t).esymm j`. -/
theorem esymm_eq_sum_neg_one_pow_mul_hsymm_mul_esymm_add (s t : Multiset R) (m : ℕ) :
    s.esymm m =
      ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ (m - j) * hsymm t (m - j) * (s + t).esymm j := by
  have hprod :
      PowerSeries.mk (fun n ↦ s.esymm n) =
        PowerSeries.mk (fun n ↦ (s + t).esymm n) *
          PowerSeries.mk (fun n ↦ (-1 : R) ^ n * hsymm t n) := by
    rw [mul_comm]
    exact mk_esymm_eq_mk_neg_one_pow_mul_hsymm_mul_mk_esymm_add s t
  have h := congrArg (PowerSeries.coeff m) hprod
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [PowerSeries.coeff_mk]
  ring

/-- Submultiset-complement formula for `PaperLib.Multiset.hsymm`: for `J ≤ Y`,
`hsymm J m = ∑ j ∈ range (m + 1), (-1) ^ j * (Y - J).esymm j * hsymm Y (m - j)`. -/
theorem hsymm_le_eq_sum [DecidableEq R] {J Y : Multiset R} (hJY : J ≤ Y) (m : ℕ) :
    hsymm J m =
      ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * (Y - J).esymm j * hsymm Y (m - j) := by
  simpa only [add_tsub_cancel_of_le hJY] using
    hsymm_eq_sum_neg_one_pow_mul_esymm_mul_hsymm_add J (Y - J) m

/-- Submultiset-complement formula for `Multiset.esymm`: for `J ≤ Y`,
`J.esymm m = ∑ j ∈ range (m + 1), (-1) ^ (m - j) * hsymm (Y - J) (m - j) * Y.esymm j`. -/
theorem esymm_le_eq_sum [DecidableEq R] {J Y : Multiset R} (hJY : J ≤ Y) (m : ℕ) :
    J.esymm m =
      ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ (m - j) * hsymm (Y - J) (m - j) * Y.esymm j := by
  simpa only [add_tsub_cancel_of_le hJY] using
    esymm_eq_sum_neg_one_pow_mul_hsymm_mul_esymm_add J (Y - J) m

/-- Complement elementary symmetric function formula: for `J ≤ Y`,
`(Y - J).esymm m = ∑ j ∈ range (m + 1), (-1) ^ j * hsymm J j * Y.esymm (m - j)`. -/
theorem esymm_sub_eq_sum [DecidableEq R] {J Y : Multiset R} (hJY : J ≤ Y) (m : ℕ) :
    (Y - J).esymm m =
      ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * hsymm J j * Y.esymm (m - j) := by
  have h := congrArg (PowerSeries.coeff m)
    (mk_esymm_eq_mk_neg_one_pow_mul_hsymm_mul_mk_esymm_add (Y - J) J)
  rw [tsub_add_cancel_of_le hJY, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [PowerSeries.coeff_mk] using h

/-- Vanishing of the submultiset `h`--`e` convolution above the complement cardinality:
for `J ≤ Y` and `Y.card - J.card < m`,
`∑ j ∈ range (m + 1), (-1) ^ j * hsymm J j * Y.esymm (m - j) = 0`. -/
theorem sum_neg_one_pow_mul_hsymm_mul_esymm_eq_zero_of_lt {J Y : Multiset R}
    (hJY : J ≤ Y) {m : ℕ} (hm : Y.card - J.card < m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : R) ^ j * hsymm J j * Y.esymm (m - j) = 0 := by
  classical
  rw [← esymm_sub_eq_sum hJY, Multiset.esymm_of_card_lt]
  rwa [Multiset.card_sub hJY]

/-! ### Gauss--Waring formulas -/

private theorem coeff_pow_eq_zero_of_constantCoeff_eq_zero {F : PowerSeries R}
    (hF : F.coeff 0 = 0) : ∀ {k m : ℕ}, m < k → (F ^ k).coeff m = 0 := by
  intro k
  induction k with
  | zero =>
    intro m hm
    exact absurd hm (Nat.not_lt_zero m)
  | succ k ih =>
    intro m hm
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
    · rw [h0, hF, zero_mul]
    · rw [ih (by omega), mul_zero]

private theorem hsymm_eq_sum_range_coeff_pow (s : Multiset R) (m : ℕ) :
    hsymm s m =
      ∑ k ∈ Finset.range (m + 1),
        ((1 - PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n)) ^ k).coeff m := by
  set H : PowerSeries R := PowerSeries.mk (fun n ↦ hsymm s n)
  set F : PowerSeries R := 1 - PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n)
  have hF0 : F.coeff 0 = 0 := by simp [F]
  have hHF : H * (1 - F) = 1 := by
    simpa only [F, sub_sub_cancel] using mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one s
  have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range n, F ^ k) * (1 - F) = 1 - F ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have hdiff : H - ∑ k ∈ Finset.range (m + 1), F ^ k = H * F ^ (m + 1) := by
    calc H - ∑ k ∈ Finset.range (m + 1), F ^ k
        = H * 1 - (∑ k ∈ Finset.range (m + 1), F ^ k) * (1 - F) * H := by
          rw [mul_one, mul_assoc, mul_comm (1 - F) H, hHF, mul_one]
      _ = H - (1 - F ^ (m + 1)) * H := by rw [hgeom (m + 1), mul_one]
      _ = H * F ^ (m + 1) := by ring
  have htail : (H * F ^ (m + 1)).coeff m = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hF0 (by omega), mul_zero]
  have hcoeff := congrArg (PowerSeries.coeff m) hdiff
  rw [_root_.map_sub, _root_.map_sum, htail, sub_eq_zero] at hcoeff
  simpa only [H, PowerSeries.coeff_mk] using hcoeff

private theorem one_sub_mk_neg_one_pow_mul_esymm_eq_sum (s : Multiset R) :
    1 - PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n) =
      ∑ j : Fin s.card,
        PowerSeries.C ((-1 : R) ^ j.val * s.esymm (j.val + 1)) * PowerSeries.X ^ (j.val + 1) := by
  ext n
  rw [_root_.map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk, _root_.map_sum]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  cases n with
  | zero => simp
  | succ r =>
    rw [ite_eq_right (Nat.succ_ne_zero r), zero_sub]
    by_cases hr : r < s.card
    · rw [Finset.sum_eq_single ⟨r, hr⟩]
      · simp [pow_succ']
      · intro j _ hj
        rw [ite_eq_right]
        intro heq
        exact hj (Fin.ext (Nat.succ.inj heq).symm)
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [Multiset.esymm_of_card_lt (by omega), mul_zero, neg_zero]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [ite_eq_right]
      have hj := j.isLt
      omega

private theorem coeff_one_sub_mk_esymm_of_pos (s : Multiset R) {r : ℕ} (hr : 1 ≤ r) :
    (1 - PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n)).coeff r =
      (-1 : R) ^ (r - 1) * s.esymm r := by
  rw [_root_.map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), zero_sub,
    PowerSeries.coeff_mk]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp [pow_succ']

/-- **Gauss--Waring formula (ordered-composition form)**: for every `1 ≤ m` and multiset `s` over
a commutative ring `R`, `hsymm s m` equals the signed sum over ordered compositions of `m` into
`k ∈ [1, m]` parts in `[1, s.card]` of `∏ i, s.esymm (c i)`. -/
theorem hsymm_eq_sum_composition (s : Multiset R) {m : ℕ} (hm : 1 ≤ m) :
    hsymm s m =
      ∑ k ∈ Finset.Icc 1 m, (-1 : R) ^ (m - k) *
        ∑ c ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 s.card).filter
          (fun c ↦ ∑ i, c i = m), ∏ i, s.esymm (c i) := by
  set F : PowerSeries R := 1 - PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n)
  rw [hsymm_eq_sum_range_coeff_pow s m]
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), pow_zero, PowerSeries.coeff_one,
    ite_eq_right (by omega), zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_pow, Finset.mul_sum]
  rw [← Finset.sum_filter_of_ne (p := fun l ↦ ∀ i ∈ Finset.range k, 1 ≤ l i ∧ l i ≤ s.card)]
  · refine Finset.sum_bij (fun l _ j ↦ l j.val) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_filter] at hl
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [Finset.mem_Icc]
        exact hl.2 j.val (Finset.mem_range.mpr j.isLt)
      · rw [Fin.sum_univ_eq_sum_range]
        exact (Finset.mem_finsuppAntidiag.mp hl.1).1
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl₁ hl₂
      ext n
      by_cases hn : n < k
      · exact congrFun heq ⟨n, hn⟩
      · have h1 : n ∉ l₁.support := fun h ↦ hn (Finset.mem_range.mp (hl₁.1.2 h))
        have h2 : n ∉ l₂.support := fun h ↦ hn (Finset.mem_range.mp (hl₂.1.2 h))
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
    · intro c hc
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hc
      let l : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range k)
        (fun n ↦ if h : n < k then c ⟨n, h⟩ else 0)
        (fun n hn ↦ Finset.mem_range.mpr (by by_contra h; exact hn (dite_eq_right h)))
      have hl_apply : ∀ n : ℕ, l n = if h : n < k then c ⟨n, h⟩ else 0 := fun _ ↦ rfl
      refine ⟨l, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [← Fin.sum_univ_eq_sum_range]
          simpa only [hl_apply, Fin.is_lt, ↓reduceDIte, Fin.eta] using hc.2
        · intro n hn
          rw [Finsupp.mem_support_iff, hl_apply] at hn
          by_contra hnk
          exact hn (dite_eq_right (Finset.mem_range.not.mp hnk))
        · intro n hn
          rw [hl_apply, dite_eq_left (Finset.mem_range.mp hn)]
          exact Finset.mem_Icc.mp (hc.1 ⟨n, Finset.mem_range.mp hn⟩)
      · funext j
        rw [hl_apply, dite_eq_left j.isLt]
    · intro l hl
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
      rw [← Fin.prod_univ_eq_prod_range]
      rw [Finset.prod_congr rfl fun j _ ↦
        coeff_one_sub_mk_esymm_of_pos s (hl.2 j.val (Finset.mem_range.mpr j.isLt)).1]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hsum : (∑ j : Fin k, (l j.val - 1)) + k = m := by
        calc (∑ j : Fin k, (l j.val - 1)) + k
            = ∑ j : Fin k, (l j.val - 1) + ∑ _j : Fin k, 1 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          _ = ∑ j : Fin k, (l j.val - 1 + 1) := by rw [Finset.sum_add_distrib]
          _ = ∑ j : Fin k, l j.val := Finset.sum_congr rfl fun j _ ↦
              Nat.sub_add_cancel (hl.2 j.val (Finset.mem_range.mpr j.isLt)).1
          _ = m := by rw [Fin.sum_univ_eq_sum_range]; exact hl.1.1
      omega
  · intro l _ hne i hi
    have hFi : F.coeff (l i) ≠ 0 := fun h0 ↦ hne (Finset.prod_eq_zero hi h0)
    have hpos : 1 ≤ l i := by
      by_contra hlt
      have h0 : l i = 0 := by omega
      exact hFi (by simp [F, h0])
    refine ⟨hpos, ?_⟩
    by_contra hgt
    rw [coeff_one_sub_mk_esymm_of_pos s hpos, Multiset.esymm_of_card_lt (by omega), mul_zero] at hFi
    exact hFi rfl

/-- **Gauss--Waring formula (multinomial form)**: for every `m : ℕ` and multiset `s` over a
commutative ring `R`, `hsymm s m` equals the signed multinomial sum over all exponent vectors
`α : Fin s.card → ℕ` of weight `∑ j, (j + 1) * α j = m`. -/
theorem hsymm_eq_sum_multinomial (s : Multiset R) (m : ℕ) :
    hsymm s m =
      ∑ α ∈ (Fintype.piFinset fun _ : Fin s.card ↦ Finset.range (m + 1)).filter
          (fun α ↦ ∑ j : Fin s.card, (j.val + 1) * α j = m),
        (-1 : R) ^ (m - ∑ j, α j) * (Nat.multinomial Finset.univ α : R) *
          ∏ j : Fin s.card, s.esymm (j.val + 1) ^ α j := by
  rw [hsymm_eq_sum_range_coeff_pow s m]
  have hpow : ∀ k : ℕ,
      ((1 - PowerSeries.mk (fun n ↦ (-1 : R) ^ n * s.esymm n)) ^ k).coeff m =
        ∑ α ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin s.card)) k).filter
            (fun α ↦ ∑ j : Fin s.card, (j.val + 1) * α j = m),
          (-1 : R) ^ (m - ∑ j, α j) * (Nat.multinomial Finset.univ α : R) *
            ∏ j : Fin s.card, s.esymm (j.val + 1) ^ α j := by
    intro k
    rw [one_sub_mk_neg_one_pow_mul_esymm_eq_sum s, Finset.sum_pow_eq_sum_piAntidiag, _root_.map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hprod_term :
        (Nat.multinomial Finset.univ α : PowerSeries R) *
          ∏ j : Fin s.card,
            (PowerSeries.C ((-1 : R) ^ j.val * s.esymm (j.val + 1)) *
              PowerSeries.X ^ (j.val + 1)) ^ α j =
        PowerSeries.C ((Nat.multinomial Finset.univ α : R) *
            ((-1 : R) ^ (∑ j : Fin s.card, j.val * α j) *
              ∏ j : Fin s.card, s.esymm (j.val + 1) ^ α j)) *
          PowerSeries.X ^ (∑ j : Fin s.card, (j.val + 1) * α j) := by
      have hsign :
          ∏ j : Fin s.card, ((-1 : R) ^ j.val * s.esymm (j.val + 1)) ^ α j =
            (-1 : R) ^ (∑ j : Fin s.card, j.val * α j) *
              ∏ j : Fin s.card, s.esymm (j.val + 1) ^ α j := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
        Finset.prod_pow_eq_pow_sum]
      rw [hsign, ← map_natCast PowerSeries.C, ← mul_assoc, ← _root_.map_mul]
    rw [hprod_term, PowerSeries.coeff_C_mul_X_pow]
    by_cases hw : ∑ j : Fin s.card, (j.val + 1) * α j = m
    · rw [ite_eq_left hw.symm, ite_eq_left hw]
      have hsub : ∑ j : Fin s.card, j.val * α j = m - ∑ j : Fin s.card, α j := by
        have hadd : (∑ j : Fin s.card, j.val * α j) + ∑ j : Fin s.card, α j = m := by
          rw [← Finset.sum_add_distrib, ← hw]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        omega
      rw [hsub]
      ring
    · rw [ite_eq_right (Ne.symm hw), ite_eq_right hw]
  simp_rw [hpow]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_piAntidiag,
      Finset.mem_univ, Fintype.mem_piFinset]
    constructor
    · rintro ⟨k, _, ⟨_, _⟩, hw⟩
      refine ⟨fun j ↦ ?_, hw⟩
      have hle : α j ≤ ∑ i : Fin s.card, (i.val + 1) * α i := by
        calc α j ≤ (j.val + 1) * α j := Nat.le_mul_of_pos_left (α j) (Nat.succ_pos j.val)
          _ ≤ ∑ i : Fin s.card, (i.val + 1) * α i :=
              Finset.single_le_sum (f := fun i : Fin s.card ↦ (i.val + 1) * α i)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    · rintro ⟨_, hw⟩
      refine ⟨∑ j : Fin s.card, α j, ?_, ⟨rfl, fun _ _ ↦ trivial⟩, hw⟩
      have hle : ∑ j : Fin s.card, α j ≤ ∑ j : Fin s.card, (j.val + 1) * α j :=
        Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (α j) (Nat.succ_pos j.val)
      omega
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α h₁ h₂
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at h₁ h₂
    exact hne (h₁.1.1.symm.trans h₂.1.1)

/-- Subring integrality for `PaperLib.Multiset.hsymm`: if every elementary symmetric value
`s.esymm k` (`k ≤ s.card`) belongs to a subring `A : Subring R`, then every `hsymm s m` belongs
to `A`. -/
theorem hsymm_mem_subring_of_esymm_mem (A : Subring R) {s : Multiset R}
    (hs : ∀ k ≤ s.card, s.esymm k ∈ A) (m : ℕ) :
    hsymm s m ∈ A := by
  rw [hsymm_eq_sum_multinomial s m]
  refine A.sum_mem fun α _ ↦ A.mul_mem (A.mul_mem ?_ (natCast_mem A _)) ?_
  · exact A.pow_mem (A.neg_mem A.one_mem) _
  · exact A.prod_mem fun j _ ↦ A.pow_mem (hs (j.val + 1) j.isLt) _

/-- Integer integrality for `PaperLib.Multiset.hsymm`: if every elementary symmetric value
`s.esymm k` (`k ≤ s.card`) is the image of an integer in a commutative ring `R`, then every
`hsymm s m` is likewise the image of an integer. -/
theorem exists_int_eq_hsymm_of_esymm {s : Multiset R}
    (hs : ∀ k ≤ s.card, ∃ z : ℤ, (z : R) = s.esymm k) (m : ℕ) :
    ∃ z : ℤ, (z : R) = hsymm s m := by
  have hmem : hsymm s m ∈ (Int.castRingHom R).range :=
    hsymm_mem_subring_of_esymm_mem (Int.castRingHom R).range
      (fun k hk ↦ by simpa only [RingHom.mem_range, Int.coe_castRingHom] using hs k hk) m
  simpa only [RingHom.mem_range, Int.coe_castRingHom] using hmem

end CommRing

/-! ### Non-vacuity and sharpness witnesses over `ℤ` -/

section Witnesses

/-- Nontrivial witness over `ℤ`: on `{1, 2}`, `hsymm 2 = 7` whereas `esymm 2 = 2`. -/
theorem hsymm_pair_two_ne_esymm_int :
    (hsymm ({1, 2} : Multiset ℤ) 2 = 7) ∧
      (hsymm ({1, 2} : Multiset ℤ) 2 ≠ ({1, 2} : Multiset ℤ).esymm 2) := by
  have h2 : hsymm ({1, 2} : Multiset ℤ) 2 = 7 := by
    rw [show ({1, 2} : Multiset ℤ) = (1 : ℤ) ::ₘ ({2} : Multiset ℤ) from rfl,
      hsymm_cons, hsymm_cons, hsymm_singleton, hsymm_singleton, hsymm_zero_degree]
    norm_num
  have he2 : ({1, 2} : Multiset ℤ).esymm 2 = 2 := by
    rw [show ({1, 2} : Multiset ℤ) = (1 : ℤ) ::ₘ ({2} : Multiset ℤ) from rfl,
      Multiset.esymm_pair_two]
    norm_num
  exact ⟨h2, by omega⟩

/-- Sharpness witness for `sum_neg_one_pow_mul_hsymm_mul_esymm_eq_zero_of_lt`: at the boundary
`m = Y.card - J.card` with `J = {1}` and `Y = {1, 2}` over `ℤ`, the convolution equals `2 ≠ 0`. -/
theorem sum_neg_one_pow_mul_hsymm_mul_esymm_ne_zero_at_sub_card_int :
    let J : Multiset ℤ := {1}
    let Y : Multiset ℤ := {1, 2}
    J ≤ Y ∧
      ∑ j ∈ Finset.range (Y.card - J.card + 1),
        (-1 : ℤ) ^ j * hsymm J j * Y.esymm (Y.card - J.card - j) ≠ 0 := by
  dsimp only
  have hJY : ({1} : Multiset ℤ) ≤ ({1, 2} : Multiset ℤ) := by
    rw [show ({1, 2} : Multiset ℤ) = (1 : ℤ) ::ₘ ({2} : Multiset ℤ) from rfl]
    exact Multiset.le_iff_exists_add.mpr ⟨{2}, by simp [Multiset.singleton_add]⟩
  refine ⟨hJY, ?_⟩
  rw [← esymm_sub_eq_sum hJY]
  have hcard : ({1, 2} : Multiset ℤ).card - ({1} : Multiset ℤ).card = 1 := by decide
  have hsub : ({1, 2} : Multiset ℤ) - ({1} : Multiset ℤ) = {2} := by decide
  rw [hcard, hsub, Multiset.esymm_one]
  norm_num

/-- Sharpness witness for `sum_range_neg_one_pow_mul_esymm_mul_hsymm`: at `k = 0`, the `h`--`e`
convolution equals `1 ≠ 0`. -/
theorem sum_range_neg_one_pow_mul_esymm_mul_hsymm_zero_ne_zero_int :
    ∑ j ∈ Finset.range (0 + 1),
      (-1 : ℤ) ^ j * ({1} : Multiset ℤ).esymm j * hsymm ({1} : Multiset ℤ) (0 - j) ≠ 0 := by
  simp

/-- Sharpness witness for `hsymm_eq_sum_composition`: at `m = 0`,
`hsymm ({1} : Multiset ℤ) 0 = 1`, whereas the composition sum over `Finset.Icc 1 0` vanishes. -/
theorem hsymm_zero_ne_empty_composition_sum_int :
    hsymm ({1} : Multiset ℤ) 0 ≠
      ∑ k ∈ Finset.Icc 1 0, (-1 : ℤ) ^ (0 - k) *
        ∑ c ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 ({1} : Multiset ℤ).card).filter
          (fun c ↦ ∑ i, c i = 0), ∏ i, ({1} : Multiset ℤ).esymm (c i) := by
  simp

end Witnesses

end Multiset

end PaperLib
