module

public import PaperLib.RingTheory.MvPolynomial.IntValued
public import TauCeti.RingTheory.MvPolynomial.Binomial.Basis

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Multivariate Pólya–Ostrowski Binomial Product Basis and Non-Noetherian Structure

Building on `PaperLib.RingTheory.MvPolynomial.IntValued`,
`TauCeti.RingTheory.MvPolynomial.Binomial.Basis`, and
`TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree`, this module establishes the multivariate
Pólya–Ostrowski characterization of integer-valued polynomials over nontrivial commutative
`ℚ`-algebras and the non-UFD / non-Noetherian structure of `mvIntValuedInt σ`:

1. **Coordinate difference biorthogonality and five-way Pólya–Ostrowski characterization
   ( (a)–(b))**: over any commutative `ℚ`-algebra `K`, unit
   coordinate differences `fwdDiff (Pi.single i 1)` lower toral binomial products
   `n.prod (fun j k ↦ Ring.choose (X j) k)` and `iterCoordFwdDiff σ K m` extracts Newton–Gregory
   coordinates at `0`, yielding the five-way equivalence `MvPolynomial.mem_mvIntValued_int_tfae`
   and subalgebra generation `MvPolynomial.mvIntValued_int_eq_adjoin` when `K` is nontrivial.
2. **Free `ℤ`-bases and bounded-total-degree filtration ( (c))**:
   the toral binomial products form a free `ℤ`-basis `MvPolynomial.mvIntValuedIntBasis K σ` of
   `mvIntValued ℤ σ K`, and restricting to `{n: σ →₀ ℕ // n.degree ≤ d}` gives a free `ℤ`-basis
   `MvPolynomial.mvIntValuedTotalDegreeLEBasis K σ d` of `mvIntValuedTotalDegreeLE K σ d`, of
   rank `(d + Fintype.card σ).choose (Fintype.card σ)` when `σ` is finite.
3. **Failure of unique factorization and Noetherianity
**: for any variable set `σ`,
   `2: mvIntValuedInt σ` is irreducible (`irreducible_two_mvIntValued`); when `[Nonempty σ]`, `2`
   is not prime (`not_prime_two_mvIntValued`), so `mvIntValuedInt σ` is not a unique factorization
   domain (`not_uniqueFactorizationMonoid_mvIntValued`), and the evaluation-at-zero kernel
   `mvIntValuedKerEvalZero σ` is not finitely generated (`not_fg_mvIntValuedKerEvalZero`), so
   `mvIntValuedInt σ` is not Noetherian (`not_isNoetherianRing_mvIntValued`).

## Main declarations

* `MvPolynomial.fwdDiff_piSingle_one_prod_ringChoose_X`,
  `MvPolynomial.iterCoordFwdDiff_prod_ringChoose_X`,
  `MvPolynomial.eval_zero_iterCoordFwdDiff_prod_ringChoose_X`,
  `MvPolynomial.mvBinomialPolynomialBasis_repr_apply`: toral binomial product lowering,
  biorthogonality, and Newton–Gregory coordinate extraction.
* `MvPolynomial.mem_mvIntValued_int_tfae`, `MvPolynomial.mvIntValued_int_eq_adjoin`: five-way
  Pólya–Ostrowski characterization and `ℤ`-subalgebra generation.
* `MvPolynomial.mvIntValuedIntBasis`, `MvPolynomial.mvIntValuedTotalDegreeLE`,
  `MvPolynomial.mvIntValuedTotalDegreeLEBasis`, `MvPolynomial.finrank_mvIntValuedTotalDegreeLE`:
  free `ℤ`-bases of `mvIntValued ℤ σ K` and its bounded-total-degree stages.
* `MvPolynomial.irreducible_two_mvIntValued`, `MvPolynomial.not_prime_two_mvIntValued`,
  `MvPolynomial.not_uniqueFactorizationMonoid_mvIntValued`, `MvPolynomial.mvIntValuedKerEvalZero`,
  `MvPolynomial.not_fg_mvIntValuedKerEvalZero`, `MvPolynomial.not_isNoetherianRing_mvIntValued`:
  non-UFD and non-Noetherian theorems for `mvIntValuedInt σ`.
-/

@[expose] public section

namespace MvPolynomial

open Finset

/-! ### Toral binomial product lowering and the Pólya–Ostrowski basis theorem -/

private lemma aeval_X_ringChoose (K : Type*) {σ : Type*} [CommRing K]
    [BinomialRing (Polynomial K)] [BinomialRing (MvPolynomial σ K)] (j : σ) (m : ℕ) :
    Ring.choose (X j : MvPolynomial σ K) m =
      Polynomial.aeval (X j : MvPolynomial σ K) (Ring.choose (Polynomial.X : Polynomial K) m) := by
  simpa using (Ring.map_choose (Polynomial.aeval (X j : MvPolynomial σ K)).toRingHom
    (Polynomial.X : Polynomial K) m).symm

section PolyaBasis

attribute [local instance] TauCeti.moduleNNRat
attribute [local instance] BinomialRing.toHasUniqueDiv

/-- Evaluating a univariate polynomial `p : K[X]` at `X i` intertwines `fwdDiff (Pi.single i 1)`
with `Polynomial.stepFwdDiff K 1`. -/
theorem fwdDiff_piSingle_one_aeval_X {K σ : Type*} [CommRing K] [DecidableEq σ] (i : σ)
    (p : Polynomial K) :
    fwdDiff (Pi.single i (1 : K)) (Polynomial.aeval (X i : MvPolynomial σ K) p) =
      Polynomial.aeval (X i : MvPolynomial σ K) (Polynomial.stepFwdDiff K 1 p) := by
  rw [fwdDiff_apply, Polynomial.stepFwdDiff_one_apply, map_sub]
  congr 1
  change (taylor (Pi.single i (1 : K))).comp (Polynomial.aeval (X i : MvPolynomial σ K)) p =
    Polynomial.aeval (X i : MvPolynomial σ K) (p.comp (Polynomial.X + 1))
  rw [Polynomial.comp_eq_aeval, ← AlgHom.comp_apply]
  congr 1
  apply Polynomial.algHom_ext
  simp [taylor_X, Pi.single_eq_same]

variable (K : Type*) [CommRing K] [Algebra ℚ K]

private lemma prod_ringChoose_split {σ : Type*} (i : σ) (n : σ →₀ ℕ) :
    (n.prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k) =
      Ring.choose (X i : MvPolynomial σ K) (n i) *
        ((n.erase i).prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k) := by
  classical
  by_cases hi : i ∈ n.support
  · rw [Finsupp.prod, Finsupp.prod,
      ← Finset.mul_prod_erase n.support (fun j ↦ Ring.choose (X j : MvPolynomial σ K) (n j)) hi,
      Finsupp.support_erase]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hj)]
  · have hni : n i = 0 := Finsupp.notMem_support_iff.mp hi
    have herase : n.erase i = n := Finsupp.erase_of_notMem_support hi
    rw [hni, Ring.choose_zero_right, one_mul, herase]

/-- Unit coordinate forward difference `fwdDiff (Pi.single i 1)` lowers the `i`-th exponent of the
toral binomial product `n.prod (fun j k ↦ Ring.choose (X j) k)` when `1 ≤ n i` and annihilates it
when `n i = 0`. -/
theorem fwdDiff_piSingle_one_prod_ringChoose_X {σ : Type*} [DecidableEq σ] (i : σ) (n : σ →₀ ℕ) :
    fwdDiff (Pi.single i (1 : K))
      (n.prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k) =
      if 1 ≤ n i then
        (n - Finsupp.single i 1).prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k
      else 0 := by
  let rest : MvPolynomial σ K :=
    (n.erase i).prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k
  have hsplit : (n.prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k) =
      Ring.choose (X i : MvPolynomial σ K) (n i) * rest :=
    prod_ringChoose_split K i n
  have hnotvars : i ∉ rest.vars := by
    refine mt (fun hmem ↦ ?_) (Finset.notMem_erase i n.support)
    have hsub : rest.vars ⊆ n.support.erase i := by
      rw [← Finsupp.support_erase]
      refine (vars_prod _).trans ?_
      intro x hx
      obtain ⟨j, hj, hjx⟩ := Finset.mem_biUnion.mp hx
      change x ∈ (Ring.choose (X j : MvPolynomial σ K) ((n.erase i) j)).vars at hjx
      rw [aeval_X_ringChoose K j ((n.erase i) j)] at hjx
      have hmem_supp : Polynomial.aeval (X j : MvPolynomial σ K)
          (Ring.choose (Polynomial.X : Polynomial K) ((n.erase i) j)) ∈
            supported K ({j} : Set σ) := by
        rw [supported_eq_range_rename]
        refine ⟨Polynomial.aeval (X ⟨j, Set.mem_singleton j⟩ : MvPolynomial ({j} : Set σ) K)
          (Ring.choose (Polynomial.X : Polynomial K) ((n.erase i) j)), ?_⟩
        have hcomp : (rename ((↑) : ({j} : Set σ) → σ)).comp
            (Polynomial.aeval (X ⟨j, Set.mem_singleton j⟩ : MvPolynomial ({j} : Set σ) K)) =
            Polynomial.aeval (X j : MvPolynomial σ K) := by
          apply Polynomial.algHom_ext
          simp
        exact congr($hcomp _)
      exact (Set.mem_singleton_iff.mp ((mem_supported.mp hmem_supp) hjx)) ▸ hj
    exact hsub hmem
  have htaylor_rest : taylor (Pi.single i (1 : K)) rest = rest :=
    taylor_piSingle_of_notMem_vars (1 : K) hnotvars
  have hdiff_rest : fwdDiff (Pi.single i (1 : K)) rest = 0 :=
    fwdDiff_piSingle_of_notMem_vars (1 : K) hnotvars
  rw [hsplit, mul_comm, fwdDiff_mul, htaylor_rest, hdiff_rest, zero_mul, add_zero]
  rcases hni : n i with _ | k
  · have hcond : ¬ (1 ≤ (0 : ℕ)) := Nat.not_succ_le_zero 0
    rw [ite_eq_right hcond, aeval_X_ringChoose K i 0, fwdDiff_piSingle_one_aeval_X,
      Polynomial.stepFwdDiff_one_ringChoose_X_zero, map_zero, mul_zero]
  · have hcond : 1 ≤ k + 1 := Nat.le_add_left 1 k
    rw [ite_eq_left hcond, aeval_X_ringChoose K i (k + 1), fwdDiff_piSingle_one_aeval_X,
      Polynomial.stepFwdDiff_one_ringChoose_X_succ, ← aeval_X_ringChoose K i k]
    have herase : (n - Finsupp.single i 1).erase i = n.erase i := by
      ext j
      by_cases hji : j = i <;> simp [hji]
    have hsub_i : (n - Finsupp.single i (1 : ℕ)) i = k := by
      rw [Finsupp.tsub_apply, hni, Finsupp.single_eq_same, Nat.add_sub_cancel]
    rw [prod_ringChoose_split K i (n - Finsupp.single i 1), herase, hsub_i, mul_comm]

/-- Applying `iterCoordFwdDiff σ K m` to the toral binomial product indexed by `n` yields the
product indexed by `n - m` when `m ≤ n` coordinatewise and `0` otherwise. -/
theorem iterCoordFwdDiff_prod_ringChoose_X {σ : Type*} (m n : σ →₀ ℕ) :
    iterCoordFwdDiff σ K m (n.prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k) =
      if m ≤ n then
        (n - m).prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k
      else 0 := by
  classical
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i k m him hk ih =>
    have hstep_single : ∀ (r : ℕ) (p : σ →₀ ℕ),
        iterCoordFwdDiff σ K (Finsupp.single i r)
          (p.prod fun j s ↦ Ring.choose (X j : MvPolynomial σ K) s) =
          if r ≤ p i then
            (p - Finsupp.single i r).prod fun j s ↦ Ring.choose (X j : MvPolynomial σ K) s
          else 0 := by
      intro r
      induction r with
      | zero => intro p; simp
      | succ r ihr =>
        intro p
        have hadd_single : Finsupp.single i (r + 1) = Finsupp.single i 1 + Finsupp.single i r := by
          rw [← Finsupp.single_add, add_comm]
        rw [hadd_single, iterCoordFwdDiff_add_apply, ihr p]
        by_cases hrp : r ≤ p i
        · rw [ite_eq_left hrp, iterCoordFwdDiff_single_apply, Function.iterate_one,
            fwdDiff_piSingle_one_prod_ringChoose_X]
          have hsub_eq : p - Finsupp.single i r - Finsupp.single i 1 =
              p - (Finsupp.single i 1 + Finsupp.single i r) := by
            ext j
            by_cases hji : j = i
            · subst hji; simp; omega
            · simp [hji]
          have hcond : (1 ≤ (p - Finsupp.single i r) i) ↔ (r + 1 ≤ p i) := by
            simp; omega
          by_cases hr1 : r + 1 ≤ p i
          · rw [ite_eq_left (hcond.mpr hr1), ite_eq_left hr1, hsub_eq, ← hadd_single]
          · rw [ite_eq_right (mt hcond.mp hr1), ite_eq_right hr1]
        · have hr1 : ¬ (r + 1 ≤ p i) := by omega
          rw [ite_eq_right hrp, ite_eq_right hr1, map_zero]
    rw [iterCoordFwdDiff_add_apply, ih]
    have hm_i : m i = 0 := Finsupp.notMem_support_iff.mp him
    by_cases hmn : m ≤ n
    · rw [ite_eq_left hmn, hstep_single k (n - m)]
      have hcond : (k ≤ (n - m) i) ↔ (Finsupp.single i k + m ≤ n) := by
        constructor
        · intro hki j
          by_cases hji : j = i
          · subst hji; simpa [hm_i] using hki
          · simpa [hji] using hmn j
        · intro hle
          have hi := hle i
          simpa [hm_i] using hi
      have hsub_eq : n - m - Finsupp.single i k = n - (Finsupp.single i k + m) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hm_i]
        · simp [hji]
      by_cases hall : Finsupp.single i k + m ≤ n
      · rw [ite_eq_left (hcond.mpr hall), ite_eq_left hall, hsub_eq]
      · rw [ite_eq_right (mt hcond.mp hall), ite_eq_right hall]
    · have hall : ¬ (Finsupp.single i k + m ≤ n) := fun hle ↦
        hmn (le_trans (le_add_of_nonneg_left bot_le) hle)
      rw [ite_eq_right hmn, ite_eq_right hall, map_zero]

/-- Evaluating the toral binomial product `r.prod (fun j k ↦ Ring.choose (X j) k)` at `0` yields
`1` when `r = 0` and `0` otherwise. -/
theorem eval_zero_prod_ringChoose_X {σ : Type*} [DecidableEq σ] (r : σ →₀ ℕ) :
    eval 0 (r.prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k) =
      if r = 0 then 1 else 0 := by
  by_cases hr : r = 0
  · subst hr
    simp
  · rw [ite_eq_right hr]
    obtain ⟨j₀, hj₀⟩ := Finsupp.support_nonempty_iff.mpr hr
    rw [Finsupp.prod, map_prod]
    refine Finset.prod_eq_zero hj₀ ?_
    have h0 := Ring.map_choose (eval (0 : σ → K)) (X j₀ : MvPolynomial σ K) (r j₀)
    have hrj : r j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀
    simpa [hrj, Ring.choose_zero_ite] using h0

/-- **Biorthogonality of coordinate differences and toral binomial products**:
`eval 0 (iterCoordFwdDiff σ K m (n.prod (fun j k ↦ Ring.choose (X j) k)))` equals `1` if `m = n`
and `0` otherwise. -/
theorem eval_zero_iterCoordFwdDiff_prod_ringChoose_X {σ : Type*} [DecidableEq σ] (m n : σ →₀ ℕ) :
    eval 0 (iterCoordFwdDiff σ K m
      (n.prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k)) =
      if m = n then 1 else 0 := by
  rw [iterCoordFwdDiff_prod_ringChoose_X]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn]
    by_cases hmeq : m = n
    · subst hmeq
      simp
    · rw [ite_eq_right hmeq]
      have hne : n - m ≠ 0 := fun h0 ↦
        hmeq (le_antisymm hmn (tsub_eq_zero_iff_le.mp h0))
      rw [eval_zero_prod_ringChoose_X, ite_eq_right hne]
  · have hmeq : m ≠ n := fun heq ↦ hmn (le_of_eq heq)
    rw [ite_eq_right hmn, ite_eq_right hmeq, map_zero]

/-- Constant-coefficient biorthogonality of `iterCoordFwdDiff σ K m` on the toral binomial product
`n.prod (fun j k ↦ Ring.choose (X j) k)`. -/
@[simp]
theorem constantCoeff_iterCoordFwdDiff_prod_ringChoose_X {σ : Type*} [DecidableEq σ]
    (m n : σ →₀ ℕ) :
    constantCoeff (iterCoordFwdDiff σ K m
      (n.prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k)) =
      if m = n then 1 else 0 := by
  rw [← eval_zero, eval_zero_iterCoordFwdDiff_prod_ringChoose_X]

/-- Evaluating the toral binomial product `n.prod (fun j k ↦ Ring.choose (X j) k)` at an integer
point `z : σ → ℤ` gives the integer cast of `n.prod (fun j k ↦ Ring.choose (z j) k)`. -/
theorem eval_intCast_prod_ringChoose_X {σ : Type*} (n : σ →₀ ℕ) (z : σ → ℤ) :
    eval (Int.cast ∘ z) (n.prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k) =
      ((n.prod fun j k ↦ Ring.choose (z j) k : ℤ) : K) := by
  rw [Finsupp.prod, Finsupp.prod, map_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h := Ring.map_choose (eval (Int.cast ∘ z : σ → K)) (X j : MvPolynomial σ K) (n j)
  simpa [Function.comp_apply, TauCeti.Ring.choose_intCast] using h

/-- Every toral binomial product `n.prod (fun j k ↦ Ring.choose (X j) k)` belongs to
`mvIntValued ℤ σ K`. -/
theorem prod_ringChoose_X_mem_mvIntValued_int {σ : Type*} (n : σ →₀ ℕ) :
    (n.prod fun j k ↦ Ring.choose (X j : MvPolynomial σ K) k) ∈ mvIntValued ℤ σ K := by
  intro z
  refine ⟨n.prod fun j k ↦ Ring.choose (z j) k, ?_⟩
  have hfn : (algebraMap ℤ K ∘ z) = (Int.cast ∘ z) := by
    funext i
    exact eq_intCast (algebraMap ℤ K) (z i)
  rw [hfn, eq_intCast]
  exact (eval_intCast_prod_ringChoose_X K n z).symm

/-- Every single-variable binomial polynomial `Ring.choose (X i) k` belongs to
`mvIntValued ℤ σ K`. -/
theorem ringChoose_X_mem_mvIntValued_int {σ : Type*} (i : σ) (k : ℕ) :
    Ring.choose (X i : MvPolynomial σ K) k ∈ mvIntValued ℤ σ K := by
  simpa [Finsupp.prod_single_index] using
    prod_ringChoose_X_mem_mvIntValued_int K (Finsupp.single i k)

/-- Each toral binomial product `n.prod (fun i k ↦ Ring.choose (X i) k)` has total degree at most
`n.degree`. -/
theorem totalDegree_prod_ringChoose_X_le {σ : Type*} (n : σ →₀ ℕ) :
    (n.prod fun i k ↦ Ring.choose (X i : MvPolynomial σ K) k).totalDegree ≤ n.degree := by
  cases subsingleton_or_nontrivial K
  · simp [Subsingleton.elim (n.prod fun i k ↦ Ring.choose (X i : MvPolynomial σ K) k) 0]
  rw [Finsupp.prod, Finsupp.degree_apply]
  refine (totalDegree_finsetProd n.support
    (fun i ↦ Ring.choose (X i : MvPolynomial σ K) (n i))).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [aeval_X_ringChoose K i (n i)]
  have hmem : Polynomial.aeval (X i : MvPolynomial σ K)
      (Ring.choose (Polynomial.X : Polynomial K) (n i)) ∈ restrictTotalDegree σ K (n i) := by
    have hp := TauCeti.natDegree_ringChoose_X K (n i)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hk_le : k ≤ n i := by
      rw [Finset.mem_range, hp, Nat.lt_succ_iff] at hk
      exact hk
    rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    rw [mem_restrictTotalDegree]
    exact ((totalDegree_pow (X i : MvPolynomial σ K) k).trans_eq
      (by rw [totalDegree_X, mul_one])).trans hk_le
  exact (mem_restrictTotalDegree σ (n i) _).mp hmem

variable [Nontrivial K]

/-- In `TauCeti.mvBinomialPolynomialBasis K σ`, the `m`-th coordinate of any `f : MvPolynomial σ K`
equals `eval 0 (iterCoordFwdDiff σ K m f)`. -/
@[simp]
theorem mvBinomialPolynomialBasis_repr_apply {σ : Type*} (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (TauCeti.mvBinomialPolynomialBasis K σ).repr f m = eval 0 (iterCoordFwdDiff σ K m f) := by
  classical
  conv_rhs => rw [← (TauCeti.mvBinomialPolynomialBasis K σ).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum]
  let c := (TauCeti.mvBinomialPolynomialBasis K σ).repr f
  have hc : c = (TauCeti.mvBinomialPolynomialBasis K σ).repr f := rfl
  have hterm : ∀ n ∈ c.support,
      eval 0 (iterCoordFwdDiff σ K m (c n • TauCeti.mvBinomialPolynomialBasis K σ n)) =
        if m = n then c n else 0 := by
    intro n _
    rw [LinearMap.map_smul, TauCeti.mvBinomialPolynomialBasis_apply, smul_eq_C_mul, map_mul,
      eval_C, eval_zero_iterCoordFwdDiff_prod_ringChoose_X]
    split_ifs <;> simp
  rw [← hc, Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hm : m ∈ c.support
  · exact (ite_eq_left hm).symm
  · rw [ite_eq_right hm]
    exact Finsupp.notMem_support_iff.mp hm

/-- **Five-way multivariate Pólya–Ostrowski characterization**: for `f : MvPolynomial σ K` over a
nontrivial commutative `ℚ`-algebra `K`, membership in `mvIntValued ℤ σ K`, integer values on `ℕ^σ`,
integer iterated coordinate differences at `0`, membership in `TauCeti.prodRingChooseSpan X`, and
existence of a unique finitely supported `ℤ`-expansion in toral binomial products are equivalent. -/
theorem mem_mvIntValued_int_tfae {σ : Type*} (f : MvPolynomial σ K) : List.TFAE
    [f ∈ mvIntValued ℤ σ K,
     ∀ u : σ → ℕ, eval (fun i ↦ (u i : K)) f ∈ Set.range (Int.cast : ℤ → K),
     ∀ n : σ →₀ ℕ, eval 0 (iterCoordFwdDiff σ K n f) ∈ Set.range (Int.cast : ℤ → K),
     f ∈ TauCeti.prodRingChooseSpan (X : σ → MvPolynomial σ K),
     ∃! a : (σ →₀ ℕ) →₀ ℤ,
       a.sum (fun n z ↦ z • n.prod (fun i k ↦ Ring.choose (X i : MvPolynomial σ K) k)) = f] := by
  tfae_have 1 → 2
  | hf, u => by
    have h := hf (fun i ↦ (u i : ℤ))
    simpa [Function.comp_def, eq_intCast] using h
  tfae_have 2 → 3
  | hu, n => eval_zero_iterCoordFwdDiff_mem_intRange hu n
  tfae_have 3 → 4
  | hdiff => by
    classical
    have hlin := (TauCeti.mvBinomialPolynomialBasis K σ).linearCombination_repr f
    rw [← hlin, Finsupp.linearCombination_apply, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun n _ ↦ ?_
    rw [mvBinomialPolynomialBasis_repr_apply, TauCeti.mvBinomialPolynomialBasis_apply]
    obtain ⟨z, hz⟩ := hdiff n
    rw [← hz, Int.cast_smul_eq_zsmul]
    exact AddSubgroup.zsmul_mem _ (TauCeti.prod_ringChoose_mem_prodRingChooseSpan _ n) z
  tfae_have 4 → 5
  | h4 => (TauCeti.mem_prodRingChooseSpan_X_iff_existsUnique K σ f).mp h4
  tfae_have 5 → 4
  | h5 => (TauCeti.mem_prodRingChooseSpan_X_iff_existsUnique K σ f).mpr h5
  tfae_have 4 → 1
  | hspan => by
    have hle : TauCeti.prodRingChooseSpan (X : σ → MvPolynomial σ K) ≤
        (mvIntValued ℤ σ K).toSubmodule.toAddSubgroup := by
      rw [TauCeti.prodRingChooseSpan_le_iff]
      exact prod_ringChoose_X_mem_mvIntValued_int K
    exact hle hspan
  tfae_finish

/-- Membership in `mvIntValued ℤ σ K` coincides with membership in
`TauCeti.prodRingChooseSpan (X : σ → MvPolynomial σ K)`. -/
theorem mem_mvIntValued_int_iff_mem_prodRingChooseSpan {σ : Type*} (f : MvPolynomial σ K) :
    f ∈ mvIntValued ℤ σ K ↔ f ∈ TauCeti.prodRingChooseSpan (X : σ → MvPolynomial σ K) :=
  (mem_mvIntValued_int_tfae K f).out 1 4

/-- As a `ℤ`-submodule of `MvPolynomial σ K`, `mvIntValued ℤ σ K` coincides with the integral
binomial-product span `(TauCeti.prodRingChooseSpan X).toIntSubmodule`. -/
theorem toSubmodule_mvIntValued_int (σ : Type*) :
    Subalgebra.toSubmodule (mvIntValued ℤ σ K) =
      (TauCeti.prodRingChooseSpan (X : σ → MvPolynomial σ K)).toIntSubmodule := by
  ext f
  exact mem_mvIntValued_int_iff_mem_prodRingChooseSpan K f

/-- Over a nontrivial commutative `ℚ`-algebra `K`, `mvIntValued ℤ σ K` is generated as a
`ℤ`-subalgebra by the coordinate binomial polynomials `{Ring.choose (X i) k | i : σ, k : ℕ}`. -/
theorem mvIntValued_int_eq_adjoin (σ : Type*) :
    mvIntValued ℤ σ K =
      Algebra.adjoin ℤ {p : MvPolynomial σ K | ∃ (i : σ) (k : ℕ), p = Ring.choose (X i) k} := by
  refine le_antisymm ?_ ?_
  · intro f hf
    have hspan := (mem_mvIntValued_int_iff_mem_prodRingChooseSpan K f).mp hf
    have hle : TauCeti.prodRingChooseSpan (X : σ → MvPolynomial σ K) ≤
        (Algebra.adjoin ℤ
          {p : MvPolynomial σ K |
            ∃ (i : σ) (k : ℕ), p = Ring.choose (X i) k}).toSubmodule.toAddSubgroup := by
      rw [TauCeti.prodRingChooseSpan_le_iff]
      intro n
      rw [Finsupp.prod]
      exact Subalgebra.prod_mem _ fun i _ ↦ Algebra.subset_adjoin ⟨i, n i, rfl⟩
    exact hle hspan
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, k, rfl⟩
    exact ringChoose_X_mem_mvIntValued_int K i k

/-- **Pólya–Ostrowski multivariate `ℤ`-basis**: the toral binomial product polynomials
`n ↦ n.prod (fun i k ↦ Ring.choose (X i) k)` form a `ℤ`-basis of `mvIntValued ℤ σ K`. -/
noncomputable def mvIntValuedIntBasis (σ : Type*) :
    Module.Basis (σ →₀ ℕ) ℤ (mvIntValued ℤ σ K) :=
  (TauCeti.mvBinomialSpanBasis K σ).map
    (LinearEquiv.ofEq _ _ (toSubmodule_mvIntValued_int K σ).symm)

/-- Definitional unfolding of `MvPolynomial.mvIntValuedIntBasis`. -/
theorem mvIntValuedIntBasis_def (σ : Type*) :
    mvIntValuedIntBasis K σ =
      (TauCeti.mvBinomialSpanBasis K σ).map
        (LinearEquiv.ofEq _ _ (toSubmodule_mvIntValued_int K σ).symm) :=
  rfl

/-- Underlying polynomial of the `n`-th Pólya–Ostrowski basis element
`mvIntValuedIntBasis K σ n`. -/
@[simp]
theorem coe_mvIntValuedIntBasis_apply (σ : Type*) (n : σ →₀ ℕ) :
    (mvIntValuedIntBasis K σ n : MvPolynomial σ K) =
      n.prod (fun i k ↦ Ring.choose (X i) k) :=
  TauCeti.coe_mvBinomialSpanBasis_apply K σ n

/-- `mvIntValued ℤ σ K` is a free `ℤ`-module over any nontrivial commutative `ℚ`-algebra `K`. -/
instance instModuleFreeMvIntValuedInt (σ : Type*) : Module.Free ℤ (mvIntValued ℤ σ K) :=
  Module.Free.of_basis (mvIntValuedIntBasis K σ)

/-- The `m`-th coordinate of `f : mvIntValued ℤ σ K` in `mvIntValuedIntBasis K σ`, cast to `K`,
equals the Newton–Gregory coefficient `eval 0 (iterCoordFwdDiff σ K m f)`. -/
@[simp]
theorem intCast_mvIntValuedIntBasis_repr_apply {σ : Type*} (f : mvIntValued ℤ σ K) (m : σ →₀ ℕ) :
    ((mvIntValuedIntBasis K σ).repr f m : K) =
      eval 0 (iterCoordFwdDiff σ K m (f : MvPolynomial σ K)) := by
  classical
  let c := (mvIntValuedIntBasis K σ).repr f
  have hc : c = (mvIntValuedIntBasis K σ).repr f := rfl
  let coeHom : mvIntValued ℤ σ K →+ MvPolynomial σ K := (mvIntValued ℤ σ K).val.toAddMonoidHom
  have hlin := congrArg coeHom ((mvIntValuedIntBasis K σ).linearCombination_repr f)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hlin
  have hval : (f : MvPolynomial σ K) =
      ∑ n ∈ c.support, c n • n.prod (fun i k ↦ Ring.choose (X i : MvPolynomial σ K) k) := by
    change coeHom f = _
    rw [← hlin, ← hc]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change ((c n • mvIntValuedIntBasis K σ n : mvIntValued ℤ σ K) : MvPolynomial σ K) = _
    rw [SetLike.val_smul, coe_mvIntValuedIntBasis_apply]
  rw [hval, ← hc, map_sum, map_sum]
  have hterm : ∀ n ∈ c.support,
      eval 0 (iterCoordFwdDiff σ K m
        (c n • n.prod fun i k ↦ Ring.choose (X i : MvPolynomial σ K) k)) =
        if m = n then (c n : K) else 0 := by
    intro n _
    rw [← Int.cast_smul_eq_zsmul K, LinearMap.map_smul, smul_eq_C_mul, map_mul, eval_C,
      eval_zero_iterCoordFwdDiff_prod_ringChoose_X]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hm : m ∈ c.support
  · exact (ite_eq_left hm).symm
  · rw [ite_eq_right hm, Finsupp.notMem_support_iff.mp hm, Int.cast_zero]

end PolyaBasis

/-! ### Bounded-total-degree filtration and finite free `ℤ`-bases -/

section TotalDegreeFiltration

/-- The `ℤ`-submodule of `mvIntValued ℤ σ K` consisting of integer-valued polynomials of total
degree at most `d`. -/
noncomputable def mvIntValuedTotalDegreeLE (K σ : Type*) [CommRing K] (d : ℕ) :
    Submodule ℤ (mvIntValued ℤ σ K) :=
  ((restrictTotalDegree σ K d).restrictScalars ℤ).comap (mvIntValued ℤ σ K).toSubmodule.subtype

/-- Definitional unfolding of `MvPolynomial.mvIntValuedTotalDegreeLE`. -/
theorem mvIntValuedTotalDegreeLE_def (K σ : Type*) [CommRing K] (d : ℕ) :
    mvIntValuedTotalDegreeLE K σ d =
      ((restrictTotalDegree σ K d).restrictScalars ℤ).comap
        (mvIntValued ℤ σ K).toSubmodule.subtype :=
  rfl

/-- Membership characterization of `MvPolynomial.mvIntValuedTotalDegreeLE K σ d`:
`f ∈ mvIntValuedTotalDegreeLE K σ d ↔ (f : MvPolynomial σ K).totalDegree ≤ d`. -/
@[simp, grind =]
theorem mem_mvIntValuedTotalDegreeLE_iff {K σ : Type*} [CommRing K] (d : ℕ)
    (f : mvIntValued ℤ σ K) :
    f ∈ mvIntValuedTotalDegreeLE K σ d ↔ (f : MvPolynomial σ K).totalDegree ≤ d :=
  mem_restrictTotalDegree σ d (f : MvPolynomial σ K)

attribute [local instance] TauCeti.moduleNNRat
attribute [local instance] BinomialRing.toHasUniqueDiv

variable (K : Type*) [CommRing K] [Algebra ℚ K] [Nontrivial K]

/-- A polynomial `p : MvPolynomial σ K` has total degree at most `d` if and only if every
multi-index `n` in its `TauCeti.mvBinomialPolynomialBasis K σ` support satisfies `n.degree ≤ d`. -/
theorem mem_restrictTotalDegree_iff_support_repr_mvBinomial {σ : Type*} (d : ℕ)
    (p : MvPolynomial σ K) :
    p ∈ restrictTotalDegree σ K d ↔
      ∀ n ∈ ((TauCeti.mvBinomialPolynomialBasis K σ).repr p).support, n.degree ≤ d := by
  classical
  constructor
  · intro hp n hn
    by_contra! hgt
    have hdeg_lt : p.totalDegree < n.degree :=
      lt_of_le_of_lt ((mem_restrictTotalDegree σ d p).mp hp) hgt
    refine Finsupp.mem_support_iff.mp hn ?_
    rw [mvBinomialPolynomialBasis_repr_apply,
      iterCoordFwdDiff_eq_zero_of_totalDegree_lt hdeg_lt, map_zero]
  · intro hsupp
    have hlin := (TauCeti.mvBinomialPolynomialBasis K σ).linearCombination_repr p
    rw [← hlin, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ ?_
    rw [TauCeti.mvBinomialPolynomialBasis_apply, mem_restrictTotalDegree]
    exact (totalDegree_prod_ringChoose_X_le K n).trans (hsupp n hn)

/-- The bounded-total-degree stage `mvIntValuedTotalDegreeLE K σ d` coincides with the `ℤ`-span of
`{mvIntValuedIntBasis K σ n | n.degree ≤ d}`. -/
theorem mvIntValuedTotalDegreeLE_eq_span (σ : Type*) (d : ℕ) :
    mvIntValuedTotalDegreeLE K σ d =
      Submodule.span ℤ (Set.range fun n : {n : σ →₀ ℕ // n.degree ≤ d} ↦
        mvIntValuedIntBasis K σ n.val) := by
  have : CharZero K := algebraRat.charZero K
  refine le_antisymm ?_ ?_
  · intro f hf
    have hlin := (mvIntValuedIntBasis K σ).linearCombination_repr f
    rw [← hlin, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun n hn ↦ ?_
    have hndeg : n.degree ≤ d := by
      have hp : (f : MvPolynomial σ K) ∈ restrictTotalDegree σ K d :=
        (mem_restrictTotalDegree σ d _).mpr ((mem_mvIntValuedTotalDegreeLE_iff d f).mp hf)
      refine (mem_restrictTotalDegree_iff_support_repr_mvBinomial K d (f : MvPolynomial σ K)).mp hp
        n ?_
      rw [Finsupp.mem_support_iff, mvBinomialPolynomialBasis_repr_apply,
        ← intCast_mvIntValuedIntBasis_repr_apply, Int.cast_ne_zero]
      exact Finsupp.mem_support_iff.mp hn
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n, hndeg⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, mem_mvIntValuedTotalDegreeLE_iff, coe_mvIntValuedIntBasis_apply]
    exact (totalDegree_prod_ringChoose_X_le K n.val).trans n.property

/-- Free `ℤ`-module basis of `mvIntValuedTotalDegreeLE K σ d` indexed by
`{n : σ →₀ ℕ // n.degree ≤ d}`. -/
noncomputable def mvIntValuedTotalDegreeLEBasis (σ : Type*) (d : ℕ) :
    Module.Basis {n : σ →₀ ℕ // n.degree ≤ d} ℤ (mvIntValuedTotalDegreeLE K σ d) :=
  (Module.Basis.span ((mvIntValuedIntBasis K σ).linearIndependent.comp
    (Subtype.val : {n : σ →₀ ℕ // n.degree ≤ d} → σ →₀ ℕ) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (mvIntValuedTotalDegreeLE_eq_span K σ d).symm)

/-- Definitional unfolding of `MvPolynomial.mvIntValuedTotalDegreeLEBasis`. -/
theorem mvIntValuedTotalDegreeLEBasis_def (σ : Type*) (d : ℕ) :
    mvIntValuedTotalDegreeLEBasis K σ d =
      (Module.Basis.span ((mvIntValuedIntBasis K σ).linearIndependent.comp
        (Subtype.val : {n : σ →₀ ℕ // n.degree ≤ d} → σ →₀ ℕ) Subtype.val_injective)).map
        (LinearEquiv.ofEq _ _ (mvIntValuedTotalDegreeLE_eq_span K σ d).symm) :=
  rfl

/-- Underlying polynomial of the `n`-th basis element of `mvIntValuedTotalDegreeLEBasis K σ d`. -/
@[simp]
theorem coe_mvIntValuedTotalDegreeLEBasis_apply (σ : Type*) (d : ℕ)
    (n : {n : σ →₀ ℕ // n.degree ≤ d}) :
    (((mvIntValuedTotalDegreeLEBasis K σ d n : mvIntValuedTotalDegreeLE K σ d) :
      mvIntValued ℤ σ K) : MvPolynomial σ K) =
      n.val.prod (fun i k ↦ Ring.choose (X i) k) := by
  simp [mvIntValuedTotalDegreeLEBasis]

/-- Every bounded-total-degree stage `mvIntValuedTotalDegreeLE K σ d` is a free `ℤ`-module. -/
instance instModuleFreeMvIntValuedTotalDegreeLE (σ : Type*) (d : ℕ) :
    Module.Free ℤ (mvIntValuedTotalDegreeLE K σ d) :=
  Module.Free.of_basis (mvIntValuedTotalDegreeLEBasis K σ d)

/-- When `σ` is finite, every bounded-total-degree stage `mvIntValuedTotalDegreeLE K σ d` is a
finite `ℤ`-module. -/
instance instModuleFiniteMvIntValuedTotalDegreeLE (σ : Type*) [Finite σ] (d : ℕ) :
    Module.Finite ℤ (mvIntValuedTotalDegreeLE K σ d) := by
  have hfin : Finite {n : σ →₀ ℕ // n.degree ≤ d} := by
    have hset : {n : σ →₀ ℕ | n.degree ≤ d} = {n : σ →₀ ℕ | (n.sum fun _ e ↦ e) ≤ d} := by
      ext n
      simp [Finsupp.sum, Finsupp.degree_apply]
    have hsub : {n : σ →₀ ℕ | (n.sum fun _ e ↦ e) ≤ d} ⊆ {n : σ →₀ ℕ | ∀ a, n a ≤ d} := by
      intro n hn i
      by_cases h0 : n i = 0
      · omega
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr h0)).trans hn
    have hpi : Set.Finite {n : σ →₀ ℕ | ∀ a, n a ≤ d} :=
      (Set.Finite.pi' fun _ ↦ Set.finite_le_nat d).preimage DFunLike.coe_injective.injOn
    exact (hpi.subset (hset.trans_subset hsub)).to_subtype
  exact Module.Finite.of_basis (mvIntValuedTotalDegreeLEBasis K σ d)

/-- When `σ` is finite, `mvIntValuedTotalDegreeLE K σ d` is a finite free `ℤ`-module of rank
`(d + Fintype.card σ).choose (Fintype.card σ)`. -/
theorem finrank_mvIntValuedTotalDegreeLE (σ : Type*) [Fintype σ] (d : ℕ) :
    Module.finrank ℤ (mvIntValuedTotalDegreeLE K σ d) =
      (d + Fintype.card σ).choose (Fintype.card σ) := by
  rw [Module.finrank_eq_nat_card_basis (mvIntValuedTotalDegreeLEBasis K σ d)]
  have hrat := TauCeti.finrank_restrictTotalDegree σ ℚ d
  rw [Module.finrank_eq_nat_card_basis (basisRestrictTotalDegree σ ℚ d)] at hrat
  exact hrat

end TotalDegreeFiltration

/-! ### Failure of unique factorization and Noetherianity in `mvIntValuedInt σ` -/

section NonNoetherian

/-- For any variable `i : σ`, `Ring.choose (X i) 2` belongs to `mvIntValuedInt σ`. -/
theorem ringChoose_X_two_mem_mvIntValued {σ : Type*} (i : σ) :
    Ring.choose (X i : MvPolynomial σ ℚ) 2 ∈ mvIntValuedInt σ := by
  rw [aeval_X_ringChoose ℚ i 2]
  exact aeval_X_mem_mvIntValued i Polynomial.ringChoose_X_two_mem_intValued

/-- Strict containment over `ℤ[X_σ]`: for any `i : σ`, `Ring.choose (X i : MvPolynomial σ ℚ) 2` does
not lie in the coefficientwise image of `MvPolynomial σ ℤ` in `MvPolynomial σ ℚ`. -/
theorem ringChoose_X_two_notMem_range_map_intCast {σ : Type*} (i : σ) :
    Ring.choose (X i : MvPolynomial σ ℚ) 2 ∉ Set.range (map (Int.castRingHom ℚ)) := by
  classical
  rintro ⟨p, hp⟩
  refine Polynomial.ringChoose_X_two_notMem_range_map_intCast ?_
  refine ⟨aeval (Pi.single i (Polynomial.X : Polynomial ℤ)) p, ?_⟩
  have h1 := congrArg (aeval (Pi.single i (Polynomial.X : Polynomial ℚ))) hp
  have hcomp : ((aeval (Pi.single i (Polynomial.X : Polynomial ℚ))).toRingHom).comp
      (map (Int.castRingHom ℚ)) =
      (Polynomial.mapRingHom (Int.castRingHom ℚ)).comp
        (aeval (Pi.single i (Polynomial.X : Polynomial ℤ))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro j
      by_cases hji : j = i <;> simp [hji]
  have hmap : aeval (Pi.single i (Polynomial.X : Polynomial ℚ)) (map (Int.castRingHom ℚ) p) =
      Polynomial.map (Int.castRingHom ℚ) (aeval (Pi.single i (Polynomial.X : Polynomial ℤ)) p) :=
    congr($hcomp p)
  have hrhs : aeval (Pi.single i (Polynomial.X : Polynomial ℚ))
      (Ring.choose (X i : MvPolynomial σ ℚ) 2) = Ring.choose (Polynomial.X : Polynomial ℚ) 2 := by
    have hm := Ring.map_choose
      (aeval (Pi.single i (Polynomial.X : Polynomial ℚ))).toRingHom (X i : MvPolynomial σ ℚ) 2
    simpa [Pi.single_eq_same] using hm
  exact hmap.symm.trans (h1.trans hrhs)

private noncomputable def evalMvIntZero (σ : Type*) : mvIntValuedInt σ →+* ℤ :=
  (mvIntValuedEvalAlgHom (R := ℤ) (σ := σ) (S := ℚ) Int.cast_injective (0 : σ → ℤ)).toRingHom

private lemma ratCast_evalMvIntZero {σ : Type*} (f : mvIntValuedInt σ) :
    ((evalMvIntZero σ f : ℤ) : ℚ) = eval 0 (f : MvPolynomial σ ℚ) := by
  change ((mvIntValuedEvalAlgHom Int.cast_injective (0 : σ → ℤ) f : ℤ) : ℚ) = _
  have h0 : algebraMap ℤ ℚ ∘ (0 : σ → ℤ) = (0 : σ → ℚ) := by
    funext i
    simp
  simpa only [eq_intCast, h0] using
    algebraMap_mvIntValuedEvalAlgHom Int.cast_injective (0 : σ → ℤ) f

/-- The constant element `2` is not a unit in `mvIntValuedInt σ`. -/
theorem not_isUnit_two_mvIntValued (σ : Type*) : ¬ IsUnit (2 : mvIntValuedInt σ) := fun hu ↦ by
  have huZ : IsUnit (evalMvIntZero σ 2) := hu.map (evalMvIntZero σ)
  rw [map_ofNat] at huZ
  rcases Int.isUnit_iff.mp huZ with h | h <;> omega

/-- For any variable set `σ`, the constant element `2` is irreducible in `mvIntValuedInt σ`. -/
theorem irreducible_two_mvIntValued (σ : Type*) : Irreducible (2 : mvIntValuedInt σ) := by
  refine ⟨not_isUnit_two_mvIntValued σ, fun f g hfg ↦ ?_⟩
  have hQ : (2 : MvPolynomial σ ℚ) = (f : MvPolynomial σ ℚ) * (g : MvPolynomial σ ℚ) :=
    congrArg Subtype.val hfg
  have hf0 : (f : MvPolynomial σ ℚ) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hQ; exact two_ne_zero hQ
  have hg0 : (g : MvPolynomial σ ℚ) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hQ; exact two_ne_zero hQ
  have hdeg : (f : MvPolynomial σ ℚ).totalDegree + (g : MvPolynomial σ ℚ).totalDegree = 0 := by
    rw [← totalDegree_mul_of_isDomain hf0 hg0, ← hQ]
    have h2 : (2 : MvPolynomial σ ℚ) = C 2 := by rw [← map_ofNat C 2]
    rw [h2, totalDegree_C]
  have hfdeg : (f : MvPolynomial σ ℚ).totalDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have hgdeg : (g : MvPolynomial σ ℚ).totalDegree = 0 := Nat.eq_zero_of_add_eq_zero_left hdeg
  let a : ℤ := evalMvIntZero σ f
  let b : ℤ := evalMvIntZero σ g
  have hfC : (f : MvPolynomial σ ℚ) = C (a : ℚ) := by
    have hc := totalDegree_eq_zero_iff_eq_C.mp hfdeg
    have hev : eval 0 (f : MvPolynomial σ ℚ) = (f : MvPolynomial σ ℚ).coeff 0 := by
      conv_lhs => rw [hc]
      simp
    rw [hc, ← hev, ← ratCast_evalMvIntZero]
  have hgC : (g : MvPolynomial σ ℚ) = C (b : ℚ) := by
    have hc := totalDegree_eq_zero_iff_eq_C.mp hgdeg
    have hev : eval 0 (g : MvPolynomial σ ℚ) = (g : MvPolynomial σ ℚ).coeff 0 := by
      conv_lhs => rw [hc]
      simp
    rw [hc, ← hev, ← ratCast_evalMvIntZero]
  have hab : a * b = 2 := by
    simpa only [map_mul, map_ofNat] using (congrArg (evalMvIntZero σ) hfg).symm
  have habs : a.natAbs * b.natAbs = 2 := by rw [← Int.natAbs_mul, hab]; rfl
  have hunit : a.natAbs = 1 ∨ b.natAbs = 1 := by
    by_contra! hne
    have ha0 : a.natAbs ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at habs; norm_num at habs
    have hb0 : b.natAbs ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at habs; norm_num at habs
    have ha2 : 2 ≤ a.natAbs := by omega
    have hb2 : 2 ≤ b.natAbs := by omega
    nlinarith
  have hneg1 : IsUnit (-1 : mvIntValuedInt σ) := isUnit_iff_exists_inv.mpr ⟨-1, by ring⟩
  rcases hunit with ha1 | hb1
  · left
    rcases Int.natAbs_eq_iff.mp ha1 with ha | ha
    · exact (Subtype.ext (by rw [hfC, ha]; simp) : f = 1) ▸ isUnit_one
    · exact (Subtype.ext (by rw [hfC, ha]; simp) : f = -1) ▸ hneg1
  · right
    rcases Int.natAbs_eq_iff.mp hb1 with hb | hb
    · exact (Subtype.ext (by rw [hgC, hb]; simp) : g = 1) ▸ isUnit_one
    · exact (Subtype.ext (by rw [hgC, hb]; simp) : g = -1) ▸ hneg1

/-- When `σ` is nonempty, `2` is not prime in `mvIntValuedInt σ`. -/
theorem not_prime_two_mvIntValued (σ : Type*) [Nonempty σ] :
    ¬ Prime (2 : mvIntValuedInt σ) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  intro hp
  let emb := (coordEmbedIntValuedAlgHom ℤ ℚ i₀).toRingHom
  let ret := (coordRetractIntValuedAlgHom ℤ ℚ i₀).toRingHom
  have hret_emb : ∀ u : Polynomial.intValuedInt, ret (emb u) = u := fun u ↦
    congr($((coordRetract_comp_coordEmbed (R := ℤ) (S := ℚ) i₀)) u)
  refine Polynomial.not_prime_two_intValued ?_
  refine ⟨Polynomial.irreducible_two_intValued.ne_zero,
    Polynomial.irreducible_two_intValued.not_isUnit, fun a b hab ↦ ?_⟩
  have hdvd_mv : (2 : mvIntValuedInt σ) ∣ emb a * emb b := by
    obtain ⟨c, hc⟩ := hab
    exact ⟨emb c, by rw [← map_mul, hc, map_mul, map_ofNat]⟩
  rcases hp.dvd_or_dvd hdvd_mv with ha | hb
  · left
    obtain ⟨q, hq⟩ := ha
    exact ⟨ret q, by simpa [map_mul, map_ofNat, hret_emb] using congrArg ret hq⟩
  · right
    obtain ⟨q, hq⟩ := hb
    exact ⟨ret q, by simpa [map_mul, map_ofNat, hret_emb] using congrArg ret hq⟩

/-- When `σ` is nonempty, `mvIntValuedInt σ` is not a unique factorization domain. -/
theorem not_uniqueFactorizationMonoid_mvIntValued (σ : Type*) [Nonempty σ] :
    ¬ UniqueFactorizationMonoid (mvIntValuedInt σ) := fun _ ↦
  not_prime_two_mvIntValued σ
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_two_mvIntValued σ))

/-- When `σ` is nonempty, `mvIntValuedInt σ` is not a GCD monoid (`IsGCDMonoid`). -/
theorem not_isGCDMonoid_mvIntValued (σ : Type*) [Nonempty σ] :
    ¬ IsGCDMonoid (mvIntValuedInt σ) := fun _ ↦
  not_prime_two_mvIntValued σ (irreducible_iff_prime.mp (irreducible_two_mvIntValued σ))

/-- When `σ` is nonempty, `mvIntValuedInt σ` admits no `GCDMonoid` structure. -/
theorem not_nonempty_gcdMonoid_mvIntValued (σ : Type*) [Nonempty σ] :
    ¬ Nonempty (GCDMonoid (mvIntValuedInt σ)) := fun ⟨h⟩ ↦
  not_isGCDMonoid_mvIntValued σ ⟨h⟩

/-- The evaluation-at-zero kernel `{f ∈ mvIntValuedInt σ | eval 0 f = 0}`. -/
noncomputable def mvIntValuedKerEvalZero (σ : Type*) : Ideal (mvIntValuedInt σ) :=
  RingHom.ker
    (mvIntValuedEvalAlgHom (R := ℤ) (σ := σ) (S := ℚ) Int.cast_injective (0 : σ → ℤ)).toRingHom

/-- Definitional unfolding of `MvPolynomial.mvIntValuedKerEvalZero`. -/
theorem mvIntValuedKerEvalZero_def (σ : Type*) :
    mvIntValuedKerEvalZero σ =
      RingHom.ker
        (mvIntValuedEvalAlgHom (R := ℤ) (σ := σ) (S := ℚ)
          Int.cast_injective (0 : σ → ℤ)).toRingHom :=
  rfl

/-- Membership characterization of `MvPolynomial.mvIntValuedKerEvalZero σ`:
`f ∈ mvIntValuedKerEvalZero σ ↔ eval 0 (f : MvPolynomial σ ℚ) = 0`. -/
@[simp, grind =]
theorem mem_mvIntValuedKerEvalZero_iff {σ : Type*} (f : mvIntValuedInt σ) :
    f ∈ mvIntValuedKerEvalZero σ ↔ eval 0 (f : MvPolynomial σ ℚ) = 0 := by
  rw [mvIntValuedKerEvalZero_def, RingHom.mem_ker]
  change evalMvIntZero σ f = 0 ↔ eval 0 (f : MvPolynomial σ ℚ) = 0
  rw [← Int.cast_eq_zero (α := ℚ), ratCast_evalMvIntZero]

/-- When `σ` is nonempty, `mvIntValuedKerEvalZero σ` is not finitely generated. -/
theorem not_fg_mvIntValuedKerEvalZero (σ : Type*) [Nonempty σ] :
    ¬ (mvIntValuedKerEvalZero σ).FG := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  intro hfg
  let ret := (coordRetractIntValuedAlgHom ℤ ℚ i₀).toRingHom
  have hmap : (mvIntValuedKerEvalZero σ).map ret = Polynomial.intValuedKerEvalZero := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, Polynomial.mem_intValuedKerEvalZero_iff]
      have hf0 := (mem_mvIntValuedKerEvalZero_iff f).mp hf
      change (aeval (Pi.single i₀ (Polynomial.X : Polynomial ℚ)) (f : MvPolynomial σ ℚ)).eval 0 = 0
      have hcomp : (Polynomial.aeval (0 : ℚ)).comp
          (aeval (Pi.single i₀ (Polynomial.X : Polynomial ℚ))) = aeval (0 : σ → ℚ) := by
        apply MvPolynomial.algHom_ext
        intro j
        by_cases hji : j = i₀ <;> simp [hji]
      simpa using (congr($hcomp (f : MvPolynomial σ ℚ))).trans hf0
    · intro g hg
      have hg0 := (Polynomial.mem_intValuedKerEvalZero_iff g).mp hg
      have hmem : coordEmbedIntValuedAlgHom ℤ ℚ i₀ g ∈ mvIntValuedKerEvalZero σ := by
        rw [mem_mvIntValuedKerEvalZero_iff, coe_coordEmbedIntValuedAlgHom]
        simpa [hg0] using (Polynomial.aeval_algHom_apply (aeval (0 : σ → ℚ))
          (X i₀ : MvPolynomial σ ℚ) (g : Polynomial ℚ)).symm
      have himg : ret (coordEmbedIntValuedAlgHom ℤ ℚ i₀ g) ∈ (mvIntValuedKerEvalZero σ).map ret :=
        Ideal.mem_map_of_mem ret hmem
      rwa [show ret (coordEmbedIntValuedAlgHom ℤ ℚ i₀ g) = g from
        congr($((coordRetract_comp_coordEmbed (R := ℤ) (S := ℚ) i₀)) g)] at himg
  exact Polynomial.not_fg_intValuedKerEvalZero (hmap ▸ hfg.map ret)

/-- **Multivariate Skolem–Cahen–Chabert**: when `σ` is nonempty, `mvIntValuedInt σ` is not a
Noetherian ring. -/
theorem not_isNoetherianRing_mvIntValued (σ : Type*) [Nonempty σ] :
    ¬ IsNoetherianRing (mvIntValuedInt σ) := fun _ ↦
  not_fg_mvIntValuedKerEvalZero σ (IsNoetherian.noetherian (mvIntValuedKerEvalZero σ))

end NonNoetherian

end MvPolynomial
