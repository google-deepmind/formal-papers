module

public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Greedy p-Orderings and Bhargava Valuations over Dedekind Domains

This module develops Bhargava's theory of $\mathfrak{p}$-orderings and local Bhargava valuations
$\nu_{S,\mathfrak{p}}(n)$ for an arbitrary subset $S$ of a Dedekind domain $R$, including
existence of greedy $\mathfrak{p}$-orderings on infinite subsets, monic-polynomial upper bounds,
independence of the chosen $\mathfrak{p}$-ordering, monotonicity in $n$, subset antitonicity,
the Vandermonde determinant valuation bound, and finite prime support.

## Main declarations

- `IsDedekindDomain.IsPOrdering`, `IsDedekindDomain.isPOrdering_def`,
  `IsDedekindDomain.isPOrdering_iff`, `IsDedekindDomain.IsPOrdering.mem`,
  `IsDedekindDomain.IsPOrdering.maximal_intValuation`,
  `IsDedekindDomain.IsPOrdering.prod_sub_ne_zero`, `IsDedekindDomain.IsPOrdering.injective`,
  `IsDedekindDomain.exists_isPOrdering`: greedy $\mathfrak{p}$-orderings and their existence on
  infinite subsets.
- `IsDedekindDomain.bhargavaVal`, `IsDedekindDomain.bhargavaVal_def`,
  `IsDedekindDomain.bhargavaVal_eq_zero_of_not_infinite`, `IsDedekindDomain.bhargavaVal_zero`,
  `IsDedekindDomain.bhargavaVal_eq_of_isPOrdering`,
  `IsDedekindDomain.intValuation_prod_eq_exp_neg_bhargavaVal`,
  `IsDedekindDomain.prod_sub_mem_pow_bhargavaVal`: the canonical local valuation
  $\nu_{S,\mathfrak{p}}(n)$ and Bhargava's independence theorem.
- `IsDedekindDomain.exists_notMem_pow_succ_eval_of_monic`,
  `IsDedekindDomain.exists_count_eval_le_bhargavaVal_of_monic`,
  `IsDedekindDomain.le_bhargavaVal_of_forall_mem_pow_eval_of_monic`: monic-polynomial upper
  bounds on $\mathfrak{p}$-adic valuations.
- `IsDedekindDomain.bhargavaVal_mono`, `IsDedekindDomain.bhargavaVal_anti_set`,
  `IsDedekindDomain.sum_bhargavaVal_le_count_det_vandermonde`,
  `IsDedekindDomain.hasFiniteMulSupport_bhargavaVal`: monotonicity, subset antitonicity,
  Vandermonde determinant lower bound, and finite prime support.

## References

* Brian Diaz, *Bhargava Gamma functions for determinant-admissible sets*, arXiv:2607.26321
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace IsDedekindDomain

section POrdering

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- A sequence `a : ℕ → R` is a `p`-ordering of `S : Set R` if `a n ∈ S` for all `n` and, at
each stage `n`, `a n` minimizes the `p`-adic valuation (maximizes `p.intValuation`) of
`∏ j ∈ Finset.range n, (x - a j)` over all `x ∈ S`. -/
def IsPOrdering (p : HeightOneSpectrum R) (S : Set R) (a : ℕ → R) : Prop :=
  (∀ n, a n ∈ S) ∧
    ∀ n, ∀ x ∈ S,
      p.intValuation (∏ j ∈ Finset.range n, (x - a j)) ≤
        p.intValuation (∏ j ∈ Finset.range n, (a n - a j))

/-- Definitional unfolding of `IsDedekindDomain.IsPOrdering`. -/
theorem isPOrdering_def (p : HeightOneSpectrum R) (S : Set R) (a : ℕ → R) :
    IsPOrdering p S a ↔ (∀ n, a n ∈ S) ∧ ∀ n, ∀ x ∈ S,
      p.intValuation (∏ j ∈ Finset.range n, (x - a j)) ≤
        p.intValuation (∏ j ∈ Finset.range n, (a n - a j)) := by rfl

/-- Characterization of `IsDedekindDomain.IsPOrdering`. -/
@[simp, grind =]
theorem isPOrdering_iff (p : HeightOneSpectrum R) (S : Set R) (a : ℕ → R) :
    IsPOrdering p S a ↔ (∀ n, a n ∈ S) ∧ ∀ n, ∀ x ∈ S,
      p.intValuation (∏ j ∈ Finset.range n, (x - a j)) ≤
        p.intValuation (∏ j ∈ Finset.range n, (a n - a j)) := by rfl

/-- Every element of a `p`-ordering of `S` belongs to `S`. -/
theorem IsPOrdering.mem {p : HeightOneSpectrum R} {S : Set R} {a : ℕ → R}
    (ha : IsPOrdering p S a) (n : ℕ) : a n ∈ S := ha.1 n

/-- Greedy valuation maximality at stage `n` of a `p`-ordering. -/
theorem IsPOrdering.maximal_intValuation {p : HeightOneSpectrum R} {S : Set R} {a : ℕ → R}
    (ha : IsPOrdering p S a) (n : ℕ) {x : R} (hx : x ∈ S) :
    p.intValuation (∏ j ∈ Finset.range n, (x - a j)) ≤
      p.intValuation (∏ j ∈ Finset.range n, (a n - a j)) := ha.2 n x hx

/-- For an infinite subset `S`, the greedy products of a `p`-ordering are nonzero at every stage. -/
theorem IsPOrdering.prod_sub_ne_zero {p : HeightOneSpectrum R} {S : Set R} (hS : S.Infinite)
    {a : ℕ → R} (ha : IsPOrdering p S a) (n : ℕ) : ∏ j ∈ Finset.range n, (a n - a j) ≠ 0 := by
  classical
  obtain ⟨y, hyS, hyImg⟩ := (hS.sdiff (Finset.finite_toSet ((Finset.range n).image a))).nonempty
  have hyProd : ∏ j ∈ Finset.range n, (y - a j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun hya ↦ hyImg (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, hya.symm⟩))
  have hle : 0 < p.intValuation (∏ j ∈ Finset.range n, (a n - a j)) :=
    lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (p.intValuation_ne_zero _ hyProd))
      (ha.maximal_intValuation n hyS)
  intro hzero; rw [hzero, map_zero] at hle; exact lt_irrefl 0 hle

/-- Every `p`-ordering of an infinite subset is injective. -/
theorem IsPOrdering.injective {p : HeightOneSpectrum R} {S : Set R} (hS : S.Infinite)
    {a : ℕ → R} (ha : IsPOrdering p S a) : Function.Injective a := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hji
    · rfl
    · exact (this hij.symm hji).symm
  exact absurd (Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by rw [hij, sub_self]))
    (ha.prod_sub_ne_zero hS j)

private noncomputable def pOrderingStep (p : HeightOneSpectrum R) (S : Set R) (L : List R) : R := by
  classical
  exact if h : ∃ x ∈ S, ∀ y ∈ S,
      p.intValuation (L.map (fun z ↦ y - z)).prod ≤
        p.intValuation (L.map (fun z ↦ x - z)).prod
    then Classical.choose h else 0

private lemma exists_pOrderingStep (p : HeightOneSpectrum R) {S : Set R} (hS : S.Infinite)
    (L : List R) :
    ∃ x ∈ S, ∀ y ∈ S,
      p.intValuation (L.map (fun z ↦ y - z)).prod ≤
        p.intValuation (L.map (fun z ↦ x - z)).prod := by
  classical
  let K : Set ℕ :=
    {k : ℕ | ∃ x ∈ S, (L.map (fun z ↦ x - z)).prod ≠ 0 ∧
      (Associates.mk p.asIdeal).count
        (Associates.mk (Ideal.span {(L.map (fun z ↦ x - z)).prod})).factors = k}
  have hK : K.Nonempty := by
    obtain ⟨y, hyS, hyL⟩ := (hS.sdiff L.finite_toSet).nonempty
    have hprod : (L.map (fun z ↦ y - z)).prod ≠ 0 := fun h0 ↦ by
      rw [List.prod_eq_zero_iff, List.mem_map] at h0
      obtain ⟨z, _, hzy⟩ := h0; exact hyL (by rwa [sub_eq_zero.mp hzy])
    exact ⟨_, y, hyS, hprod, rfl⟩
  obtain ⟨x, hxS, hxprod, hxk⟩ := Nat.find_spec hK
  refine ⟨x, hxS, fun y hyS ↦ ?_⟩
  by_cases hyprod : (L.map (fun z ↦ y - z)).prod = 0
  · simp [hyprod]
  have hle := Nat.find_min' hK ⟨y, hyS, hyprod, rfl⟩
  rw [p.intValuation_if_neg hyprod, p.intValuation_if_neg hxprod, WithZero.exp_le_exp,
    neg_le_neg_iff, Int.ofNat_le, hxk]
  exact hle

private noncomputable def pOrderingPrefix (p : HeightOneSpectrum R) (S : Set R) : ℕ → List R
  | 0 => []
  | n + 1 => pOrderingStep p S (pOrderingPrefix p S n) :: pOrderingPrefix p S n

private lemma prod_map_pOrderingPrefix (p : HeightOneSpectrum R) (S : Set R) (f : R → R) (n : ℕ) :
    ((pOrderingPrefix p S n).map f).prod =
      ∏ j ∈ Finset.range n, f (pOrderingStep p S (pOrderingPrefix p S j)) := by
  induction n with
  | zero => simp [pOrderingPrefix]
  | succ n ih =>
    rw [pOrderingPrefix, List.map_cons, List.prod_cons, ih, Finset.prod_range_succ, mul_comm]

/-- Every infinite subset `S` of a Dedekind domain `R` admits a `p`-ordering for every
height-one prime `p`. -/
theorem exists_isPOrdering (p : HeightOneSpectrum R) (S : Set R) (hS : S.Infinite) :
    ∃ a : ℕ → R, IsPOrdering p S a := by
  classical
  let a : ℕ → R := fun n ↦ pOrderingStep p S (pOrderingPrefix p S n)
  refine ⟨a, fun n ↦ ?_, fun n x hxS ↦ ?_⟩
  · have h := exists_pOrderingStep p hS (pOrderingPrefix p S n)
    simpa [a, pOrderingStep, dite_eq_left h] using (Classical.choose_spec h).1
  · have h := exists_pOrderingStep p hS (pOrderingPrefix p S n)
    have hstep := (Classical.choose_spec h).2 x hxS
    rw [← prod_map_pOrderingPrefix p S (fun z ↦ x - z) n,
      ← prod_map_pOrderingPrefix p S (fun z ↦ a n - z) n]
    simpa [a, pOrderingStep, dite_eq_left h] using hstep

/-- The `n`-th Bhargava valuation $\nu_{S,p}(n)$ of `S : Set R` at `p` (`0` if `¬ S.Infinite`). -/
noncomputable def bhargavaVal (p : HeightOneSpectrum R) (S : Set R) (n : ℕ) : ℕ := by
  classical
  exact if hS : S.Infinite then
    let a := (exists_isPOrdering p S hS).choose
    (Associates.mk p.asIdeal).count
      (Associates.mk (Ideal.span {∏ j ∈ Finset.range n, (a n - a j)})).factors
  else 0

/-- Definitional unfolding of `IsDedekindDomain.bhargavaVal`. -/
theorem bhargavaVal_def (p : HeightOneSpectrum R) (S : Set R) (n : ℕ) :
    bhargavaVal p S n = @dite ℕ S.Infinite (Classical.propDecidable S.Infinite)
      (fun hS ↦ let a := (exists_isPOrdering p S hS).choose
        (Associates.mk p.asIdeal).count
          (Associates.mk (Ideal.span {∏ j ∈ Finset.range n, (a n - a j)})).factors)
      (fun _ ↦ 0) := by classical rfl

/-- For non-infinite sets `S`, `bhargavaVal p S n` defaults to `0`. -/
theorem bhargavaVal_eq_zero_of_not_infinite {p : HeightOneSpectrum R} {S : Set R}
    (hS : ¬ S.Infinite) (n : ℕ) : bhargavaVal p S n = 0 := by
  classical
  rw [bhargavaVal_def, dite_eq_right hS]

/-- At stage `0`, `bhargavaVal p S 0 = 0`. -/
@[simp, grind =]
theorem bhargavaVal_zero (p : HeightOneSpectrum R) (S : Set R) : bhargavaVal p S 0 = 0 := by
  classical
  by_cases hS : S.Infinite
  · rw [bhargavaVal_def, dite_eq_left hS]
    simp [Ideal.span_singleton_one, ← Ideal.one_eq_top, Associates.factors_one,
      Associates.count_zero p.associates_irreducible]
  · exact bhargavaVal_eq_zero_of_not_infinite hS 0

omit [IsDedekindDomain R] in
private lemma monic_prod_X_sub (a : ℕ → R) (k : ℕ) :
    (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (a j))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (a j)

private lemma natDegree_prod_X_sub (a : ℕ → R) (k : ℕ) :
    (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (a j))).natDegree = k := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (a j)]; simp

private lemma prod_eval_newton_expansion (a : ℕ → R) (n : ℕ) (P : R[X])
    (hP : P.natDegree ≤ n) :
    ∃ c : ℕ → R,
      P = ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (c k) * ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (a j)) ∧
        c n = P.coeff n := by
  classical
  induction n generalizing P with
  | zero =>
    refine ⟨fun _ ↦ P.coeff 0, ?_, rfl⟩
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.prod_empty, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hP)
  | succ n ih =>
    let f : ℕ → R[X] := fun k ↦ ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (a j))
    let Q : R[X] := P - Polynomial.C (P.coeff (n + 1)) * f (n + 1)
    have hQdeg : Q.natDegree ≤ n := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.lt_iff_add_one_le.mp hd) with rfl | hgt
      · have hlead : (f (n + 1)).coeff (n + 1) = 1 := by
          have := (monic_prod_X_sub a (n + 1)).leadingCoeff
          rwa [Polynomial.leadingCoeff, natDegree_prod_X_sub a (n + 1)] at this
        simp [hlead]
      · have hP0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt)
        have hf0 : (f (n + 1)).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_eq_of_lt (natDegree_prod_X_sub a (n + 1)) hgt)
        simp [hP0, hf0]
    obtain ⟨c', hQeq, -⟩ := ih Q hQdeg
    refine ⟨Function.update c' (n + 1) (P.coeff (n + 1)), ?_, by simp⟩
    rw [Finset.sum_range_succ, Function.update_self]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Function.update c' (n + 1) (P.coeff (n + 1)) k) * f k = Q := by
      have hQeq' : Q = ∑ k ∈ Finset.range (n + 1), Polynomial.C (c' k) * f k := hQeq
      rw [hQeq']
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.mem_range.mp hk).ne]
    change P = _ + Polynomial.C (P.coeff (n + 1)) * f (n + 1)
    rw [hsum, sub_add_cancel]

private lemma exists_notMem_pow_succ_of_isPOrdering {p : HeightOneSpectrum R} {S : Set R}
    (hS : S.Infinite) {a : ℕ → R} (ha : IsPOrdering p S a) {P : R[X]} (hP : P.Monic) :
    ∃ k ≤ P.natDegree,
      P.eval (a k) ∉ p.asIdeal ^
        ((Associates.mk p.asIdeal).count
          (Associates.mk (Ideal.span {∏ j ∈ Finset.range P.natDegree,
            (a P.natDegree - a j)})).factors + 1) := by
  classical
  set n := P.natDegree
  let f : ℕ → R[X] := fun k ↦ ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (a j))
  let ν : ℕ := (Associates.mk p.asIdeal).count
    (Associates.mk (Ideal.span {∏ j ∈ Finset.range n, (a n - a j)})).factors
  obtain ⟨c, hPeq, hcn⟩ := prod_eval_newton_expansion a n P le_rfl
  have hcn1 : c n = 1 := hcn.trans hP.leadingCoeff
  by_contra! hall
  have hmem_diag : ∀ k ≤ n, c k * (f k).eval (a k) ∈ p.asIdeal ^ (ν + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hPeval : P.eval (a k) =
          (∑ i ∈ Finset.range k, c i * (f i).eval (a k)) + c k * (f k).eval (a k) := by
        have hsub_sum : ∑ i ∈ Finset.range (n + 1), c i * (f i).eval (a k) =
            ∑ i ∈ Finset.range (k + 1), c i * (f i).eval (a k) := by
          refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
            fun i hi1 hi2 ↦ ?_).symm
          have hki : k ∈ Finset.range i := by
            simp only [Finset.mem_range] at hi1 hi2 ⊢; omega
          have hf0 : (f i).eval (a k) = 0 := by
            simp only [f, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C]
            exact Finset.prod_eq_zero hki (sub_self _)
          rw [hf0, mul_zero]
        conv_lhs => rw [hPeq, ← Polynomial.coe_evalRingHom, map_sum]
        simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        rw [hsub_sum, Finset.sum_range_succ]
      have hsum_mem : (∑ i ∈ Finset.range k, c i * (f i).eval (a k)) ∈ p.asIdeal ^ (ν + 1) := by
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hih := ih i hik (hik.le.trans hk)
        rw [← p.intValuation_le_pow_iff_mem] at hih ⊢
        have hfi : (f i).eval (a k) = ∏ j ∈ Finset.range i, (a k - a j) := by
          simp [f, Polynomial.eval_prod]
        have hfii : (f i).eval (a i) = ∏ j ∈ Finset.range i, (a i - a j) := by
          simp [f, Polynomial.eval_prod]
        rw [map_mul, hfii] at hih
        rw [map_mul, hfi]
        exact (mul_le_mul_right (ha.maximal_intValuation i (ha.mem k)) _).trans hih
      have hsub := sub_mem (hall k hk) hsum_mem
      rwa [hPeval, add_sub_cancel_left] at hsub
  have hn_mem := hmem_diag n le_rfl
  rw [hcn1, one_mul] at hn_mem
  have hfn : (f n).eval (a n) = ∏ j ∈ Finset.range n, (a n - a j) := by
    simp [f, Polynomial.eval_prod]
  rw [hfn, ← p.intValuation_le_pow_iff_mem, p.intValuation_if_neg (ha.prod_sub_ne_zero hS n),
    WithZero.exp_le_exp, neg_le_neg_iff, Int.ofNat_le] at hn_mem
  exact Nat.not_succ_le_self ν hn_mem

private lemma count_prod_eq_of_isPOrdering {p : HeightOneSpectrum R} {S : Set R} (hS : S.Infinite)
    {a b : ℕ → R} (ha : IsPOrdering p S a) (hb : IsPOrdering p S b) (n : ℕ) :
    (Associates.mk p.asIdeal).count
        (Associates.mk (Ideal.span {∏ j ∈ Finset.range n, (a n - a j)})).factors =
      (Associates.mk p.asIdeal).count
        (Associates.mk (Ideal.span {∏ j ∈ Finset.range n, (b n - b j)})).factors := by
  have hle : ∀ {x y : ℕ → R}, IsPOrdering p S x → IsPOrdering p S y →
      (Associates.mk p.asIdeal).count
        (Associates.mk (Ideal.span {∏ j ∈ Finset.range n, (y n - y j)})).factors ≤
      (Associates.mk p.asIdeal).count
        (Associates.mk (Ideal.span {∏ j ∈ Finset.range n, (x n - x j)})).factors := by
    intro x y hx hy
    let P : R[X] := ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (y j))
    obtain ⟨k, _, hk⟩ := exists_notMem_pow_succ_of_isPOrdering hS hx (monic_prod_X_sub y n)
    rw [natDegree_prod_X_sub y n] at hk
    by_contra! hlt
    apply hk
    have hval : p.intValuation (P.eval (x k)) ≤
        p.intValuation (∏ j ∈ Finset.range n, (y n - y j)) := by
      simpa [P, Polynomial.eval_prod] using hy.maximal_intValuation n (hx.mem k)
    rw [← p.intValuation_le_pow_iff_mem]
    refine hval.trans ?_
    rw [p.intValuation_if_neg (hy.prod_sub_ne_zero hS n), WithZero.exp_le_exp, neg_le_neg_iff,
      Int.ofNat_le]
    exact hlt
  exact le_antisymm (hle hb ha) (hle ha hb)

/-- **Bhargava's independence theorem**: for an infinite subset `S`, `bhargavaVal p S n` equals
the `p`-adic multiplicity of `∏ j ∈ Finset.range n, (a n - a j)` for any `p`-ordering `a` of `S`.
-/
theorem bhargavaVal_eq_of_isPOrdering {p : HeightOneSpectrum R} {S : Set R} (hS : S.Infinite)
    {a : ℕ → R} (ha : IsPOrdering p S a) (n : ℕ) :
    bhargavaVal p S n =
      (Associates.mk p.asIdeal).count
        (Associates.mk (Ideal.span {∏ j ∈ Finset.range n, (a n - a j)})).factors := by
  classical
  rw [bhargavaVal_def, dite_eq_left hS]
  exact count_prod_eq_of_isPOrdering hS (exists_isPOrdering p S hS).choose_spec ha n

/-- Valuation-group form of `bhargavaVal`: for any `p`-ordering `a` of an infinite subset `S`,
`p.intValuation (∏ j ∈ Finset.range n, (a n - a j)) = WithZero.exp (-(bhargavaVal p S n : ℤ))`.
-/
theorem intValuation_prod_eq_exp_neg_bhargavaVal {p : HeightOneSpectrum R} {S : Set R}
    (hS : S.Infinite) {a : ℕ → R} (ha : IsPOrdering p S a) (n : ℕ) :
    p.intValuation (∏ j ∈ Finset.range n, (a n - a j)) =
      WithZero.exp (-(bhargavaVal p S n : ℤ)) := by
  rw [p.intValuation_if_neg (ha.prod_sub_ne_zero hS n), bhargavaVal_eq_of_isPOrdering hS ha n]

/-- Every greedy polynomial `∏ j ∈ Finset.range n, (x - a j)` of a `p`-ordering `a` of `S`
evaluates into `p.asIdeal ^ bhargavaVal p S n` on all `x ∈ S`. -/
theorem prod_sub_mem_pow_bhargavaVal {p : HeightOneSpectrum R} {S : Set R} (hS : S.Infinite)
    {a : ℕ → R} (ha : IsPOrdering p S a) (n : ℕ) {x : R} (hx : x ∈ S) :
    (∏ j ∈ Finset.range n, (x - a j)) ∈ p.asIdeal ^ bhargavaVal p S n := by
  rw [← p.intValuation_le_pow_iff_mem, ← intValuation_prod_eq_exp_neg_bhargavaVal hS ha n]
  exact ha.maximal_intValuation n hx

/-- **Monic-polynomial non-containment theorem**: for any infinite subset `S` and any monic
polynomial `P : R[X]` of degree `n`, not all values `P.eval x` for `x ∈ S` lie in
`p.asIdeal ^ (bhargavaVal p S n + 1)`. -/
theorem exists_notMem_pow_succ_eval_of_monic {p : HeightOneSpectrum R} {S : Set R}
    (hS : S.Infinite) {P : R[X]} (hP : P.Monic) :
    ∃ x ∈ S, P.eval x ∉ p.asIdeal ^ (bhargavaVal p S P.natDegree + 1) := by
  classical
  let a := (exists_isPOrdering p S hS).choose
  have ha := (exists_isPOrdering p S hS).choose_spec
  obtain ⟨k, _, hk⟩ := exists_notMem_pow_succ_of_isPOrdering hS ha hP
  rw [← bhargavaVal_eq_of_isPOrdering hS ha P.natDegree] at hk
  exact ⟨a k, ha.mem k, hk⟩

/-- **Monic-polynomial upper bound**: for any infinite subset `S` and any monic polynomial
`P : R[X]`, there exists `x ∈ S` with `P.eval x ≠ 0` whose `p`-adic multiplicity is at most
`bhargavaVal p S P.natDegree`. -/
theorem exists_count_eval_le_bhargavaVal_of_monic {p : HeightOneSpectrum R} {S : Set R}
    (hS : S.Infinite) {P : R[X]} (hP : P.Monic) :
    ∃ x ∈ S, P.eval x ≠ 0 ∧
      (Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {P.eval x})).factors ≤
        bhargavaVal p S P.natDegree := by
  obtain ⟨x, hxS, hxnot⟩ := exists_notMem_pow_succ_eval_of_monic hS hP
  have hxne : P.eval x ≠ 0 := fun h0 ↦ hxnot (h0.symm ▸ Ideal.zero_mem _)
  refine ⟨x, hxS, hxne, ?_⟩
  have hspan : (Ideal.span {P.eval x} : Ideal R) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hxne
  by_contra! hgt
  exact hxnot (Ideal.dvd_span_singleton.mp
    (Ideal.dvd_iff_le.mpr ((p.le_count_associates_iff_le_pow hspan _).mp hgt)))

/-- Fixed-divisor upper bound for monic polynomials: if `P : R[X]` is monic and `P.eval x` lies
in `p.asIdeal ^ k` for all `x ∈ S`, then `k ≤ bhargavaVal p S P.natDegree`. -/
theorem le_bhargavaVal_of_forall_mem_pow_eval_of_monic {p : HeightOneSpectrum R} {S : Set R}
    (hS : S.Infinite) {P : R[X]} (hP : P.Monic) {k : ℕ}
    (hk : ∀ x ∈ S, P.eval x ∈ p.asIdeal ^ k) :
    k ≤ bhargavaVal p S P.natDegree := by
  obtain ⟨x, _, hxnot⟩ := exists_notMem_pow_succ_eval_of_monic hS hP
  by_contra! hgt
  exact hxnot ((Ideal.pow_le_pow_right hgt) (hk x ‹_›))

/-- Monotonicity of `bhargavaVal p S n` in `n`. -/
theorem bhargavaVal_mono {p : HeightOneSpectrum R} {S : Set R} {m n : ℕ} (hmn : m ≤ n) :
    bhargavaVal p S m ≤ bhargavaVal p S n := by
  classical
  by_cases hS : S.Infinite
  · let a := (exists_isPOrdering p S hS).choose
    have ha := (exists_isPOrdering p S hS).choose_spec
    refine Nat.le_induction le_rfl (fun k _ ih ↦ ih.trans ?_) n hmn
    rw [← Int.ofNat_le, ← neg_le_neg_iff, ← WithZero.exp_le_exp,
      ← intValuation_prod_eq_exp_neg_bhargavaVal hS ha k,
      ← intValuation_prod_eq_exp_neg_bhargavaVal hS ha (k + 1), Finset.prod_range_succ, map_mul]
    exact (mul_le_of_le_one_right' (p.intValuation_le_one _)).trans
      (ha.maximal_intValuation k (ha.mem (k + 1)))
  · simp [bhargavaVal_eq_zero_of_not_infinite hS]

/-- Antitonicity of `bhargavaVal p S n` in the set `S`. -/
theorem bhargavaVal_anti_set {p : HeightOneSpectrum R} {S T : Set R} (hST : S ⊆ T)
    (hS : S.Infinite) (n : ℕ) : bhargavaVal p T n ≤ bhargavaVal p S n := by
  classical
  have hT : T.Infinite := hS.mono hST
  let a := (exists_isPOrdering p T hT).choose
  have ha := (exists_isPOrdering p T hT).choose_spec
  have h := le_bhargavaVal_of_forall_mem_pow_eval_of_monic hS (monic_prod_X_sub a n)
    fun x hx ↦ by simpa [Polynomial.eval_prod] using prod_sub_mem_pow_bhargavaVal hT ha n (hST hx)
  rwa [natDegree_prod_X_sub a n] at h

omit [IsDedekindDomain R] in
private lemma prod_mem_ideal_pow_sum {ι : Type*} (s : Finset ι) (I : Ideal R) (e : ι → ℕ)
    (g : ι → R) (hg : ∀ i ∈ s, g i ∈ I ^ e i) :
    (∏ i ∈ s, g i) ∈ I ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pow_add]
    exact Ideal.mul_mem_mul (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- **Vandermonde determinant valuation lower bound**: for any `n + 1` distinct points
`v : Fin (n + 1) → R` in an infinite set `S`, the sum `∑ i : Fin (n + 1), bhargavaVal p S i` is
bounded above by the `p`-adic multiplicity of `(Matrix.vandermonde v).det`. -/
theorem sum_bhargavaVal_le_count_det_vandermonde {S : Set R} (hS : S.Infinite) {n : ℕ}
    {v : Fin (n + 1) → R} (hv_mem : ∀ i, v i ∈ S) (hv_inj : Function.Injective v)
    (p : HeightOneSpectrum R) :
    ∑ i : Fin (n + 1), bhargavaVal p S i ≤
      (Associates.mk p.asIdeal).count
        (Associates.mk (Ideal.span {(Matrix.vandermonde v).det})).factors := by
  classical
  let a := (exists_isPOrdering p S hS).choose
  have ha := (exists_isPOrdering p S hS).choose_spec
  let f : Fin (n + 1) → R[X] :=
    fun j ↦ ∏ k ∈ Finset.range j, (Polynomial.X - Polynomial.C (a k))
  have hdet := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v f
    (fun j ↦ natDegree_prod_X_sub a j) (fun j ↦ monic_prod_X_sub a j)
  have hmem : (Matrix.vandermonde v).det ∈
      p.asIdeal ^ ∑ i : Fin (n + 1), bhargavaVal p S i := by
    rw [hdet, Matrix.det_apply]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    have hprod_mem : (∏ j : Fin (n + 1), (f j).eval (v (σ j))) ∈
        p.asIdeal ^ ∑ i : Fin (n + 1), bhargavaVal p S i := by
      refine prod_mem_ideal_pow_sum (Finset.univ : Finset (Fin (n + 1))) p.asIdeal
        (fun j : Fin (n + 1) ↦ bhargavaVal p S j) (fun j : Fin (n + 1) ↦ (f j).eval (v (σ j)))
        fun j _ ↦ ?_
      simpa [f, Polynomial.eval_prod] using prod_sub_mem_pow_bhargavaVal hS ha j (hv_mem (σ j))
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · simpa [hσ] using hprod_mem
    · simpa [hσ] using Submodule.neg_mem _ hprod_mem
  have hne : (Ideal.span {(Matrix.vandermonde v).det} : Ideal R) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  rw [p.le_count_associates_iff_le_pow hne, Ideal.span_singleton_le_iff_mem]
  exact hmem

end POrdering

section ExplicitBaseRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- **Finite prime support**: for every subset `S : Set R` and every `n : ℕ`, only finitely many
height-one primes `p` have `p.asIdeal ^ bhargavaVal p S n ≠ ⊤`. -/
theorem hasFiniteMulSupport_bhargavaVal (S : Set R) (n : ℕ) :
    Function.HasFiniteMulSupport fun p : HeightOneSpectrum R ↦
      p.asIdeal ^ bhargavaVal p S n := by
  classical
  by_cases hS : S.Infinite
  · obtain ⟨T, hTS, hcard⟩ := hS.exists_subset_card_eq (n + 1)
    let e : Fin (n + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let v : Fin (n + 1) → R := fun i ↦ (e i : R)
    have hv_inj : Function.Injective v := Subtype.coe_injective.comp e.injective
    have hI : (Ideal.span {(Matrix.vandermonde v).det} : Ideal R) ≠ 0 := by
      simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using
        Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
    refine Ideal.hasFiniteMulSupport_asIdeal_pow_of_le_count hI (fun p ↦ bhargavaVal p S n)
      fun p ↦ ?_
    have hle := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ bhargavaVal p S i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last n))
    simpa using hle.trans
      (sum_bhargavaVal_le_count_det_vandermonde hS (fun i ↦ hTS (e i).property) hv_inj p)
  · have hsub : (Function.mulSupport fun p : HeightOneSpectrum R ↦
        p.asIdeal ^ bhargavaVal p S n) = ∅ := by
      ext p; simp [bhargavaVal_eq_zero_of_not_infinite hS]
    rw [Function.HasFiniteMulSupport, hsub]; exact Set.finite_empty

end ExplicitBaseRing

end IsDedekindDomain
