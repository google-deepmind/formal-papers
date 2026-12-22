module

public import TauCeti.FieldTheory.RatFunc.Mobius

import TauCeti.FieldTheory.RatFunc.Automorphism

/-!
# Translation Bridges, Shift-Coprime Polynomials, and Hypergeometric Sequences

This module provides foundational algebraic definitions and structural lemmas for Gosper's
indefinite hypergeometric summation algorithm over fields:

1. **Rational function translation bridges** (`PaperLib.RatFunc`): action of
   `RatFunc.translationAut` on embedded polynomials (`PaperLib.RatFunc.translationAut_algebraMap`),
   group-theoretic laws (`PaperLib.RatFunc.translationAut_zero`,
   `PaperLib.RatFunc.translationAut_trans`, `PaperLib.RatFunc.translationAut_mul`,
   `PaperLib.RatFunc.translationAut_symm`), and eventual natural-number evaluation rigidity over
   characteristic-zero fields (`PaperLib.RatFunc.eq_zero_of_eventually_nat_eval_eq_zero`,
   `PaperLib.RatFunc.eq_of_eventually_nat_eval_eq`).
2. **Polynomial shift invariance and shift coprimality over characteristic zero**
   (`PaperLib.Polynomial`): degree-zero rigidity of shift-invariant polynomials
   (`PaperLib.Polynomial.comp_X_add_C_eq_self_natDegree_eq_zero`), shift non-divisibility and
   coprimality of irreducible polynomials
   (`PaperLib.Polynomial.not_dvd_comp_X_add_C_of_irreducible`,
   `PaperLib.Polynomial.isCoprime_comp_X_add_C_of_irreducible`,
   `PaperLib.Polynomial.isCoprime_comp_X_add_C_shifts`), and existence of maximal natural forward
   and backward shift divisors (`PaperLib.Polynomial.exists_max_nat_shift_dvd`,
   `PaperLib.Polynomial.exists_max_nat_sub_shift_dvd`).
3. **Shift-coprime polynomial pairs** (`PaperLib.Polynomial`): the predicate
   `PaperLib.Polynomial.IsShiftCoprime`, its unfolding API, unit/zero characterizations,
   multiplicative and divisibility closure, and the canonical characteristic-zero example
   `(X - 1, X)` alongside a negative witness `(X + 1, X)`.
4. **Hypergeometric sequences** (`PaperLib.Seq`): rational-ratio certificates
   `PaperLib.Seq.HasRationalRatioFrom`, the eventual-ratio predicates
   `PaperLib.Seq.IsHypergeometricFrom` and `PaperLib.Seq.IsHypergeometric`, uniqueness of the
   rational ratio in characteristic zero, and closure under scaling, products, reciprocals,
   quotients, shifts, eventual agreement, and backward differences `t n - t (n - 1)`.

## Main definitions

* `PaperLib.Polynomial.IsShiftCoprime`: shift-coprimality of a polynomial pair `(q, r)`.
* `PaperLib.Seq.HasRationalRatioFrom`: eventual rational-ratio certificate for a sequence `t`.
* `PaperLib.Seq.IsHypergeometricFrom`, `PaperLib.Seq.IsHypergeometric`: hypergeometric sequences
  from an index `k₀` or eventually.

## Main results

* `PaperLib.RatFunc.translationAut_algebraMap`, `PaperLib.RatFunc.translationAut_zero`,
  `PaperLib.RatFunc.translationAut_trans`, `PaperLib.RatFunc.translationAut_mul`,
  `PaperLib.RatFunc.translationAut_symm`,
  `PaperLib.RatFunc.eq_zero_of_eventually_nat_eval_eq_zero`,
  `PaperLib.RatFunc.eq_of_eventually_nat_eval_eq`: translation automorphism laws and eventual
  evaluation rigidity.
* `PaperLib.Polynomial.comp_X_add_C_eq_self_natDegree_eq_zero`,
  `PaperLib.Polynomial.not_dvd_comp_X_add_C_of_irreducible`,
  `PaperLib.Polynomial.isCoprime_comp_X_add_C_of_irreducible`,
  `PaperLib.Polynomial.isCoprime_comp_X_add_C_shifts`,
  `PaperLib.Polynomial.exists_max_nat_shift_dvd`,
  `PaperLib.Polynomial.exists_max_nat_sub_shift_dvd`: shift invariance and maximal shift divisors
  in characteristic zero.
* `PaperLib.Polynomial.isShiftCoprime_iff`, `PaperLib.Polynomial.isShiftCoprime_iff_isCoprime_sub`,
  `PaperLib.Polynomial.IsShiftCoprime.mul_left`, `PaperLib.Polynomial.IsShiftCoprime.mul_right`,
  `PaperLib.Polynomial.IsShiftCoprime.of_dvd_left`,
  `PaperLib.Polynomial.IsShiftCoprime.of_dvd_right`: structural API for shift-coprime pairs.
* `PaperLib.Seq.HasRationalRatioFrom.unique`, `PaperLib.Seq.HasRationalRatioFrom.diff_sub_prev`,
  `PaperLib.Seq.IsHypergeometric.mul`, `PaperLib.Seq.IsHypergeometric.div`,
  `PaperLib.Seq.IsHypergeometric.diff_sub_prev_of_not_eventually_eq`: uniqueness and closure of
  hypergeometric sequences.

## References

* R. W. Gosper, *Decision procedure for indefinite hypergeometric summation*, Proceedings of the
  National Academy of Sciences 75 (1978), 40--42, `doi:10.1073/pnas.75.1.40`.
* P. Paule, *Greatest Factorial Factorization and Symbolic Summation*, Journal of Symbolic
  Computation 20 (1995), 235--268, `doi:10.1006/jsco.1995.1049`.
* M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer, Wien, 2011,
  `doi:10.1007/978-3-7091-0445-3`.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139856065`.
* Hossein Teimoori Faal, *On Gosper-Karaji algebraic Identities*, arXiv:2212.10979 (2022)
  (source licensed under CC BY 4.0).

## Tags

Gosper summation, hypergeometric sequence, shift coprime, rational function, translation
automorphism
-/

public section

open scoped Polynomial RatFunc

/-! ### 1. Rational function translation bridges and evaluation rigidity -/

namespace PaperLib.RatFunc

open _root_.RatFunc

section Translation

variable {K : Type*} [Field K]

/-- Applying the translation automorphism `X ↦ X + c` to an embedded polynomial `p : K[X]` in
`K(X)` computes polynomial composition with `X + C c`. -/
@[simp]
theorem translationAut_algebraMap (c : K) (p : K[X]) :
    TauCeti.RatFunc.translationAut c (algebraMap K[X] K⟮X⟯ p) =
      algebraMap K[X] K⟮X⟯ (p.comp (Polynomial.X + Polynomial.C c)) := by
  have halg : (TauCeti.RatFunc.translationAut c).toAlgHom.comp
      (IsScalarTower.toAlgHom K K[X] K⟮X⟯) =
      (IsScalarTower.toAlgHom K K[X] K⟮X⟯).comp
        (Polynomial.algEquivAevalXAddC c).toAlgHom := by
    apply Polynomial.algHom_ext
    simp [Polynomial.algEquivAevalXAddC_apply, TauCeti.RatFunc.translationAut_X]
  simpa [Polynomial.algEquivAevalXAddC_apply, Polynomial.comp_eq_aeval] using
    DFunLike.congr_fun halg p

/-- Translating by `0` is the identity automorphism of `K(X)`. -/
@[simp]
theorem translationAut_zero : TauCeti.RatFunc.translationAut (0 : K) = AlgEquiv.refl :=
  TauCeti.RatFunc.algEquiv_ext (by simp [TauCeti.RatFunc.translationAut_X])

/-- Composition of translation automorphisms via `AlgEquiv.trans` adds their shift
parameters. -/
theorem translationAut_trans (b c : K) :
    (TauCeti.RatFunc.translationAut c).trans (TauCeti.RatFunc.translationAut b) =
      TauCeti.RatFunc.translationAut (b + c) := by
  refine TauCeti.RatFunc.algEquiv_ext ?_
  simp only [AlgEquiv.trans_apply, TauCeti.RatFunc.translationAut_X, map_add, ← algebraMap_eq_C,
    AlgEquiv.commutes]
  simp only [algebraMap_eq_C, add_assoc]

/-- Multiplication in `Aut_K(K(X))` of two translation automorphisms adds their shift
parameters. -/
@[simp]
theorem translationAut_mul (b c : K) :
    TauCeti.RatFunc.translationAut b * TauCeti.RatFunc.translationAut c =
      TauCeti.RatFunc.translationAut (b + c) := by
  refine TauCeti.RatFunc.algEquiv_ext ?_
  simp only [AlgEquiv.mul_apply, TauCeti.RatFunc.translationAut_X, map_add, ← algebraMap_eq_C,
    AlgEquiv.commutes]
  simp only [algebraMap_eq_C, add_assoc]

/-- The inverse of translation by `c` is translation by `-c`. -/
@[simp]
theorem translationAut_symm (c : K) :
    (TauCeti.RatFunc.translationAut c).symm = TauCeti.RatFunc.translationAut (-c) := by
  refine TauCeti.RatFunc.algEquiv_ext ?_
  rw [AlgEquiv.symm_apply_eq]
  simp only [TauCeti.RatFunc.translationAut_X, map_add, ← algebraMap_eq_C, AlgEquiv.commutes]
  simp only [algebraMap_eq_C, map_neg, add_assoc, add_neg_cancel, add_zero]

end Translation

section CharZeroEval

variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field, if `p / q` vanishes as a ratio `p(n) / q(n) = 0` at all
sufficiently large natural numbers `n` with `q ≠ 0`, then `p = 0`. -/
theorem eq_zero_of_eventually_nat_eval_eq_zero {p q : K[X]} (hq : q ≠ 0)
    (hevt : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p.eval (n : K) / q.eval (n : K) = 0) :
    p = 0 := by
  obtain ⟨N, hN⟩ := hevt
  have hinf : (Set.range (fun k : ℕ ↦ ((N + k : ℕ) : K))).Infinite := by
    refine Set.infinite_range_of_injective fun k₁ k₂ h ↦ ?_
    exact Nat.add_left_cancel (Nat.cast_injective h)
  have hpq : p * q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot (p * q) (hinf.mono ?_)
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_mul]
    rcases div_eq_zero_iff.mp (hN (N + k) (Nat.le_add_right N k)) with hp | hqk
    · rw [hp, zero_mul]
    · rw [hqk, mul_zero]
  exact (mul_eq_zero.mp hpq).resolve_right hq

/-- Over a characteristic-zero field, two rational functions whose reduced numerator/denominator
evaluations `num(n) / denom(n)` agree for all sufficiently large natural numbers `n` are equal. -/
theorem eq_of_eventually_nat_eval_eq {r₁ r₂ : K⟮X⟯}
    (hevt : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      r₁.num.eval (n : K) / r₁.denom.eval (n : K) =
        r₂.num.eval (n : K) / r₂.denom.eval (n : K)) :
    r₁ = r₂ := by
  obtain ⟨N, hN⟩ := hevt
  have hq : r₁.denom * r₂.denom ≠ 0 := mul_ne_zero r₁.denom_ne_zero r₂.denom_ne_zero
  have hzero : r₁.num * r₂.denom - r₂.num * r₁.denom = 0 := by
    refine eq_zero_of_eventually_nat_eval_eq_zero hq ⟨N, fun n hn ↦ ?_⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    by_cases h₁ : r₁.denom.eval (n : K) = 0
    · simp [h₁]
    by_cases h₂ : r₂.denom.eval (n : K) = 0
    · simp [h₂]
    have hmul : r₁.num.eval (n : K) * r₂.denom.eval (n : K) =
        r₂.num.eval (n : K) * r₁.denom.eval (n : K) :=
      (div_eq_div_iff h₁ h₂).mp (hN n hn)
    rw [hmul, sub_self, zero_div]
  have heq : r₁.num * r₂.denom = r₂.num * r₁.denom := sub_eq_zero.mp hzero
  rw [← r₁.num_div_denom, ← r₂.num_div_denom, div_eq_div_iff
    (algebraMap_ne_zero r₁.denom_ne_zero) (algebraMap_ne_zero r₂.denom_ne_zero),
    ← map_mul, ← map_mul, heq]

end CharZeroEval

end PaperLib.RatFunc

/-! ### 2. Polynomial shift invariance, irreducibility, and shift coprimality -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section ShiftInvariance

/-- Over a characteristic-zero integral domain, any polynomial invariant under a nonzero shift
`X ↦ X + c` has degree zero. -/
theorem comp_X_add_C_eq_self_natDegree_eq_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p : R[X]} {c : R} (hc : c ≠ 0) (hp : p.comp (X + C c) = p) :
    p.natDegree = 0 := by
  have hiter : ∀ k : ℕ, p.comp (X + C ((k : R) * c)) = p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcomp : (X + C ((k : R) * c)).comp (X + C c) =
          X + C (((k + 1 : ℕ) : R) * c) := by
        simp only [add_comp, X_comp, C_comp, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          map_add]
        ring
      rw [← hcomp, ← comp_assoc, ih, hp]
  have hinf : (Set.range (fun k : ℕ ↦ (k : R) * c)).Infinite := by
    refine Set.infinite_range_of_injective fun k₁ k₂ h ↦ ?_
    exact Nat.cast_injective (mul_right_cancel₀ hc h)
  have hconst : p - C (p.eval 0) = 0 := by
    refine eq_zero_of_infinite_isRoot (p - C (p.eval 0)) (hinf.mono ?_)
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_C]
    have hev := congrArg (eval 0) (hiter k)
    simp only [eval_comp, eval_add, eval_X, eval_C, zero_add] at hev
    rw [hev, sub_self]
  rw [sub_eq_zero.mp hconst, natDegree_C]

end ShiftInvariance

private lemma natDegree_pos_of_irreducible {K : Type*} [Field K] {u : K[X]}
    (hu : Irreducible u) :
    0 < u.natDegree := by
  by_contra hle
  obtain ⟨b, hb⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_not_pos hle)
  have hb_ne : b ≠ 0 := fun h ↦ hu.ne_zero (by rw [← hb, h, C_0])
  exact hu.not_isUnit (by rw [← hb]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb_ne))

section ShiftCoprimeCharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field, an irreducible polynomial never divides any nonzero shift of
itself. -/
theorem not_dvd_comp_X_add_C_of_irreducible {u : K[X]} (hu : Irreducible u) {c : K} (hc : c ≠ 0) :
    ¬ u ∣ u.comp (X + C c) := by
  rintro ⟨q, hq⟩
  have hcomp_ne : u.comp (X + C c) ≠ 0 := by
    have hneq := (algEquivAevalXAddC c).injective.ne_iff' (map_zero _) |>.mpr hu.ne_zero
    simpa [algEquivAevalXAddC_apply, ← comp_eq_aeval] using hneq
  have hq_ne : q ≠ 0 := fun h0 ↦ hcomp_ne (by rw [hq, h0, mul_zero])
  have hdeg_q : q.natDegree = 0 := by
    have hcomp_deg : (u.comp (X + C c)).natDegree = u.natDegree := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]
    have hmul : (u.comp (X + C c)).natDegree = u.natDegree + q.natDegree := by
      rw [hq, natDegree_mul hu.ne_zero hq_ne]
    omega
  obtain ⟨a, ha⟩ := natDegree_eq_zero.mp hdeg_q
  have ha1 : a = 1 := by
    have hle : u.leadingCoeff * a = u.leadingCoeff := by
      calc u.leadingCoeff * a = (u * q).leadingCoeff := by
            rw [← ha, leadingCoeff_mul, leadingCoeff_C]
        _ = (u.comp (X + C c)).leadingCoeff := by rw [hq]
        _ = u.leadingCoeff := by
            rw [leadingCoeff_comp (by simp), leadingCoeff_X_add_C, one_pow, mul_one]
    exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hu.ne_zero) (by simpa using hle)
  have hdeg_u := comp_X_add_C_eq_self_natDegree_eq_zero hc (by rw [hq, ← ha, ha1, C_1, mul_one])
  exact (natDegree_pos_of_irreducible hu).ne' hdeg_u

/-- Over a characteristic-zero field, an irreducible polynomial is coprime to every nonzero shift
of itself. -/
theorem isCoprime_comp_X_add_C_of_irreducible {u : K[X]} (hu : Irreducible u) {c : K}
    (hc : c ≠ 0) :
    IsCoprime u (u.comp (X + C c)) :=
  hu.coprime_iff_not_dvd.mpr (not_dvd_comp_X_add_C_of_irreducible hu hc)

/-- Over a characteristic-zero field, distinct natural-number shifts of an irreducible polynomial
are coprime. -/
theorem isCoprime_comp_X_add_C_shifts {u : K[X]} (hu : Irreducible u) {m n : ℕ} (hmn : m ≠ n) :
    IsCoprime (u.comp (X + C (m : K))) (u.comp (X + C (n : K))) := by
  have hne : (n : K) - (m : K) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hmn (Nat.cast_injective h.symm)
  have hmap := (isCoprime_comp_X_add_C_of_irreducible hu hne).map
    (algEquivAevalXAddC (m : K)).toRingHom
  simpa [algEquivAevalXAddC_apply, ← comp_eq_aeval, comp_assoc, add_assoc] using hmap

/-- Over a characteristic-zero field, if an irreducible polynomial `u` divides a nonzero polynomial
`v`, there is a largest natural number `N` such that `u(X + N)` divides `v`. -/
theorem exists_max_nat_shift_dvd {u v : K[X]} (hu : Irreducible u) (hv : v ≠ 0) (h0 : u ∣ v) :
    ∃ N : ℕ, u.comp (X + C (N : K)) ∣ v ∧ ∀ m : ℕ, N < m → ¬ u.comp (X + C (m : K)) ∣ v := by
  classical
  have hu_pos : 0 < u.natDegree := natDegree_pos_of_irreducible hu
  let A : Set ℕ := {k : ℕ | u.comp (X + C (k : K)) ∣ v}
  have hcard_le : ∀ S : Finset ℕ, (∀ k ∈ S, k ∈ A) → S.card ≤ v.natDegree := by
    intro S hSA
    have hdvd : (∏ k ∈ S, u.comp (X + C (k : K))) ∣ v :=
      Finset.prod_dvd_of_coprime (fun _ _ _ _ hmn ↦ isCoprime_comp_X_add_C_shifts hu hmn)
        fun k hk ↦ hSA k hk
    have hdeg_le := natDegree_le_of_dvd hdvd hv
    have hshift_ne : ∀ k ∈ S, u.comp (X + C (k : K)) ≠ 0 := by
      intro k hk hzero
      exact hv (zero_dvd_iff.mp (hzero ▸ hSA k hk))
    have hdeg_prod : (∏ k ∈ S, u.comp (X + C (k : K))).natDegree = S.card * u.natDegree := by
      rw [natDegree_prod _ _ hshift_ne]
      simp only [natDegree_comp, natDegree_X_add_C, mul_one, Finset.sum_const, smul_eq_mul]
    have hmul_le : S.card ≤ S.card * u.natDegree := Nat.le_mul_of_pos_right S.card hu_pos
    omega
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨S, hSA, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (v.natDegree + 1)
    have hle := hcard_le S fun k hk ↦ hSA hk
    omega
  have h0A : (0 : ℕ) ∈ hfin.toFinset := by
    simpa [A] using h0
  refine ⟨hfin.toFinset.max' ⟨0, h0A⟩, ?_, ?_⟩
  · exact hfin.mem_toFinset.mp (Finset.max'_mem _ _)
  · intro m hm hmdvd
    have hle : m ≤ hfin.toFinset.max' ⟨0, h0A⟩ :=
      Finset.le_max' _ _ (hfin.mem_toFinset.mpr hmdvd)
    omega

/-- Over a characteristic-zero field, if an irreducible polynomial `u` divides a nonzero polynomial
`v`, there is a largest natural number `N` such that `u(X - N)` divides `v`. -/
theorem exists_max_nat_sub_shift_dvd {u v : K[X]} (hu : Irreducible u) (hv : v ≠ 0) (h0 : u ∣ v) :
    ∃ N : ℕ, u.comp (X - C (N : K)) ∣ v ∧ ∀ m : ℕ, N < m → ¬ u.comp (X - C (m : K)) ∣ v := by
  let σ : K[X] ≃ₐ[K] K[X] := algEquivAevalNegX
  have hu' : Irreducible (σ u) := (MulEquiv.irreducible_iff σ.toMulEquiv).mpr hu
  have hv' : σ v ≠ 0 := fun h ↦ hv (σ.injective (by simpa using h))
  have h0' : σ u ∣ σ v := _root_.map_dvd σ h0
  obtain ⟨N, hNdvd, hNmax⟩ := exists_max_nat_shift_dvd hu' hv' h0'
  have hshift : ∀ m : ℕ, (σ u).comp (X + C (m : K)) = σ (u.comp (X - C (m : K))) := by
    intro m
    simp only [σ, algEquivAevalNegX_apply, ← comp_eq_aeval, comp_assoc]
    congr 1
    simp [sub_eq_add_neg, add_comm]
  refine ⟨N, ?_, ?_⟩
  · rw [hshift N] at hNdvd
    exact (map_dvd_iff σ).mp hNdvd
  · intro m hm hmdvd
    exact hNmax m hm (by rw [hshift m]; exact _root_.map_dvd σ hmdvd)

end ShiftCoprimeCharZero

section IsShiftCoprime

section Field

variable {K : Type*} [Field K]

/-- Two polynomials `q, r : K[X]` are *shift-coprime* if `q` is coprime to every nonnegative
integer forward shift `r(X + j)` (`j : ℕ`). -/
@[expose] def IsShiftCoprime (q r : K[X]) : Prop :=
  ∀ j : ℕ, IsCoprime q (r.comp (X + C (j : K)))

/-- Definitional formula for `PaperLib.Polynomial.IsShiftCoprime`. -/
theorem isShiftCoprime_def (q r : K[X]) :
    IsShiftCoprime q r = (∀ j : ℕ, IsCoprime q (r.comp (X + C (j : K)))) :=
  rfl

/-- Equivalence characterization of `PaperLib.Polynomial.IsShiftCoprime`. -/
@[grind =]
theorem isShiftCoprime_iff (q r : K[X]) :
    IsShiftCoprime q r ↔ ∀ j : ℕ, IsCoprime q (r.comp (X + C (j : K))) :=
  Iff.rfl

/-- `1` is shift-coprime on the left to every polynomial. -/
theorem isShiftCoprime_one_left (r : K[X]) : IsShiftCoprime 1 r :=
  fun _ ↦ isCoprime_one_left

/-- Every polynomial is shift-coprime to `1` on the right. -/
theorem isShiftCoprime_one_right (q : K[X]) : IsShiftCoprime q 1 :=
  fun _ ↦ by simpa using isCoprime_one_right

/-- `0` is shift-coprime to `r` on the left if and only if `r` is a unit. -/
theorem isShiftCoprime_zero_left_iff (r : K[X]) : IsShiftCoprime 0 r ↔ IsUnit r := by
  refine ⟨fun h ↦ ?_, fun hr j ↦ ?_⟩
  · have h0 := isCoprime_zero_left.mp (h 0)
    simpa using h0
  · refine isCoprime_zero_left.mpr ?_
    simpa [algEquivAevalXAddC_apply, ← comp_eq_aeval] using
      hr.map (algEquivAevalXAddC (j : K)).toRingHom

/-- `q` is shift-coprime to `0` on the right if and only if `q` is a unit. -/
theorem isShiftCoprime_zero_right_iff (q : K[X]) : IsShiftCoprime q 0 ↔ IsUnit q := by
  refine ⟨fun h ↦ isCoprime_zero_right.mp (by simpa using h 0), fun hq j ↦ ?_⟩
  simpa using isCoprime_zero_right.mpr hq

/-- Shift-coprimality is closed under left multiplication. -/
theorem IsShiftCoprime.mul_left {q₁ q₂ r : K[X]} (h₁ : IsShiftCoprime q₁ r)
    (h₂ : IsShiftCoprime q₂ r) :
    IsShiftCoprime (q₁ * q₂) r :=
  fun j ↦ (h₁ j).mul_left (h₂ j)

/-- Shift-coprimality is closed under right multiplication. -/
theorem IsShiftCoprime.mul_right {q r₁ r₂ : K[X]} (h₁ : IsShiftCoprime q r₁)
    (h₂ : IsShiftCoprime q r₂) :
    IsShiftCoprime q (r₁ * r₂) := by
  intro j
  rw [mul_comp]
  exact (h₁ j).mul_right (h₂ j)

/-- Shift-coprimality passes to divisors on the left. -/
theorem IsShiftCoprime.of_dvd_left {q₁ q₂ r : K[X]} (hdvd : q₁ ∣ q₂)
    (h : IsShiftCoprime q₂ r) :
    IsShiftCoprime q₁ r :=
  fun j ↦ (h j).of_isCoprime_of_dvd_left hdvd

/-- Shift-coprimality passes to divisors on the right. -/
theorem IsShiftCoprime.of_dvd_right {q r₁ r₂ : K[X]} (hdvd : r₁ ∣ r₂)
    (h : IsShiftCoprime q r₂) :
    IsShiftCoprime q r₁ := by
  intro j
  have hdvd' : r₁.comp (X + C (j : K)) ∣ r₂.comp (X + C (j : K)) := by
    simpa [algEquivAevalXAddC_apply, ← comp_eq_aeval] using
      _root_.map_dvd (algEquivAevalXAddC (j : K)) hdvd
  exact (h j).of_isCoprime_of_dvd_right hdvd'

/-- Equivalent backward-shift formulation of `Polynomial.IsShiftCoprime`. -/
theorem isShiftCoprime_iff_isCoprime_sub (q r : K[X]) :
    IsShiftCoprime q r ↔ ∀ j : ℕ, IsCoprime (q.comp (X - C (j : K))) r := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · have hmap := (h j).map (algEquivAevalXAddC (-(j : K))).toRingHom
    simpa [algEquivAevalXAddC_apply, ← comp_eq_aeval, comp_assoc, sub_eq_add_neg] using hmap
  · have hmap := (h j).map (algEquivAevalXAddC (j : K)).toRingHom
    simpa [algEquivAevalXAddC_apply, ← comp_eq_aeval, comp_assoc, sub_eq_add_neg] using hmap

/-- No nonunit divisor of `q` can have a backward shift `u(X - j)` dividing `r` when `q` and
`r` are shift-coprime. -/
theorem IsShiftCoprime.not_comp_X_sub_C_dvd {q r u : K[X]} (h : IsShiftCoprime q r)
    (hu : ¬ IsUnit u) (huq : u ∣ q) (j : ℕ) :
    ¬ u.comp (X - C (j : K)) ∣ r := by
  intro hdvd
  exact hu ((h j).isUnit_of_dvd' huq ((dvd_comp_X_add_C_iff u r (j : K)).mpr hdvd))

/-- Negative benchmark witness: `(X + 1, X)` is not shift-coprime over any field, because
at `j = 1` the shifted polynomial coincides with `X + 1`. -/
theorem not_isShiftCoprime_X_add_one_X : ¬ IsShiftCoprime (X + 1 : K[X]) X := by
  intro h
  have h1 : IsCoprime (X + 1 : K[X]) (X + 1) := by
    simpa using h 1
  have hunit : IsUnit (X + 1 : K[X]) := isCoprime_self.mp h1
  have hdeg : (X + 1 : K[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  have hone : (X + 1 : K[X]).natDegree = 1 := natDegree_X_add_C 1
  omega

end Field

/-- Positive benchmark witness over characteristic-zero fields: `X - 1` and `X` are
shift-coprime, since `(X + j) - (X - 1) = j + 1 ≠ 0` is a unit for every `j : ℕ`. -/
theorem isShiftCoprime_X_sub_one_X {K : Type*} [Field K] [CharZero K] :
    IsShiftCoprime (X - 1 : K[X]) X := by
  intro j
  have hj : (j : K) + 1 ≠ 0 := by
    have : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    simpa [Nat.cast_add] using this
  refine ⟨-C (((j : K) + 1)⁻¹), C (((j : K) + 1)⁻¹), ?_⟩
  simp only [X_comp]
  have hlin : -C (((j : K) + 1)⁻¹) * (X - 1) + C (((j : K) + 1)⁻¹) * (X + C (j : K)) =
      C (((j : K) + 1)⁻¹ * ((j : K) + 1)) := by
    rw [map_mul, map_add, map_one]
    ring
  rw [hlin, inv_mul_cancel₀ hj, C_1]

end IsShiftCoprime

end PaperLib.Polynomial

/-! ### 3. Hypergeometric sequences and closure properties -/

namespace PaperLib.Seq

section Field

variable {K : Type*} [Field K]

/-- A sequence `t : ℕ → K` has rational ratio `r : K(X)` from index `k₀ : ℕ` if
`r = algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q` for some polynomials `p, q : K[X]` with
`q ≠ 0` such that for all `n ≥ k₀`, both `t n` and `q.eval (n : K)` are nonzero and
`t (n + 1) / t n = p.eval (n : K) / q.eval (n : K)`. -/
@[expose] def HasRationalRatioFrom (t : ℕ → K) (k₀ : ℕ) (r : K⟮X⟯) : Prop :=
  ∃ p q : K[X], q ≠ 0 ∧ r = algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q ∧
    ∀ n : ℕ, k₀ ≤ n → t n ≠ 0 ∧ q.eval (n : K) ≠ 0 ∧
      t (n + 1) / t n = p.eval (n : K) / q.eval (n : K)

/-- Definitional formula for `PaperLib.Seq.HasRationalRatioFrom`. -/
theorem hasRationalRatioFrom_def (t : ℕ → K) (k₀ : ℕ) (r : K⟮X⟯) :
    HasRationalRatioFrom t k₀ r =
      (∃ p q : K[X], q ≠ 0 ∧ r = algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q ∧
        ∀ n : ℕ, k₀ ≤ n → t n ≠ 0 ∧ q.eval (n : K) ≠ 0 ∧
          t (n + 1) / t n = p.eval (n : K) / q.eval (n : K)) :=
  rfl

/-- Equivalence characterization of `PaperLib.Seq.HasRationalRatioFrom`. -/
@[grind =]
theorem hasRationalRatioFrom_iff (t : ℕ → K) (k₀ : ℕ) (r : K⟮X⟯) :
    HasRationalRatioFrom t k₀ r ↔
      ∃ p q : K[X], q ≠ 0 ∧ r = algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q ∧
        ∀ n : ℕ, k₀ ≤ n → t n ≠ 0 ∧ q.eval (n : K) ≠ 0 ∧
          t (n + 1) / t n = p.eval (n : K) / q.eval (n : K) :=
  Iff.rfl

/-- Constructing a rational-ratio certificate from a polynomial recurrence
`q(n) * t (n + 1) = p(n) * t n` for `n ≥ k₀`, with nonvanishing `t n` and `q(n)`. -/
theorem hasRationalRatioFrom_of_rec {t : ℕ → K} {k₀ : ℕ} {p q : K[X]}
    (ht : ∀ n : ℕ, k₀ ≤ n → t n ≠ 0) (hq : ∀ n : ℕ, k₀ ≤ n → q.eval (n : K) ≠ 0)
    (hrec : ∀ n : ℕ, k₀ ≤ n → q.eval (n : K) * t (n + 1) = p.eval (n : K) * t n) :
    HasRationalRatioFrom t k₀ (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q) := by
  have hq0 : q ≠ 0 := fun h ↦ hq k₀ le_rfl (by simp [h])
  refine ⟨p, q, hq0, rfl, fun n hn ↦ ⟨ht n hn, hq n hn, ?_⟩⟩
  refine (div_eq_div_iff (ht n hn) (hq n hn)).mpr ?_
  rw [mul_comm (t (n + 1)) (q.eval (n : K)), hrec n hn]

/-- Constructing a rational-ratio certificate from an initial nonvanishing value `t k₀ ≠ 0`,
nonvanishing evaluations of `p` and `q` from `k₀`, and the recurrence
`q(n) * t (n + 1) = p(n) * t n`. -/
theorem hasRationalRatioFrom_of_rec_init {t : ℕ → K} {k₀ : ℕ} {p q : K[X]}
    (ht₀ : t k₀ ≠ 0) (hp : ∀ n : ℕ, k₀ ≤ n → p.eval (n : K) ≠ 0)
    (hq : ∀ n : ℕ, k₀ ≤ n → q.eval (n : K) ≠ 0)
    (hrec : ∀ n : ℕ, k₀ ≤ n → q.eval (n : K) * t (n + 1) = p.eval (n : K) * t n) :
    HasRationalRatioFrom t k₀ (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q) := by
  have ht : ∀ n : ℕ, k₀ ≤ n → t n ≠ 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ht₀
    | succ m hm ihm =>
      intro h0
      have hprod := hrec m hm
      rw [h0, mul_zero] at hprod
      exact (mul_ne_zero (hp m hm) ihm) hprod.symm
  exact hasRationalRatioFrom_of_rec ht hq hrec

/-- Every term `t n` with `k₀ ≤ n` is nonzero when `HasRationalRatioFrom t k₀ r` holds. -/
theorem HasRationalRatioFrom.ne_zero_of_le {t : ℕ → K} {k₀ n : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) (hn : k₀ ≤ n) :
    t n ≠ 0 := by
  obtain ⟨_, _, _, _, h⟩ := ht
  exact (h n hn).1

/-- Rational-ratio certificates are monotone in the starting index `k₀`. -/
theorem HasRationalRatioFrom.mono {t : ℕ → K} {k₀ k₁ : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) (hk : k₀ ≤ k₁) :
    HasRationalRatioFrom t k₁ r := by
  obtain ⟨p, q, hq, hr, h⟩ := ht
  exact ⟨p, q, hq, hr, fun n hn ↦ h n (hk.trans hn)⟩

/-- A rational-ratio certificate forces the rational function `r` to be nonzero. -/
theorem HasRationalRatioFrom.ratio_ne_zero {t : ℕ → K} {k₀ : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) :
    r ≠ 0 := by
  obtain ⟨p, q, hq, rfl, h⟩ := ht
  obtain ⟨ht0, -, heq⟩ := h k₀ le_rfl
  have ht1 : t (k₀ + 1) ≠ 0 := (h (k₀ + 1) (Nat.le_succ k₀)).1
  have hdiv : p.eval (k₀ : K) / q.eval (k₀ : K) ≠ 0 := by
    rw [← heq]
    exact div_ne_zero ht1 ht0
  have hp0 : p.eval (k₀ : K) ≠ 0 := fun hpz ↦ hdiv (by simp [hpz])
  have hp : p ≠ 0 := fun hpz ↦ hp0 (by simp [hpz])
  exact div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)

/-- The normalized denominator `r.denom` of a rational ratio never vanishes at `(n : K)` for
`k₀ ≤ n`. -/
theorem HasRationalRatioFrom.denom_eval_ne_zero {t : ℕ → K} {k₀ n : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) (hn : k₀ ≤ n) :
    r.denom.eval (n : K) ≠ 0 := by
  obtain ⟨p, q, -, rfl, h⟩ := ht
  have hdvd : (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q).denom ∣ q :=
    RatFunc.denom_div_dvd p q
  intro hzero
  exact (h n hn).2.1 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hzero)

/-- For `k₀ ≤ n`, the ratio `t (n + 1) / t n` equals the reduced quotient
`r.num.eval (n : K) / r.denom.eval (n : K)`. -/
theorem HasRationalRatioFrom.num_denom_eq {t : ℕ → K} {k₀ n : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) (hn : k₀ ≤ n) :
    t (n + 1) / t n = r.num.eval (n : K) / r.denom.eval (n : K) := by
  have hden : r.denom.eval (n : K) ≠ 0 := ht.denom_eval_ne_zero hn
  obtain ⟨p, q, hq, rfl, h⟩ := ht
  obtain ⟨-, hqn, heq⟩ := h n hn
  have hcross : (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q).num * q =
      p * (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q).denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have hev := congrArg (Polynomial.eval (n : K)) hcross
  simp only [Polynomial.eval_mul] at hev
  rw [heq]
  exact ((div_eq_div_iff hqn hden).mpr hev.symm)

/-- The normalized numerator `r.num` of a rational ratio never vanishes at `(n : K)` for
`k₀ ≤ n`. -/
theorem HasRationalRatioFrom.num_eval_ne_zero {t : ℕ → K} {k₀ n : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) (hn : k₀ ≤ n) :
    r.num.eval (n : K) ≠ 0 := by
  have hratio : t (n + 1) / t n ≠ 0 :=
    div_ne_zero (ht.ne_zero_of_le (hn.trans (Nat.le_succ n))) (ht.ne_zero_of_le hn)
  rw [ht.num_denom_eq hn] at hratio
  intro hz
  apply hratio
  simp [hz]

/-- Shifting a sequence `t` forward by `m` translates its rational ratio by
`TauCeti.RatFunc.translationAut` and lowers the starting index from `k₀` to `k₀ - m`. -/
theorem HasRationalRatioFrom.shift {t : ℕ → K} {k₀ : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) (m : ℕ) :
    HasRationalRatioFrom (fun n ↦ t (n + m)) (k₀ - m)
      (TauCeti.RatFunc.translationAut (m : K) r) := by
  obtain ⟨p, q, _, rfl, h⟩ := ht
  refine ⟨p.comp (Polynomial.X + Polynomial.C (m : K)),
    q.comp (Polynomial.X + Polynomial.C (m : K)), ?_, ?_, fun n hn ↦ ?_⟩
  · intro hq0
    have hq_eval := congrArg (Polynomial.eval ((k₀ - m : ℕ) : K)) hq0
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_zero, ← Nat.cast_add] at hq_eval
    exact (h ((k₀ - m) + m) (by omega)).2.1 hq_eval
  · rw [map_div₀, RatFunc.translationAut_algebraMap, RatFunc.translationAut_algebraMap]
  · obtain ⟨htn, hqn, heq⟩ := h (n + m) (by omega)
    refine ⟨htn, by simpa [Polynomial.eval_comp, Nat.cast_add] using hqn, ?_⟩
    have heq' : t (n + 1 + m) / t (n + m) =
        p.eval ((n + m : ℕ) : K) / q.eval ((n + m : ℕ) : K) := by
      simpa [add_right_comm n 1 m] using heq
    simpa [Polynomial.eval_comp, Nat.cast_add] using heq'

/-- Multiplying a sequence by a nonzero constant preserves its rational-ratio certificate. -/
theorem HasRationalRatioFrom.const_mul {t : ℕ → K} {k₀ : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) {c : K} (hc : c ≠ 0) :
    HasRationalRatioFrom (fun n ↦ c * t n) k₀ r := by
  obtain ⟨p, q, hq, rfl, h⟩ := ht
  refine ⟨p, q, hq, rfl, fun n hn ↦ ?_⟩
  obtain ⟨htn, hqn, heq⟩ := h n hn
  exact ⟨mul_ne_zero hc htn, hqn, by rw [mul_div_mul_left _ _ hc, heq]⟩

/-- Termwise product of two sequences with rational ratios `r₁` and `r₂` has rational ratio
`r₁ * r₂` from `max k₁ k₂`. -/
theorem HasRationalRatioFrom.mul {t₁ t₂ : ℕ → K} {k₁ k₂ : ℕ} {r₁ r₂ : K⟮X⟯}
    (h₁ : HasRationalRatioFrom t₁ k₁ r₁) (h₂ : HasRationalRatioFrom t₂ k₂ r₂) :
    HasRationalRatioFrom (fun n ↦ t₁ n * t₂ n) (max k₁ k₂) (r₁ * r₂) := by
  obtain ⟨p₁, q₁, hq₁, rfl, ht₁⟩ := h₁
  obtain ⟨p₂, q₂, hq₂, rfl, ht₂⟩ := h₂
  refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by rw [map_mul, map_mul, div_mul_div_comm],
    fun n hn ↦ ?_⟩
  obtain ⟨hn₁, hqn₁, heq₁⟩ := ht₁ n ((le_max_left k₁ k₂).trans hn)
  obtain ⟨hn₂, hqn₂, heq₂⟩ := ht₂ n ((le_max_right k₁ k₂).trans hn)
  refine ⟨mul_ne_zero hn₁ hn₂, by simpa using mul_ne_zero hqn₁ hqn₂, ?_⟩
  simp only [Polynomial.eval_mul]
  rw [← div_mul_div_comm, heq₁, heq₂, div_mul_div_comm]

/-- Termwise reciprocal of a sequence with rational ratio `r` has rational ratio `r⁻¹` from the
same starting index `k₀`. -/
theorem HasRationalRatioFrom.inv {t : ℕ → K} {k₀ : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) :
    HasRationalRatioFrom (fun n ↦ (t n)⁻¹) k₀ r⁻¹ := by
  obtain ⟨p, q, _, rfl, h⟩ := ht
  have hp0 : ∀ n : ℕ, k₀ ≤ n → p.eval (n : K) ≠ 0 := by
    intro n hn hpz
    obtain ⟨htn, _, heq⟩ := h n hn
    have hdiv := div_ne_zero (h (n + 1) (hn.trans (Nat.le_succ n))).1 htn
    rw [heq, hpz, zero_div] at hdiv
    exact hdiv rfl
  refine ⟨q, p, fun hpz ↦ hp0 k₀ le_rfl (by simp [hpz]), inv_div _ _, fun n hn ↦ ?_⟩
  obtain ⟨htn, _, heq⟩ := h n hn
  refine ⟨inv_ne_zero htn, hp0 n hn, ?_⟩
  dsimp only
  rw [← inv_div (p.eval (n : K)) (q.eval (n : K)), ← heq, inv_div, div_eq_mul_inv, inv_inv,
    mul_comm, ← div_eq_mul_inv]

/-- Termwise quotient of two sequences with rational ratios `r₁` and `r₂` has rational ratio
`r₁ / r₂` from `max k₁ k₂`. -/
theorem HasRationalRatioFrom.div {t₁ t₂ : ℕ → K} {k₁ k₂ : ℕ} {r₁ r₂ : K⟮X⟯}
    (h₁ : HasRationalRatioFrom t₁ k₁ r₁) (h₂ : HasRationalRatioFrom t₂ k₂ r₂) :
    HasRationalRatioFrom (fun n ↦ t₁ n / t₂ n) (max k₁ k₂) (r₁ / r₂) := by
  simpa only [div_eq_mul_inv] using h₁.mul h₂.inv

/-- Congruence from `k₀`: a sequence agreeing with `t₁` for all `n ≥ k₀` inherits its
rational-ratio certificate. -/
theorem HasRationalRatioFrom.congr_from {t₁ t₂ : ℕ → K} {k₀ : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t₁ k₀ r) (heq : ∀ n : ℕ, k₀ ≤ n → t₁ n = t₂ n) :
    HasRationalRatioFrom t₂ k₀ r := by
  obtain ⟨p, q, hq, rfl, h⟩ := ht
  refine ⟨p, q, hq, rfl, fun n hn ↦ ?_⟩
  obtain ⟨htn, hqn, hr⟩ := h n hn
  exact ⟨heq n hn ▸ htn, hqn, heq (n + 1) (hn.trans (Nat.le_succ n)) ▸ heq n hn ▸ hr⟩

/-- Backward difference closure on rational-ratio certificates: if `t` has rational ratio `r`
from `k₀` and `t n ≠ t (n - 1)` for all `n ≥ N`, then `n ↦ t n - t (n - 1)` has rational ratio
`translationAut (-1) r * (r - 1) / (translationAut (-1) r - 1)` from `max (k₀ + 1) N`. -/
theorem HasRationalRatioFrom.diff_sub_prev {t : ℕ → K} {k₀ N : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) (hne : ∀ n : ℕ, N ≤ n → t n ≠ t (n - 1)) :
    HasRationalRatioFrom (fun n ↦ t n - t (n - 1)) (max (k₀ + 1) N)
      (TauCeti.RatFunc.translationAut (-1 : K) r * (r - 1) /
        (TauCeti.RatFunc.translationAut (-1 : K) r - 1)) := by
  obtain ⟨p, q, hq0, rfl, h⟩ := ht
  let pPrev : K[X] := p.comp (Polynomial.X - 1)
  let qPrev : K[X] := q.comp (Polynomial.X - 1)
  let P : K[X] := pPrev * (p - q)
  let Q : K[X] := q * (pPrev - qPrev)
  have hcast_prev : ∀ n : ℕ, 1 ≤ n → ((n - 1 : ℕ) : K) = (n : K) - 1 := fun n hn ↦ by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hpq_prev_ne : ∀ n : ℕ, max (k₀ + 1) N ≤ n →
      pPrev.eval (n : K) - qPrev.eval (n : K) ≠ 0 := by
    intro n hn
    have hk1 : k₀ + 1 ≤ n := (le_max_left _ _).trans hn
    have hN : N ≤ n := (le_max_right _ _).trans hn
    obtain ⟨ht_prev, hq_prev, heq_prev⟩ := h (n - 1) (by omega)
    rw [show (n - 1) + 1 = n by omega] at heq_prev
    simp only [pPrev, qPrev, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, ← hcast_prev n (by omega)]
    intro hdiff
    rw [sub_eq_zero.mp hdiff, div_self hq_prev] at heq_prev
    exact hne n hN ((div_eq_one_iff_eq ht_prev).mp heq_prev)
  have hQ_eval : ∀ n : ℕ, max (k₀ + 1) N ≤ n → Q.eval (n : K) ≠ 0 := fun n hn ↦ by
    have hmax : k₀ + 1 ≤ max (k₀ + 1) N := le_max_left _ _
    simpa [Q, Polynomial.eval_mul, Polynomial.eval_sub] using
      mul_ne_zero (h n (by omega)).2.1 (hpq_prev_ne n hn)
  have hQ0 : Q ≠ 0 := fun h0 ↦ hQ_eval (max (k₀ + 1) N) le_rfl (by simp [h0])
  have hrat : TauCeti.RatFunc.translationAut (-1 : K)
      (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q) *
        (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q - 1) /
      (TauCeti.RatFunc.translationAut (-1 : K)
        (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q) - 1) =
      algebraMap K[X] K⟮X⟯ P / algebraMap K[X] K⟮X⟯ Q := by
    have htr : TauCeti.RatFunc.translationAut (-1 : K)
        (algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q) =
        algebraMap K[X] K⟮X⟯ pPrev / algebraMap K[X] K⟮X⟯ qPrev := by
      rw [map_div₀, RatFunc.translationAut_algebraMap, RatFunc.translationAut_algebraMap]
      simp only [pPrev, qPrev, map_neg, Polynomial.C_1, ← sub_eq_add_neg]
    have hqPrev0 : qPrev ≠ 0 := fun h0 ↦ by
      have h0' := congrArg (Polynomial.eval ((max (k₀ + 1) N : ℕ) : K)) h0
      have hmax : k₀ + 1 ≤ max (k₀ + 1) N := le_max_left _ _
      simp only [qPrev, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_zero, ← hcast_prev (max (k₀ + 1) N) (by omega)] at h0'
      exact (h (max (k₀ + 1) N - 1) (by omega)).2.1 h0'
    have hdiff0 : pPrev - qPrev ≠ 0 := fun h0 ↦ hpq_prev_ne (max (k₀ + 1) N) le_rfl
      (by simpa using congrArg (Polynomial.eval ((max (k₀ + 1) N : ℕ) : K)) h0)
    have hq_rf : algebraMap K[X] K⟮X⟯ q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
    have hqPrev_rf : algebraMap K[X] K⟮X⟯ qPrev ≠ 0 := RatFunc.algebraMap_ne_zero hqPrev0
    have : algebraMap K[X] K⟮X⟯ pPrev / algebraMap K[X] K⟮X⟯ qPrev - 1 ≠ 0 := by
      rw [div_sub_one hqPrev_rf, div_ne_zero_iff, ← map_sub]
      exact ⟨RatFunc.algebraMap_ne_zero hdiff0, hqPrev_rf⟩
    rw [htr]
    simp only [P, Q, map_mul, map_sub]
    field_simp
  rw [hrat]
  refine ⟨P, Q, hQ0, rfl, fun n hn ↦ ?_⟩
  have hk1 : k₀ + 1 ≤ n := (le_max_left _ _).trans hn
  have hN : N ≤ n := (le_max_right _ _).trans hn
  obtain ⟨ht_prev, hq_prev, heq_prev⟩ := h (n - 1) (by omega)
  obtain ⟨htn, hqn, heq⟩ := h n (by omega)
  rw [show (n - 1) + 1 = n by omega] at heq_prev
  have hrec_prev : q.eval ((n - 1 : ℕ) : K) * t n = p.eval ((n - 1 : ℕ) : K) * t (n - 1) :=
    (div_eq_div_iff ht_prev hq_prev).mp heq_prev |>.symm.trans (mul_comm _ _) |>.symm
  have hrec_n : q.eval (n : K) * t (n + 1) = p.eval (n : K) * t n :=
    (div_eq_div_iff htn hqn).mp heq |>.symm.trans (mul_comm _ _) |>.symm
  have hd_ne : t n - t (n - 1) ≠ 0 := sub_ne_zero.mpr (hne n hN)
  refine ⟨hd_ne, hQ_eval n hn, ?_⟩
  dsimp only
  rw [show t (n + 1) - t ((n + 1) - 1) = t (n + 1) - t n by simp]
  refine (div_eq_div_iff hd_ne (hQ_eval n hn)).mpr ?_
  have hsub_eval : pPrev.eval (n : K) = p.eval ((n - 1 : ℕ) : K) ∧
      qPrev.eval (n : K) = q.eval ((n - 1 : ℕ) : K) := by
    simp [pPrev, qPrev, Polynomial.eval_comp, hcast_prev n (by omega)]
  simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_sub, hsub_eval.1, hsub_eval.2]
  linear_combination
    (p.eval ((n - 1 : ℕ) : K) - q.eval ((n - 1 : ℕ) : K)) * hrec_n -
      (p.eval (n : K) - q.eval (n : K)) * hrec_prev

/-- A sequence `t : ℕ → K` is *hypergeometric from `k₀`* if it has some rational ratio
`r : K(X)` from index `k₀`. -/
@[expose] def IsHypergeometricFrom (t : ℕ → K) (k₀ : ℕ) : Prop :=
  ∃ r : K⟮X⟯, HasRationalRatioFrom t k₀ r

/-- Definitional formula for `PaperLib.Seq.IsHypergeometricFrom`. -/
theorem isHypergeometricFrom_def (t : ℕ → K) (k₀ : ℕ) :
    IsHypergeometricFrom t k₀ = (∃ r : K⟮X⟯, HasRationalRatioFrom t k₀ r) :=
  rfl

/-- Equivalence characterization of `PaperLib.Seq.IsHypergeometricFrom`. -/
@[grind =]
theorem isHypergeometricFrom_iff (t : ℕ → K) (k₀ : ℕ) :
    IsHypergeometricFrom t k₀ ↔ ∃ r : K⟮X⟯, HasRationalRatioFrom t k₀ r :=
  Iff.rfl

/-- A sequence `t : ℕ → K` is *hypergeometric* if it is hypergeometric from some index `k₀ : ℕ`. -/
@[expose] def IsHypergeometric (t : ℕ → K) : Prop :=
  ∃ k₀ : ℕ, IsHypergeometricFrom t k₀

/-- Definitional formula for `PaperLib.Seq.IsHypergeometric`. -/
theorem isHypergeometric_def (t : ℕ → K) :
    IsHypergeometric t = (∃ k₀ : ℕ, IsHypergeometricFrom t k₀) :=
  rfl

/-- Equivalence characterization of `PaperLib.Seq.IsHypergeometric`. -/
@[grind =]
theorem isHypergeometric_iff (t : ℕ → K) :
    IsHypergeometric t ↔ ∃ k₀ : ℕ, IsHypergeometricFrom t k₀ :=
  Iff.rfl

/-- Every rational-ratio certificate `HasRationalRatioFrom t k₀ r` witnesses
`IsHypergeometricFrom t k₀`. -/
theorem HasRationalRatioFrom.isHypergeometricFrom {t : ℕ → K} {k₀ : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) :
    IsHypergeometricFrom t k₀ :=
  ⟨r, ht⟩

/-- Every rational-ratio certificate `HasRationalRatioFrom t k₀ r` witnesses
`IsHypergeometric t`. -/
theorem HasRationalRatioFrom.isHypergeometric {t : ℕ → K} {k₀ : ℕ} {r : K⟮X⟯}
    (ht : HasRationalRatioFrom t k₀ r) :
    IsHypergeometric t :=
  ⟨k₀, r, ht⟩

/-- Being hypergeometric from `k₀` implies being hypergeometric. -/
theorem IsHypergeometricFrom.isHypergeometric {t : ℕ → K} {k₀ : ℕ}
    (ht : IsHypergeometricFrom t k₀) :
    IsHypergeometric t :=
  ⟨k₀, ht⟩

/-- `IsHypergeometricFrom` is monotone in the starting index `k₀`. -/
theorem IsHypergeometricFrom.mono {t : ℕ → K} {k₀ k₁ : ℕ} (ht : IsHypergeometricFrom t k₀)
    (hk : k₀ ≤ k₁) :
    IsHypergeometricFrom t k₁ := by
  obtain ⟨r, hr⟩ := ht
  exact ⟨r, hr.mono hk⟩

/-- Any nonzero constant sequence has rational ratio `1` from index `0`. -/
theorem hasRationalRatioFrom_const {c : K} (hc : c ≠ 0) :
    HasRationalRatioFrom (fun _ : ℕ ↦ c) 0 1 := by
  refine ⟨1, 1, one_ne_zero, by simp, fun n _ ↦ ⟨hc, by simp, div_self hc |>.trans ?_⟩⟩
  simp

/-- Every nonzero constant sequence is hypergeometric. -/
theorem IsHypergeometric.const {c : K} (hc : c ≠ 0) : IsHypergeometric (fun _ : ℕ ↦ c) :=
  (hasRationalRatioFrom_const hc).isHypergeometric

/-- Scaling a hypergeometric sequence by a nonzero constant yields a hypergeometric sequence. -/
theorem IsHypergeometric.const_mul {t : ℕ → K} (ht : IsHypergeometric t) {c : K} (hc : c ≠ 0) :
    IsHypergeometric (fun n ↦ c * t n) := by
  obtain ⟨k₀, r, hr⟩ := ht
  exact (hr.const_mul hc).isHypergeometric

/-- Termwise product of two hypergeometric sequences is hypergeometric. -/
theorem IsHypergeometric.mul {t₁ t₂ : ℕ → K} (h₁ : IsHypergeometric t₁)
    (h₂ : IsHypergeometric t₂) :
    IsHypergeometric (fun n ↦ t₁ n * t₂ n) := by
  obtain ⟨k₁, r₁, hr₁⟩ := h₁
  obtain ⟨k₂, r₂, hr₂⟩ := h₂
  exact (hr₁.mul hr₂).isHypergeometric

/-- Termwise reciprocal of a hypergeometric sequence is hypergeometric. -/
theorem IsHypergeometric.inv {t : ℕ → K} (ht : IsHypergeometric t) :
    IsHypergeometric (fun n ↦ (t n)⁻¹) := by
  obtain ⟨k₀, r, hr⟩ := ht
  exact hr.inv.isHypergeometric

/-- Termwise quotient of two hypergeometric sequences is hypergeometric. -/
theorem IsHypergeometric.div {t₁ t₂ : ℕ → K} (h₁ : IsHypergeometric t₁)
    (h₂ : IsHypergeometric t₂) :
    IsHypergeometric (fun n ↦ t₁ n / t₂ n) := by
  obtain ⟨k₁, r₁, hr₁⟩ := h₁
  obtain ⟨k₂, r₂, hr₂⟩ := h₂
  exact (hr₁.div hr₂).isHypergeometric

/-- Shifting a hypergeometric sequence by `m : ℕ` yields a hypergeometric sequence. -/
theorem IsHypergeometric.shift {t : ℕ → K} (ht : IsHypergeometric t) (m : ℕ) :
    IsHypergeometric (fun n ↦ t (n + m)) := by
  obtain ⟨k₀, r, hr⟩ := ht
  exact (hr.shift m).isHypergeometric

/-- Any sequence eventually equal to a hypergeometric sequence is hypergeometric. -/
theorem IsHypergeometric.congr_eventually {t₁ t₂ : ℕ → K} (ht : IsHypergeometric t₁)
    (heq : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → t₁ n = t₂ n) :
    IsHypergeometric t₂ := by
  obtain ⟨k₀, r, hr⟩ := ht
  obtain ⟨N, hN⟩ := heq
  exact ((hr.mono (le_max_left k₀ N)).congr_from
    (fun n hn ↦ hN n ((le_max_right k₀ N).trans hn))).isHypergeometric

/-- Backward difference closure: if `t` is hypergeometric and `t n ≠ t (n - 1)` eventually, then
`fun n ↦ t n - t (n - 1)` is hypergeometric. -/
theorem IsHypergeometric.diff_sub_prev {t : ℕ → K} (ht : IsHypergeometric t)
    (hne : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → t n ≠ t (n - 1)) :
    IsHypergeometric (fun n ↦ t n - t (n - 1)) := by
  obtain ⟨k₀, r, hr⟩ := ht
  obtain ⟨N, hN⟩ := hne
  exact (hr.diff_sub_prev hN).isHypergeometric

/-- Positive benchmark witness: every nonzero geometric sequence `n ↦ c ^ n` is hypergeometric. -/
theorem isHypergeometric_geom {c : K} (hc : c ≠ 0) : IsHypergeometric (fun n : ℕ ↦ c ^ n) := by
  refine ⟨0, RatFunc.C c, Polynomial.C c, 1, one_ne_zero, by simp, fun n _ ↦ ?_⟩
  refine ⟨pow_ne_zero n hc, by simp, ?_⟩
  dsimp only
  rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero n hc)]
  simp

/-- Negative benchmark witness: the identically zero sequence is not hypergeometric. -/
theorem not_isHypergeometric_zero : ¬ IsHypergeometric (0 : ℕ → K) := by
  rintro ⟨k₀, r, hr⟩
  exact hr.ne_zero_of_le (le_refl k₀) rfl

end Field

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field, the rational ratio of a hypergeometric sequence `t` is
uniquely determined even across certificates with different starting indices. -/
theorem HasRationalRatioFrom.unique {t : ℕ → K} {k₁ k₂ : ℕ} {r₁ r₂ : K⟮X⟯}
    (h₁ : HasRationalRatioFrom t k₁ r₁) (h₂ : HasRationalRatioFrom t k₂ r₂) :
    r₁ = r₂ := by
  refine RatFunc.eq_of_eventually_nat_eval_eq ⟨max k₁ k₂, fun n hn ↦ ?_⟩
  rw [← h₁.num_denom_eq ((le_max_left k₁ k₂).trans hn),
    ← h₂.num_denom_eq ((le_max_right k₁ k₂).trans hn)]

/-- Over a characteristic-zero field, if `t` is hypergeometric and not eventually constant, then
its backward difference `fun n ↦ t n - t (n - 1)` is hypergeometric. -/
theorem IsHypergeometric.diff_sub_prev_of_not_eventually_eq {t : ℕ → K} (ht : IsHypergeometric t)
    (hne : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → t (n + 1) = t n) :
    IsHypergeometric (fun n ↦ t n - t (n - 1)) := by
  obtain ⟨k₀, r, hr⟩ := ht
  obtain ⟨p, q, hq0, rfl, h⟩ := hr
  have hpq : p - q ≠ 0 := by
    intro h0
    have hp_eq : p = q := sub_eq_zero.mp h0
    refine hne ⟨k₀, fun n hn ↦ ?_⟩
    obtain ⟨htn, hqn, heq⟩ := h n hn
    rw [hp_eq, div_self hqn] at heq
    exact (div_eq_one_iff_eq htn).mp heq
  have hfin_roots : {x : K | (p - q).IsRoot x}.Finite :=
    Polynomial.finite_setOfPred_isRoot hpq
  have hfin_nat : {m : ℕ | (p - q).IsRoot (m : K)}.Finite :=
    hfin_roots.preimage Nat.cast_injective.injOn
  obtain ⟨M, hM⟩ := hfin_nat.bddAbove
  refine IsHypergeometric.diff_sub_prev ⟨k₀, algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ q,
    p, q, hq0, rfl, h⟩ ⟨max (k₀ + 1) (M + 2), fun n hn heq ↦ ?_⟩
  have hleft : k₀ + 1 ≤ n := (le_max_left _ _).trans hn
  have hright : M + 2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨ht_prev, hq_prev, heq_prev⟩ := h (n - 1) (by omega)
  rw [show (n - 1) + 1 = n by omega, heq, div_self ht_prev] at heq_prev
  have hpq_zero : (p - q).IsRoot ((n - 1 : ℕ) : K) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub,
      sub_eq_zero.mpr ((div_eq_one_iff_eq hq_prev).mp heq_prev.symm)]
  exact absurd (hM hpq_zero) (Nat.not_le_of_gt (by omega))

/-- Positive benchmark witness over characteristic-zero fields: the factorial sequence
`n ↦ (n! : K)` is hypergeometric with rational ratio `X + 1`. -/
theorem isHypergeometric_factorial : IsHypergeometric (fun n : ℕ ↦ (n.factorial : K)) := by
  refine ⟨0, RatFunc.X + 1, ?_⟩
  have hrat : (RatFunc.X + 1 : K⟮X⟯) =
      algebraMap K[X] K⟮X⟯ (Polynomial.X + 1) / algebraMap K[X] K⟮X⟯ 1 := by
    simp
  rw [hrat]
  refine hasRationalRatioFrom_of_rec
    (fun n _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (fun _ _ ↦ by simp) (fun n _ ↦ ?_)
  simp [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]

end CharZero

end PaperLib.Seq
