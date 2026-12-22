module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.Polynomial.HasseWronskian

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.LinearAlgebra.Matrix.Polynomial
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Hasse Wronskian Criterion in Arbitrary Characteristic

This module extends `TauCeti.RingTheory.Polynomial.HasseWronskian` (`Polynomial.hasseWronskian`)
with algebraic transformation, degree, and divisibility properties over arbitrary commutative rings,
and proves the positive-characteristic Hasse Wronskian criterion for linear independence of
polynomials of degree strictly less than the field characteristic (Guruswami–Kopparty; Muir).

All theorems are proved under standard Lean axioms.

## Main results

* `Polynomial.hasseWronskian_linearComb`: transforming a polynomial family by an `m × m` scalar
  matrix `A` scales the Hasse Wronskian by `C A.det`.
* `Polynomial.natDegree_hasseWronskian_le_sub`,
  `Polynomial.natDegree_hasseWronskian_le_of_degreeLT`: degree upper bounds for the Hasse
  Wronskian, complementing `Polynomial.natDegree_hasseWronskian_le` from `TauCeti`.
* `Polynomial.prod_dvd_hasseWronskian`, `Polynomial.pow_X_sub_C_dvd_hasseWronskian`: columnwise
  divisibility of all Hasse derivatives transfers to the Hasse Wronskian.
* `Polynomial.hasseWronskian_ne_zero_of_injective_natDegree_of_lt_ringChar`: over an integral
  domain `R`, nonzero polynomials of pairwise distinct degrees all strictly below `ringChar R`
  (or in characteristic zero) have nonzero Hasse Wronskian.
* `Polynomial.hasseWronskian_ne_zero_of_linearIndependent_of_lt_ringChar`,
  `Polynomial.linearIndependent_iff_hasseWronskian_ne_zero_of_lt_ringChar`,
  `Polynomial.hasseWronskian_ne_zero_of_linearIndependent_of_degreeLT`,
  `Polynomial.linearIndependent_iff_hasseWronskian_ne_zero_of_degreeLT`,
  `Polynomial.linearIndependent_iff_hasseWronskian_ne_zero_zmod`: over a field `K` with
  `ringChar K = 0 ∨ k ≤ ringChar K`, a family in `Polynomial.degreeLT K k` is linearly independent
  if and only if its Hasse Wronskian is nonzero.
* `Polynomial.hasseWronskian_zmod3_example`, `Polynomial.hasseWronskian_zmod2_counterexample`:
  sharpness witnesses at `k = p = 3` (`1, X, X ^ 2` over `ZMod 3`) and `k = 3 > 2 = p`
  (`1, X ^ 2` over `ZMod 2`, linearly independent with vanishing Hasse Wronskian).

## References

* V. Guruswami and S. Kopparty, *Explicit subspace designs*, Combinatorica **36** (2016),
  161–185.
* F. K. Schmidt, *Die Wronskische Determinante in beliebigen differenzierbaren Funktionenkörpern*,
  Math. Z. **45** (1939), 62–74.
* T. Muir, *A Treatise on the Theory of Determinants*, revised and enlarged by W. H. Metzler,
  Longmans, Green and Co., 1933.
* Yeyuan Chen, Zihan Zhang, *Explicit Folded Reed-Solomon and Multiplicity Codes Achieve Relaxed
  Generalized Singleton Bounds*, arXiv:2408.15925 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open Matrix Finset

section AlgebraicAPI

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Forming scalar linear combinations of a family of polynomials via an `m × m` matrix `A`
multiplies the Hasse Wronskian by `C A.det`. -/
theorem hasseWronskian_linearComb (A : Matrix (Fin m) (Fin m) R) (f : Fin m → R[X]) :
    hasseWronskian (fun j ↦ ∑ r, A r j • f r) = C A.det * hasseWronskian f :=
  hasseWronskian_sum_smul A f

/-- Sharp degree upper bound for the Hasse Wronskian over any commutative ring:
`(hasseWronskian f).natDegree ≤ (∑ j, (f j).natDegree) - ∑ k : Fin m, (k : ℕ)`. -/
theorem natDegree_hasseWronskian_le_sub (f : Fin m → R[X]) :
    (hasseWronskian f).natDegree ≤ (∑ j, (f j).natDegree) - ∑ k : Fin m, (k : ℕ) := by
  rw [hasseWronskian_def, det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have hsign (p : R[X]) : (Equiv.Perm.sign σ • p).natDegree = p.natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, natDegree_neg]
  rw [hsign]
  by_cases hlt : ∃ j : Fin m, (f j).natDegree < (σ j : ℕ)
  · obtain ⟨j, hj⟩ := hlt
    have hzero : ∏ i : Fin m, (of fun k l : Fin m ↦ hasseDeriv (k : ℕ) (f l)) (σ i) i = 0 :=
      prod_eq_zero (mem_univ j) (by simpa using hasseDeriv_eq_zero_of_lt_natDegree (f j) (σ j) hj)
    rw [hzero, natDegree_zero]
    exact Nat.zero_le _
  · push Not at hlt
    have hle :
        (∏ i : Fin m, (of fun k l : Fin m ↦ hasseDeriv (k : ℕ) (f l)) (σ i) i).natDegree ≤
          ∑ i : Fin m, ((f i).natDegree - (σ i : ℕ)) :=
      (natDegree_prod_le _ _).trans <|
        sum_le_sum fun i _ ↦ by simpa using natDegree_hasseDeriv_le (f i) (σ i)
    refine hle.trans_eq ?_
    refine Nat.eq_sub_of_add_eq ?_
    have hperm : ∑ i : Fin m, (σ i : ℕ) = ∑ k : Fin m, (k : ℕ) :=
      Equiv.sum_comp σ fun k : Fin m ↦ (k : ℕ)
    rw [← hperm, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hlt i)

/-- For a family of `m` polynomials in `Polynomial.degreeLT R k`, the Hasse Wronskian has degree
at most `m * (k - 1)`. -/
theorem natDegree_hasseWronskian_le_of_degreeLT {k : ℕ} (f : Fin m → Polynomial.degreeLT R k) :
    (hasseWronskian (fun j ↦ (f j : R[X]))).natDegree ≤ m * (k - 1) := by
  refine (natDegree_hasseWronskian_le _).trans ?_
  calc
    ∑ j : Fin m, (f j : R[X]).natDegree ≤ ∑ _ : Fin m, (k - 1) := by
      refine sum_le_sum fun j _ ↦ ?_
      rcases eq_or_ne (f j : R[X]) 0 with h0 | h0
      · simp [h0]
      · exact Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp
          (f j).property))
    _ = m * (k - 1) := by simp

/-- If every Hasse derivative of order `< m` of `f j` (for `j ∈ s`) is divisible by `q j`, then
`∏ j ∈ s, q j` divides `hasseWronskian f`. -/
theorem prod_dvd_hasseWronskian {f : Fin m → R[X]} {s : Finset (Fin m)} {q : Fin m → R[X]}
    (hf : ∀ j ∈ s, ∀ i : Fin m, q j ∣ hasseDeriv (i : ℕ) (f j)) :
    (∏ j ∈ s, q j) ∣ hasseWronskian f := by
  rw [hasseWronskian_def, det_apply]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  have hsub :
      (∏ j ∈ s, (of fun k l : Fin m ↦ hasseDeriv (k : ℕ) (f l)) (σ j) j) ∣
        ∏ j : Fin m, (of fun k l : Fin m ↦ hasseDeriv (k : ℕ) (f l)) (σ j) j :=
    Finset.prod_dvd_prod_of_subset s univ _ (subset_univ s)
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun j hj ↦ by simpa using hf j hj (σ j)).trans hsub

/-- If `(X - C α) ^ d` divides `hasseDeriv i (f j)` for all `j ∈ s` and all `i : Fin m`, then
`(X - C α) ^ (d * s.card)` divides `hasseWronskian f`. -/
theorem pow_X_sub_C_dvd_hasseWronskian {f : Fin m → R[X]} {s : Finset (Fin m)} {α : R} {d : ℕ}
    (hf : ∀ j ∈ s, ∀ i : Fin m, (X - C α) ^ d ∣ hasseDeriv (i : ℕ) (f j)) :
    (X - C α) ^ (d * s.card) ∣ hasseWronskian f := by
  have hdvd := prod_dvd_hasseWronskian (q := fun _ ↦ (X - C α) ^ d) hf
  simpa [Finset.prod_const, ← pow_mul] using hdvd

end AlgebraicAPI

section PositiveCharCriterion

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Over an integral domain `R`, a family of nonzero polynomials with pairwise distinct degrees
all strictly less than `ringChar R` (or in characteristic zero) has nonzero Hasse Wronskian. -/
theorem hasseWronskian_ne_zero_of_injective_natDegree_of_lt_ringChar [IsDomain R]
    {g : Fin m → R[X]} (hg : ∀ l, g l ≠ 0)
    (hinj : Function.Injective fun l ↦ (g l).natDegree)
    (hchar : ringChar R = 0 ∨ ∀ l, (g l).natDegree < ringChar R) :
    hasseWronskian g ≠ 0 := by
  have hcoeff (k : ℕ) (p : R[X]) (n : ℕ) :
      (X ^ k * hasseDeriv k p).coeff n = (n.choose k : R) * p.coeff n := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [hasseDeriv_coeff, Nat.sub_add_cancel h]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  let B : Matrix (Fin m) (Fin m) R[X] := of fun k l ↦ X ^ (k : ℕ) * hasseDeriv k (g l)
  have hdeg (k l : Fin m) : (B k l).natDegree ≤ (g l).natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      simp [B, hcoeff, coeff_eq_zero_of_natDegree_lt hn]
  have hcast_inj : Function.Injective fun l : Fin m ↦ ((g l).natDegree : R) := by
    rcases hchar with h0 | hlt
    · have : CharZero R := (CharP.ringChar_zero_iff_CharZero R).mp h0
      exact Nat.cast_injective.comp hinj
    · intro l₁ l₂ h
      have hmod := (CharP.cast_eq_iff_mod_eq R (ringChar R)).mp h
      rw [Nat.mod_eq_of_lt (hlt l₁), Nat.mod_eq_of_lt (hlt l₂)] at hmod
      exact hinj hmod
  have hV :
      (of fun k l : Fin m ↦ (descPochhammer R k).eval ((g l).natDegree : R)).det ≠ 0 :=
    TauCeti.det_descPochhammer_eval_ne_zero hcast_inj
  have hchoose_det :
      (of fun k l : Fin m ↦ ((g l).natDegree.choose k : R)).det ≠ 0 := by
    have hmul :
        (∏ k : Fin m, ((k : ℕ).factorial : R)) *
            (of fun k l : Fin m ↦ ((g l).natDegree.choose k : R)).det =
          (of fun k l : Fin m ↦ (descPochhammer R k).eval ((g l).natDegree : R)).det := by
      rw [← det_mul_column]
      congr 1
      ext1 k l
      simp only [of_apply, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    exact right_ne_zero_of_mul (hmul.symm ▸ hV)
  have htop : B.det.coeff (∑ l, (g l).natDegree) ≠ 0 := by
    rw [coeff_det_sum_eq_of_natDegree_le B _ hdeg]
    convert mul_ne_zero (prod_ne_zero_iff.mpr fun l _ ↦ leadingCoeff_ne_zero.mpr (hg l))
      hchoose_det
    rw [← det_mul_row]
    congr 1
    ext1 k l
    simp [B, hcoeff, mul_comm]
  have hB : B.det = (∏ k : Fin m, X ^ (k : ℕ)) * hasseWronskian g := by
    rw [hasseWronskian_def, ← det_mul_column]
    simp [B]
  intro hW
  exact htop (by rw [hB, hW, mul_zero, coeff_zero])

/-- Over a field `K`, a linearly independent family of polynomials whose degrees are all strictly
less than `ringChar K` (or in characteristic zero) has nonzero Hasse Wronskian. -/
theorem hasseWronskian_ne_zero_of_linearIndependent_of_lt_ringChar {K : Type*} [Field K]
    {g : Fin m → K[X]} (hg : LinearIndependent K g)
    (hchar : ringChar K = 0 ∨ ∀ l, (g l).natDegree < ringChar K) :
    hasseWronskian g ≠ 0 := by
  induction hN : ∑ l, (g l).natDegree using Nat.strong_induction_on generalizing g with
  | _ N ih =>
  by_cases hinj : Function.Injective fun l ↦ (g l).natDegree
  · exact hasseWronskian_ne_zero_of_injective_natDegree_of_lt_ringChar hg.ne_zero hinj hchar
  obtain ⟨i, j, hdeg, hij⟩ : ∃ i j, (g i).natDegree = (g j).natDegree ∧ i ≠ j := by
    simpa [Function.Injective] using hinj
  set a := (g j).leadingCoeff / (g i).leadingCoeff
  set g' := Function.update g j (g j + (-a) • g i)
  have hgi := hg.ne_zero i
  have hgj := hg.ne_zero j
  have hg' : LinearIndependent K g' := by
    convert (linearIndependent_add_smul_iff (c := Pi.single j (-a)) (i := i)
      (Pi.single_eq_of_ne hij _)).mpr hg using 1
    ext1 l
    rcases eq_or_ne l j with rfl | hl
    · simp [g']
    · simp [g', hl]
  have hlt : (g' j).natDegree < (g j).natDegree := by
    have hg'j : g' j ≠ 0 := hg'.ne_zero j
    simp only [g', Function.update_self, neg_smul, ← sub_eq_add_neg] at hg'j ⊢
    have ha : a ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hgj) (leadingCoeff_ne_zero.mpr hgi)
    refine natDegree_lt_natDegree hg'j (degree_sub_lt_left ?_ hgj ?_)
    · rw [smul_eq_C_mul, degree_C_mul ha, degree_eq_natDegree hgi, degree_eq_natDegree hgj, hdeg]
    · rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hgi)]
  have hle : ∀ l, (g' l).natDegree ≤ (g l).natDegree := fun l ↦ by
    rcases eq_or_ne l j with rfl | hl
    · exact hlt.le
    · simp [g', hl]
  have hchar' : ringChar K = 0 ∨ ∀ l, (g' l).natDegree < ringChar K :=
    hchar.imp_right fun h l ↦ (hle l).trans_lt (h l)
  rw [← hasseWronskian_update_add_smul g hij (-a)]
  refine ih _ ?_ hg' hchar' rfl
  rw [← hN]
  exact sum_lt_sum (fun l _ ↦ hle l) ⟨j, mem_univ j, hlt⟩

/-- Over a field `K`, for any family of polynomials whose degrees are all strictly less than
`ringChar K` (or in characteristic zero), linear independence is equivalent to nonvanishing of
the Hasse Wronskian. -/
theorem linearIndependent_iff_hasseWronskian_ne_zero_of_lt_ringChar {K : Type*} [Field K]
    {g : Fin m → K[X]} (hchar : ringChar K = 0 ∨ ∀ l, (g l).natDegree < ringChar K) :
    LinearIndependent K g ↔ hasseWronskian g ≠ 0 :=
  ⟨fun hg ↦ hasseWronskian_ne_zero_of_linearIndependent_of_lt_ringChar hg hchar,
    fun h ↦ by_contra fun h' ↦ h (hasseWronskian_eq_zero_of_not_linearIndependent h')⟩

private lemma lt_ringChar_of_degreeLT {K : Type*} [Field K] {k m : ℕ}
    (hk : ringChar K = 0 ∨ k ≤ ringChar K) (g : Fin m → Polynomial.degreeLT K k) :
    ringChar K = 0 ∨ ∀ l, (g l : K[X]).natDegree < ringChar K := by
  rcases eq_or_ne (ringChar K) 0 with h0 | hp0
  · exact Or.inl h0
  · refine Or.inr fun l ↦ ?_
    have hk' : k ≤ ringChar K := hk.resolve_left hp0
    rcases eq_or_ne (g l : K[X]) 0 with hgl | hgl
    · rw [hgl, natDegree_zero]
      exact Nat.pos_of_ne_zero hp0
    · exact ((natDegree_lt_iff_degree_lt hgl).mpr (mem_degreeLT.mp (g l).property)).trans_le hk'

/-- Over a field `K` with `ringChar K = 0 ∨ k ≤ ringChar K`, any linearly independent family in
`Polynomial.degreeLT K k` has nonzero Hasse Wronskian. -/
theorem hasseWronskian_ne_zero_of_linearIndependent_of_degreeLT {K : Type*} [Field K] {k m : ℕ}
    (hk : ringChar K = 0 ∨ k ≤ ringChar K) {g : Fin m → Polynomial.degreeLT K k}
    (hg : LinearIndependent K (fun j ↦ (g j : K[X]))) :
    hasseWronskian (fun j ↦ (g j : K[X])) ≠ 0 :=
  hasseWronskian_ne_zero_of_linearIndependent_of_lt_ringChar hg (lt_ringChar_of_degreeLT hk g)

/-- **Positive-characteristic Hasse Wronskian criterion.** Over a field `K` satisfying
`ringChar K = 0 ∨ k ≤ ringChar K`, a family of polynomials in `Polynomial.degreeLT K k` is
linearly independent if and only if its Hasse Wronskian is nonzero. -/
theorem linearIndependent_iff_hasseWronskian_ne_zero_of_degreeLT {K : Type*} [Field K] {k m : ℕ}
    (hk : ringChar K = 0 ∨ k ≤ ringChar K) {g : Fin m → Polynomial.degreeLT K k} :
    LinearIndependent K (fun j ↦ (g j : K[X])) ↔ hasseWronskian (fun j ↦ (g j : K[X])) ≠ 0 :=
  linearIndependent_iff_hasseWronskian_ne_zero_of_lt_ringChar (lt_ringChar_of_degreeLT hk g)

/-- Specialization of the Hasse Wronskian criterion to the prime field `ZMod p` for `k ≤ p`. -/
theorem linearIndependent_iff_hasseWronskian_ne_zero_zmod {p k m : ℕ} [Fact p.Prime]
    (hk : k ≤ p) {g : Fin m → Polynomial.degreeLT (ZMod p) k} :
    LinearIndependent (ZMod p) (fun j ↦ (g j : (ZMod p)[X])) ↔
      hasseWronskian (fun j ↦ (g j : (ZMod p)[X])) ≠ 0 :=
  linearIndependent_iff_hasseWronskian_ne_zero_of_degreeLT
    (Or.inr (by simpa [ZMod.ringChar_zmod_n] using hk))

end PositiveCharCriterion

section SharpnessExamples

/-- Boundary base-case witness (`k = p = 3`): over `ZMod 3`, the monomials `1, X, X ^ 2` lie in
`Polynomial.degreeLT (ZMod 3) 3`, have nonzero Hasse Wronskian `1`, and are linearly
independent. -/
theorem hasseWronskian_zmod3_example :
    hasseWronskian (![1, X, X ^ 2] : Fin 3 → (ZMod 3)[X]) ≠ 0 ∧
      LinearIndependent (ZMod 3) (![1, X, X ^ 2] : Fin 3 → (ZMod 3)[X]) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let g : Fin 3 → Polynomial.degreeLT (ZMod 3) 3 := fun j ↦
    ⟨(X : (ZMod 3)[X]) ^ (j : ℕ), mem_degreeLT.mpr <|
      (degree_X_pow_le (j : ℕ)).trans_lt (Nat.cast_lt.mpr j.isLt)⟩
  have hval : (fun j ↦ (g j : (ZMod 3)[X])) = (![1, X, X ^ 2] : Fin 3 → (ZMod 3)[X]) := by
    ext j
    fin_cases j <;> simp [g]
  have hW : hasseWronskian (![1, X, X ^ 2] : Fin 3 → (ZMod 3)[X]) ≠ 0 := by
    rw [← hval]
    change hasseWronskian (fun j : Fin 3 ↦ (X : (ZMod 3)[X]) ^ (j : ℕ)) ≠ 0
    rw [hasseWronskian_X_pow (ZMod 3) 3]
    exact one_ne_zero
  refine ⟨hW, ?_⟩
  rw [← hval]
  exact (linearIndependent_iff_hasseWronskian_ne_zero_zmod (p := 3) (k := 3) le_rfl).mpr
    (by rwa [hval])

/-- Sharpness counterexample (`k = 3 > 2 = p`): over `ZMod 2`, the polynomials `1` and `X ^ 2`
lie in `Polynomial.degreeLT (ZMod 2) 3` and are linearly independent, yet their Hasse Wronskian
vanishes. Thus the hypothesis `k ≤ ringChar K` cannot be weakened to `k ≤ ringChar K + 1`. -/
theorem hasseWronskian_zmod2_counterexample :
    (∀ j : Fin 2, (![1, X ^ 2] : Fin 2 → (ZMod 2)[X]) j ∈ Polynomial.degreeLT (ZMod 2) 3) ∧
      LinearIndependent (ZMod 2) (![1, X ^ 2] : Fin 2 → (ZMod 2)[X]) ∧
      hasseWronskian (![1, X ^ 2] : Fin 2 → (ZMod 2)[X]) = 0 := by
  have hmem :
      ∀ j : Fin 2, (![1, X ^ 2] : Fin 2 → (ZMod 2)[X]) j ∈ Polynomial.degreeLT (ZMod 2) 3 := by
    intro j
    fin_cases j
    · simp [mem_degreeLT]
    · exact mem_degreeLT.mpr <| (degree_X_pow_le 2).trans_lt (by decide)
  have hli : LinearIndependent (ZMod 2) (![1, X ^ 2] : Fin 2 → (ZMod 2)[X]) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congr_arg (fun p : (ZMod 2)[X] ↦ p.coeff 0) hc
    have h2 := congr_arg (fun p : (ZMod 2)[X] ↦ p.coeff 2) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      coeff_add, smul_eq_C_mul, coeff_C_mul, coeff_one, coeff_X_pow, coeff_zero] at h0 h2
    fin_cases i
    · simpa using h0
    · simpa using h2
  have hW : hasseWronskian (![1, X ^ 2] : Fin 2 → (ZMod 2)[X]) = 0 := by
    rw [hasseWronskian_fin_two, wronskian]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, derivative_one, zero_mul, sub_zero,
      one_mul, derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero, zero_mul]
  exact ⟨hmem, hli, hW⟩

end SharpnessExamples

end Polynomial
