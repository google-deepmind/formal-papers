module

public import PaperLib.Computability.ProbabilisticPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Interpolation on the Boolean Hypercube

This file develops Vandermonde-style polynomial evaluation determinants, unimodularity of shifted
binomial matrices, and exact weight-interval and local threshold interpolation on the Boolean
hypercube using elementary symmetric polynomials.

## References

* S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Springer (2012).
* R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit complexity*,
  STOC (1987).
* A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*, Mathematical Notes (1987).
-/

@[expose] public section

namespace Computability

open scoped BigOperators Matrix


section TriangularVandermondeAndUnimodularity

/-- Evaluation matrix of a family of polynomials `P` at a family of points `x`, with `(i, j)`
entry `(P j).eval (x i)`. -/
def polyEvalMatrix {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin r → R) (P : Fin r → Polynomial R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ (P j).eval (x i)

theorem det_polyEvalMatrix_eq_prod_coeff_mul_vandermonde {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin r → R) (P : Fin r → Polynomial R) (hdeg : ∀ j : Fin r, (P j).natDegree ≤ j) :
    (polyEvalMatrix x P).det =
      (∏ j : Fin r, (P j).coeff j) * ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  let C : Matrix (Fin r) (Fin r) R := Matrix.of fun k j ↦ (P j).coeff k.val
  have hmul : polyEvalMatrix x P = Matrix.vandermonde x * C := by
    ext i j
    simp only [polyEvalMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, C]
    have hlt : (P j).natDegree < r := Nat.lt_of_le_of_lt (hdeg j) j.isLt
    rw [Polynomial.eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm]
  have htri : C.BlockTriangular id := by
    intro k j hjk
    have hlt : (P j).natDegree < k.val := Nat.lt_of_le_of_lt (hdeg j) hjk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have hCdet : C.det = ∏ j : Fin r, (P j).coeff j := by
    rw [Matrix.det_of_isUpperTriangular htri]
    rfl
  rw [hmul, Matrix.det_mul, Matrix.det_vandermonde, hCdet, mul_comm]

/-- Integer shifted binomial matrix with `(i, j)` entry `(m + i).choose j`. -/
def intBinomShiftMatrix (m r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j ↦ ((m + i.val).choose j.val : ℤ)

private lemma descPochhammer_eval_eq_descFactorial (n k : ℕ) :
    (descPochhammer ℚ k).eval (n : ℚ) = (n.descFactorial k : ℚ) := by
  induction k with
  | zero => simp [descPochhammer_zero]
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_sub,
      Polynomial.eval_X]
    simp only [Polynomial.eval_natCast]
    by_cases h : n < k
    · have h1 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h
      have h2 : n.descFactorial (k + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt h)
      rw [h1, h2, Nat.cast_zero, zero_mul]
    · have hk : k ≤ n := Nat.le_of_not_lt h
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk, mul_comm]

private lemma descPochhammer_natDegree_le (k : ℕ) :
    (descPochhammer ℚ k).natDegree ≤ k := by
  induction k with
  | zero => simp [descPochhammer_zero]
  | succ k ih =>
    rw [descPochhammer_succ_right]
    refine (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih ?_)
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp

private lemma descPochhammer_coeff_self (k : ℕ) :
    (descPochhammer ℚ k).coeff k = 1 := by
  induction k with
  | zero => simp [descPochhammer_zero]
  | succ k ih =>
    rw [descPochhammer_succ_right, mul_sub, Polynomial.coeff_sub,
      Polynomial.coeff_mul_X, ih]
    have hdeg : (descPochhammer ℚ k).natDegree < k + 1 :=
      Nat.lt_succ_of_le (descPochhammer_natDegree_le k)
    have hzero : (descPochhammer ℚ k).coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
    have hsub : (descPochhammer ℚ k * (k : Polynomial ℚ)).coeff (k + 1) = 0 := by
      rw [← map_natCast Polynomial.C k, mul_comm, Polynomial.coeff_C_mul, hzero,
        mul_zero]
    simp only [hsub, sub_zero]

private lemma prod_sub_fin_eq_factorial (r : ℕ) :
    ∏ i : Fin r, ((r : ℚ) - (i.val : ℚ)) = (r.factorial : ℚ) := by
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ (r : ℚ) - (k : ℚ)) r]
  have h1 : ∏ k ∈ Finset.range r, ((r : ℚ) - (k : ℚ)) =
      ∏ k ∈ Finset.range r, ((r - 1 - k + 1 : ℕ) : ℚ) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hklt : k < r := Finset.mem_range.mp hk
    have hsub : r - 1 - k + 1 = r - k := by omega
    rw [hsub, Nat.cast_sub (Nat.le_of_lt hklt)]
  rw [h1, Finset.prod_range_reflect (fun k ↦ ((k + 1 : ℕ) : ℚ)) r]
  have h2 : ∀ n : ℕ, ∏ k ∈ Finset.range n, ((k + 1 : ℕ) : ℚ) = (n.factorial : ℚ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.prod_range_succ, ihn, Nat.factorial_succ, Nat.cast_mul, mul_comm]
  exact h2 r

private lemma prod_Ioi_sub_fin_eq_prod_factorial (r : ℕ) :
    ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((j.val : ℚ) - (i.val : ℚ)) =
      ∏ j : Fin r, (j.val.factorial : ℚ) := by
  have hIoi : ∀ (m : ℕ) (i : Fin m),
      ∏ j ∈ Finset.Ioi i, ((j.val : ℚ) - (i.val : ℚ)) =
        ∏ j : Fin m, if i < j then ((j.val : ℚ) - (i.val : ℚ)) else 1 := by
    intro m i
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext j
    simp
  induction r with
  | zero => simp
  | succ r ih =>
    simp_rw [hIoi (r + 1)]
    rw [Fin.prod_univ_castSucc]
    have hlast : (∏ j : Fin (r + 1), if Fin.last r < j then
        ((j.val : ℚ) - ((Fin.last r).val : ℚ)) else 1) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [ite_eq_right (not_lt_of_ge (Fin.le_last j))]
    rw [hlast, mul_one]
    have hstep : ∀ i : Fin r,
        (∏ j : Fin (r + 1), if Fin.castSucc i < j then
          ((j.val : ℚ) - ((Fin.castSucc i).val : ℚ)) else 1) =
          (∏ j : Fin r, if i < j then ((j.val : ℚ) - (i.val : ℚ)) else 1) *
            ((r : ℚ) - (i.val : ℚ)) := by
      intro i
      rw [Fin.prod_univ_castSucc]
      simp
    simp_rw [hstep, Finset.prod_mul_distrib, ← hIoi r, ih, prod_sub_fin_eq_factorial]
    rw [Fin.prod_univ_castSucc]
    simp

theorem det_intBinomShiftMatrix (m r : ℕ) :
    (intBinomShiftMatrix m r).det = 1 := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_one]
  change (Int.castRingHom ℚ) (intBinomShiftMatrix m r).det = 1
  rw [(Int.castRingHom ℚ).map_det]
  let x : Fin r → ℚ := fun i ↦ ((m + i.val : ℕ) : ℚ)
  let P : Fin r → Polynomial ℚ :=
    fun j ↦ Polynomial.C ((j.val.factorial : ℚ)⁻¹) * descPochhammer ℚ j.val
  have hmat : (Int.castRingHom ℚ).mapMatrix (intBinomShiftMatrix m r) = polyEvalMatrix x P := by
    ext i j
    simp only [RingHom.mapMatrix_apply, intBinomShiftMatrix, Matrix.map_apply, Matrix.of_apply,
      Int.coe_castRingHom, Int.cast_natCast, polyEvalMatrix, x, P, Polynomial.eval_mul,
      Polynomial.eval_C]
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
    have hfac : (j.val.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  have hdeg : ∀ j : Fin r, (P j).natDegree ≤ j := fun j ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (descPochhammer_natDegree_le j.val)
  rw [hmat, det_polyEvalMatrix_eq_prod_coeff_mul_vandermonde x P hdeg]
  have hcoeff : ∀ j : Fin r, (P j).coeff j = (j.val.factorial : ℚ)⁻¹ := by
    intro j
    simp only [P, Polynomial.coeff_C_mul, descPochhammer_coeff_self, mul_one]
  have hsub : ∀ i j : Fin r, x j - x i = (j.val : ℚ) - (i.val : ℚ) := by
    intro i j
    simp only [x, Nat.cast_add]
    ring
  simp_rw [hcoeff, hsub, prod_Ioi_sub_fin_eq_prod_factorial, Finset.prod_inv_distrib]
  have hprod_ne : (∏ j : Fin r, (j.val.factorial : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
  exact inv_mul_cancel₀ hprod_ne

/-- Shifted binomial matrix over a commutative ring `R`, obtained by casting
`intBinomShiftMatrix`. -/
def binomShiftMatrix (R : Type*) [CommRing R] (m r : ℕ) : Matrix (Fin r) (Fin r) R :=
  (Int.castRingHom R).mapMatrix (intBinomShiftMatrix m r)

end TriangularVandermondeAndUnimodularity

section ElementarySymmetricAndWeightInterpolation

@[simp, grind =]
theorem evalCube_esymm (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι]
    (j : ℕ) (x : ι → Bool) :
    evalCube (MvPolynomial.esymm ι R j) x =
      ((BooleanCircuit.hammingWeight x).choose j : R) := by
  have hhw : BooleanCircuit.hammingWeight x = (Finset.univ.filter fun i ↦ x i = true).card := rfl
  have heval : evalCube (MvPolynomial.esymm ι R j) x =
      ∑ t ∈ (Finset.univ : Finset ι).powersetCard j,
        ∏ i ∈ t, evalCube (MvPolynomial.X i) x := by
    rw [MvPolynomial.esymm]
    simp only [evalCube, map_sum, map_prod]
  have hX_true : ∀ i : ι, x i = true → evalCube (MvPolynomial.X i : MvPolynomial ι R) x = 1 := by
    intro i hi
    simp [evalCube, boolPoint, hi]
  have hX_false : ∀ i : ι, x i = false → evalCube (MvPolynomial.X i : MvPolynomial ι R) x = 0 := by
    intro i hi
    simp [evalCube, boolPoint, hi]
  let S : Finset ι := Finset.univ.filter (fun i ↦ x i = true)
  classical
  have hprod : ∀ t ∈ (Finset.univ : Finset ι).powersetCard j,
      (∏ i ∈ t, evalCube (MvPolynomial.X i : MvPolynomial ι R) x) =
        if t ∈ S.powersetCard j then 1 else 0 := by
    intro t ht
    by_cases htS : t ∈ S.powersetCard j
    · rw [ite_eq_left htS]
      have hsub : t ⊆ S := (Finset.mem_powersetCard.mp htS).1
      refine Finset.prod_eq_one fun i hi ↦ ?_
      exact hX_true i (Finset.mem_filter.mp (hsub hi)).2
    · rw [ite_eq_right htS]
      have hcard : t.card = j := (Finset.mem_powersetCard.mp ht).2
      have hnotsub : ¬ t ⊆ S := fun hsub ↦ htS (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩)
      obtain ⟨i, hit, hiS⟩ := Finset.not_subset.mp hnotsub
      have hfalse : x i = false := by
        cases hxi : x i
        · rfl
        · exfalso; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
      exact Finset.prod_eq_zero hit (hX_false i hfalse)
  have hsub_pow : S.powersetCard j ⊆ (Finset.univ : Finset ι).powersetCard j :=
    Finset.powersetCard_mono (Finset.subset_univ S)
  rw [heval, Finset.sum_congr rfl hprod, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hsub_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_powersetCard, hhw]

/-- Sparse multilinear representation of the `j`-th elementary symmetric polynomial. -/
noncomputable def sparseEsymm (R : Type*) [CommSemiring R] (ι : Type*) [Fintype ι]
    (j : ℕ) : Finset ι →₀ R :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard j, Finsupp.single S 1

/-- Left endpoint (as a natural number) of the integer interval `(k, k + r]`. -/
def weightIntervalStart (k : ℤ) : ℕ := (max (k + 1) 0).toNat

/-- Coefficients in the elementary symmetric basis for interpolating `c` on `(k, k + r]`. -/
noncomputable def weightIntervalCoeffs {R : Type*} [CommRing R]
    (k : ℤ) (r : ℕ) (c : ℤ → R) : Fin r → R :=
  (binomShiftMatrix R (weightIntervalStart k) r)⁻¹.mulVec
    (fun i : Fin r ↦ c ((weightIntervalStart k + i.val : ℕ) : ℤ))

/-- Symmetric polynomial interpolating `c` at all Hamming weights in `(k, k + r]`. -/
noncomputable def weightIntervalPoly (R : Type*) [CommRing R] (ι : Type*) [Fintype ι]
    (k : ℤ) (r : ℕ) (c : ℤ → R) : MvPolynomial ι R :=
  ∑ j : Fin r, MvPolynomial.C (weightIntervalCoeffs k r c j) * MvPolynomial.esymm ι R j.val

lemma weightIntervalPoly_def (R : Type*) [CommRing R] (ι : Type*) [Fintype ι]
    (k : ℤ) (r : ℕ) (c : ℤ → R) :
    weightIntervalPoly R ι k r c =
      ∑ j : Fin r,
        MvPolynomial.C (weightIntervalCoeffs k r c j) * MvPolynomial.esymm ι R j.val :=
  rfl

private lemma totalDegree_finset_sum_le {σ R α : Type*} [CommSemiring R]
    (s : Finset α) (f : α → MvPolynomial σ R) (d : ℕ)
    (h : ∀ a ∈ s, (f a).totalDegree ≤ d) :
    (∑ a ∈ s, f a).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)

private lemma totalDegree_esymm_le (R : Type*) [CommSemiring R] (ι : Type*) [Fintype ι]
    (j : ℕ) : (MvPolynomial.esymm ι R j).totalDegree ≤ j := by
  classical
  rw [MvPolynomial.esymm]
  refine totalDegree_finset_sum_le _ _ j fun t ht ↦ ?_
  have hcard : t.card = j := (Finset.mem_powersetCard.mp ht).2
  rw [← hcard]
  clear ht hcard
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, Nat.add_comm]
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ih)
    rcases subsingleton_or_nontrivial R with _ | _
    · rw [Subsingleton.elim (MvPolynomial.X a : MvPolynomial ι R) 0]
      simp
    · simp only [MvPolynomial.totalDegree_X, le_refl]

theorem totalDegree_weightIntervalPoly_le (R : Type*) [CommRing R] (ι : Type*) [Fintype ι]
    (k : ℤ) (r : ℕ) (c : ℤ → R) :
    (weightIntervalPoly R ι k r c).totalDegree ≤ r - 1 := by
  rw [weightIntervalPoly_def]
  refine totalDegree_finset_sum_le _ _ (r - 1) fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (totalDegree_esymm_le R ι j.val).trans (Nat.le_pred_of_lt j.isLt)

theorem evalCube_weightIntervalPoly (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (k : ℤ) (r : ℕ) (c : ℤ → R) {x : ι → Bool}
    (hlo : k + 1 ≤ (BooleanCircuit.hammingWeight x : ℤ))
    (hhi : (BooleanCircuit.hammingWeight x : ℤ) ≤ k + r) :
    evalCube (weightIntervalPoly R ι k r c) x = c (BooleanCircuit.hammingWeight x : ℤ) := by
  let w : ℕ := BooleanCircuit.hammingWeight x
  let m : ℕ := weightIntervalStart k
  have hm_int : (m : ℤ) = max (k + 1) 0 := Int.toNat_of_nonneg (le_max_right _ _)
  have hmw : m ≤ w := by omega
  have hwm_lt : w - m < r := by omega
  let i₀ : Fin r := ⟨w - m, hwm_lt⟩
  have hmi : m + i₀.val = w := by simp only [i₀]; omega
  have heval_sum : evalCube (weightIntervalPoly R ι k r c) x =
      ∑ j : Fin r, weightIntervalCoeffs k r c j *
        evalCube (MvPolynomial.esymm ι R j.val) x := by
    rw [weightIntervalPoly_def]
    simp only [evalCube, map_sum, map_mul, MvPolynomial.eval_C]
  rw [heval_sum]
  simp_rw [evalCube_esymm]
  let A : Matrix (Fin r) (Fin r) R := binomShiftMatrix R m r
  let v : Fin r → R := fun i ↦ c ((m + i.val : ℕ) : ℤ)
  have hdet : IsUnit A.det := by
    change IsUnit ((Int.castRingHom R).mapMatrix (intBinomShiftMatrix m r)).det
    rw [← (Int.castRingHom R).map_det, det_intBinomShiftMatrix, map_one]
    exact isUnit_one
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hstep : (∑ j : Fin r, weightIntervalCoeffs k r c j * (w.choose j.val : R)) =
      (A.mulVec (A⁻¹.mulVec v)) i₀ := by
    have hcoeffs : weightIntervalCoeffs k r c = A⁻¹.mulVec v := rfl
    rw [hcoeffs, ← hmi]
    simp only [A, binomShiftMatrix, RingHom.mapMatrix_apply, intBinomShiftMatrix,
      Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom, Int.cast_natCast, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
  rw [hstep, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  simp only [v, hmi]
  rfl

/-- Sparse multilinear representation of `weightIntervalPoly`. -/
noncomputable def sparseWeightInterval (R : Type*) [CommRing R] (ι : Type*)
    [Fintype ι] (k : ℤ) (r : ℕ) (c : ℤ → R) : Finset ι →₀ R :=
  ∑ j : Fin r, weightIntervalCoeffs k r c j • sparseEsymm R ι j.val

private lemma sparseToMvPoly_single {R : Type*} [CommSemiring R] {ι : Type*} (S : Finset ι) :
    sparseToMvPoly (Finsupp.single S (1 : R)) = ∏ i ∈ S, MvPolynomial.X i := by
  classical
  rw [sparseToMvPoly, Finsupp.sum_single_index (by simp only [map_zero]),
    MvPolynomial.monomial_eq, map_one, one_mul, setMonomial, Finsupp.prod]
  exact Finset.prod_congr (by ext i; simp [Finsupp.single_apply])
    (fun i hi ↦ by simp [Finsupp.single_apply, hi])

private lemma sparseToMvPoly_sum {R : Type*} [CommSemiring R] {ι α : Type*}
    (s : Finset α) (f : α → Finset ι →₀ R) :
    sparseToMvPoly (∑ a ∈ s, f a) = ∑ a ∈ s, sparseToMvPoly (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, sparseToMvPoly, Finsupp.sum_zero_index]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]
    simp only [sparseToMvPoly]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp only [map_zero])
      (fun _ _ _ ↦ by simp only [map_add])

private lemma sparseToMvPoly_smul {R : Type*} [CommSemiring R] {ι : Type*}
    (a : R) (f : Finset ι →₀ R) :
    sparseToMvPoly (a • f) = MvPolynomial.C a * sparseToMvPoly f := by
  simp only [sparseToMvPoly]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp only [map_zero])]
  simp only [smul_eq_mul, ← MvPolynomial.C_mul_monomial, Finsupp.sum, Finset.mul_sum]

lemma sparseToMvPoly_sparseWeightInterval (R : Type*) [CommRing R] (ι : Type*)
    [Fintype ι] (k : ℤ) (r : ℕ) (c : ℤ → R) :
    sparseToMvPoly (sparseWeightInterval R ι k r c) = weightIntervalPoly R ι k r c := by
  rw [sparseWeightInterval, weightIntervalPoly, sparseToMvPoly_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sparseToMvPoly_smul, sparseEsymm, sparseToMvPoly_sum, MvPolynomial.esymm]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ sparseToMvPoly_single S

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_apply]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, ih]

lemma card_mem_support_sparseWeightInterval_le {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] (k : ℤ) (r : ℕ) (c : ℤ → R) :
    ∀ S ∈ (sparseWeightInterval R ι k r c).support, S.card ≤ r - 1 := by
  intro S hS
  rw [Finsupp.mem_support_iff, sparseWeightInterval, finsupp_finset_sum_apply] at hS
  have hex : ∃ j : Fin r, (weightIntervalCoeffs k r c j • sparseEsymm R ι j.val) S ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hS (Finset.sum_eq_zero fun j _ ↦ hnone j)
  obtain ⟨j, hj⟩ := hex
  rw [smul_apply, smul_eq_mul] at hj
  have hEsymm : sparseEsymm R ι j.val S ≠ 0 := fun h0 ↦ hj (by rw [h0, mul_zero])
  rw [sparseEsymm, finsupp_finset_sum_apply] at hEsymm
  have hexT : ∃ T ∈ (Finset.univ : Finset ι).powersetCard j.val,
      (Finsupp.single T (1 : R)) S ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hEsymm (Finset.sum_eq_zero hnone)
  obtain ⟨T, hT, hTS⟩ := hexT
  have hTeq : T = S := by
    by_contra hne
    exact hTS (by simp [hne])
  subst hTeq
  exact (Finset.mem_powersetCard.mp hT).2 ▸ Nat.le_pred_of_lt j.isLt

/-- Boolean threshold predicate comparing the Hamming weight of `x` against `θ * |ι|`. -/
noncomputable def realThresholdBool {ι : Type*} [Fintype ι] (θ : ℝ) (x : ι → Bool) : Bool :=
  decide (θ * (Fintype.card ι : ℝ) ≤ (BooleanCircuit.hammingWeight x : ℝ))

@[simp, grind =]
lemma realThresholdBool_eq_true_iff {ι : Type*} [Fintype ι] (θ : ℝ) (x : ι → Bool) :
    realThresholdBool θ x = true ↔
      θ * (Fintype.card ι : ℝ) ≤ (BooleanCircuit.hammingWeight x : ℝ) := by
  simp [realThresholdBool]

@[simp, grind =]
lemma realThresholdBool_eq_false_iff {ι : Type*} [Fintype ι] (θ : ℝ) (x : ι → Bool) :
    realThresholdBool θ x = false ↔
      (BooleanCircuit.hammingWeight x : ℝ) < θ * (Fintype.card ι : ℝ) := by
  simp [realThresholdBool]

/-- Low-degree integer polynomial computing the threshold `θ * n` on weights within `B` of
`θ * n`. -/
noncomputable def localThresholdPoly (n : ℕ) (θ : ℝ) (B : ℕ) : MvPolynomial (Fin n) ℤ :=
  weightIntervalPoly ℤ (Fin n) (⌊θ * (n : ℝ)⌋ - (B : ℤ) - 1) (2 * B + 1)
    (fun z ↦ if θ * (n : ℝ) ≤ (z : ℝ) then 1 else 0)

lemma totalDegree_localThresholdPoly_le (n : ℕ) (θ : ℝ) (B : ℕ) :
    (localThresholdPoly n θ B).totalDegree ≤ 2 * B := by
  simpa [localThresholdPoly] using
    totalDegree_weightIntervalPoly_le ℤ (Fin n) (⌊θ * (n : ℝ)⌋ - (B : ℤ) - 1) (2 * B + 1)
      (fun z ↦ if θ * (n : ℝ) ≤ (z : ℝ) then 1 else 0)

theorem evalCube_localThresholdPoly {n : ℕ} (θ : ℝ) (B : ℕ) {x : Fin n → Bool}
    (hclose : |(BooleanCircuit.hammingWeight x : ℝ) - θ * (n : ℝ)| ≤ (B : ℝ)) :
    evalCube (localThresholdPoly n θ B) x = boolBit ℤ (realThresholdBool θ x) := by
  obtain ⟨hle1, hle2⟩ := abs_sub_le_iff.mp hclose
  have hfloor1 : ⌊θ * (n : ℝ)⌋ ≤ (BooleanCircuit.hammingWeight x : ℤ) + (B : ℤ) := by
    have hR : (⌊θ * (n : ℝ)⌋ : ℝ) ≤ (((BooleanCircuit.hammingWeight x : ℤ) + (B : ℤ) : ℤ) : ℝ) := by
      have hf : (⌊θ * (n : ℝ)⌋ : ℝ) ≤ θ * (n : ℝ) := Int.floor_le (θ * (n : ℝ))
      push_cast
      linarith
    exact Int.cast_le.mp hR
  have hfloor2 : (BooleanCircuit.hammingWeight x : ℤ) - (B : ℤ) ≤ ⌊θ * (n : ℝ)⌋ := by
    refine Int.le_floor.mpr ?_
    push_cast
    linarith
  have hlo : (⌊θ * (n : ℝ)⌋ - (B : ℤ) - 1) + 1 ≤ (BooleanCircuit.hammingWeight x : ℤ) := by
    linarith
  have hhi : (BooleanCircuit.hammingWeight x : ℤ) ≤
      (⌊θ * (n : ℝ)⌋ - (B : ℤ) - 1) + ((2 * B + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  rw [localThresholdPoly, evalCube_weightIntervalPoly ℤ (⌊θ * (n : ℝ)⌋ - (B : ℤ) - 1)
    (2 * B + 1) _ hlo hhi]
  rw [Int.cast_natCast]
  by_cases h : θ * (n : ℝ) ≤ (BooleanCircuit.hammingWeight x : ℝ)
  · have hb : realThresholdBool θ x = true := by
      rw [realThresholdBool_eq_true_iff, Fintype.card_fin]
      exact h
    rw [ite_eq_left h, hb]
    simp [boolBit]
  · have hb : realThresholdBool θ x = false := by
      rw [realThresholdBool_eq_false_iff, Fintype.card_fin]
      exact lt_of_not_ge h
    rw [ite_eq_right h, hb]
    simp [boolBit]

end ElementarySymmetricAndWeightInterpolation

end Computability

end
