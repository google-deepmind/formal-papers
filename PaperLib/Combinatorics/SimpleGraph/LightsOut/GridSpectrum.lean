module

public import PaperLib.Combinatorics.SimpleGraph.LightsOut.NullspaceMatrix
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Minpoly.Field

import PaperLib.NumberTheory.FibonacciPolynomial.CharTwo
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Spectral Minimal Polynomial and Polynomial GCD Criterion for Grid Nullspace Matrices

This module develops the spectral theory of the $\mathbb{F}_2$ tridiagonal path operator
`PaperLib.Combinatorics.LightsOut.tridiagOne`, establishes the symmetric polynomial $\gcd$
criterion for existence of binary nullspace matrices, and proves the exponential grid existence and
nonexistence theorems for dimensions $2^k - 3$, $2^k - 2$, $2^k - 1$, and $2^k$.

## Main declarations

- **Cyclic vector, annihilation, and minimal polynomial of `tridiagOne n`**:
  `PaperLib.Combinatorics.LightsOut.aeval_tridiagOne_eq_aeval_pathAdj`,
  `PaperLib.Combinatorics.LightsOut.aeval_tridiagOne_fibonacciPoly_comp_X_add_one_eq_zero`,
  `PaperLib.Combinatorics.LightsOut.aeval_tridiagOne_ne_zero_of_natDegree_lt`,
  `PaperLib.Combinatorics.LightsOut.aeval_tridiagOne_eq_zero_iff`,
  `PaperLib.Combinatorics.LightsOut.minpoly_tridiagOne`.
- **Symmetric polynomial GCD criterion**:
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_iff_not_isUnit_gcd`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_iff_gcd_ne_one`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_iff_gcd_comp_ne_one`.
- **Exponential grid existence and nonexistence families**:
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_three_two_pow_sub_one_iff`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_three_two_pow_sub_one`,
  `PaperLib.Combinatorics.LightsOut.not_existsNullspaceMatrix_two_pow_sub_three_two_pow_sub_one`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sq`,
  `PaperLib.Combinatorics.LightsOut.existsNullspaceMatrix_two_pow_sub_two_two_pow`.

## References

* J. Goldwasser, W. Klostermeyer, and H. Ware, *Fibonacci polynomials and parity domination
  in grid graphs*, Graphs Combin. (2002), doi:10.1007/s003730200020.
* K. Sutner, *Linear cellular automata and the garden-of-eden*, Math. Intelligencer **11**
  (1989), 49–53, doi:10.1007/BF03023823.
* M. Anderson and T. Feil, *Turning Lights Out with linear algebra*, Math. Mag. **71** (1998),
  300–303, doi:10.1080/0025570X.1998.11996658.
* William F. Klostermeyer, *Prime Nullspace Matrices and Even Dominating Sets*, arXiv:2610.31475
  (2026) (source licensed under CC BY 4.0).
-/

public section

open _root_.SimpleGraph PaperLib.SimpleGraph Matrix
open scoped Polynomial

namespace PaperLib.Combinatorics.LightsOut

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma isUnit_zmod2_poly_iff (g : (ZMod 2)[X]) : IsUnit g ↔ g = 1 := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, hc_unit, rfl⟩ := Polynomial.isUnit_iff.mp hg
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · exact absurd hc_unit not_isUnit_zero
    · exact Polynomial.C_1
  · rintro rfl
    exact isUnit_one

private lemma monic_comp_X_add_one {p : (ZMod 2)[X]} (hp : p.Monic) :
    (p.comp (Polynomial.X + 1)).Monic := by
  have hX1 : (Polynomial.X + Polynomial.C (1 : ZMod 2)).Monic :=
    Polynomial.monic_X_add_C (1 : ZMod 2)
  have hdeg : (Polynomial.X + Polynomial.C (1 : ZMod 2)).natDegree ≠ 0 := by simp
  simpa only [map_one] using hp.comp hX1 hdeg

private lemma natDegree_comp_X_add_one (p : (ZMod 2)[X]) :
    (p.comp (Polynomial.X + 1)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp]
  have hdeg : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 1 := by
    simpa only [map_one] using Polynomial.natDegree_X_add_C (1 : ZMod 2)
  rw [hdeg, mul_one]

section SpectralMinpoly

private def basisVec (n k : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if i.val = k then 1 else 0

private lemma basisVec_def (n k : ℕ) :
    basisVec n k = fun i : Fin n ↦ if i.val = k then 1 else 0 :=
  rfl

private lemma basisVec_eq_single {n k : ℕ} (hk : k < n) :
    basisVec n k = Pi.single (⟨k, hk⟩ : Fin n) (1 : ZMod 2) := by
  ext i
  rw [basisVec_def, Pi.single_apply]
  by_cases hik : i.val = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext hik
    simp [hi]
  · have hi : i ≠ ⟨k, hk⟩ := fun h ↦ hik (congrArg Fin.val h)
    simp [hik, hi]

private lemma basisVec_eq_zero_of_le {n k : ℕ} (hk : n ≤ k) :
    basisVec n k = 0 := by
  ext i
  rw [basisVec_def, Pi.zero_apply, ite_eq_right_iff]
  intro hik
  omega

private lemma pathAdj_mulVec_basisVec_zero (n : ℕ) :
    (_root_.SimpleGraph.pathGraph n).adjMatrix (ZMod 2) *ᵥ basisVec n 0 = basisVec n 1 := by
  ext i
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · by_cases hi1 : i.val = 1
      · have hadj : (_root_.SimpleGraph.pathGraph n).Adj i ⟨0, hn⟩ :=
          _root_.SimpleGraph.pathGraph_adj.mpr (Or.inr hi1.symm)
        simp [basisVec_def, hi1, hadj]
      · have hadj : ¬ (_root_.SimpleGraph.pathGraph n).Adj i ⟨0, hn⟩ := by
          rw [_root_.SimpleGraph.pathGraph_adj]
          dsimp
          omega
        simp [basisVec_def, hi1, hadj]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [basisVec_def, hj0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private lemma pathAdj_mulVec_basisVec_succ {n m : ℕ} (hm : m + 1 < n) :
    (_root_.SimpleGraph.pathGraph n).adjMatrix (ZMod 2) *ᵥ basisVec n (m + 1) =
      basisVec n (m + 2) + basisVec n m := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨m + 1, hm⟩ : Fin n)]
  · simp only [_root_.SimpleGraph.adjMatrix_apply, _root_.SimpleGraph.pathGraph_adj, Pi.add_apply,
      basisVec_def, ↓reduceIte, mul_one]
    split_ifs <;> first | omega | decide
  · intro j _ hj
    have hj_ne : j.val ≠ m + 1 := fun h ↦ hj (Fin.ext h)
    simp [basisVec_def, hj_ne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma aeval_pathAdj_fibonacciPoly_mulVec (n : ℕ) :
    ∀ k : ℕ, k ≤ n + 1 →
      Polynomial.aeval ((_root_.SimpleGraph.pathGraph n).adjMatrix (ZMod 2))
        (Polynomial.fibonacciPoly (ZMod 2) k) *ᵥ basisVec n 0 =
        if k = 0 then 0 else basisVec n (k - 1) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro _
    simp
  | one =>
    intro _
    simp
  | more k ih0 ih1 =>
    intro hk
    rw [Polynomial.fibonacciPoly_add_two, map_add, map_mul, Polynomial.aeval_X,
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ih1 (by omega), ih0 (by omega)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    cases k with
    | zero =>
      simp only [↓reduceIte, add_zero]
      exact pathAdj_mulVec_basisVec_zero n
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hm : m + 1 < n := by omega
      have hself : basisVec n m + basisVec n m = 0 := by
        ext i
        exact CharTwo.add_self_eq_zero _
      rw [pathAdj_mulVec_basisVec_succ hm, add_assoc, hself, add_zero]
      simp

/-- Evaluating a polynomial `f ∈ (ZMod 2)[X]` at `tridiagOne n` equals evaluating `f.comp (X + 1)`
at the adjacency matrix `(_root_.SimpleGraph.pathGraph n).adjMatrix (ZMod 2)`. -/
theorem aeval_tridiagOne_eq_aeval_pathAdj (n : ℕ) (f : (ZMod 2)[X]) :
    Polynomial.aeval (tridiagOne n) f =
      Polynomial.aeval ((_root_.SimpleGraph.pathGraph n).adjMatrix (ZMod 2))
        (f.comp (Polynomial.X + 1)) := by
  rw [Polynomial.aeval_comp]
  congr 1
  rw [map_add, Polynomial.aeval_X, map_one, tridiagOne_def,
    PaperLib.SimpleGraph.neighborhoodMatrix_def, add_comm]

/-- The shifted Fibonacci polynomial `(fibonacciPoly (ZMod 2) (n + 1)).comp (X + 1)` annihilates
`tridiagOne n`. -/
theorem aeval_tridiagOne_fibonacciPoly_comp_X_add_one_eq_zero (n : ℕ) :
    Polynomial.aeval (tridiagOne n)
      ((Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1)) = 0 := by
  rw [aeval_tridiagOne_eq_aeval_pathAdj, Polynomial.comp_X_add_one_involutive]
  set A := (_root_.SimpleGraph.pathGraph n).adjMatrix (ZMod 2)
  set M := Polynomial.aeval A (Polynomial.fibonacciPoly (ZMod 2) (n + 1))
  have h0 : M *ᵥ basisVec n 0 = 0 := by
    have h := aeval_pathAdj_fibonacciPoly_mulVec n (n + 1) le_rfl
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h
    exact h.trans (basisVec_eq_zero_of_le le_rfl)
  ext i j
  rw [Matrix.zero_apply]
  have hj : (M *ᵥ Pi.single j (1 : ZMod 2)) i = M i j := by
    simp [Matrix.mulVec_single, Matrix.col_apply]
  rw [← hj, ← basisVec_eq_single j.isLt]
  have hbj : basisVec n j.val =
      Polynomial.aeval A (Polynomial.fibonacciPoly (ZMod 2) (j.val + 1)) *ᵥ basisVec n 0 := by
    have h := aeval_pathAdj_fibonacciPoly_mulVec n (j.val + 1) (by omega)
    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] using h.symm
  have hcomm : M *ᵥ (Polynomial.aeval A (Polynomial.fibonacciPoly (ZMod 2) (j.val + 1)) *ᵥ
      basisVec n 0) =
      Polynomial.aeval A (Polynomial.fibonacciPoly (ZMod 2) (j.val + 1)) *ᵥ
        (M *ᵥ basisVec n 0) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul, mul_comm]
  rw [hbj, hcomm, h0, Matrix.mulVec_zero, Pi.zero_apply]

private lemma tridiagOne_pow_mulVec_basisVec_zero (n k : ℕ) (i : Fin n) :
    (k < i.val → ((tridiagOne n ^ k) *ᵥ basisVec n 0) i = 0) ∧
      (k = i.val → ((tridiagOne n ^ k) *ᵥ basisVec n 0) i = 1) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, basisVec_def]
    refine ⟨fun hk ↦ ite_eq_right_iff.mpr fun hik ↦ by omega,
      fun hk ↦ ite_eq_left_iff.mpr fun hik ↦ absurd hk.symm hik⟩
  | succ k ih =>
    have hmul : (tridiagOne n ^ (k + 1) *ᵥ basisVec n 0) i =
        ∑ j : Fin n, tridiagOne n i j * ((tridiagOne n ^ k) *ᵥ basisVec n 0) j := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · rw [hmul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [tridiagOne_apply]
      split_ifs with hdist
      · have hkj : k < j.val := by omega
        rw [(ih j).1 hkj, mul_zero]
      · rw [zero_mul]
    · have hkn : k < n := by omega
      rw [hmul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨k, hkn⟩ : Fin n))]
      have hdiag : tridiagOne n i ⟨k, hkn⟩ * ((tridiagOne n ^ k) *ᵥ basisVec n 0) ⟨k, hkn⟩ = 1 := by
        rw [tridiagOne_apply, ite_eq_left_iff.mpr (by intro h; dsimp at h; omega),
          (ih ⟨k, hkn⟩).2 rfl, mul_one]
      have hrest :
          ∑ j ∈ Finset.univ.erase (⟨k, hkn⟩ : Fin n),
            tridiagOne n i j * ((tridiagOne n ^ k) *ᵥ basisVec n 0) j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ ⟨k, hkn⟩ := Finset.ne_of_mem_erase hj
        have hjk : j.val ≠ k := fun h ↦ hne (Fin.ext h)
        rw [tridiagOne_apply]
        split_ifs with hdist
        · have hkj : k < j.val := by omega
          rw [(ih j).1 hkj, mul_zero]
        · rw [zero_mul]
      rw [hdiag, hrest, add_zero]

/-- No nonzero polynomial `g ∈ (ZMod 2)[X]` of degree strictly less than `n` annihilates
`tridiagOne n`. -/
theorem aeval_tridiagOne_ne_zero_of_natDegree_lt {n : ℕ} {g : (ZMod 2)[X]}
    (hg : g ≠ 0) (hdeg : g.natDegree < n) :
    Polynomial.aeval (tridiagOne n) g ≠ 0 := by
  intro haeval
  set d := g.natDegree
  have hsum : g = ∑ k ∈ Finset.range (d + 1), Polynomial.C (g.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow' g (Nat.lt_succ_self d)
  have hvec : (Polynomial.aeval (tridiagOne n) g *ᵥ basisVec n 0) ⟨d, hdeg⟩ = 0 := by
    rw [haeval, Matrix.zero_mulVec, Pi.zero_apply]
  have hcalc : (Polynomial.aeval (tridiagOne n) g *ᵥ basisVec n 0) ⟨d, hdeg⟩ = g.leadingCoeff := by
    conv_lhs => rw [hsum]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Matrix.sum_mulVec, Finset.sum_apply]
    rw [← Finset.add_sum_erase (Finset.range (d + 1)) _ (Finset.mem_range.mpr (Nat.lt_succ_self d))]
    have htop : ((algebraMap (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) (g.coeff d) *
        tridiagOne n ^ d) *ᵥ basisVec n 0) ⟨d, hdeg⟩ = g.leadingCoeff := by
      rw [← Matrix.mulVec_mulVec, Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal,
        (tridiagOne_pow_mulVec_basisVec_zero n d ⟨d, hdeg⟩).2 rfl, mul_one]
      rfl
    have hlow :
        ∑ k ∈ (Finset.range (d + 1)).erase d,
          ((algebraMap (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) (g.coeff k) *
            tridiagOne n ^ k) *ᵥ basisVec n 0) ⟨d, hdeg⟩ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨hne, hk_mem⟩ := Finset.mem_erase.mp hk
      rw [Finset.mem_range] at hk_mem
      have hk_lt : k < (⟨d, hdeg⟩ : Fin n).val := by
        change k < d
        omega
      rw [← Matrix.mulVec_mulVec, Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal,
        (tridiagOne_pow_mulVec_basisVec_zero n k ⟨d, hdeg⟩).1 hk_lt, mul_zero]
    rw [htop, hlow, add_zero]
  rw [hcalc] at hvec
  exact hg (Polynomial.leadingCoeff_eq_zero.mp hvec)

/-- A polynomial `f ∈ (ZMod 2)[X]` annihilates `tridiagOne n` if and only if
`(fibonacciPoly (ZMod 2) (n + 1)).comp (X + 1)` divides `f`. -/
theorem aeval_tridiagOne_eq_zero_iff {n : ℕ} (f : (ZMod 2)[X]) :
    Polynomial.aeval (tridiagOne n) f = 0 ↔
      (Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1) ∣ f := by
  set P := (Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1)
  have hP_ann : Polynomial.aeval (tridiagOne n) P = 0 :=
    aeval_tridiagOne_fibonacciPoly_comp_X_add_one_eq_zero n
  refine ⟨fun hf ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | _hn
    · have hP1 : P = 1 := by simp [P]
      rw [hP1]
      exact one_dvd f
    · have hP_mon : P.Monic := monic_comp_X_add_one (Polynomial.monic_fibonacciPoly (ZMod 2) n)
      have hP_deg : P.natDegree = n := by
        rw [natDegree_comp_X_add_one, Polynomial.natDegree_fibonacciPoly]
      have hP_ne : P ≠ 0 := hP_mon.ne_zero
      rw [← EuclideanDomain.mod_eq_zero]
      by_contra hr0
      have hr_ann : Polynomial.aeval (tridiagOne n) (f % P) = 0 := by
        have hdiv := EuclideanDomain.div_add_mod f P
        have haeval := congrArg (Polynomial.aeval (tridiagOne n)) hdiv
        rw [hf, map_add, map_mul, hP_ann, zero_mul, zero_add] at haeval
        exact haeval
      have hr_lt : (f % P).natDegree < n := by
        have hlt : (f % P).degree < P.degree := EuclideanDomain.mod_lt f hP_ne
        rw [← hP_deg]
        exact Polynomial.natDegree_lt_natDegree hr0 hlt
      exact aeval_tridiagOne_ne_zero_of_natDegree_lt hr0 hr_lt hr_ann
  · rw [hq, map_mul, hP_ann, zero_mul]

/-- For every `n ≥ 1`, the minimal polynomial of `tridiagOne n` over `ZMod 2` is
`(fibonacciPoly (ZMod 2) (n + 1)).comp (X + 1)`. -/
theorem minpoly_tridiagOne {n : ℕ} (_hn : 1 ≤ n) :
    minpoly (ZMod 2) (tridiagOne n) =
      (Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1) := by
  set P := (Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1)
  have hP_mon : P.Monic := monic_comp_X_add_one (Polynomial.monic_fibonacciPoly (ZMod 2) n)
  have hP_ann : Polynomial.aeval (tridiagOne n) P = 0 :=
    aeval_tridiagOne_fibonacciPoly_comp_X_add_one_eq_zero n
  refine (minpoly.unique (ZMod 2) (tridiagOne n) hP_mon hP_ann fun q hq_mon hq_ann ↦ ?_).symm
  have hdvd : P ∣ q := (aeval_tridiagOne_eq_zero_iff q).mp hq_ann
  exact Polynomial.degree_le_of_dvd hdvd hq_mon.ne_zero

end SpectralMinpoly

section GcdCriterion

/-- Symmetric polynomial $\gcd$ criterion: for `m, n ≥ 1`, an `m × n` nullspace matrix over
`ZMod 2` exists if and only if the greatest common divisor of `fibonacciPoly (ZMod 2) (m + 1)` and
`(fibonacciPoly (ZMod 2) (n + 1)).comp (X + 1)` is not a unit. -/
theorem existsNullspaceMatrix_iff_not_isUnit_gcd {m n : ℕ} (hm : 1 ≤ m) (_hn : 1 ≤ n) :
    ExistsNullspaceMatrix m n ↔
      ¬ IsUnit (EuclideanDomain.gcd (Polynomial.fibonacciPoly (ZMod 2) (m + 1))
        ((Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1))) := by
  rw [existsNullspaceMatrix_iff_exists_nonzero_aeval_fibonacciPoly hm]
  set F := Polynomial.fibonacciPoly (ZMod 2) (m + 1)
  set P := (Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1)
  set D := EuclideanDomain.gcd F P
  have hP_ann : Polynomial.aeval (tridiagOne n) P = 0 :=
    aeval_tridiagOne_fibonacciPoly_comp_X_add_one_eq_zero n
  constructor
  · rintro ⟨w, hw0, hFw⟩ hunit
    obtain ⟨u, hu⟩ := hunit
    set v : (ZMod 2)[X] := ↑u⁻¹
    have hbez : F * (EuclideanDomain.gcdA F P * v) +
        P * (EuclideanDomain.gcdB F P * v) = 1 := by
      calc
        F * (EuclideanDomain.gcdA F P * v) + P * (EuclideanDomain.gcdB F P * v)
          = (F * EuclideanDomain.gcdA F P + P * EuclideanDomain.gcdB F P) * v := by ring
        _ = D * v := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = (u : (ZMod 2)[X]) * v := by rw [← hu]
        _ = 1 := Units.mul_inv u
    have haeval : Polynomial.aeval (tridiagOne n) F *
        Polynomial.aeval (tridiagOne n) (EuclideanDomain.gcdA F P * v) = 1 := by
      have h1 := congrArg (Polynomial.aeval (tridiagOne n)) hbez
      have hP0 : Polynomial.aeval (tridiagOne n) (P * (EuclideanDomain.gcdB F P * v)) = 0 := by
        rw [map_mul, hP_ann, zero_mul]
      rw [map_add, map_mul, hP0, add_zero, map_one] at h1
      exact h1
    have hcomm : Polynomial.aeval (tridiagOne n) (EuclideanDomain.gcdA F P * v) *
        Polynomial.aeval (tridiagOne n) F = 1 := by
      rw [← map_mul, mul_comm, map_mul, haeval]
    apply hw0
    calc
      w = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = (Polynomial.aeval (tridiagOne n) (EuclideanDomain.gcdA F P * v) *
            Polynomial.aeval (tridiagOne n) F) *ᵥ w := by rw [hcomm]
      _ = Polynomial.aeval (tridiagOne n) (EuclideanDomain.gcdA F P * v) *ᵥ
            (Polynomial.aeval (tridiagOne n) F *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Polynomial.aeval (tridiagOne n) (EuclideanDomain.gcdA F P * v) *ᵥ 0 := by rw [hFw]
      _ = 0 := Matrix.mulVec_zero _
  · intro hnunit
    have hP_mon : P.Monic := monic_comp_X_add_one (Polynomial.monic_fibonacciPoly (ZMod 2) n)
    have hP_ne : P ≠ 0 := hP_mon.ne_zero
    have hP_deg : P.natDegree = n := by
      rw [natDegree_comp_X_add_one, Polynomial.natDegree_fibonacciPoly]
    obtain ⟨Q, hPQ⟩ := EuclideanDomain.gcd_dvd_right F P
    have hPQ' : D * Q = P := hPQ.symm
    have hD_ne : D ≠ 0 := fun h ↦ hP_ne (by rw [← hPQ', h, zero_mul])
    have hQ_ne : Q ≠ 0 := fun h ↦ hP_ne (by rw [← hPQ', h, mul_zero])
    have hD_deg_pos : 1 ≤ D.natDegree := by
      by_contra h0
      have hdeg0 : D.natDegree = 0 := by omega
      have hD1 : D = 1 := by
        have hlc : D.leadingCoeff = 1 := by
          rcases zmod2_eq_zero_or_one D.leadingCoeff with hlc0 | hlc1
          · exact absurd (Polynomial.leadingCoeff_eq_zero.mp hlc0) hD_ne
          · exact hlc1
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, ← hdeg0, ← Polynomial.leadingCoeff, hlc,
          Polynomial.C_1]
      exact hnunit (hD1 ▸ isUnit_one)
    have hQ_deg : Q.natDegree < n := by
      have hmul : P.natDegree = D.natDegree + Q.natDegree := by
        rw [← hPQ']
        exact Polynomial.natDegree_mul hD_ne hQ_ne
      omega
    have hQ_ne_zero : Polynomial.aeval (tridiagOne n) Q ≠ 0 :=
      aeval_tridiagOne_ne_zero_of_natDegree_lt hQ_ne hQ_deg
    have hex_col :
        ∃ j : Fin n, Polynomial.aeval (tridiagOne n) Q *ᵥ Pi.single j (1 : ZMod 2) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hQ_ne_zero
      ext i j
      rw [Matrix.zero_apply]
      have hj : (Polynomial.aeval (tridiagOne n) Q *ᵥ Pi.single j (1 : ZMod 2)) i =
          Polynomial.aeval (tridiagOne n) Q i j := by
        simp [Matrix.mulVec_single, Matrix.col_apply]
      rw [← hj, hall j, Pi.zero_apply]
    obtain ⟨j, hj⟩ := hex_col
    refine ⟨Polynomial.aeval (tridiagOne n) Q *ᵥ Pi.single j (1 : ZMod 2), hj, ?_⟩
    obtain ⟨R, hFR⟩ := EuclideanDomain.gcd_dvd_left F P
    have hFR' : D * R = F := hFR.symm
    have hFP : Polynomial.aeval (tridiagOne n) F * Polynomial.aeval (tridiagOne n) Q =
        Polynomial.aeval (tridiagOne n) R * Polynomial.aeval (tridiagOne n) P := by
      rw [← map_mul, ← map_mul]
      congr 1
      calc
        F * Q = (D * R) * Q := by rw [hFR']
        _ = R * (D * Q) := by ring
        _ = R * P := by rw [hPQ']
    rw [Matrix.mulVec_mulVec, hFP, hP_ann, Matrix.mul_zero, Matrix.zero_mulVec]

/-- Symmetric polynomial $\gcd$ criterion in `≠ 1` form: for `m, n ≥ 1`,
`ExistsNullspaceMatrix m n` holds if and only if the greatest common divisor of
`fibonacciPoly (ZMod 2) (m + 1)` and `(fibonacciPoly (ZMod 2) (n + 1)).comp (X + 1)` is not `1`.
-/
theorem existsNullspaceMatrix_iff_gcd_ne_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ExistsNullspaceMatrix m n ↔
      EuclideanDomain.gcd (Polynomial.fibonacciPoly (ZMod 2) (m + 1))
        ((Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1)) ≠ 1 :=
  (existsNullspaceMatrix_iff_not_isUnit_gcd hm hn).trans
    (not_congr (isUnit_zmod2_poly_iff _))

/-- Commuted symmetric polynomial $\gcd$ criterion: for `m, n ≥ 1`, `ExistsNullspaceMatrix m n`
holds if and only if the greatest common divisor of
`(fibonacciPoly (ZMod 2) (n + 1)).comp (X + 1)` and `fibonacciPoly (ZMod 2) (m + 1)` is not `1`.
-/
theorem existsNullspaceMatrix_iff_gcd_comp_ne_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ExistsNullspaceMatrix m n ↔
      EuclideanDomain.gcd ((Polynomial.fibonacciPoly (ZMod 2) (n + 1)).comp (Polynomial.X + 1))
        (Polynomial.fibonacciPoly (ZMod 2) (m + 1)) ≠ 1 := by
  rw [existsNullspaceMatrix_iff_not_isUnit_gcd hm hn, ne_eq,
    ← not_congr (isUnit_zmod2_poly_iff _)]
  refine not_congr ⟨fun h ↦ isUnit_of_dvd_unit ?_ h, fun h ↦ isUnit_of_dvd_unit ?_ h⟩
  · exact EuclideanDomain.dvd_gcd
      (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
  · exact EuclideanDomain.dvd_gcd
      (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)

end GcdCriterion

section ExponentialGrids

private lemma zmod2_natFib_eq_mod_three (m : ℕ) :
    (Nat.fib m : ZMod 2) = (Nat.fib (m % 3) : ZMod 2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m 3 with hm3 | hm3
    · rw [Nat.mod_eq_of_lt hm3]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      have hfib : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib k + Nat.fib (k + 1) := by
        rw [Nat.fib_add_two, Nat.fib_add_two]
        ring
      have hcast : (Nat.fib (k + 3) : ZMod 2) = (Nat.fib k : ZMod 2) := by
        rw [hfib]
        push_cast
        have h2 : (Nat.fib (k + 1) : ZMod 2) + (Nat.fib (k + 1) : ZMod 2) = 0 :=
          CharTwo.add_self_eq_zero _
        calc
          (Nat.fib (k + 1) : ZMod 2) + (Nat.fib k : ZMod 2) + (Nat.fib (k + 1) : ZMod 2)
            = ((Nat.fib (k + 1) : ZMod 2) + (Nat.fib (k + 1) : ZMod 2)) +
                (Nat.fib k : ZMod 2) := by ring
          _ = (Nat.fib k : ZMod 2) := by rw [h2, zero_add]
      rw [hcast, ih k (by omega), Nat.add_mod_right]

private lemma zmod2_natFib_eq_zero_iff (m : ℕ) :
    (Nat.fib m : ZMod 2) = 0 ↔ 3 ∣ m := by
  rw [zmod2_natFib_eq_mod_three, Nat.dvd_iff_mod_eq_zero]
  have hlt : m % 3 < 3 := Nat.mod_lt m (by decide)
  interval_cases m % 3 <;> simp [Nat.fib_zero, Nat.fib_one, Nat.fib_two]

private lemma three_dvd_two_pow_sub_two_iff {n : ℕ} (hn : 2 ≤ n) :
    3 ∣ 2 ^ n - 2 ↔ Odd n := by
  have h4 : 4 ≤ 2 ^ n :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn)
  rw [← ZMod.natCast_eq_zero_iff (2 ^ n - 2) 3, Nat.cast_sub (by omega), Nat.cast_pow,
    Nat.cast_ofNat]
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2, sub_eq_zero]
  rcases Nat.even_or_odd n with heven | hodd
  · rw [heven.neg_one_pow]
    exact iff_of_false (by decide) (Nat.not_odd_iff_even.mpr heven)
  · rw [hodd.neg_one_pow]
    exact iff_of_true rfl hodd

/-- For every `n ≥ 2`, a `(2 ^ n - 3) × (2 ^ n - 1)` binary nullspace matrix exists over
$\mathbb{F}_2$ if and only if `n` is odd. -/
theorem existsNullspaceMatrix_two_pow_sub_three_two_pow_sub_one_iff {n : ℕ} (hn : 2 ≤ n) :
    ExistsNullspaceMatrix (2 ^ n - 3) (2 ^ n - 1) ↔ Odd n := by
  have h4 : 4 ≤ 2 ^ n :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn)
  have hm1 : 1 ≤ 2 ^ n - 3 := by omega
  have hn1 : 1 ≤ 2 ^ n - 1 := by omega
  have hm_sub : (2 ^ n - 3) + 1 = 2 ^ n - 2 := by omega
  have hn_sub : (2 ^ n - 1) + 1 = 2 ^ n := by omega
  rw [existsNullspaceMatrix_iff_not_isUnit_gcd hm1 hn1, hm_sub, hn_sub,
    Polynomial.fibonacciPoly_two_pow_charTwo (ZMod 2) (by omega : 1 ≤ n),
    Polynomial.pow_comp, Polynomial.X_comp]
  set f : (ZMod 2)[X] := Polynomial.fibonacciPoly (ZMod 2) (2 ^ n - 2)
  set p : (ZMod 2)[X] := Polynomial.X + 1
  have hp_sub : p = Polynomial.X - Polynomial.C (1 : ZMod 2) := by
    simp only [p, map_one, sub_eq_add_neg, CharTwo.neg_eq]
  have hp_irr : Irreducible p := by
    rw [hp_sub]
    exact Polynomial.irreducible_X_sub_C (1 : ZMod 2)
  have hp_dvd_iff : p ∣ f ↔ Odd n := by
    rw [hp_sub, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def,
      Polynomial.eval_one_fibonacciPoly, zmod2_natFib_eq_zero_iff,
      three_dvd_two_pow_sub_two_iff hn]
  refine ⟨fun hnot ↦ ?_, fun hodd hunit ↦ ?_⟩
  · by_contra hnot_odd
    have hnot_dvd : ¬ p ∣ f := mt hp_dvd_iff.mp hnot_odd
    have hgcd_ne0 : EuclideanDomain.gcd f (p ^ (2 ^ n - 1)) ≠ 0 := by
      intro h0
      have hdvd0 : (0 : (ZMod 2)[X]) ∣ p ^ (2 ^ n - 1) :=
        h0 ▸ EuclideanDomain.gcd_dvd_right f (p ^ (2 ^ n - 1))
      exact pow_ne_zero (2 ^ n - 1) hp_irr.ne_zero (zero_dvd_iff.mp hdvd0)
    obtain ⟨q, hq_irr, hqg⟩ := WfDvdMonoid.exists_irreducible_factor hnot hgcd_ne0
    have hqp : q ∣ p :=
      hq_irr.prime.dvd_of_dvd_pow (hqg.trans (EuclideanDomain.gcd_dvd_right f (p ^ (2 ^ n - 1))))
    have hpq : p ∣ q := (hp_irr.dvd_iff.mp hqp).resolve_left hq_irr.not_isUnit |>.dvd
    exact hnot_dvd (hpq.trans (hqg.trans (EuclideanDomain.gcd_dvd_left f (p ^ (2 ^ n - 1)))))
  · have hpf : p ∣ f := hp_dvd_iff.mpr hodd
    have hppow : p ∣ p ^ (2 ^ n - 1) := dvd_pow_self p (by omega)
    have hpgcd : p ∣ EuclideanDomain.gcd f (p ^ (2 ^ n - 1)) :=
      EuclideanDomain.dvd_gcd hpf hppow
    exact hp_irr.not_isUnit (isUnit_of_dvd_unit hpgcd hunit)

/-- For every odd `n ≥ 3`, a `(2 ^ n - 3) × (2 ^ n - 1)` binary nullspace matrix exists over
$\mathbb{F}_2$. -/
theorem existsNullspaceMatrix_two_pow_sub_three_two_pow_sub_one {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) :
    ExistsNullspaceMatrix (2 ^ n - 3) (2 ^ n - 1) :=
  (existsNullspaceMatrix_two_pow_sub_three_two_pow_sub_one_iff (by omega : 2 ≤ n)).mpr hodd

/-- For every even `n ≥ 2`, no `(2 ^ n - 3) × (2 ^ n - 1)` binary nullspace matrix exists over
$\mathbb{F}_2$. -/
theorem not_existsNullspaceMatrix_two_pow_sub_three_two_pow_sub_one {n : ℕ}
    (hn : 2 ≤ n) (heven : Even n) :
    ¬ ExistsNullspaceMatrix (2 ^ n - 3) (2 ^ n - 1) := by
  rw [existsNullspaceMatrix_two_pow_sub_three_two_pow_sub_one_iff hn]
  exact Nat.not_odd_iff_even.mpr heven

/-- For every `k ≥ 4`, a `(2 ^ k - 2) × (2 ^ k - 2)` binary nullspace matrix exists over
$\mathbb{F}_2$. -/
theorem existsNullspaceMatrix_two_pow_sub_two {k : ℕ} (hk : 4 ≤ k) :
    ExistsNullspaceMatrix (2 ^ k - 2) (2 ^ k - 2) := by
  have h16 : 16 ≤ 2 ^ k :=
    (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)
  have hm1 : 1 ≤ 2 ^ k - 2 := by omega
  have hsub : (2 ^ k - 2) + 1 = 2 ^ k - 1 := by omega
  rw [existsNullspaceMatrix_iff_gcd_comp_ne_one hm1 hm1, hsub]
  intro h1
  apply Polynomial.not_isUnit_gcd_fibonacciPoly_two_pow_sub_one hk
  rw [h1]
  exact isUnit_one

/-- For every `k ≥ 4`, a `2 ^ k × 2 ^ k` binary nullspace matrix exists over $\mathbb{F}_2$. -/
theorem existsNullspaceMatrix_two_pow_sq {k : ℕ} (hk : 4 ≤ k) :
    ExistsNullspaceMatrix (2 ^ k) (2 ^ k) := by
  have h16 : 16 ≤ 2 ^ k :=
    (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)
  have hm1 : 1 ≤ 2 ^ k := by omega
  rw [existsNullspaceMatrix_iff_gcd_comp_ne_one hm1 hm1]
  intro h1
  apply Polynomial.not_isUnit_gcd_fibonacciPoly_two_pow_add_one hk
  rw [h1]
  exact isUnit_one

/-- For every odd `n ≥ 3`, a `(2 ^ n - 2) × 2 ^ n` binary nullspace matrix exists over
$\mathbb{F}_2$. -/
theorem existsNullspaceMatrix_two_pow_sub_two_two_pow {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ExistsNullspaceMatrix (2 ^ n - 2) (2 ^ n) := by
  have h8 : 8 ≤ 2 ^ n :=
    (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn)
  have hm1 : 1 ≤ 2 ^ n - 2 := by omega
  have hn1 : 1 ≤ 2 ^ n := by omega
  have hsub : (2 ^ n - 2) + 1 = 2 ^ n - 1 := by omega
  rw [existsNullspaceMatrix_comm, existsNullspaceMatrix_iff_gcd_ne_one hn1 hm1, hsub]
  intro h1
  apply Polynomial.not_isUnit_gcd_fibonacciPoly_two_pow_sub_one_add_one hn hodd
  have hdvd : EuclideanDomain.gcd
      ((Polynomial.fibonacciPoly (ZMod 2) (2 ^ n - 1)).comp (Polynomial.X + 1))
      (Polynomial.fibonacciPoly (ZMod 2) (2 ^ n + 1)) ∣
      EuclideanDomain.gcd (Polynomial.fibonacciPoly (ZMod 2) (2 ^ n + 1))
        ((Polynomial.fibonacciPoly (ZMod 2) (2 ^ n - 1)).comp (Polynomial.X + 1)) :=
    EuclideanDomain.dvd_gcd
      (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
  rw [h1] at hdvd
  exact isUnit_of_dvd_one hdvd

end ExponentialGrids

end PaperLib.Combinatorics.LightsOut
