module

public import PaperLib.Analysis.HarmonicAnalysis.Hypergroup.Variety
public import Mathlib.Data.Nat.Dist
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Polynomial Hypergroups and Spectral Synthesis

This module defines polynomial hypergroups over `ℝ` in the sense of Jewett, Lasser, and
Székelyhidi, constructs their canonical commutative discrete hypergroup structures on `ℕ`,
characterizes exponentials, `m`-sines, and iterated-derivative moment sequences, proves spectral
synthesis for every variety on a polynomial hypergroup (`[Sze12]`), and constructs the Chebyshev
polynomial hypergroup realization.

## Main declarations

* `PolynomialHypergroup`: real polynomial hypergroup structure with degree normalization, unit
  evaluation at `x₀`, nonnegative bounded-support linearization coefficients, and positive
  diagonal `0`-coefficient.
* `PolynomialHypergroup.convMeasure`, `PolynomialHypergroup.toCommHypergroup`,
  `PolynomialHypergroup.convEval_eq`: weighted Dirac convolution measure, canonical
  `[CommHypergroup ℕ]` realization with `idElem = 0` and `inv = id`, and finite-sum formula for
  `Hypergroup.convEval`.
* `PolynomialHypergroup.isExponential_iff`, `PolynomialHypergroup.isMSine_iff`,
  `PolynomialHypergroup.finrank_mSineSubmodule_le_one`,
  `PolynomialHypergroup.finrank_mSineSubmodule_top_eq_one`: characterizations of exponentials via
  point evaluations `n ↦ P_n(z)`, of `m`-sines via derivatives `n ↦ c * P_n'(z)`, and dimension `1`
  of the `m`-sine space.
* `PolynomialHypergroup.isMomentSeqFor_iteratedDeriv`: iterated polynomial derivatives
  `k ↦ (n ↦ (P_n^{(k)})(z))` form a moment sequence of arbitrary order.
* `PolynomialHypergroup.isSynthesizable_top`, `PolynomialHypergroup.isSynthesizable`: spectral
  synthesis on `⊤` via triangularity of iterated-derivative moment vectors and on every variety
  `V : Hypergroup.Variety ℕ` via the annihilator ideal in `ℂ[X]`.
* `PolynomialHypergroup.chebyshevT`, `PolynomialHypergroup.instCommHypergroupChebyshevT`,
  `PolynomialHypergroup.convEval_chebyshevT`, `PolynomialHypergroup.chebyshevT_isSynthesizable`:
  concrete realization by Chebyshev polynomials of the first kind `Polynomial.Chebyshev.T ℝ` with
  `x₀ = 1` and positive/negative witnesses.

## References

* Żywilla Fechner, Eszter Gselmann, László Székelyhidi, *Moment functions and exponential
  monomials on commutative hypergroups*, arXiv:2104.14295 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped Polynomial

namespace PaperLib

/-- A *polynomial hypergroup* structure on a real polynomial sequence `P : ℕ → ℝ[X]` with
`deg (P n) = n`, `P 0 = 1`, normalization point `x₀ : ℝ` (`P n x₀ = 1`), and nonnegative
linearization coefficients `linCoeff m n k` supported on `[Nat.dist m n, m + n]` with
`linCoeff n n 0 > 0`. -/
structure PolynomialHypergroup (P : ℕ → ℝ[X]) where
  /-- Exact degree normalization `(P n).natDegree = n`. -/
  natDegree_eq : ∀ n : ℕ, (P n).natDegree = n
  /-- Constant-one normalization at index `0`. -/
  eval_zero : P 0 = 1
  /-- Distinguished normalization point in `ℝ`. -/
  x₀ : ℝ
  /-- Unit evaluation of every basis polynomial at `x₀`. -/
  eval_x₀ : ∀ n : ℕ, (P n).eval x₀ = 1
  /-- Linearization coefficients of `P m * P n` in the basis `P`. -/
  linCoeff : ℕ → ℕ → ℕ → ℝ
  /-- Nonnegativity of the linearization coefficients. -/
  linCoeff_nonneg : ∀ m n k : ℕ, 0 ≤ linCoeff m n k
  /-- Support condition: `linCoeff m n k = 0` outside `[Nat.dist m n, m + n]`. -/
  linCoeff_support : ∀ m n k : ℕ, (k < Nat.dist m n ∨ m + n < k) → linCoeff m n k = 0
  /-- Positivity of the constant coefficient in `P n * P n`. -/
  linCoeff_diag_pos : ∀ n : ℕ, 0 < linCoeff n n 0
  /-- Linearization formula for `P m * P n` over `Finset.Icc (Nat.dist m n) (m + n)`. -/
  linearization : ∀ m n : ℕ,
    P m * P n =
      ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n), Polynomial.C (linCoeff m n k) * P k

namespace PolynomialHypergroup

/-! ### Basic properties of linearization coefficients and polynomial bases -/

section Basics

variable {P : ℕ → ℝ[X]} (H : PolynomialHypergroup P)

/-- Every basis polynomial `P n` in a polynomial hypergroup is nonzero. -/
theorem P_ne_zero (H : PolynomialHypergroup P) (n : ℕ) : P n ≠ 0 := by
  cases n with
  | zero => rw [H.eval_zero]; exact one_ne_zero
  | succ k =>
    intro h0; have hd := H.natDegree_eq (k + 1)
    rw [h0, Polynomial.natDegree_zero] at hd; omega

/-- Degree of `P n` as an element of `WithBot ℕ`. -/
theorem degree_eq (H : PolynomialHypergroup P) (n : ℕ) : (P n).degree = n := by
  rw [Polynomial.degree_eq_natDegree (H.P_ne_zero n), H.natDegree_eq n]

private noncomputable def realSeq (H : PolynomialHypergroup P) : Polynomial.Sequence ℝ where
  elems' := P; degree_eq' := H.degree_eq

private noncomputable def realBasis (H : PolynomialHypergroup P) : Module.Basis ℕ ℝ ℝ[X] :=
  (H.realSeq).basis fun n ↦ IsUnit.mk0 _ (Polynomial.leadingCoeff_ne_zero.mpr (H.P_ne_zero n))

private lemma realBasis_apply (H : PolynomialHypergroup P) (n : ℕ) : H.realBasis n = P n := by
  simp [realBasis, realSeq]

private lemma realBasis_repr_linearization (H : PolynomialHypergroup P) (m n j : ℕ) :
    H.realBasis.repr (P m * P n) j =
      if j ∈ Finset.Icc (Nat.dist m n) (m + n) then H.linCoeff m n j else 0 := by
  have hlin : P m * P n =
      ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n), H.linCoeff m n k • H.realBasis k := by
    rw [H.linearization m n]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.smul_eq_C_mul, H.realBasis_apply]
  rw [hlin, map_sum, sum_apply]
  simp [map_smul, smul_eq_mul, Finsupp.single_apply]

/-- Outside `Finset.Icc (Nat.dist m n) (m + n)`, `H.linCoeff m n k` vanishes. -/
theorem linCoeff_eq_zero_of_not_mem {m n k : ℕ}
    (hk : k ∉ Finset.Icc (Nat.dist m n) (m + n)) : H.linCoeff m n k = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk; exact H.linCoeff_support m n k hk

/-- The linearization coefficients at `(m, n)` sum to `1` over `Finset.Icc (Nat.dist m n) (m + n)`.
-/
theorem linCoeff_sum_eq_one (m n : ℕ) :
    ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n), H.linCoeff m n k = 1 := by
  have h := congrArg (Polynomial.eval H.x₀) (H.linearization m n)
  rw [Polynomial.eval_mul, H.eval_x₀ m, H.eval_x₀ n, one_mul, Polynomial.eval_finsetSum] at h
  simpa [Polynomial.eval_mul, Polynomial.eval_C, H.eval_x₀] using h.symm

/-- Symmetry of the linearization coefficients: `H.linCoeff m n k = H.linCoeff n m k`. -/
theorem linCoeff_comm (m n k : ℕ) : H.linCoeff m n k = H.linCoeff n m k := by
  by_cases hk : k ∈ Finset.Icc (Nat.dist m n) (m + n)
  · have h1 := H.realBasis_repr_linearization m n k; have h2 := H.realBasis_repr_linearization n m k
    have hk' : k ∈ Finset.Icc (Nat.dist n m) (n + m) := by simpa [Nat.dist_comm, add_comm] using hk
    simp only [hk, hk', ↓reduceIte] at h1 h2; rw [← h1, mul_comm, h2]
  · have hk' : k ∉ Finset.Icc (Nat.dist n m) (n + m) := by
      simpa [Nat.dist_comm, add_comm] using hk
    rw [H.linCoeff_eq_zero_of_not_mem hk, H.linCoeff_eq_zero_of_not_mem hk']

/-- Left unit property for `linCoeff`: `H.linCoeff 0 n k = if k = n then 1 else 0`. -/
theorem linCoeff_zero_left (n k : ℕ) : H.linCoeff 0 n k = if k = n then 1 else 0 := by
  split_ifs with hkn
  · subst hkn; simpa [Nat.dist_zero_left] using H.linCoeff_sum_eq_one 0 k
  · refine H.linCoeff_eq_zero_of_not_mem ?_; simpa [Nat.dist_zero_left] using hkn

/-- Right unit property for `linCoeff`: `H.linCoeff m 0 k = if k = m then 1 else 0`. -/
theorem linCoeff_zero_right (m k : ℕ) : H.linCoeff m 0 k = if k = m then 1 else 0 := by
  rw [H.linCoeff_comm m 0 k, H.linCoeff_zero_left]

/-- Associativity identity for linearization coefficients. -/
theorem linCoeff_assoc (m n p u : ℕ) :
    ∑ t ∈ Finset.Icc (Nat.dist m n) (m + n), H.linCoeff m n t * H.linCoeff t p u =
      ∑ s ∈ Finset.Icc (Nat.dist n p) (n + p), H.linCoeff n p s * H.linCoeff m s u := by
  have hstep : ∀ (a b c d : ℕ), H.realBasis.repr ((P a * P b) * P c) d =
      ∑ t ∈ Finset.Icc (Nat.dist a b) (a + b), H.linCoeff a b t * H.linCoeff t c d := by
    intro a b c d; rw [H.linearization a b, Finset.sum_mul, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, H.realBasis_repr_linearization t c d]
    split_ifs with hd <;> [rfl; rw [H.linCoeff_eq_zero_of_not_mem hd, mul_zero]]
  have hR : H.realBasis.repr (P m * (P n * P p)) u =
      ∑ s ∈ Finset.Icc (Nat.dist n p) (n + p), H.linCoeff n p s * H.linCoeff m s u := by
    rw [mul_comm (P m) (P n * P p), hstep n p m u]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [H.linCoeff_comm s m u]
  rw [← hstep m n p u, ← hR, mul_assoc]

/-- The top linearization coefficient `H.linCoeff 1 k (k + 1)` is strictly positive for all `k`. -/
theorem linCoeff_one_succ_pos (k : ℕ) : 0 < H.linCoeff 1 k (k + 1) := by
  refine lt_of_le_of_ne (H.linCoeff_nonneg 1 k (k + 1)) (Ne.symm fun h0 ↦ ?_)
  have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff (k + 1)) (H.linearization 1 k)
  have hLHS : (P 1 * P k).coeff (k + 1) ≠ 0 := by
    rw [← show (P 1 * P k).natDegree = k + 1 by
      rw [Polynomial.natDegree_mul (H.P_ne_zero 1) (H.P_ne_zero k), H.natDegree_eq 1,
        H.natDegree_eq k, add_comm]]
    exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero (H.P_ne_zero 1) (H.P_ne_zero k))
  have hRHS : (∑ j ∈ Finset.Icc (Nat.dist 1 k) (1 + k),
      Polynomial.C (H.linCoeff 1 k j) * P j).coeff (k + 1) = 0 := by
    rw [Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Polynomial.coeff_C_mul]
    rcases eq_or_ne j (k + 1) with rfl | hne
    · simp [h0]
    · have hjle := (Finset.mem_Icc.mp hj).2
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [H.natDegree_eq j]; omega), mul_zero]
  exact hLHS (hcoeff.trans hRHS)

end Basics

/-! ### Discrete commutative hypergroup realization on `ℕ` -/

section CommHypergroupStructure

variable {P : ℕ → ℝ[X]} (H : PolynomialHypergroup P)

/-- Point-mass convolution measure on `ℕ` induced by a polynomial hypergroup:
`∑ k ∈ Icc (Nat.dist m n) (m + n), ENNReal.ofReal (H.linCoeff m n k) • δ_k`. -/
@[expose]
noncomputable def convMeasure (m n : ℕ) : Measure ℕ :=
  ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n), ENNReal.ofReal (H.linCoeff m n k) • Measure.dirac k

/-- Definitional unfolding of `PolynomialHypergroup.convMeasure`. -/
theorem convMeasure_def (m n : ℕ) : H.convMeasure m n =
    ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n), ENNReal.ofReal (H.linCoeff m n k) • Measure.dirac k :=
  rfl

/-- Evaluation of `H.convMeasure m n` on any subset `s : Set ℕ`. -/
@[grind =]
theorem convMeasure_apply (m n : ℕ) (s : Set ℕ) :
    H.convMeasure m n s =
      ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n),
        s.indicator (fun k ↦ ENNReal.ofReal (H.linCoeff m n k)) k := by
  classical
  rw [convMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.of_discrete),
    Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

/-- Point mass of `H.convMeasure m n` at a single natural number `j`. -/
@[simp, grind =]
theorem convMeasure_singleton (m n j : ℕ) :
    H.convMeasure m n {j} = ENNReal.ofReal (H.linCoeff m n j) := by
  rw [convMeasure_apply]; simp only [Set.indicator_singleton, Pi.single_apply, Finset.sum_ite_eq']
  split_ifs with hj <;> [rfl; simp [H.linCoeff_eq_zero_of_not_mem hj]]

/-- Every convolution measure `H.convMeasure m n` is a Borel probability measure on `ℕ`. -/
theorem isProbabilityMeasure_convMeasure (m n : ℕ) :
    IsProbabilityMeasure (H.convMeasure m n) := by
  refine ⟨?_⟩; rw [convMeasure_apply]; simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ H.linCoeff_nonneg m n k),
    H.linCoeff_sum_eq_one m n, ENNReal.ofReal_one]

/-- Support characterization for `H.convMeasure m n`:
`k ∈ (H.convMeasure m n).support ↔ 0 < H.linCoeff m n k`. -/
@[simp, grind =]
theorem mem_support_convMeasure_iff (m n k : ℕ) :
    k ∈ (H.convMeasure m n).support ↔ 0 < H.linCoeff m n k := by
  rw [Measure.mem_support_iff_forall]
  refine ⟨fun h ↦ ?_, fun h U hU ↦ (convMeasure_singleton H m n k ▸
    ENNReal.ofReal_pos.mpr h).trans_le (measure_mono (Set.singleton_subset_iff.mpr
      (mem_of_mem_nhds hU)))⟩
  have hpos := h {k} ((isOpen_discrete {k}).mem_nhds (Set.mem_singleton k))
  rwa [convMeasure_singleton, ENNReal.ofReal_pos] at hpos

/-- Topological support of `H.convMeasure m n` is contained in `Finset.Icc (Nat.dist m n) (m + n)`.
-/
theorem support_convMeasure_subset (m n : ℕ) :
    (H.convMeasure m n).support ⊆ (Finset.Icc (Nat.dist m n) (m + n) : Set ℕ) := fun k hk ↦ by
  rw [mem_support_convMeasure_iff] at hk
  exact by_contra fun hnot ↦ hk.ne' (H.linCoeff_eq_zero_of_not_mem hnot)

/-- Integrability of any function `f : ℕ → E` against `H.convMeasure m n`. -/
theorem integrable_convMeasure {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (m n : ℕ) :
    Integrable f (H.convMeasure m n) := by
  have _ : IsProbabilityMeasure (H.convMeasure m n) := H.isProbabilityMeasure_convMeasure m n
  have hfin : (H.convMeasure m n).support.Finite :=
    (Finset.Icc (Nat.dist m n) (m + n)).finite_toSet.subset (H.support_convMeasure_subset m n)
  have hcont : Continuous f := continuous_of_discreteTopology
  obtain ⟨C, hC⟩ := hfin.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  exact Integrable.of_bound hcont.aestronglyMeasurable C
    (Filter.Eventually.mono Measure.support_mem_ae fun t ht ↦ hC t ht)

/-- Bochner integral of any function `f : ℕ → ℂ` against `H.convMeasure m n`. -/
theorem integral_convMeasure (f : ℕ → ℂ) (m n : ℕ) :
    ∫ t, f t ∂(H.convMeasure m n) =
      ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n), (H.linCoeff m n k : ℂ) * f k := by
  rw [convMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (H.linCoeff_nonneg m n k),
      Complex.real_smul]
  · exact fun k _ ↦
      (integrable_dirac (f := f) (a := k) (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Commutativity of the convolution measure `H.convMeasure m n = H.convMeasure n m`. -/
theorem convMeasure_comm (m n : ℕ) : H.convMeasure m n = H.convMeasure n m := by
  rw [convMeasure_def, convMeasure_def, Nat.dist_comm, add_comm m n]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [H.linCoeff_comm m n k]

private lemma sum_Icc_mul_sum_Icc (s : Finset ℕ) (w : ℕ → ℂ) (c : ℕ → ℕ → ℝ) (N B : ℕ)
    (hbound : ∀ t ∈ s, ∀ u ∈ Finset.Icc (Nat.dist t N) (t + N), u ≤ B)
    (hc : ∀ t ∈ s, ∀ u, u ∉ Finset.Icc (Nat.dist t N) (t + N) → c t u = 0) (h : ℕ → ℂ) :
    ∑ t ∈ s, w t * ∑ u ∈ Finset.Icc (Nat.dist t N) (t + N), (c t u : ℂ) * h u =
      ∑ u ∈ Finset.Iic B, (∑ t ∈ s, w t * (c t u : ℂ)) * h u := by
  have h1 : ∀ t ∈ s, ∑ u ∈ Finset.Icc (Nat.dist t N) (t + N), (c t u : ℂ) * h u =
      ∑ u ∈ Finset.Iic B, (c t u : ℂ) * h u := fun t ht ↦
    Finset.sum_subset (fun u hu ↦ Finset.mem_Iic.mpr (hbound t ht u hu))
      fun u _ hu_not ↦ by rw [hc t ht u hu_not, Complex.ofReal_zero, zero_mul]
  calc
    ∑ t ∈ s, w t * ∑ u ∈ Finset.Icc (Nat.dist t N) (t + N), (c t u : ℂ) * h u
      = ∑ t ∈ s, ∑ u ∈ Finset.Iic B, w t * (c t u : ℂ) * h u :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [h1 t ht, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ u ∈ Finset.Iic B, (∑ t ∈ s, w t * (c t u : ℂ)) * h u := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]

/-- Canonical commutative locally compact Borel hypergroup structure on discrete `ℕ` induced by a
polynomial hypergroup `H`, with `idElem = 0`, `inv = id`, and `conv m n = H.convMeasure m n`. -/
@[expose, instance_reducible]
noncomputable def toCommHypergroup (H : PolynomialHypergroup P) : CommHypergroup ℕ where
  idElem := 0
  inv := id
  conv m n := ⟨H.convMeasure m n, H.isProbabilityMeasure_convMeasure m n⟩
  continuous_inv := continuous_id
  inv_inv _ := rfl
  inv_idElem := rfl
  conv_idElem_left n := by simp [convMeasure_def, Nat.dist_zero_left, H.linCoeff_zero_left]
  conv_idElem_right m := by simp [convMeasure_def, Nat.dist_zero_right, H.linCoeff_zero_right]
  isCompact_support_conv m n := ((Finset.Icc (Nat.dist m n) (m + n)).finite_toSet.subset
    (H.support_convMeasure_subset m n)).isCompact
  ae_mem_support_conv _ _ := Measure.support_mem_ae
  support_conv_compact_subset K L hK hL := by
    have hKf := hK.finite_of_discrete; have hLf := hL.finite_of_discrete
    refine ⟨(Finset.Iic (hKf.toFinset.sup id + hLf.toFinset.sup id) : Set ℕ),
      (Finset.Iic _).finite_toSet.isCompact, fun m hm n hn t ht ↦ ?_⟩
    have hsub := Finset.mem_Icc.mp (Finset.mem_coe.mp (H.support_convMeasure_subset m n ht))
    have hm_le : m ≤ hKf.toFinset.sup id := Finset.le_sup (f := id) (hKf.mem_toFinset.mpr hm)
    have hn_le : n ≤ hLf.toFinset.sup id := Finset.le_sup (f := id) (hLf.mem_toFinset.mpr hn)
    rw [Finset.mem_coe, Finset.mem_Iic]; omega
  continuous_integral_conv _ := continuous_of_discreteTopology
  conv_assoc_integral h m n p := by
    change ∫ t, (∫ u, h u ∂(H.convMeasure t p)) ∂(H.convMeasure m n) =
        ∫ s, (∫ u, h u ∂(H.convMeasure m s)) ∂(H.convMeasure n p)
    rw [H.integral_convMeasure _ m n, H.integral_convMeasure _ n p]
    simp_rw [H.integral_convMeasure h]
    have hL := sum_Icc_mul_sum_Icc (Finset.Icc (Nat.dist m n) (m + n))
      (fun t ↦ (H.linCoeff m n t : ℂ)) (fun t u ↦ H.linCoeff t p u) p (m + n + p)
      (fun t ht u hu ↦ by
        have := (Finset.mem_Icc.mp ht).2; have := (Finset.mem_Icc.mp hu).2; omega)
      (fun t _ u hu ↦ H.linCoeff_eq_zero_of_not_mem hu) h
    have hR_comm : ∑ s ∈ Finset.Icc (Nat.dist n p) (n + p), (H.linCoeff n p s : ℂ) *
          ∑ u ∈ Finset.Icc (Nat.dist m s) (m + s), (H.linCoeff m s u : ℂ) * h u =
        ∑ s ∈ Finset.Icc (Nat.dist n p) (n + p), (H.linCoeff n p s : ℂ) *
          ∑ u ∈ Finset.Icc (Nat.dist s m) (s + m), (H.linCoeff s m u : ℂ) * h u :=
      Finset.sum_congr rfl fun s _ ↦ congrArg _ (by
        rw [Nat.dist_comm, add_comm m s]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [H.linCoeff_comm m s u])
    have hR := sum_Icc_mul_sum_Icc (Finset.Icc (Nat.dist n p) (n + p))
      (fun s ↦ (H.linCoeff n p s : ℂ)) (fun s u ↦ H.linCoeff s m u) m (m + n + p)
      (fun s hs u hu ↦ by
        have := (Finset.mem_Icc.mp hs).2; have := (Finset.mem_Icc.mp hu).2; omega)
      (fun s _ u hu ↦ H.linCoeff_eq_zero_of_not_mem hu) h
    rw [hL, hR_comm, hR]
    refine Finset.sum_congr rfl fun u _ ↦ congrArg (· * h u) ?_
    have hswap : ∑ t ∈ Finset.Icc (Nat.dist n p) (n + p),
          (H.linCoeff n p t : ℂ) * (H.linCoeff t m u : ℂ) =
        ∑ s ∈ Finset.Icc (Nat.dist n p) (n + p),
          (H.linCoeff n p s : ℂ) * (H.linCoeff m s u : ℂ) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [H.linCoeff_comm s m u]
    rw [hswap]; exact_mod_cast H.linCoeff_assoc m n p u
  conv_inv m n := by
    change H.convMeasure m n = (H.convMeasure n m).map id
    rw [Measure.map_id, H.convMeasure_comm m n]
  idElem_mem_support_conv_iff m n := by
    change 0 ∈ (H.convMeasure m n).support ↔ m = n; rw [H.mem_support_convMeasure_iff]
    exact ⟨fun h ↦ by_contra fun hne ↦
      h.ne' (H.linCoeff_support m n 0 (Or.inl (Nat.dist_pos_of_ne hne))),
      fun h ↦ h ▸ H.linCoeff_diag_pos m⟩
  conv_comm m n := Subtype.ext (H.convMeasure_comm m n)

/-- Identity element of `H.toCommHypergroup` is `0`. -/
@[simp] theorem idElem_toCommHypergroup (H : PolynomialHypergroup P) :
    H.toCommHypergroup.idElem = 0 := rfl

/-- Involution of `H.toCommHypergroup` is the identity map. -/
@[simp] theorem inv_toCommHypergroup (H : PolynomialHypergroup P) (n : ℕ) :
    H.toCommHypergroup.inv n = n := rfl

/-- Underlying Borel measure of `H.toCommHypergroup.conv m n` is `H.convMeasure m n`. -/
@[simp] theorem conv_toCommHypergroup (H : PolynomialHypergroup P) (m n : ℕ) :
    (H.toCommHypergroup.conv m n : Measure ℕ) = H.convMeasure m n := rfl

/-- Convolution evaluation formula on a polynomial hypergroup:
`convEval h m n = ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n), (H.linCoeff m n k : ℂ) * h k`. -/
theorem convEval_eq (h : C(ℕ, ℂ)) (m n : ℕ) :
    @Hypergroup.convEval ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup h m n =
      ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n), (H.linCoeff m n k : ℂ) * h k := by
  rw [@Hypergroup.convEval_def ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup,
    conv_toCommHypergroup, H.integral_convMeasure h m n]

end CommHypergroupStructure

/-! ### Exponentials, `m`-sines, and iterated-derivative moment sequences -/

section Characterizations

variable {P : ℕ → ℝ[X]}

private noncomputable def complexSeq (H : PolynomialHypergroup P) : Polynomial.Sequence ℂ where
  elems' n := (P n).map (algebraMap ℝ ℂ)
  degree_eq' n := by rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
    H.degree_eq n]

private noncomputable def complexBasis (H : PolynomialHypergroup P) : Module.Basis ℕ ℂ ℂ[X] :=
  (H.complexSeq).basis fun n ↦
    IsUnit.mk0 _ (Polynomial.leadingCoeff_ne_zero.mpr (H.complexSeq.ne_zero n))

private lemma complexBasis_apply (H : PolynomialHypergroup P) (n : ℕ) :
    H.complexBasis n = (P n).map (algebraMap ℝ ℂ) := by simp [complexBasis, complexSeq]

private lemma complexPoly_ne_zero (H : PolynomialHypergroup P) (n : ℕ) :
    (P n).map (algebraMap ℝ ℂ) ≠ 0 := H.complexSeq.ne_zero n

private lemma complexPoly_natDegree (H : PolynomialHypergroup P) (n : ℕ) :
    ((P n).map (algebraMap ℝ ℂ)).natDegree = n := by
  rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, H.natDegree_eq n]

private lemma complexPoly_one_eq (H : PolynomialHypergroup P) :
    (P 1).map (algebraMap ℝ ℂ) =
      Polynomial.C (((P 1).map (algebraMap ℝ ℂ)).coeff 1) * Polynomial.X +
        Polynomial.C (((P 1).map (algebraMap ℝ ℂ)).coeff 0) :=
  Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq (H.complexPoly_natDegree 1))

private lemma complexPoly_one_coeff_one_ne_zero (H : PolynomialHypergroup P) :
    ((P 1).map (algebraMap ℝ ℂ)).coeff 1 ≠ 0 := by
  nth_rw 2 [← H.complexPoly_natDegree 1]
  exact Polynomial.leadingCoeff_ne_zero.mpr (H.complexPoly_ne_zero 1)

private lemma linearization_complex (H : PolynomialHypergroup P) (m n : ℕ) :
    (P m).map (algebraMap ℝ ℂ) * (P n).map (algebraMap ℝ ℂ) =
      ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n),
        Polynomial.C (H.linCoeff m n k : ℂ) * (P k).map (algebraMap ℝ ℂ) := by
  simpa [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_C] using
    congrArg (Polynomial.map (algebraMap ℝ ℂ)) (H.linearization m n)

private lemma eq_succ_of_Icc_one_eq (H : PolynomialHypergroup P) {f g : ℕ → ℂ} {r : ℕ}
    (hsum : ∑ j ∈ Finset.Icc (Nat.dist 1 r) (1 + r), (H.linCoeff 1 r j : ℂ) * f j =
      ∑ j ∈ Finset.Icc (Nat.dist 1 r) (1 + r), (H.linCoeff 1 r j : ℂ) * g j)
    (hprev : ∀ j < r + 1, f j = g j) : f (r + 1) = g (r + 1) := by
  have hmem : r + 1 ∈ Finset.Icc (Nat.dist 1 r) (1 + r) := by
    rw [Finset.mem_Icc]; refine ⟨?_, by omega⟩; rw [Nat.dist]; omega
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hsum
  rw [Finset.sum_congr rfl fun j hj ↦ by
    have hIcc := (Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2).2
    have hne := (Finset.mem_erase.mp hj).1; rw [hprev j (by omega)]] at hsum
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (H.linCoeff_one_succ_pos r).ne')
    (add_right_cancel hsum)

/-- Characterization of exponential functions on a polynomial hypergroup (`[Sze12] Thm 2.2`):
`m : C(ℕ, ℂ)` is exponential if and only if `m n = ((P n).map (algebraMap ℝ ℂ)).eval z` for some
`z : ℂ`. -/
theorem isExponential_iff (H : PolynomialHypergroup P) (m : C(ℕ, ℂ)) :
    @Hypergroup.IsExponential ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup m ↔
      ∃ z : ℂ, ∀ n : ℕ, m n = ((P n).map (algebraMap ℝ ℂ)).eval z := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  constructor
  · intro hm
    let Q := (P 1).map (algebraMap ℝ ℂ)
    have hQ1 : Q.coeff 1 ≠ 0 := H.complexPoly_one_coeff_one_ne_zero
    let z : ℂ := (m 1 - Q.coeff 0) / Q.coeff 1
    refine ⟨z, fun n ↦ ?_⟩
    induction n using Nat.strong_induction_on with | ind n ih =>
    match n with
    | 0 =>
      have hid := hm.apply_idElem; rw [H.idElem_toCommHypergroup] at hid
      rw [hid, H.eval_zero, Polynomial.map_one, Polynomial.eval_one]
    | 1 =>
      change m 1 = Q.eval z; dsimp only [Q]; rw [H.complexPoly_one_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Q, z]
      rw [mul_div_cancel₀ _ (by simpa [Q] using hQ1), sub_add_cancel]
    | k + 2 =>
      let r := k + 1
      have hconv := hm.convEval_eq 1 r; rw [H.convEval_eq m 1 r] at hconv
      have hpoly := congrArg (Polynomial.eval z) (H.linearization_complex 1 r)
      simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C] at hpoly
      exact H.eq_succ_of_Icc_one_eq (by rw [hconv, ih 1 (by omega), ih r (by omega), hpoly])
        (fun j hj ↦ ih j hj)
  · rintro ⟨z, hm⟩
    refine ⟨fun hm0 ↦ ?_, fun i j ↦ ?_⟩
    · have h0 := DFunLike.congr_fun hm0 0
      rw [hm 0, H.eval_zero, Polynomial.map_one, Polynomial.eval_one] at h0; exact one_ne_zero h0
    · rw [H.convEval_eq m i j]
      have hpoly := congrArg (Polynomial.eval z) (H.linearization_complex i j)
      simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C] at hpoly
      rw [hm i, hm j, hpoly]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hm k]

/-- Characterization of `m`-sine functions on a polynomial hypergroup (`[Sze12] Thm 2.5`):
when `m n = ((P n).map (algebraMap ℝ ℂ)).eval z`, `s : C(ℕ, ℂ)` is an `m`-sine if and only if
`s n = c * (Polynomial.derivative ((P n).map (algebraMap ℝ ℂ))).eval z` for some `c : ℂ`. -/
theorem isMSine_iff (H : PolynomialHypergroup P) {m s : C(ℕ, ℂ)} {z : ℂ}
    (hm : ∀ n : ℕ, m n = ((P n).map (algebraMap ℝ ℂ)).eval z) :
    @Hypergroup.IsMSine ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup m s ↔
      ∃ c : ℂ, ∀ n : ℕ,
        s n = c * (Polynomial.derivative ((P n).map (algebraMap ℝ ℂ))).eval z := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  have deriv_eq : ∀ (c : ℂ) (i j : ℕ),
      ∑ k ∈ Finset.Icc (Nat.dist i j) (i + j), (H.linCoeff i j k : ℂ) *
          (c * (Polynomial.derivative ((P k).map (algebraMap ℝ ℂ))).eval z) =
      (c * (Polynomial.derivative ((P i).map (algebraMap ℝ ℂ))).eval z) * m j +
        m i * (c * (Polynomial.derivative ((P j).map (algebraMap ℝ ℂ))).eval z) := by
    intro c i j
    have hd := congrArg (fun q ↦ c * (Polynomial.derivative q).eval z) (H.linearization_complex i j)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sum, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C] at hd
    rw [hm i, hm j, show (c * (Polynomial.derivative ((P i).map (algebraMap ℝ ℂ))).eval z) *
        ((P j).map (algebraMap ℝ ℂ)).eval z + ((P i).map (algebraMap ℝ ℂ)).eval z *
        (c * (Polynomial.derivative ((P j).map (algebraMap ℝ ℂ))).eval z) =
      c * ((Polynomial.derivative ((P i).map (algebraMap ℝ ℂ))).eval z *
        ((P j).map (algebraMap ℝ ℂ)).eval z + ((P i).map (algebraMap ℝ ℂ)).eval z *
        (Polynomial.derivative ((P j).map (algebraMap ℝ ℂ))).eval z) from by ring,
      hd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  constructor
  · intro hs
    have hm_exp := (H.isExponential_iff m).mpr ⟨z, hm⟩
    let Q := (P 1).map (algebraMap ℝ ℂ)
    have hQ1 : (Polynomial.derivative Q).eval z ≠ 0 := by
      have hQd : (Polynomial.derivative Q).eval z = Q.coeff 1 := by
        dsimp only [Q]; nth_rw 1 [H.complexPoly_one_eq]; simp
      exact hQd ▸ H.complexPoly_one_coeff_one_ne_zero
    let c : ℂ := s 1 / (Polynomial.derivative Q).eval z
    refine ⟨c, fun n ↦ ?_⟩
    induction n using Nat.strong_induction_on with | ind n ih =>
    match n with
    | 0 =>
      have hs0 : s 0 = 0 := by rw [← H.idElem_toCommHypergroup]; exact hs.apply_idElem hm_exp
      rw [hs0, H.eval_zero, Polynomial.map_one, Polynomial.derivative_one, Polynomial.eval_zero,
        mul_zero]
    | 1 => change s 1 = c * (Polynomial.derivative Q).eval z; simp [c, div_mul_cancel₀ _ hQ1]
    | k + 2 =>
      let r := k + 1
      have hs_conv := hs 1 r; rw [H.convEval_eq s 1 r] at hs_conv
      exact H.eq_succ_of_Icc_one_eq (by rw [hs_conv, ih 1 (by omega), ih r (by omega),
        deriv_eq c 1 r]) (fun j hj ↦ ih j hj)
  · rintro ⟨c, hs⟩ i j
    rw [H.convEval_eq s i j, hs i, hs j, ← deriv_eq c i j]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hs k]

/-- Inside any variety `V` on a polynomial hypergroup, the `m`-sine submodule has dimension at most
`1`. -/
theorem finrank_mSineSubmodule_le_one (H : PolynomialHypergroup P)
    (V : @Hypergroup.Variety ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup) (m : C(ℕ, ℂ)) :
    Module.finrank ℂ
      (@Hypergroup.mSineSubmodule ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup V m) ≤ 1 := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  by_cases hm0 : m 0 = (1 / 2 : ℂ)
  · have hle : Hypergroup.mSineSubmodule V m ≤ ℂ ∙ m := fun s hs ↦ by
      have hs_eq : s = (2 * s 0) • m := by
        ext j
        have hj := (Hypergroup.mem_mSineSubmodule_iff.mp hs).2 0 j
        rw [H.convEval_eq s 0 j] at hj
        have hsum : ∑ k ∈ Finset.Icc (Nat.dist 0 j) (0 + j), (H.linCoeff 0 j k : ℂ) * s k =
            s j := by simp [Nat.dist_zero_left, H.linCoeff_zero_left]
        rw [hsum, hm0] at hj
        simpa [smul_apply, smul_eq_mul, mul_assoc] using
          (show s j = 2 * s 0 * m j by linear_combination 2 * hj)
      rw [hs_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    refine (Submodule.finrank_mono hle).trans ?_
    rcases eq_or_ne m 0 with rfl | hm_ne
    · rw [Submodule.finrank_eq_zero.mpr (by simp)]; exact Nat.zero_le _
    · exact (finrank_span_singleton hm_ne).le
  · let ev1 : Hypergroup.mSineSubmodule V m →ₗ[ℂ] ℂ :=
      { toFun := fun s ↦ s.val 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective ev1 := by
      rw [injective_iff_map_eq_zero]
      intro s hs1
      have hs_sine : Hypergroup.IsMSine m s.val :=
          (Hypergroup.mem_mSineSubmodule_iff.mp s.property).2
      have hs0 : s.val 0 = 0 := by
        have h00 := hs_sine 0 0; rw [H.convEval_eq s.val 0 0] at h00
        simp only [Nat.dist_self, add_zero, Finset.Icc_self, Finset.sum_singleton,
          H.linCoeff_zero_left 0 0, ↓reduceIte, Complex.ofReal_one, one_mul] at h00
        exact (mul_eq_zero.mp (show (1 - 2 * m 0) * s.val 0 = 0 by linear_combination h00)
          ).resolve_left fun hz ↦ hm0 (by linear_combination -hz / 2)
      suffices hzero : ∀ n : ℕ, s.val n = 0 from Subtype.ext (DFunLike.ext _ _ hzero)
      intro n
      induction n using Nat.strong_induction_on with | ind n ih =>
      match n with
      | 0 => exact hs0
      | 1 => exact hs1
      | k + 2 =>
        have h1r := hs_sine 1 (k + 1)
        rw [H.convEval_eq s.val 1 (k + 1), ih 1 (by omega), ih (k + 1) (by omega), zero_mul,
          mul_zero, add_zero] at h1r
        exact H.eq_succ_of_Icc_one_eq (by simpa using h1r) (fun j hj ↦ ih j hj)
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Module.finrank_self ℂ)

/-- On the full space `⊤`, the `m`-sine submodule associated to an exponential `m` has dimension
`1`. -/
theorem finrank_mSineSubmodule_top_eq_one (H : PolynomialHypergroup P) {m : C(ℕ, ℂ)}
    (hm : @Hypergroup.IsExponential ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup m) :
    Module.finrank ℂ
      (@Hypergroup.mSineSubmodule ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup ⊤ m) = 1 := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  obtain ⟨z, hz⟩ := (H.isExponential_iff m).mp hm
  let s₀ : C(ℕ, ℂ) := ⟨fun n ↦ (Polynomial.derivative ((P n).map (algebraMap ℝ ℂ))).eval z,
    continuous_of_discreteTopology⟩
  have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 1
    change (Polynomial.derivative ((P 1).map (algebraMap ℝ ℂ))).eval z = 0 at h1
    nth_rw 1 [H.complexPoly_one_eq] at h1
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      mul_one, Polynomial.derivative_C, add_zero, Polynomial.eval_C] at h1
    exact H.complexPoly_one_coeff_one_ne_zero h1
  have hsub : Hypergroup.mSineSubmodule (⊤ : Hypergroup.Variety ℕ) m = ℂ ∙ s₀ := by
    ext s; rw [Hypergroup.mem_mSineSubmodule_iff, Submodule.mem_span_singleton]
    simp only [Hypergroup.Variety.mem_top, true_and, H.isMSine_iff hz]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, DFunLike.ext _ _ fun n ↦ by simp [s₀, hc n]⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, fun n ↦ by rw [← hc]; rfl⟩⟩
  rw [hsub]; exact finrank_span_singleton hs₀_ne

/-- Iterated polynomial derivatives evaluated at `z : ℂ`,
`k ↦ (n ↦ (Polynomial.derivative^[k] ((P n).map (algebraMap ℝ ℂ))).eval z)`,
form a moment sequence of arbitrary order `N` for the exponential `n ↦ (P n).eval z`. -/
theorem isMomentSeqFor_iteratedDeriv (H : PolynomialHypergroup P) (z : ℂ) (N : ℕ) :
    @Hypergroup.IsMomentSeqFor ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup
      ⟨fun n ↦ ((P n).map (algebraMap ℝ ℂ)).eval z, continuous_of_discreteTopology⟩
      (fun k ↦ ⟨fun n ↦ (Polynomial.derivative^[k] ((P n).map (algebraMap ℝ ℂ))).eval z,
        continuous_of_discreteTopology⟩) N := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  refine ⟨(H.isExponential_iff _).mpr ⟨z, fun _ ↦ rfl⟩, by ext n; simp, fun k _ x y ↦ ?_⟩
  rw [H.convEval_eq _ x y]
  have hderiv := congrArg (fun q ↦ (Polynomial.derivative^[k] q).eval z)
    (H.linearization_complex x y)
  rw [Polynomial.iterate_derivative_sum] at hderiv
  simp only [← Polynomial.smul_eq_C_mul, Polynomial.iterate_derivative_smul,
    Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul] at hderiv
  simp only [ContinuousMap.coe_mk]
  rw [← hderiv, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, nsmul_eq_mul, Polynomial.eval_natCast, Nat.succ_eq_add_one,
    ← mul_assoc]
  rw [← Finset.sum_range_reflect (fun j ↦ (Nat.choose k j : ℂ) *
    (Polynomial.derivative^[k - j] ((P x).map (algebraMap ℝ ℂ))).eval z *
    (Polynomial.derivative^[j] ((P y).map (algebraMap ℝ ℂ))).eval z) (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [show k + 1 - 1 - j = k - j by omega, Nat.sub_sub_self hjle, Nat.choose_symm hjle]

end Characterizations

/-! ### Spectral synthesis on polynomial hypergroups -/

section Synthesis

variable {P : ℕ → ℝ[X]}

private lemma dense_of_forall_agree_le {S : Set C(ℕ, ℂ)}
    (hS : ∀ (g : C(ℕ, ℂ)) (N : ℕ), ∃ f ∈ S, ∀ n ≤ N, f n = g n) : closure S = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro g; rw [mem_closure_iff_nhds]; intro U hU
  obtain ⟨s, r, hr, hball⟩ :=
    ((PaperLib.ContinuousMap.withSeminorms_compactSeminorm ℂ ℂ).mem_nhds_iff g U).mp hU
  have hKfin : ((s.sup id : Compacts ℕ) : Set ℕ).Finite := (s.sup id).isCompact.finite_of_discrete
  obtain ⟨f, hfS, hf_agree⟩ := hS g (hKfin.toFinset.sup id)
  refine ⟨f, hball ?_, hfS⟩
  have hball_eq : s.sup (PaperLib.ContinuousMap.compactSeminorm ℂ ℂ) =
      PaperLib.ContinuousMap.compactSeminorm ℂ ℂ (s.sup id) :=
    (PaperLib.ContinuousMap.compactSeminorm_finset_sup s id).symm
  rw [hball_eq, Seminorm.mem_ball, PaperLib.ContinuousMap.compactSeminorm_lt_iff hr]
  intro n hn; simp [hf_agree n (Finset.le_sup (f := id) (hKfin.mem_toFinset.mpr hn)), hr]

private lemma eval_zero_iterate_deriv_self (H : PolynomialHypergroup P) (n : ℕ) :
    (Polynomial.derivative^[n] ((P n).map (algebraMap ℝ ℂ))).eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, show ((P n).map (algebraMap ℝ ℂ)).coeff n =
      ((P n).map (algebraMap ℝ ℂ)).leadingCoeff by
      rw [Polynomial.leadingCoeff, H.complexPoly_natDegree n]]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    (Polynomial.leadingCoeff_ne_zero.mpr (H.complexPoly_ne_zero n))

/-- Spectral synthesis on the full variety `⊤ = C(ℕ, ℂ)` (`[Sze12] Thm 6.7` for `V = ⊤`). -/
theorem isSynthesizable_top (H : PolynomialHypergroup P) :
    @Hypergroup.IsSynthesizable ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup ⊤ := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  let mom : ℕ → C(ℕ, ℂ) := fun k ↦ ⟨fun n ↦
    (Polynomial.derivative^[k] ((P n).map (algebraMap ℝ ℂ))).eval 0, continuous_of_discreteTopology⟩
  let S : Submodule ℂ C(ℕ, ℂ) := Submodule.span ℂ
    {φ : C(ℕ, ℂ) | φ ∈ (⊤ : Hypergroup.Variety ℕ) ∧ Hypergroup.IsExpMonomial φ}
  have hspan_le : Submodule.span ℂ (Set.range mom) ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    rcases eq_or_ne (mom k) 0 with h0 | hne
    · rw [h0]; exact Submodule.zero_mem S
    · exact Submodule.subset_span
        ⟨trivial, _, (H.isMomentSeqFor_iteratedDeriv 0 k).isExpMonomialOf le_rfl hne⟩)
  have hagree : ∀ (g : C(ℕ, ℂ)) (N : ℕ), ∃ f ∈ (Submodule.span ℂ (Set.range mom) :
      Set C(ℕ, ℂ)), ∀ n ≤ N, f n = g n := fun g N ↦ by
    let res : C(ℕ, ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) :=
      { toFun := fun f i ↦ f i.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let v : Fin (N + 1) → (Fin (N + 1) → ℂ) := fun k ↦ res (mom k.val)
    have hv_indep : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun c hc k ↦ by
      have hc_coord : ∀ n : ℕ, ∀ hn : n < N + 1, c ⟨n, hn⟩ = 0 := fun n ↦ by
        induction n using Nat.strong_induction_on with | ind n ih =>
        intro hn; have hzero := congrFun hc ⟨n, hn⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hzero
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n, hn⟩ : Fin (N + 1))),
          Finset.sum_eq_zero (fun j hj ↦ by
            rcases lt_trichotomy j.val n with hlt | heq | hgt
            · rw [ih j.val hlt j.isLt, zero_mul]
            · exact absurd (Fin.ext heq) (Finset.mem_erase.mp hj).1
            · have hdeg : ((P n).map (algebraMap ℝ ℂ)).natDegree < j.val :=
                (H.complexPoly_natDegree n).symm ▸ hgt
              change c j * (Polynomial.derivative^[j.val] ((P n).map (algebraMap ℝ ℂ))).eval 0 = 0
              rw [Polynomial.iterate_derivative_eq_zero hdeg, Polynomial.eval_zero, mul_zero]),
          add_zero] at hzero
        exact (mul_eq_zero.mp hzero).resolve_right (H.eval_zero_iterate_deriv_self n)
      exact hc_coord k.val k.isLt
    have hres_mem : res g ∈ Submodule.span ℂ (Set.range v) := (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hv_indep, Fintype.card_fin, Module.finrank_fin_fun])
      ).symm ▸ Submodule.mem_top
    rw [show Set.range v = res '' Set.range (fun k : Fin (N + 1) ↦ mom k.val) by ext; simp [v],
      ← Submodule.map_span] at hres_mem
    obtain ⟨f, hf_mem, hfeq⟩ := Submodule.mem_map.mp hres_mem
    refine ⟨f, Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.val, rfl⟩) hf_mem,
      fun n hn ↦ congrFun hfeq ⟨n, Nat.lt_succ_of_le hn⟩⟩
  intro g _; exact closure_mono (SetLike.coe_subset_coe.mpr hspan_le)
    ((dense_of_forall_agree_le hagree).symm ▸ Set.mem_univ g)

private noncomputable def evalPairing (H : PolynomialHypergroup P) (p : ℂ[X]) (f : C(ℕ, ℂ)) : ℂ :=
  (H.complexBasis.repr p).sum fun n c ↦ c * f n

private lemma evalPairing_zero_left (H : PolynomialHypergroup P) (f : C(ℕ, ℂ)) :
    H.evalPairing 0 f = 0 := by simp [evalPairing]

private lemma evalPairing_add_left (H : PolynomialHypergroup P) (p q : ℂ[X]) (f : C(ℕ, ℂ)) :
    H.evalPairing (p + q) f = H.evalPairing p f + H.evalPairing q f := by
  simp only [evalPairing, map_add]
  exact Finsupp.sum_add_index (fun _ _ ↦ zero_mul _) (fun _ _ _ _ ↦ add_mul _ _ _)

private lemma evalPairing_smul_left (H : PolynomialHypergroup P) (a : ℂ) (p : ℂ[X]) (f : C(ℕ, ℂ)) :
    H.evalPairing (a • p) f = a * H.evalPairing p f := by
  simp only [evalPairing, map_smul]; rw [Finsupp.sum_smul_index (fun _ ↦ zero_mul _),
    Finsupp.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma evalPairing_complexBasis (H : PolynomialHypergroup P) (n : ℕ) (f : C(ℕ, ℂ)) :
    H.evalPairing (H.complexBasis n) f = f n := by simp [evalPairing]

private lemma evalPairing_finset_sum_smul (H : PolynomialHypergroup P) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (k : ι → ℕ) (f : C(ℕ, ℂ)) :
    H.evalPairing (∑ i ∈ s, c i • H.complexBasis (k i)) f = ∑ i ∈ s, c i * f (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [H.evalPairing_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, H.evalPairing_add_left,
      H.evalPairing_smul_left, H.evalPairing_complexBasis, ih, Finset.sum_insert hi]

private lemma evalPairing_mul_complexBasis (H : PolynomialHypergroup P) (m : ℕ) (p : ℂ[X])
    (f : C(ℕ, ℂ)) : H.evalPairing (H.complexBasis m * p) f = H.evalPairing p
      (@Hypergroup.translate ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup m f) := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  have hp : p ∈ Submodule.span ℂ (Set.range H.complexBasis) :=
    H.complexBasis.span_eq ▸ Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem _ hq =>
    obtain ⟨n, rfl⟩ := hq; nth_rw 1 [H.complexBasis_apply m]; nth_rw 1 [H.complexBasis_apply n]
    rw [H.linearization_complex m n, show ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n),
          Polynomial.C (H.linCoeff m n k : ℂ) * (P k).map (algebraMap ℝ ℂ) =
        ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n), (H.linCoeff m n k : ℂ) • H.complexBasis k from
        Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.smul_eq_C_mul, H.complexBasis_apply k],
      H.evalPairing_finset_sum_smul, ← H.convEval_eq f m n, Hypergroup.convEval_comm f m n,
      H.evalPairing_complexBasis]; rfl
  | zero => rw [mul_zero, H.evalPairing_zero_left, H.evalPairing_zero_left]
  | add _ _ _ _ ih₁ ih₂ => rw [mul_add, H.evalPairing_add_left, H.evalPairing_add_left, ih₁, ih₂]
  | smul _ _ _ ih => rw [mul_smul_comm, H.evalPairing_smul_left, H.evalPairing_smul_left, ih]

private noncomputable def annihilatorIdeal (H : PolynomialHypergroup P)
    (V : @Hypergroup.Variety ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup) : Ideal ℂ[X] where
  carrier := {p : ℂ[X] | ∀ f ∈ V, H.evalPairing p f = 0}
  zero_mem' f _ := H.evalPairing_zero_left f
  add_mem' ha hb f hf := by rw [H.evalPairing_add_left, ha f hf, hb f hf, add_zero]
  smul_mem' q p hp := by
    let _ : CommHypergroup ℕ := H.toCommHypergroup
    change ∀ f ∈ V, H.evalPairing (q * p) f = 0
    have hq : q ∈ Submodule.span ℂ (Set.range H.complexBasis) :=
      H.complexBasis.span_eq ▸ Submodule.mem_top
    induction hq using Submodule.span_induction with
    | mem _ hr =>
      obtain ⟨m, rfl⟩ := hr
      exact fun f hf ↦ by rw [H.evalPairing_mul_complexBasis]; exact hp _ (V.translate_mem m hf)
    | zero => exact fun f _ ↦ by rw [zero_mul, H.evalPairing_zero_left]
    | add _ _ _ _ ih₁ ih₂ =>
      exact fun f hf ↦ by rw [add_mul, H.evalPairing_add_left, ih₁ f hf, ih₂ f hf, add_zero]
    | smul _ _ _ ih =>
      exact fun f hf ↦ by rw [smul_mul_assoc, H.evalPairing_smul_left, ih f hf, mul_zero]

private lemma complexBasis_repr_eq_zero_of_natDegree_lt (H : PolynomialHypergroup P) {R : ℂ[X]}
    {n m : ℕ} (hR : R.degree ≤ n) (hm : n < m) : H.complexBasis.repr R m = 0 := by
  have hmem : R ∈ Polynomial.degreeLE ℂ n := Polynomial.mem_degreeLE.mpr hR
  have hspan : Polynomial.degreeLE ℂ n = Submodule.span ℂ (H.complexBasis '' Set.Iic n) := by
    rw [show H.complexBasis '' Set.Iic n = H.complexSeq '' Set.Iic n by
      ext q; simp [H.complexBasis_apply, complexSeq]]
    exact (H.complexSeq.span_degreeLE fun _ _ ↦
      IsUnit.mk0 _ (Polynomial.leadingCoeff_ne_zero.mpr (H.complexSeq.ne_zero _))).symm
  rw [hspan, Module.Basis.mem_span_image] at hmem
  exact by_contra fun hne ↦ not_le_of_gt hm (hmem (Finsupp.mem_support_iff.mpr hne))

private lemma complexBasis_repr_natDegree_ne_zero (H : PolynomialHypergroup P) {R : ℂ[X]}
    (hR : R ≠ 0) : H.complexBasis.repr R R.natDegree ≠ 0 := by
  intro h0
  have hsum : R = ∑ m ∈ Finset.range R.natDegree, H.complexBasis.repr R m • H.complexBasis m := by
    have hlin := H.complexBasis.linearCombination_repr R
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin; nth_rw 1 [← hlin]
    refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr ?_)
      (fun m _ hm_not ↦ by rw [Finsupp.notMem_support_iff.mp hm_not, zero_smul])
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
    · exact Finsupp.mem_support_iff.mp hm h0
    · exact Finsupp.mem_support_iff.mp hm
        (H.complexBasis_repr_eq_zero_of_natDegree_lt Polynomial.degree_le_natDegree hgt)
  have hdeg_lt : R.degree < R.natDegree := by
    nth_rw 1 [hsum]; refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    change _ < (WithBot.some R.natDegree); rw [Finset.sup_lt_iff (WithBot.bot_lt_coe R.natDegree)]
    intro m hm; refine (Polynomial.degree_smul_le _ _).trans_lt ?_
    rw [H.complexBasis_apply m, Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
      H.degree_eq m]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hm)
  rw [Polynomial.degree_eq_natDegree hR] at hdeg_lt; exact lt_irrefl _ hdeg_lt

private lemma variety_eq_top_of_annihilatorIdeal_eq_bot (H : PolynomialHypergroup P)
    (V : @Hypergroup.Variety ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup)
    (hI_bot : H.annihilatorIdeal V = ⊥) : V = ⊤ := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  have hagree : ∀ (g : C(ℕ, ℂ)) (N : ℕ), ∃ f ∈ (V : Set C(ℕ, ℂ)), ∀ n ≤ N, f n = g n := fun g N ↦ by
    let res : C(ℕ, ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ) :=
      { toFun := fun f i ↦ f i.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let W : Submodule ℂ (Fin (N + 1) → ℂ) := V.toSubmodule.map res
    have hW_top : W = ⊤ := by
      by_contra hne
      obtain ⟨v, hv⟩ : ∃ v : Fin (N + 1) → ℂ, v ∉ W :=
        by_contra fun h ↦ by push Not at h; exact hne (eq_top_iff.mpr fun v _ ↦ h v)
      obtain ⟨φ, hφ_ann, hφv⟩ : ∃ φ : Module.Dual ℂ (Fin (N + 1) → ℂ),
          φ ∈ W.dualAnnihilator ∧ φ v ≠ 0 := by_contra fun h ↦ by
        push Not at h; exact hv ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W v).mp h)
      have hpi : ∀ u : Fin (N + 1) → ℂ, u = ∑ i : Fin (N + 1), u i • Pi.single i (1 : ℂ) :=
        fun u ↦ by ext j; simp [Finset.sum_apply, Pi.single_apply]
      let c : Fin (N + 1) → ℂ := fun i ↦ φ (Pi.single i 1)
      let p : ℂ[X] := ∑ i : Fin (N + 1), c i • H.complexBasis i.val
      have hp_mem : p ∈ H.annihilatorIdeal V := fun f hf ↦ by
        rw [show H.evalPairing p f = ∑ i : Fin (N + 1), c i * f i.val from
          H.evalPairing_finset_sum_smul Finset.univ c (fun i ↦ i.val) f]
        have hφ_res := (Submodule.mem_dualAnnihilator φ).mp hφ_ann _ ⟨f, hf, rfl⟩
        rw [hpi (res f), map_sum] at hφ_res
        simpa [res, c, smul_eq_mul, mul_comm] using hφ_res
      have hp0 : p = 0 := by rwa [hI_bot, Ideal.mem_bot] at hp_mem
      have hc0 : ∀ i : Fin (N + 1), c i = 0 := fun i ↦ by
        have hi := congrArg (fun q ↦ H.complexBasis.repr q i.val) hp0
        simp only [p, map_sum, map_smul, Module.Basis.repr_self, map_zero, sum_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, FunLike.coe_zero,
          Pi.zero_apply] at hi
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [show i.val ≠ (j : ℕ) from
          fun h ↦ hji (Fin.ext h.symm)]) (fun hi_not ↦ absurd (Finset.mem_univ i) hi_not)] at hi
        simpa using hi
      apply hφv; rw [hpi v, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, smul_eq_mul, show φ (Pi.single i 1) = c i from rfl, hc0 i, mul_zero]
    obtain ⟨f, hfV, hfeq⟩ := hW_top ▸ Submodule.mem_top (x := res g)
    exact ⟨f, hfV, fun n hn ↦ congrFun hfeq ⟨n, Nat.lt_succ_of_le hn⟩⟩
  ext f; simp only [Hypergroup.Variety.mem_top, iff_true]
  have hcl := dense_of_forall_agree_le hagree
  rw [V.isClosed.closure_eq] at hcl; change f ∈ (V : Set C(ℕ, ℂ)); rw [hcl]; exact Set.mem_univ f

private lemma finiteDimensional_of_generator_ne_zero (H : PolynomialHypergroup P)
    (V : @Hypergroup.Variety ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup)
    {Q : ℂ[X]} (hQ_mem : Q ∈ H.annihilatorIdeal V) (hQne : Q ≠ 0) :
    FiniteDimensional ℂ
      (@Hypergroup.Variety.toSubmodule ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup V) := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  let d := Q.natDegree
  let resV : V.toSubmodule →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun f i ↦ f.val i.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine FiniteDimensional.of_injective resV ((injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_)
  suffices hfn : ∀ n : ℕ, f.val n = 0 from Subtype.ext (DFunLike.ext _ _ hfn)
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  by_cases hnd : n < d
  · exact congrFun hf ⟨n, hnd⟩
  · let k := n - d; let R : ℂ[X] := Polynomial.X ^ k * Q
    have hR_ne : R ≠ 0 := mul_ne_zero (pow_ne_zero k Polynomial.X_ne_zero) hQne
    have hR_deg : R.natDegree = n := by
      rw [Polynomial.natDegree_mul (pow_ne_zero k Polynomial.X_ne_zero) hQne,
        Polynomial.natDegree_X_pow]; change k + d = n; omega
    have hpair : H.evalPairing R f.val = 0 :=
      (H.annihilatorIdeal V).mul_mem_left (Polynomial.X ^ k) hQ_mem f.val f.property
    have hpair_sum : H.evalPairing R f.val =
        ∑ m ∈ Finset.range (n + 1), H.complexBasis.repr R m * f.val m := by
      rw [evalPairing, Finsupp.sum]
      refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr ?_)
        (fun m _ hm_not ↦ by rw [Finsupp.notMem_support_iff.mp hm_not, zero_mul])
      exact by_contra fun hge ↦ (Finsupp.mem_support_iff.mp hm)
        (H.complexBasis_repr_eq_zero_of_natDegree_lt
          (hR_deg ▸ Polynomial.degree_le_natDegree) (not_lt.mp hge))
    rw [hpair_sum, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun m hm ↦ by rw [ih m (Finset.mem_range.mp hm), mul_zero]),
      zero_add] at hpair
    exact (mul_eq_zero.mp hpair).resolve_left (hR_deg ▸ H.complexBasis_repr_natDegree_ne_zero hR_ne)

/-- Spectral synthesis on a polynomial hypergroup (`[Sze12] Thm 6.7`): every variety
`V : Hypergroup.Variety ℕ` is synthesizable. -/
theorem isSynthesizable (H : PolynomialHypergroup P)
    (V : @Hypergroup.Variety ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup) :
    @Hypergroup.IsSynthesizable ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup V := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  let I : Ideal ℂ[X] := H.annihilatorIdeal V
  have _ : Submodule.IsPrincipal I := IsPrincipalIdealRing.principal I
  let Q : ℂ[X] := Submodule.IsPrincipal.generator I
  have hI_span : Ideal.span {Q} = I := Submodule.IsPrincipal.span_singleton_generator I
  rcases eq_or_ne Q 0 with hQ0 | hQne
  · have hI_bot : I = ⊥ := by rw [← hI_span, hQ0, Ideal.span_singleton_eq_bot.mpr rfl]
    rw [H.variety_eq_top_of_annihilatorIdeal_eq_bot V hI_bot]; exact H.isSynthesizable_top
  · have hQ_mem : Q ∈ I := hI_span ▸ Ideal.subset_span rfl
    have _ : FiniteDimensional ℂ V.toSubmodule :=
      H.finiteDimensional_of_generator_ne_zero V hQ_mem hQne
    exact V.isSynthesizable_of_finiteDimensional

end Synthesis

/-! ### Chebyshev polynomial hypergroup realization -/

section Chebyshev

private noncomputable def chebyshevLinCoeff (m n k : ℕ) : ℝ :=
  if k = Nat.dist m n ∧ k = m + n then 1 else if k = Nat.dist m n ∨ k = m + n then 1 / 2 else 0

private lemma sum_Icc_chebyshevLinCoeff {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (m n : ℕ) (g : ℕ → M) :
    ∑ k ∈ Finset.Icc (Nat.dist m n) (m + n), chebyshevLinCoeff m n k • g k =
      (1 / 2 : ℝ) • (g (Nat.dist m n) + g (m + n)) := by
  by_cases hdeq : Nat.dist m n = m + n
  · rw [← hdeq, Finset.Icc_self, Finset.sum_singleton]
    simp only [chebyshevLinCoeff, hdeq, and_self, ↓reduceIte, one_smul]
    rw [← two_smul ℝ (g (m + n)), smul_smul]; norm_num
  · have hdlt : Nat.dist m n < m + n := lt_of_le_of_ne (by rw [Nat.dist]; omega) hdeq
    let s := Finset.Icc (Nat.dist m n) (m + n)
    rw [← Finset.add_sum_erase s _ (Finset.mem_Icc.mpr ⟨le_rfl, hdlt.le⟩),
      ← Finset.add_sum_erase (s.erase _) _
        (Finset.mem_erase.mpr ⟨Ne.symm hdeq, Finset.mem_Icc.mpr ⟨hdlt.le, le_rfl⟩⟩),
      Finset.sum_eq_zero (fun k hk ↦ by
        obtain ⟨hks, hk_sub⟩ := Finset.mem_erase.mp hk
        obtain ⟨hkd, _⟩ := Finset.mem_erase.mp hk_sub; simp [chebyshevLinCoeff, hkd, hks]),
      add_zero, show chebyshevLinCoeff m n (Nat.dist m n) = 1 / 2 by
        simp [chebyshevLinCoeff, hdeq], show chebyshevLinCoeff m n (m + n) = 1 / 2 by
        simp [chebyshevLinCoeff, Ne.symm hdeq], smul_add, add_comm]

/-- Concrete polynomial hypergroup realized by the Chebyshev polynomials of the first kind
`n ↦ Polynomial.Chebyshev.T ℝ n`, with normalization point `x₀ = 1` and linearization coefficients
`linCoeff m n k = 1` if `k = Nat.dist m n = m + n`, `1 / 2` if `k ∈ {Nat.dist m n, m + n}` and
`Nat.dist m n < m + n`, and `0` otherwise. -/
@[expose]
noncomputable def chebyshevT : PolynomialHypergroup (fun n : ℕ ↦ Polynomial.Chebyshev.T ℝ n) where
  natDegree_eq n := by simp
  eval_zero := by simp
  x₀ := 1
  eval_x₀ n := by simp
  linCoeff m n k :=
    if k = Nat.dist m n ∧ k = m + n then 1 else if k = Nat.dist m n ∨ k = m + n then 1 / 2 else 0
  linCoeff_nonneg _ _ _ := by split_ifs <;> norm_num
  linCoeff_support m n k hk := by
    rw [Nat.dist] at hk ⊢; simp [show k ≠ m - n + (n - m) by omega, show k ≠ m + n by omega]
  linCoeff_diag_pos n := by simp only [Nat.dist_self]; by_cases hn : 0 = n + n <;> simp [hn]
  linearization m n := by
    have hprod := Polynomial.Chebyshev.T_mul_T_nat_real m n
    rw [show Int.natAbs ((m : ℤ) - n) = Nat.dist m n by rw [Nat.dist]; omega,
      show (m : ℤ) + n = ↑(m + n) by push_cast; rfl,
      add_comm (Polynomial.Chebyshev.T ℝ ↑(m + n))] at hprod
    have hsum := sum_Icc_chebyshevLinCoeff m n (fun k ↦ Polynomial.Chebyshev.T ℝ k)
    simp only [chebyshevLinCoeff, Polynomial.smul_eq_C_mul] at hsum hprod
    exact hprod.trans hsum.symm

/-- Scoped canonical commutative hypergroup instance on `ℕ` induced by `chebyshevT`. -/
noncomputable scoped instance instCommHypergroupChebyshevT : CommHypergroup ℕ :=
  chebyshevT.toCommHypergroup

/-- Explicit convolution evaluation formula on the Chebyshev polynomial hypergroup `chebyshevT`. -/
theorem convEval_chebyshevT (h : C(ℕ, ℂ)) (m n : ℕ) :
    Hypergroup.convEval h m n = (1 / 2 : ℂ) * (h (Nat.dist m n) + h (m + n)) := by
  rw [chebyshevT.convEval_eq h m n]
  have hsum := sum_Icc_chebyshevLinCoeff m n (fun k ↦ h k)
  simp only [chebyshevLinCoeff, Complex.real_smul] at hsum; simpa [chebyshevT] using hsum

/-- Every variety on the Chebyshev polynomial hypergroup `chebyshevT` is synthesizable. -/
theorem chebyshevT_isSynthesizable (V : Hypergroup.Variety ℕ) : Hypergroup.IsSynthesizable V :=
  chebyshevT.isSynthesizable V

/-- Positive exponential witness on `chebyshevT`: `1` is exponential (at `z = 1`). -/
theorem isExponential_one_chebyshevT : Hypergroup.IsExponential (1 : C(ℕ, ℂ)) :=
  (chebyshevT.isExponential_iff 1).mpr ⟨1, fun n ↦ by simp⟩

/-- Negative witness on `chebyshevT`: the constant function `2` is not exponential. -/
theorem not_isExponential_two_chebyshevT : ¬ Hypergroup.IsExponential
    (ContinuousMap.const ℕ (2 : ℂ)) := by intro hm; have h0 := hm.apply_idElem; simp at h0

end Chebyshev

end PolynomialHypergroup

end PaperLib
