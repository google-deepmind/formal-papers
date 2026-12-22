module

public import PaperLib.Optimization.SumOfSquares.ZeroReduction

import PaperLib.Optimization.SumOfSquares.LawrencePrism
import PaperLib.Probability.Moments.Hamburger
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Convexity, SOS-Convexity, and Sum-of-Squares in One, Two, and Vanishing Three Variables

This module proves that global polynomial convexity and SOS-convexity coincide in one and two
variables and deduces the SOS-convexity and sum-of-squares characterization for ternary homogeneous
convex forms vanishing at a nonzero point:

1. **Univariate polynomials (arbitrary degree, not necessarily homogeneous)**: every globally
   convex polynomial `p : MvPolynomial (Fin 1) ℝ` is SOS-convex
   (`isSOSConvex_of_convexOn_univ`, `isSOSConvex_iff_convexOn_fin_one`).
2. **Bivariate homogeneous forms (arbitrary degree `d : ℕ`)**: every homogeneous binary form
   `p : MvPolynomial (Fin 2) ℝ` is globally convex iff it is SOS-convex
   (`isSOSConvex_iff_convexOn_of_isHomogeneous_fin_two`); in even degree `d = 2 * m + 2`,
   dehomogenizing at `(t, 1)` and applying the four-square Lawrence prism factorization yields an
   explicit `4 × 2` homogeneous degree-`m` matrix factorization `hessianMatrix p = Vᵀ * V`
   (`exists_four_by_two_hessianMatrix_of_isHomogeneous_of_convexOn`).
3. **Sum-of-squares consequences and low-degree sharpness**: convex binary forms of degree `d ≥ 2`
   are sums of squares (`isSumSq_of_isHomogeneous_of_convexOn_fin_two`), degree-`0` forms are
   sums of squares iff nonnegative (`isSumSq_iff_eval_nonneg_of_isHomogeneous_zero_fin_two`), and
   `-1` (`d = 0`) and `X 0` (`d = 1`, vanishing at `![0, 1] ≠ 0`) are convex and SOS-convex yet
   not sums of squares, alongside nontrivial `Fin 1` and `Fin 2` positive and negative witnesses.
4. **Ternary convex forms vanishing at a nonzero point**: any homogeneous globally convex ternary
   polynomial `p : MvPolynomial (Fin 3) ℝ` of degree `d : ℕ` with `eval z p = 0` for `z ≠ 0`
   reduces via `exists_linearEquiv_rename_castSucc_of_eval_eq_zero` to a binary form and is
   therefore SOS-convex for all `d` and `IsSumSq` whenever `d ≠ 1`
   (`isSOSConvex_and_isSumSq_of_isHomogeneous_fin_three_of_eval_eq_zero`), with degree-`4`
   positive and degree-`1` sharpness witnesses.

## Main declarations

* `Optimization.SumOfSquares.isSOSConvex_of_convexOn_univ`,
  `Optimization.SumOfSquares.isSOSConvex_iff_convexOn_fin_one`,
  `Optimization.SumOfSquares.exists_four_by_two_hessianMatrix_of_isHomogeneous_of_convexOn`,
  `Optimization.SumOfSquares.isSOSConvex_iff_convexOn_of_isHomogeneous_fin_two`,
  `Optimization.SumOfSquares.isSumSq_of_isHomogeneous_of_convexOn_fin_two`,
  `Optimization.SumOfSquares.isSumSq_iff_eval_nonneg_of_isHomogeneous_zero_fin_two`,
  `Optimization.SumOfSquares.univariate_nonhomogeneous_convex_witness`,
  `Optimization.SumOfSquares.bivariate_quartic_convex_sos_witness`,
  `Optimization.SumOfSquares.bivariate_quadratic_not_convex_witness`,
  `Optimization.SumOfSquares.bivariate_degree_zero_and_one_sharpness_witness`.
* `Optimization.SumOfSquares.isSOSConvex_and_isSumSq_of_isHomogeneous_fin_three_of_eval_eq_zero`,
  `Optimization.SumOfSquares.isSOSConvex_of_convexOn_of_isHomogeneous_fin_three_of_eval_eq_zero`,
  `Optimization.SumOfSquares.isSumSq_of_convexOn_of_isHomogeneous_fin_three_of_eval_eq_zero`,
  `Optimization.SumOfSquares.ternary_convex_zero_quartic_witness`,
  `Optimization.SumOfSquares.ternary_degree_one_convex_zero_sharpness_witness`.

## References

* Amir Ali Ahmadi, Grigoriy Blekherman, Pablo A. Parrilo, *Convex Ternary Quartics Are
  SOS-Convex*, arXiv:2404.14440 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

section UnivariateAndBivariateConvex

private noncomputable def toPoly1 : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] Polynomial ℝ :=
  aeval (fun _ ↦ Polynomial.X)

private noncomputable def ofPoly1 : Polynomial ℝ →ₐ[ℝ] MvPolynomial (Fin 1) ℝ :=
  Polynomial.aeval (X (0 : Fin 1))

private lemma ofPoly1_toPoly1 (q : MvPolynomial (Fin 1) ℝ) : ofPoly1 (toPoly1 q) = q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [toPoly1, ofPoly1]
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i
    simp [toPoly1, ofPoly1]

private lemma eval_toPoly1 (q : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    (toPoly1 q).eval t = eval (fun _ : Fin 1 ↦ t) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [toPoly1]
  | add _ _ hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X _ i hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    simp [toPoly1]

/-- **Univariate Convexity Implies SOS-Convexity**: every globally convex univariate real
polynomial `p : MvPolynomial (Fin 1) ℝ` (not necessarily homogeneous) is SOS-convex. -/
theorem isSOSConvex_of_convexOn_univ {p : MvPolynomial (Fin 1) ℝ}
    (hp : ConvexOn ℝ Set.univ (fun x : Fin 1 → ℝ ↦ eval x p)) : IsSOSConvex p := by
  have hhess := (convexOn_iff_forall_eval_hessianForm_nonneg p).mp hp
  have hp''_nonneg : ∀ t : ℝ, 0 ≤ (toPoly1 (pderiv 0 (pderiv 0 p))).eval t := fun t ↦ by
    simpa [eval_toPoly1, eval_hessianForm, Fin.sum_univ_one] using hhess (fun _ ↦ t) (fun _ ↦ 1)
  obtain ⟨u₀, v₀, huv⟩ := Polynomial.exists_sq_add_sq_of_eval_nonneg hp''_nonneg
  have hfac : pderiv (0 : Fin 1) (pderiv 0 p) = ofPoly1 u₀ ^ 2 + ofPoly1 v₀ ^ 2 := by
    have h := congrArg ofPoly1 huv; rwa [ofPoly1_toPoly1, map_add, map_pow, map_pow] at h
  refine ⟨2, Matrix.of fun k _ ↦ if k = 0 then ofPoly1 u₀ else ofPoly1 v₀, ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i; fin_cases j
  simpa [hessianMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, ← sq]
    using hfac

/-- **Univariate Equivalence of Convexity and SOS-Convexity**: a univariate real polynomial
`p : MvPolynomial (Fin 1) ℝ` is SOS-convex if and only if it is globally convex on `ℝ`. -/
theorem isSOSConvex_iff_convexOn_fin_one (p : MvPolynomial (Fin 1) ℝ) :
    IsSOSConvex p ↔ ConvexOn ℝ Set.univ (fun x : Fin 1 → ℝ ↦ eval x p) :=
  ⟨fun h ↦ h.convexOn, isSOSConvex_of_convexOn_univ⟩

private noncomputable def dehomFin2 : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
  aeval ![Polynomial.X, 1]

private lemma eval_dehomFin2 (q : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (dehomFin2 q).eval t = eval ![t, 1] q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [dehomFin2]
  | add _ _ hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X _ i hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    fin_cases i <;> simp [dehomFin2]

private lemma natDegree_dehomFin2_le {k : ℕ} {q : MvPolynomial (Fin 2) ℝ}
    (hq : q.IsHomogeneous k) : (dehomFin2 q).natDegree ≤ k := by
  induction hq using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq =>
    rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hp hq)
  | monomial e r he =>
    have he' : e 0 + e 1 = k := by
      rw [← he, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_two]
      simp
    have hval : dehomFin2 (monomial e r) = Polynomial.C r * Polynomial.X ^ e 0 := by
      rw [dehomFin2, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
        Fin.prod_univ_two]
      simp [Polynomial.algebraMap_eq]
    rw [hval]
    exact (Polynomial.natDegree_C_mul_X_pow_le r (e 0)).trans (by omega)

private noncomputable def rehomFin2 (m : ℕ) (f : Polynomial ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ r ∈ Finset.range (m + 1),
    C (f.coeff r) * X (0 : Fin 2) ^ r * X (1 : Fin 2) ^ (m - r)

private lemma isHomogeneous_rehomFin2 (m : ℕ) (f : Polynomial ℝ) :
    (rehomFin2 m f).IsHomogeneous m := by
  refine IsHomogeneous.sum _ _ _ fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h1 : (C (f.coeff r) * X (0 : Fin 2) ^ r).IsHomogeneous r := by
    simpa using ((isHomogeneous_X ℝ (0 : Fin 2)).pow r).C_mul (f.coeff r)
  have h2 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
  have hmul := h1.mul (by simpa using h2.pow (m - r))
  rwa [show r + (m - r) = m by omega] at hmul

private lemma dehomFin2_rehomFin2 {m : ℕ} {f : Polynomial ℝ} (hf : f.natDegree ≤ m) :
    dehomFin2 (rehomFin2 m f) = f := by
  simp only [rehomFin2, map_sum, map_mul, map_pow, dehomFin2, aeval_C, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, Polynomial.algebraMap_eq]
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow]
  rw [← Finset.sum_range_add_sum_Ico (fun r ↦ Polynomial.C (f.coeff r) * Polynomial.X ^ r)
    (Nat.succ_le_succ hf)]
  have hzero : ∑ r ∈ Finset.Ico (f.natDegree + 1) (m + 1),
      Polynomial.C (f.coeff r) * Polynomial.X ^ r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Finset.mem_Ico.mp hr).1, map_zero, zero_mul]
  rw [hzero, add_zero]

private lemma eval_smul_of_isHomogeneous_fin2 {k : ℕ} {q : MvPolynomial (Fin 2) ℝ}
    (hq : q.IsHomogeneous k) (a : ℝ) (x : Fin 2 → ℝ) :
    eval (a • x) q = a ^ k * eval x q := by
  induction hq using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp₁ hp₂ => simp [map_add, hp₁, hp₂, mul_add]
  | monomial e r he =>
    simp only [eval_monomial, Pi.smul_apply, smul_eq_mul]
    rw [show e.prod (fun i j ↦ (a * x i) ^ j) = e.prod (fun i j ↦ a ^ j * x i ^ j) from
        Finsupp.prod_congr fun _ _ ↦ mul_pow _ _ _,
      Finsupp.prod_mul, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    have hdeg : ∑ i ∈ e.support, e i = k := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using he
    rw [hdeg]; ring

private lemma eq_of_isHomogeneous_of_dehomFin2_eq {k : ℕ} {p q : MvPolynomial (Fin 2) ℝ}
    (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous k) (hdehom : dehomFin2 p = dehomFin2 q) :
    p = q := by
  refine MvPolynomial.funext fun x ↦ ?_
  have hne1 : ∀ (a b : ℝ), b ≠ 0 → eval ![a, b] p = eval ![a, b] q := fun a b hb ↦ by
    have hvec : (![a, b] : Fin 2 → ℝ) = b • ![a / b, 1] := by
      ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb]
    rw [hvec, eval_smul_of_isHomogeneous_fin2 hp, eval_smul_of_isHomogeneous_fin2 hq,
      ← eval_dehomFin2 p, ← eval_dehomFin2 q, hdehom]
  by_cases hx1 : x 1 = 0
  · let seq : ℕ → Fin 2 → ℝ := fun n ↦ ![x 0, 1 / ((n : ℝ) + 1)]
    have hx_eq : x = ![x 0, 0] := by ext i; fin_cases i <;> [rfl; exact hx1]
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds x) := by
      rw [hx_eq, tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_nhds_unique
      ((MvPolynomial.continuous_eval (p := p)).continuousAt.tendsto.comp hseq_tend)
      (((MvPolynomial.continuous_eval (p := q)).continuousAt.tendsto.comp hseq_tend).congr
        fun n ↦ (hne1 (x 0) (1 / ((n : ℝ) + 1)) (by positivity)).symm)
  · have hx_eq : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx_eq]; exact hne1 (x 0) (x 1) hx1

/-- **Explicit `4 × 2` Homogeneous Matrix Factorization for Convex Binary Even Forms**:
if `p : MvPolynomial (Fin 2) ℝ` is homogeneous of even degree `2 * m + 2` and globally convex on
`ℝ²`, then `hessianMatrix p = Vᵀ * V` for an explicit `4 × 2` polynomial matrix `V` whose entries
are homogeneous of degree `m`. -/
theorem exists_four_by_two_hessianMatrix_of_isHomogeneous_of_convexOn {m : ℕ}
    {p : MvPolynomial (Fin 2) ℝ} (hp : p.IsHomogeneous (2 * m + 2))
    (hconv : ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x p)) :
    ∃ V : Matrix (Fin 4) (Fin 2) (MvPolynomial (Fin 2) ℝ),
      (∀ i j, (V i j).IsHomogeneous m) ∧ hessianMatrix p = Vᵀ * V := by
  have hH_hom : ∀ i j : Fin 2, (pderiv i (pderiv j p)).IsHomogeneous (2 * m) := fun i j ↦ by
    have h := (hp.pderiv (i := j)).pderiv (i := i)
    rwa [show 2 * m + 2 - 1 - 1 = 2 * m by omega] at h
  let A := dehomFin2 (pderiv 0 (pderiv 0 p))
  let B := dehomFin2 (pderiv 0 (pderiv 1 p))
  let C := dehomFin2 (pderiv 1 (pderiv 1 p))
  have hQ : ∀ t u : ℝ, 0 ≤ A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2 := fun t u ↦ by
    have hhess := (convexOn_iff_forall_eval_hessianForm_nonneg p).mp hconv ![t, 1] ![1, u]
    have heq : eval (Sum.elim ![t, 1] ![1, u]) (hessianForm p) =
        A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2 := by
      simp only [eval_hessianForm, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, A, B, C, eval_dehomFin2, pderiv_comm (1 : Fin 2) (0 : Fin 2)]; ring
    rwa [← heq]
  obtain ⟨p₄, q₄, hdeg, hAp, hBp, hCp⟩ := exists_four_sq_repr_of_quad_nonneg
    (natDegree_dehomFin2_le (hH_hom 0 0)) (natDegree_dehomFin2_le (hH_hom 1 1)) hQ
  let V : Matrix (Fin 4) (Fin 2) (MvPolynomial (Fin 2) ℝ) :=
    Matrix.of fun k j ↦ if j = 0 then rehomFin2 m (p₄ k) else rehomFin2 m (q₄ k)
  refine ⟨V, fun k j ↦ by fin_cases j <;> simp [V, isHomogeneous_rehomFin2], ?_⟩
  have hVV_hom : ∀ i j : Fin 2, ((Vᵀ * V) i j).IsHomogeneous (2 * m) := fun i j ↦ by
    rw [Matrix.mul_apply]
    refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    have h1 : (V k i).IsHomogeneous m := by fin_cases i <;> simp [V, isHomogeneous_rehomFin2]
    have h2 : (V k j).IsHomogeneous m := by fin_cases j <;> simp [V, isHomogeneous_rehomFin2]
    simpa [two_mul] using h1.mul h2
  have hdehom_VV : ∀ i j : Fin 2, dehomFin2 ((Vᵀ * V) i j) =
      ∑ k : Fin 4, dehomFin2 (V k i) * dehomFin2 (V k j) := fun i j ↦ by
    rw [Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.transpose_apply]
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two]
  · refine ⟨?_, ?_⟩
    · refine eq_of_isHomogeneous_of_dehomFin2_eq (hH_hom 0 0) (hVV_hom 0 0) ?_
      rw [hessianMatrix_apply, hdehom_VV]
      simp only [V, Matrix.of_apply, ↓reduceIte, ← sq, dehomFin2_rehomFin2 (hdeg _).1]
      exact hAp
    · refine eq_of_isHomogeneous_of_dehomFin2_eq (hH_hom 0 1) (hVV_hom 0 1) ?_
      rw [hessianMatrix_apply, hdehom_VV]
      simp only [V, Matrix.of_apply, ↓reduceIte, one_ne_zero,
        dehomFin2_rehomFin2 (hdeg _).1, dehomFin2_rehomFin2 (hdeg _).2]
      exact hBp
  · refine ⟨?_, ?_⟩
    · refine eq_of_isHomogeneous_of_dehomFin2_eq (hH_hom 1 0) (hVV_hom 1 0) ?_
      rw [hessianMatrix_apply, hdehom_VV]
      simp only [V, Matrix.of_apply, one_ne_zero, ↓reduceIte,
        dehomFin2_rehomFin2 (hdeg _).1, dehomFin2_rehomFin2 (hdeg _).2]
      rw [pderiv_comm 1 0]
      simpa only [mul_comm] using hBp
    · refine eq_of_isHomogeneous_of_dehomFin2_eq (hH_hom 1 1) (hVV_hom 1 1) ?_
      rw [hessianMatrix_apply, hdehom_VV]
      simp only [V, Matrix.of_apply, one_ne_zero, ↓reduceIte, ← sq,
        dehomFin2_rehomFin2 (hdeg _).2]
      exact hCp

/-- **Equivalence of Convexity and SOS-Convexity for Binary Homogeneous Forms**: for every
degree `d : ℕ` and every homogeneous binary polynomial `p : MvPolynomial (Fin 2) ℝ`
(`p.IsHomogeneous d`), `IsSOSConvex p ↔ ConvexOn ℝ Set.univ (fun x ↦ eval x p)`. -/
theorem isSOSConvex_iff_convexOn_of_isHomogeneous_fin_two {d : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.IsHomogeneous d) :
    IsSOSConvex p ↔ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x p) := by
  refine ⟨fun h ↦ h.convexOn, fun hconv ↦ ?_⟩
  rcases d with _ | _ | d'
  · rw [isSOSConvex_iff_isSumSq_hessianForm, hessianForm_eq_zero_of_isHomogeneous_zero hp]
    exact IsSumSq.zero
  · rw [isSOSConvex_iff_isSumSq_hessianForm, hessianForm_eq_zero_of_isHomogeneous_one hp]
    exact IsSumSq.zero
  · rcases Nat.even_or_odd (d' + 2) with ⟨m, _⟩ | hodd
    · obtain ⟨m', rfl⟩ : ∃ m', d' = 2 * m' := ⟨m - 1, by omega⟩
      obtain ⟨V, -, hV⟩ := exists_four_by_two_hessianMatrix_of_isHomogeneous_of_convexOn hp hconv
      exact ⟨4, V, hV⟩
    · have hd3 : 3 ≤ d' + 2 := by
        rcases Nat.eq_zero_or_pos d' with rfl | _
        · exact absurd hodd (by decide)
        · omega
      rw [eq_zero_of_isHomogeneous_odd_of_convexOn hd3 hodd hp hconv]
      exact isSOSConvex_zero

/-- Every globally convex binary homogeneous form of degree `d ≥ 2` is a sum of squares. -/
theorem isSumSq_of_isHomogeneous_of_convexOn_fin_two {d : ℕ} (hd : 2 ≤ d)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p.IsHomogeneous d)
    (hconv : ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x p)) : IsSumSq p :=
  isSumSq_of_isHomogeneous_of_isSOSConvex hd hp
    ((isSOSConvex_iff_convexOn_of_isHomogeneous_fin_two hp).mpr hconv)

/-- A degree-`0` binary form is a sum of squares if and only if its constant value is nonnegative.
-/
theorem isSumSq_iff_eval_nonneg_of_isHomogeneous_zero_fin_two {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.IsHomogeneous 0) : IsSumSq p ↔ 0 ≤ eval 0 p := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
  rw [hp, eval_C]
  refine ⟨fun h ↦ by simpa using MvPolynomial.isSumSq_eval_nonneg h 0, fun h0 ↦ ?_⟩
  have hsq : (C (p.coeff 0) : MvPolynomial (Fin 2) ℝ) = C (Real.sqrt (p.coeff 0)) ^ 2 := by
    rw [← map_pow, Real.sq_sqrt h0]
  rw [hsq]; exact IsSquare.isSumSq (IsSquare.sq _)

/-- Non-vacuity witness on `Fin 1`: the non-homogeneous polynomial `X 0 ^ 4 + X 0` is convex on
`ℝ` and SOS-convex. -/
theorem univariate_nonhomogeneous_convex_witness :
    let p : MvPolynomial (Fin 1) ℝ := X (0 : Fin 1) ^ 4 + X 0
    ConvexOn ℝ Set.univ (fun x : Fin 1 → ℝ ↦ eval x p) ∧ IsSOSConvex p := by
  let p : MvPolynomial (Fin 1) ℝ := X (0 : Fin 1) ^ 4 + X 0
  have hsos : IsSOSConvex p := by
    simpa [p, show (4 : ℕ) = 2 * 2 by norm_num] using
      (isSOSConvex_X_pow_even (0 : Fin 1) 2).add (isSOSConvex_X (0 : Fin 1))
  exact ⟨hsos.convexOn, hsos⟩

/-- Non-vacuity witness on `Fin 2`: `X 0 ^ 4 + X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4` is homogeneous of
degree `4`, globally convex, SOS-convex with an explicit `4 × 2` degree-`1` Hessian factorization,
and a sum of squares. -/
theorem bivariate_quartic_convex_sos_witness :
    let p : MvPolynomial (Fin 2) ℝ := X 0 ^ 4 + X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4
    p.IsHomogeneous 4 ∧
      ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x p) ∧
      IsSOSConvex p ∧
      IsSumSq p ∧
      ∃ V : Matrix (Fin 4) (Fin 2) (MvPolynomial (Fin 2) ℝ),
        (∀ i j, (V i j).IsHomogeneous 1) ∧ hessianMatrix p = Vᵀ * V := by
  let p : MvPolynomial (Fin 2) ℝ := X 0 ^ 4 + X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4
  have hp4 : p.IsHomogeneous 4 := by
    have hx0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
    have hx1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 1
    exact ((hx0.pow 4).add (by simpa using (hx0.pow 2).mul (hx1.pow 2))).add (hx1.pow 4)
  have hconv : ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x p) := by
    rw [convexOn_iff_forall_eval_hessianForm_nonneg]
    intro x y
    have hc1 : ∀ i : Fin 2, pderiv i (1 : MvPolynomial (Fin 2) ℝ) = 0 :=
      fun i ↦ (pderiv i).map_one_eq_zero
    have hc2 : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) ℝ) = 0 := fun i ↦ by
      rw [show (2 : MvPolynomial (Fin 2) ℝ) = 1 + 1 by norm_num, map_add, hc1, add_zero]
    have hc4 : ∀ i : Fin 2, pderiv i (4 : MvPolynomial (Fin 2) ℝ) = 0 := fun i ↦ by
      rw [show (4 : MvPolynomial (Fin 2) ℝ) = 2 + 2 by norm_num, map_add, hc2, add_zero]
    have h00 : pderiv (0 : Fin 2) (pderiv 0 p) = 12 • X 0 ^ 2 + 2 • X 1 ^ 2 := by
      simp only [p, map_add, pderiv_pow, pderiv_mul, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, mul_one, nsmul_eq_mul]
      norm_num; simp only [hc2, hc4]; ring
    have h01 : pderiv (0 : Fin 2) (pderiv 1 p) = 4 • (X 0 * X 1) := by
      simp only [p, map_add, pderiv_pow, pderiv_mul, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero, zero_add, mul_one,
        nsmul_eq_mul]
      norm_num; simp only [hc2, hc4]; ring
    have h11 : pderiv (1 : Fin 2) (pderiv 1 p) = 2 • X 0 ^ 2 + 12 • X 1 ^ 2 := by
      simp only [p, map_add, pderiv_pow, pderiv_mul, pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_mul, zero_add, mul_one,
        nsmul_eq_mul]
      norm_num; simp only [hc2, hc4]; ring
    have hH : eval (Sum.elim x y) (hessianForm p) =
        2 * (6 * x 0 ^ 2 * y 0 ^ 2 + x 1 ^ 2 * y 0 ^ 2 + 4 * x 0 * x 1 * y 0 * y 1 +
          x 0 ^ 2 * y 1 ^ 2 + 6 * x 1 ^ 2 * y 1 ^ 2) := by
      simp only [eval_hessianForm, Fin.sum_univ_two, Fin.isValue,
        pderiv_comm (1 : Fin 2) (0 : Fin 2), h00, h01, h11]
      simp [nsmul_eq_mul]; ring
    rw [hH]
    nlinarith [sq_nonneg (x 0 * y 0), sq_nonneg (x 1 * y 1),
      sq_nonneg (x 1 * y 0 + 2 * x 0 * y 1), sq_nonneg (x 0 * y 1 + 2 * x 1 * y 0)]
  exact ⟨hp4, hconv,
    (isSOSConvex_iff_convexOn_of_isHomogeneous_fin_two hp4).mpr hconv,
    isSumSq_of_isHomogeneous_of_convexOn_fin_two (by decide) hp4 hconv,
    exists_four_by_two_hessianMatrix_of_isHomogeneous_of_convexOn hp4 hconv⟩

/-- Negative non-tautology witness on `Fin 2`: `-(X 0 ^ 2)` is homogeneous of degree `2` and
neither SOS-convex nor globally convex. -/
theorem bivariate_quadratic_not_convex_witness :
    let p : MvPolynomial (Fin 2) ℝ := -(X (0 : Fin 2) ^ 2)
    p.IsHomogeneous 2 ∧ ¬ IsSOSConvex p ∧
      ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x p) := by
  let p : MvPolynomial (Fin 2) ℝ := -(X (0 : Fin 2) ^ 2)
  have hp2 : p.IsHomogeneous 2 := by simpa using ((isHomogeneous_X ℝ (0 : Fin 2)).pow 2).neg
  have hnot_sos : ¬ IsSOSConvex p := not_isSOSConvex_neg_X_zero_sq
  have hnot_conv : ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x p) := by
    rwa [← isSOSConvex_iff_convexOn_of_isHomogeneous_fin_two hp2]
  exact ⟨hp2, hnot_sos, hnot_conv⟩

/-- Sharpness witnesses at degrees `0` and `1` on `Fin 2`: `-1` (`d = 0`) and `X 0` (`d = 1`,
vanishing at `![0, 1] ≠ 0`) are homogeneous, convex, and SOS-convex, yet neither is a sum of
squares. -/
theorem bivariate_degree_zero_and_one_sharpness_witness :
    ((-1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 0 ∧
      ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x (-1 : MvPolynomial (Fin 2) ℝ)) ∧
      IsSOSConvex (-1 : MvPolynomial (Fin 2) ℝ) ∧
      ¬ IsSumSq (-1 : MvPolynomial (Fin 2) ℝ)) ∧
    ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 ∧
      (![0, 1] : Fin 2 → ℝ) ≠ 0 ∧
      eval (![0, 1] : Fin 2 → ℝ) (X (0 : Fin 2)) = 0 ∧
      ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ eval x (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ)) ∧
      IsSOSConvex (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ∧
      ¬ IsSumSq (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ)) := by
  have h0 := degree_zero_convex_not_nonneg_not_isSumSq (Fin 2)
  have h1 := degree_one_convex_not_nonneg_not_isSumSq (0 : Fin 2)
  refine ⟨⟨h0.1, h0.2.2.1, h0.2.1, h0.2.2.2.2⟩,
    ⟨h1.1, fun hz ↦ one_ne_zero (congrFun hz 1), by simp, h1.2.2.1, h1.2.1, h1.2.2.2.2⟩⟩

end UnivariateAndBivariateConvex

/-! ### Part 3: Ternary convex forms vanishing at a nonzero point -/

section TernaryConvexZero

/-- **Ternary Convex Forms Vanishing at a Point**: every homogeneous globally convex ternary
polynomial `p : MvPolynomial (Fin 3) ℝ` of degree `d : ℕ` that vanishes at a nonzero vector
`z ≠ 0` is SOS-convex, and is a sum of squares whenever `d ≠ 1`. -/
theorem isSOSConvex_and_isSumSq_of_isHomogeneous_fin_three_of_eval_eq_zero {d : ℕ}
    {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous d)
    (hconv : ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p))
    {z : Fin 3 → ℝ} (hz : eval z p = 0) (hz0 : z ≠ 0) :
    IsSOSConvex p ∧ (d ≠ 1 → IsSumSq p) := by
  obtain ⟨_, q, _, _, _, hq_hom, hq_conv, hq_ss, hq_sos⟩ :=
    exists_linearEquiv_rename_castSucc_of_eval_eq_zero hp hconv hz hz0
  refine ⟨hq_sos.mpr ((isSOSConvex_iff_convexOn_of_isHomogeneous_fin_two hq_hom).mpr hq_conv),
    fun hd1 ↦ ?_⟩
  rcases d with _ | _ | d'
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp, eval_C] at hz
    have hp0 : p = 0 := by rw [hp, hz, map_zero]
    rw [hp0]
    exact IsSumSq.zero
  · exact absurd rfl hd1
  · exact hq_ss.mpr (isSumSq_of_isHomogeneous_of_convexOn_fin_two (by omega) hq_hom hq_conv)

/-- Every homogeneous globally convex ternary polynomial `p : MvPolynomial (Fin 3) ℝ` of arbitrary
degree `d : ℕ` vanishing at a nonzero vector `z ≠ 0` is SOS-convex. -/
theorem isSOSConvex_of_convexOn_of_isHomogeneous_fin_three_of_eval_eq_zero {d : ℕ}
    {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous d)
    (hconv : ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p))
    {z : Fin 3 → ℝ} (hz : eval z p = 0) (hz0 : z ≠ 0) : IsSOSConvex p :=
  (isSOSConvex_and_isSumSq_of_isHomogeneous_fin_three_of_eval_eq_zero hp hconv hz hz0).1

/-- Every homogeneous globally convex ternary polynomial `p : MvPolynomial (Fin 3) ℝ` of degree
`d ≠ 1` vanishing at a nonzero vector `z ≠ 0` is a sum of squares. -/
theorem isSumSq_of_convexOn_of_isHomogeneous_fin_three_of_eval_eq_zero {d : ℕ} (hd : d ≠ 1)
    {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous d)
    (hconv : ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p))
    {z : Fin 3 → ℝ} (hz : eval z p = 0) (hz0 : z ≠ 0) : IsSumSq p :=
  (isSOSConvex_and_isSumSq_of_isHomogeneous_fin_three_of_eval_eq_zero hp hconv hz hz0).2 hd

/-- Positive non-vacuity witness on `Fin 3`: `(X 0 + X 1) ^ 4` is homogeneous of degree `4`,
globally convex, vanishes at `![1, -1, 0] ≠ 0`, is SOS-convex, and is a sum of squares. -/
theorem ternary_convex_zero_quartic_witness :
    let p : MvPolynomial (Fin 3) ℝ := (X 0 + X 1) ^ 4
    let z : Fin 3 → ℝ := ![1, -1, 0]
    p.IsHomogeneous 4 ∧
      ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p) ∧
      eval z p = 0 ∧
      z ≠ 0 ∧
      IsSOSConvex p ∧
      IsSumSq p := by
  obtain ⟨hp4, hsos, hconv, hz, hz0, -⟩ := zero_reduction_quartic_fin_three_witness
  exact ⟨hp4, hconv, hz, hz0, hsos,
    isSumSq_of_convexOn_of_isHomogeneous_fin_three_of_eval_eq_zero (by decide) hp4 hconv hz hz0⟩

/-- Sharpness witness at degree `1` on `Fin 3`: `X 0` is homogeneous of degree `1`, globally
convex, SOS-convex, and vanishes at `![0, 1, 0] ≠ 0`, yet `¬ IsSumSq (X (0 : Fin 3))`. -/
theorem ternary_degree_one_convex_zero_sharpness_witness :
    let p : MvPolynomial (Fin 3) ℝ := X (0 : Fin 3)
    let z : Fin 3 → ℝ := ![0, 1, 0]
    p.IsHomogeneous 1 ∧
      ConvexOn ℝ Set.univ (fun x : Fin 3 → ℝ ↦ eval x p) ∧
      IsSOSConvex p ∧
      eval z p = 0 ∧
      z ≠ 0 ∧
      ¬ IsSumSq p := by
  have h1 := degree_one_convex_not_nonneg_not_isSumSq (0 : Fin 3)
  refine ⟨h1.1, h1.2.2.1, h1.2.1, by simp, fun hz ↦ one_ne_zero (congrFun hz 1), h1.2.2.2.2⟩

end TernaryConvexZero

end Optimization.SumOfSquares
