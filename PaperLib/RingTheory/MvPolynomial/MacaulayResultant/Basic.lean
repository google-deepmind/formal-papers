module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Macaulay Matrix, Cramer Annihilation, and the Generic Incidence Chart

Constructs the homogeneous monomial index `HomogMonomial`, the universal homogeneous polynomial
tuple `univHomogPoly` over `MvPolynomial (ResultantVar n d) R`, the Macaulay critical degree
`macaulayCritDeg`, the least-index pivot `macaulayPivot`, the Macaulay matrix `macaulayMatrix` and
its non-reduced submatrix `macaulaySubmatrix`, and the affine incidence chart homomorphism
`resultantIncHom` on the locus $x_{n - 1} = 1$.

Over any commutative ring, Cramer's rule annihilates $x_k^D \det(\mathrm{macaulayMatrix})$ on any
common root $x$ (`det_macaulayMatrix_eq_zero_of_eval_eq_zero`), so the universal Macaulay
determinant vanishes identically on the affine incidence chart
(`resultantIncHom_det_macaulayMatrix_eq_zero`). Over a field of characteristic zero, the head-row
and off-corner restriction `resultantBaseIncHom` is injective (`resultantBaseIncHom_injective`) via
a minimal-degree Jacobian argument, each affine chart coordinate satisfies a nonzero Macaulay
determinant relation over the base variables (`exists_poly_root_resultantIncVar`), and the
resulting fraction-field extension is finite (`finite_fractionRing_resultantIncVar`).

## Main definitions

* `PaperLib.MvPolynomial.HomogMonomial`, `PaperLib.MvPolynomial.ResultantVar`,
  `PaperLib.MvPolynomial.univHomogPoly`, `PaperLib.MvPolynomial.evalResultantCoeffs`.
* `PaperLib.MvPolynomial.macaulayCritDeg`, `PaperLib.MvPolynomial.macaulayPivot`,
  `PaperLib.MvPolynomial.macaulayMatrix`, `PaperLib.MvPolynomial.IsNonReducedMonomial`,
  `PaperLib.MvPolynomial.macaulaySubmatrix`.
* `PaperLib.MvPolynomial.lastIdx`, `PaperLib.MvPolynomial.cornerMonomial`,
  `PaperLib.MvPolynomial.lastCornerVar`, `PaperLib.MvPolynomial.ResultantBaseVar`,
  `PaperLib.MvPolynomial.ResultantOffCornerVar`, `PaperLib.MvPolynomial.ResultantIncVar`,
  `PaperLib.MvPolynomial.resultantVarEquivOption`, `PaperLib.MvPolynomial.chartCornerFormula`,
  `PaperLib.MvPolynomial.resultantIncHom`, `PaperLib.MvPolynomial.resultantBaseIncHom`,
  `PaperLib.MvPolynomial.chartVec`, `PaperLib.MvPolynomial.resultantBaseIncFracHom`.

## Main results

* `PaperLib.MvPolynomial.coeff_univHomogPoly`,
  `PaperLib.MvPolynomial.isHomogeneous_univHomogPoly`,
  `PaperLib.MvPolynomial.map_evalResultantCoeffs_univHomogPoly`.
* `PaperLib.MvPolynomial.exists_le_of_mem_homogMonomial_macaulayCritDeg`,
  `PaperLib.MvPolynomial.le_apply_macaulayPivot`, `PaperLib.MvPolynomial.lt_of_lt_macaulayPivot`,
  `PaperLib.MvPolynomial.map_macaulayMatrix`,
  `PaperLib.MvPolynomial.macaulayMatrix_mulVec_monomialVec`,
  `PaperLib.MvPolynomial.macaulayMatrix_diagonal`,
  `PaperLib.MvPolynomial.det_macaulayMatrix_X_pow`,
  `PaperLib.MvPolynomial.det_macaulaySubmatrix_X_pow`,
  `PaperLib.MvPolynomial.det_macaulayMatrix_linear_eq_det`,
  `PaperLib.MvPolynomial.det_macaulayMatrix_mul_monomial_eq_zero_of_eval_eq_zero`,
  `PaperLib.MvPolynomial.det_macaulayMatrix_eq_zero_of_eval_eq_zero`.
* `PaperLib.MvPolynomial.eval_chartVec_map_resultantIncHom_univHomogPoly`,
  `PaperLib.MvPolynomial.resultantIncHom_det_macaulayMatrix_eq_zero`,
  `PaperLib.MvPolynomial.resultantBaseIncHom_injective`,
  `PaperLib.MvPolynomial.resultantBaseIncHom_int_injective`,
  `PaperLib.MvPolynomial.exists_poly_root_resultantIncVar`,
  `PaperLib.MvPolynomial.finite_fractionRing_resultantIncVar`.
* `PaperLib.MvPolynomial.det_macaulayMatrix_fin_two_eq_resultant`: binary Sylvester comparison
  (with concrete `Fin 2` quadratic `example` over `ℤ`).

## References

* F. S. Macaulay, *The Algebraic Theory of Modular Systems*, Cambridge University Press, 1916,
  `doi:10.3792/chmm/1263317740`.
* J.-P. Jouanolou, *Le formalisme du résultant*, Adv. Math. 90 (1991), 117–263,
  `doi:10.1016/0001-8708(91)90031-2`.
* I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, `doi:10.1007/978-0-8176-4771-1`.
* D. A. Cox, J. Little, and D. O'Shea, *Using Algebraic Geometry*, 2nd ed., Graduate Texts in
  Mathematics 185, Springer, 2005, `doi:10.1007/b138611`.
* Projesh Nath Choudhury, Krushnachandra Panigrahy, *Positivity of GCD tensors and their
  determinants*, arXiv:2506.24053 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Homogeneous monomials and universal homogeneous polynomials -/

section HomogMonomialAndUniversal

private lemma finsupp_degree_eq_sum_univ {n : ℕ} (α : Fin n →₀ ℕ) :
    α.degree = ∑ i : Fin n, α i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦ Finsupp.notMem_support_iff.mp h

/-- Multi-indices `α : Fin n →₀ ℕ` of exact total degree `d`, indexing the degree-`d` homogeneous
monomials in `n` variables. -/
abbrev HomogMonomial (n d : ℕ) : Type := {α : Fin n →₀ ℕ // α.degree = d}

/-- The sum of all coordinates of `α : HomogMonomial n d` equals `d`. -/
theorem HomogMonomial.sum_apply {n d : ℕ} (α : HomogMonomial n d) : ∑ i : Fin n, α.val i = d :=
  (finsupp_degree_eq_sum_univ α.val).symm.trans α.property

/-- Every coordinate of `α : HomogMonomial n d` is at most `d`. -/
theorem HomogMonomial.apply_le {n d : ℕ} (α : HomogMonomial n d) (i : Fin n) : α.val i ≤ d :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans α.sum_apply.le

/-- Equivalence between `HomogMonomial n d` and bounded tuples `f : Fin n → Fin (d + 1)` summing
to `d`. -/
def homogMonomialEquivFin (n d : ℕ) :
    HomogMonomial n d ≃ {f : Fin n → Fin (d + 1) // ∑ i, (f i).val = d} where
  toFun α := ⟨fun i ↦ ⟨α.val i, Nat.lt_succ_of_le (α.apply_le i)⟩, α.sum_apply⟩
  invFun f := ⟨⟨Finset.univ.filter fun i ↦ (f.val i).val ≠
    0, fun i ↦ (f.val i).val, fun _ ↦ by simp⟩,
    by rw [Finsupp.degree_apply]; exact (Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦ by
      simpa using h).trans f.property⟩
  left_inv _ := Subtype.ext (Finsupp.ext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (funext fun _ ↦ Fin.ext rfl)

/-- Coordinate evaluation of `homogMonomialEquivFin`. -/
@[simp, grind =] theorem homogMonomialEquivFin_apply_val {n d : ℕ} (α : HomogMonomial n d)
    (i : Fin n) : ((homogMonomialEquivFin n d α).val i).val = α.val i := by rfl

/-- Coordinate evaluation of `(homogMonomialEquivFin n d).symm`. -/
@[simp, grind =] theorem homogMonomialEquivFin_symm_apply_val {n d : ℕ}
    (f : {f : Fin n → Fin (d + 1) // ∑ i, (f i).val = d}) (i : Fin n) :
    ((homogMonomialEquivFin n d).symm f).val i = (f.val i).val := by rfl

/-- Finite enumeration of `HomogMonomial n d` via `homogMonomialEquivFin`. -/
scoped instance instFintypeHomogMonomial (n d : ℕ) :
    Fintype (HomogMonomial n d) :=
  Fintype.ofEquiv {f : Fin n → Fin (d + 1) // ∑ i, (f i).val = d} (homogMonomialEquivFin n d).symm

/-- Indeterminate index type for the universal system of `n` homogeneous polynomials of degrees
`d : Fin n → ℕ`, consisting of pairs `⟨i, β⟩` with `i : Fin n` and `β : HomogMonomial n (d i)`. -/
abbrev ResultantVar (n : ℕ) (d : Fin n → ℕ) : Type := Σ i : Fin n, HomogMonomial n (d i)

/-- The `i`-th universal homogeneous polynomial of degree `d i` in `n` variables over
`MvPolynomial (ResultantVar n d) R`. -/
noncomputable def univHomogPoly (n : ℕ) (d : Fin n → ℕ) (R : Type*) [CommSemiring R]
    (i : Fin n) : MvPolynomial (Fin n) (MvPolynomial (ResultantVar n d) R) :=
  ∑ β : HomogMonomial n (d i), C (X ⟨i, β⟩) * monomial β.val 1

/-- Coefficient of `univHomogPoly n d R i` at `α : Fin n →₀ ℕ`: equals `X ⟨i, ⟨α, h⟩⟩` when
`α.degree = d i` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_univHomogPoly (n : ℕ) (d : Fin n → ℕ) (R : Type*) [CommSemiring R]
    (i : Fin n) (α : Fin n →₀ ℕ) :
    (univHomogPoly n d R i).coeff α = if h : α.degree = d i then X ⟨i, ⟨α, h⟩⟩ else 0 := by
  dsimp only [univHomogPoly]; rw [coeff_sum]; split_ifs with h
  · rw [Finset.sum_eq_single ⟨α, h⟩]
    · simp [C_mul_monomial]
    · intro β _ hne; have hne' : β.val ≠ α := fun heq ↦ hne (Subtype.ext heq)
      simp [C_mul_monomial, coeff_monomial, hne'.symm]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hne' : β.val ≠ α := fun heq ↦ h (heq ▸ β.property)
    simp [C_mul_monomial, coeff_monomial, hne'.symm]

/-- Each universal polynomial `univHomogPoly n d R i` is homogeneous of degree `d i`. -/
theorem isHomogeneous_univHomogPoly (n : ℕ) (d : Fin n → ℕ) (R : Type*) [CommSemiring R]
    (i : Fin n) : (univHomogPoly n d R i).IsHomogeneous (d i) := by
  dsimp only [univHomogPoly]; refine IsHomogeneous.sum _ _ _ fun β _ ↦ ?_
  rw [C_mul_monomial, mul_one]; exact isHomogeneous_monomial _ β.property

/-- Algebra homomorphism evaluating each universal coefficient variable `X ⟨i, β⟩` at
`(F i).coeff β.1`. -/
noncomputable def evalResultantCoeffs {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommSemiring R]
    (F : Fin n → MvPolynomial (Fin n) R) : MvPolynomial (ResultantVar n d) R →ₐ[R] R :=
  aeval fun v ↦ (F v.1).coeff v.2.val

/-- Definitional unfolding of `evalResultantCoeffs`. -/
theorem evalResultantCoeffs_def {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommSemiring R]
    (F : Fin n → MvPolynomial (Fin n) R) :
    evalResultantCoeffs (d := d) F = aeval fun v ↦ (F v.1).coeff v.2.val := by rfl

/-- Evaluating `evalResultantCoeffs F` at `X v` extracts `(F v.1).coeff v.2.1`. -/
@[simp, grind =] theorem evalResultantCoeffs_X {n : ℕ} {d : Fin n → ℕ} {R : Type*}
    [CommSemiring R] (F : Fin n → MvPolynomial (Fin n) R) (v : ResultantVar n d) :
    evalResultantCoeffs (d := d) F (X v) = (F v.1).coeff v.2.val := aeval_X _ v

/-- Specializing `univHomogPoly n d R i` along `evalResultantCoeffs F` recovers `F i` whenever
`F i` is homogeneous of degree `d i`. -/
theorem map_evalResultantCoeffs_univHomogPoly {n : ℕ} {d : Fin n → ℕ} {R : Type*}
    [CommSemiring R] (F : Fin n → MvPolynomial (Fin n) R) {i : Fin n}
    (hF : (F i).IsHomogeneous (d i)) :
    MvPolynomial.map (evalResultantCoeffs (d := d) F) (univHomogPoly n d R i) = F i := by
  ext α; rw [coeff_map, coeff_univHomogPoly]; split_ifs with h
  · simp
  · rw [map_zero, hF.coeff_eq_zero h]

end HomogMonomialAndUniversal

/-! ### 2. Macaulay critical degree, pivot, matrix, and Cramer vanishing -/

section MacaulayMatrix

/-- The Macaulay critical degree $D = 1 + \sum_{i = 0}^{n - 1} (d_i - 1)$ for `d : Fin n → ℕ`. -/
def macaulayCritDeg {n : ℕ} (d : Fin n → ℕ) : ℕ := (∑ i : Fin n, (d i - 1)) + 1

/-- Definitional unfolding of `macaulayCritDeg`. -/
theorem macaulayCritDeg_def {n : ℕ} (d : Fin n → ℕ) :
    macaulayCritDeg d = (∑ i : Fin n, (d i - 1)) + 1 := by rfl

/-- At `n = 0`, the Macaulay critical degree is `1`. -/
@[simp, grind =] theorem macaulayCritDeg_zero (d : Fin 0 → ℕ) : macaulayCritDeg d = 1 := by
  simp [macaulayCritDeg]

/-- When all degrees are `1`, the Macaulay critical degree is `1`. -/
@[simp, grind =] theorem macaulayCritDeg_const_one (n : ℕ) :
    macaulayCritDeg (fun _ : Fin n ↦ 1) = 1 := by simp [macaulayCritDeg]

/-- The Macaulay critical degree is always strictly positive. -/
theorem macaulayCritDeg_pos {n : ℕ} (d : Fin n → ℕ) : 0 < macaulayCritDeg d := Nat.succ_pos _

/-- **Macaulay pigeonhole lemma**: when `1 ≤ d i` for all `i : Fin n`, every monomial
`α : HomogMonomial n (macaulayCritDeg d)` satisfies `d i ≤ α.1 i` for at least one `i : Fin n`. -/
theorem exists_le_of_mem_homogMonomial_macaulayCritDeg {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (α : HomogMonomial n (macaulayCritDeg d)) : ∃ i : Fin n, d i ≤ α.val i := by
  by_contra! hlt
  have h1 : (∑ i : Fin n, α.val i) + n ≤ ∑ i : Fin n, d i := by
    simpa [Finset.sum_add_distrib] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Nat.succ_le_of_lt (hlt i)
  have h2 : ∑ i : Fin n, d i = (∑ i : Fin n, (d i - 1)) + n := by
    simpa [Finset.sum_add_distrib] using
      Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ (Nat.sub_add_cancel (hd i)).symm
  have hdeg : ∑ i : Fin n, α.val i = (∑ i : Fin n, (d i - 1)) + 1 := α.sum_apply
  omega

/-- The least variable index `i : Fin n` such that `d i ≤ α.1 i` for a degree-$D$ monomial `α`. -/
def macaulayPivot {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (α : HomogMonomial n (macaulayCritDeg d)) : Fin n :=
  Fin.find (fun i ↦ d i ≤ α.val i) (exists_le_of_mem_homogMonomial_macaulayCritDeg hd α)

/-- At `i = macaulayPivot hd α`, the monomial `α` has exponent at least `d i`. -/
theorem le_apply_macaulayPivot {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (α : HomogMonomial n (macaulayCritDeg d)) :
    d (macaulayPivot hd α) ≤ α.val (macaulayPivot hd α) := Fin.find_spec (p :=
      fun i ↦ d i ≤ α.val i) _

/-- Below `macaulayPivot hd α`, every `j < macaulayPivot hd α` satisfies `α.1 j < d j`. -/
theorem lt_of_lt_macaulayPivot {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (α : HomogMonomial n (macaulayCritDeg d)) : ∀ j < macaulayPivot hd α, α.val j < d j :=
  fun _ hj ↦ lt_of_not_ge (Fin.find_min _ hj)

/-- Characterization of `macaulayPivot hd α = i` as the least index `i` with `d i ≤ α.1 i`. -/
theorem macaulayPivot_eq_iff {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (α : HomogMonomial n (macaulayCritDeg d)) (i : Fin n) :
    macaulayPivot hd α = i ↔ d i ≤ α.val i ∧ ∀ j < i, α.val j < d j := by
  refine ⟨?_, fun ⟨hi, hmin⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨le_apply_macaulayPivot hd α, lt_of_lt_macaulayPivot hd α⟩
  · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (le_apply_macaulayPivot hd α) (not_le_of_gt (hmin _ hlt))
    · exact absurd hi (not_le_of_gt (lt_of_lt_macaulayPivot hd α i hgt))

/-- Macaulay's square matrix indexed by `HomogMonomial n (macaulayCritDeg d)`, whose row `α`
records the coefficients of $X^{\alpha - d_i e_i} F_i$ where `i = macaulayPivot hd α`. -/
noncomputable def macaulayMatrix {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommSemiring R] (F : Fin n → MvPolynomial (Fin n) R) :
    Matrix (HomogMonomial n (macaulayCritDeg d)) (HomogMonomial n (macaulayCritDeg d)) R :=
  Matrix.of fun α γ ↦
    let i := macaulayPivot hd α
    let δ := α.val - Finsupp.single i (d i)
    if δ ≤ γ.val then (F i).coeff (γ.val - δ) else 0

/-- Entry `(α, γ)` of `macaulayMatrix hd F`. -/
@[grind =] theorem macaulayMatrix_apply {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommSemiring R] (F : Fin n → MvPolynomial (Fin n) R)
    (α γ : HomogMonomial n (macaulayCritDeg d)) :
    macaulayMatrix hd F α γ =
      if α.val - Finsupp.single (macaulayPivot hd α) (d (macaulayPivot hd α)) ≤ γ.val then
        (F (macaulayPivot hd α)).coeff
          (γ.val - (α.val - Finsupp.single (macaulayPivot hd α) (d (macaulayPivot hd α))))
      else 0 := by rfl

/-- A degree-$D$ monomial `α` is non-reduced for degrees `d` if at least two distinct indices
`i ≠ j` satisfy `d i ≤ α.1 i` and `d j ≤ α.1 j`. -/
def IsNonReducedMonomial {n : ℕ} (d : Fin n → ℕ)
    (α : HomogMonomial n (macaulayCritDeg d)) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ d i ≤ α.val i ∧ d j ≤ α.val j

/-- Logical characterization of `IsNonReducedMonomial`. -/
@[grind =] theorem isNonReducedMonomial_iff {n : ℕ} (d : Fin n → ℕ)
    (α : HomogMonomial n (macaulayCritDeg d)) :
    IsNonReducedMonomial d α ↔ ∃ i j : Fin n, i ≠ j ∧ d i ≤ α.val i ∧ d j ≤ α.val j := Iff.rfl

/-- Decidability of `IsNonReducedMonomial d`. -/
instance instDecidablePredIsNonReducedMonomial {n : ℕ} (d : Fin n → ℕ) :
    DecidablePred (IsNonReducedMonomial d) :=
  fun α ↦ decidable_of_iff _ (isNonReducedMonomial_iff d α).symm

/-- Macaulay's principal submatrix restricted to non-reduced monomials. -/
noncomputable def macaulaySubmatrix {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommSemiring R] (F : Fin n → MvPolynomial (Fin n) R) :
    Matrix {α : HomogMonomial n (macaulayCritDeg d) // IsNonReducedMonomial d α}
      {α : HomogMonomial n (macaulayCritDeg d) // IsNonReducedMonomial d α} R :=
  (macaulayMatrix hd F).submatrix Subtype.val Subtype.val

/-- Entry `(α, γ)` of `macaulaySubmatrix hd F`. -/
@[simp, grind =] theorem macaulaySubmatrix_apply {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommSemiring R] (F : Fin n → MvPolynomial (Fin n) R)
    (α γ : {α : HomogMonomial n (macaulayCritDeg d) // IsNonReducedMonomial d α}) :
    macaulaySubmatrix hd F α γ = macaulayMatrix hd F α.val γ.val := by rfl

/-- Base-change functoriality of `macaulayMatrix` along any ring homomorphism `φ : R →+* S`. -/
@[simp, grind =]
theorem map_macaulayMatrix {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (F : Fin n → MvPolynomial (Fin n) R) :
    (macaulayMatrix hd F).map φ = macaulayMatrix hd (fun i ↦ MvPolynomial.map φ (F i)) := by
  ext α γ; simp only [Matrix.map_apply, macaulayMatrix_apply, coeff_map]; split_ifs <;> simp

private lemma single_pivot_le {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (α : HomogMonomial n (macaulayCritDeg d)) :
    Finsupp.single (macaulayPivot hd α) (d (macaulayPivot hd α)) ≤ α.val := by
  intro k
  by_cases hk : k = macaulayPivot hd α
  · subst hk; simpa only [Finsupp.single_eq_same] using le_apply_macaulayPivot hd α
  · rw [Finsupp.single_eq_of_ne hk]; exact Nat.zero_le _

/-- Multiplying `macaulayMatrix hd F` by the degree-$D$ Veronese monomial vector at `x : Fin n → R`
evaluates row `α` (with `i := macaulayPivot hd α` and `δ := α.1 - Finsupp.single i (d i)`) to
`(∏ k, x k ^ δ k) * eval x (F i)`. -/
theorem macaulayMatrix_mulVec_monomialVec {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommSemiring R] {F : Fin n → MvPolynomial (Fin n) R}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) (x : Fin n → R)
    (α : HomogMonomial n (macaulayCritDeg d)) :
    (macaulayMatrix hd F *ᵥ (fun γ ↦ ∏ k : Fin n, x k ^ γ.val k)) α =
      (∏ k : Fin n, x k ^
        (α.val - Finsupp.single (macaulayPivot hd α) (d (macaulayPivot hd α))) k) *
        eval x (F (macaulayPivot hd α)) := by
  set i := macaulayPivot hd α; set δ := α.val - Finsupp.single i (d i)
  have hδ_add : δ + Finsupp.single i (d i) = α.val := tsub_add_cancel_of_le (single_pivot_le hd α)
  have hδ_deg : δ.degree + d i = macaulayCritDeg d := by
    simpa [map_add, α.property] using congrArg Finsupp.degree hδ_add
  have hbij : (∑ γ : HomogMonomial n (macaulayCritDeg d),
      macaulayMatrix hd F α γ * ∏ k : Fin n, x k ^ γ.val k) =
      ∑ β : HomogMonomial n (d i), (F i).coeff β.val * ∏ k : Fin n, x k ^ (δ k + β.val k) := by
    simp only [macaulayMatrix_apply, ite_mul, zero_mul]; rw [← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun γ hγ ↦ ⟨γ.val - δ, by
        have hadd := congrArg Finsupp.degree (add_tsub_cancel_of_le (Finset.mem_filter.mp hγ).2)
        dsimp only [δ, i] at hδ_deg ⊢; rw [map_add, γ.property] at hadd; omega⟩)
      (fun β _ ↦ ⟨δ + β.val, by rw [map_add, β.property, hδ_deg]⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_self_add⟩)
      (fun _ hγ ↦ Subtype.ext (add_tsub_cancel_of_le (Finset.mem_filter.mp hγ).2))
      (fun _ _ ↦ Subtype.ext (by ext k; simp)) (fun γ hγ ↦ ?_)
    have hγ_eq : (δ + (γ.val - δ) : Fin n →₀ ℕ) = γ.val :=
      add_tsub_cancel_of_le (Finset.mem_filter.mp hγ).2
    congr 2; ext k; exact congrArg (fun m : Fin n →₀ ℕ ↦ x k ^ m k) hγ_eq.symm
  change (∑ γ : HomogMonomial n (macaulayCritDeg d),
      macaulayMatrix hd F α γ * ∏ k : Fin n, x k ^ γ.val k) = _
  rw [hbij]
  have hsplit : (∑ β : HomogMonomial n (d i),
      (F i).coeff β.val * ∏ k : Fin n, x k ^ (δ k + β.val k)) =
      (∏ k : Fin n, x k ^ δ k) *
        ∑ β : HomogMonomial n (d i), (F i).coeff β.val * ∏ k : Fin n, x k ^ β.val k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [pow_add, Finset.prod_mul_distrib]; ring
  rw [hsplit]; congr 1; rw [eval_eq']; symm
  calc ∑ m ∈ (F i).support, (F i).coeff m * ∏ k : Fin n, x k ^ m k
      = ∑ β ∈ Finset.univ.filter (fun β : HomogMonomial n (d i) ↦ β.val ∈ (F i).support),
          (F i).coeff β.val * ∏ k : Fin n, x k ^ β.val k :=
        Finset.sum_bij'
          (fun m hm ↦ ⟨m, by
            rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hF i (mem_support_iff.mp hm)⟩)
          (fun β _ ↦ β.val)
          (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          (fun _ hβ ↦ (Finset.mem_filter.mp hβ).2)
          (fun _ _ ↦ rfl) (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ rfl)
    _ = ∑ β : HomogMonomial n (d i), (F i).coeff β.val * ∏ k : Fin n, x k ^ β.val k := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun β _ hβ ↦ ?_
        have hnot : β.val ∉ (F i).support :=
          fun hm ↦ hβ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        rw [notMem_support_iff.mp hnot, zero_mul]

/-- For pure-power multiples `F i = C (c i) * X i ^ (d i)`, `macaulayMatrix` is diagonal with
diagonal entry `c (macaulayPivot hd α)` at row `α`. -/
theorem macaulayMatrix_diagonal {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommSemiring R] (c : Fin n → R) :
    macaulayMatrix hd (fun i ↦ C (c i) * (X i : MvPolynomial (Fin n) R) ^ d i) =
      Matrix.diagonal (fun α ↦ c (macaulayPivot hd α)) := by
  ext α γ; rw [macaulayMatrix_apply, Matrix.diagonal_apply]
  set i := macaulayPivot hd α; set δ := α.val - Finsupp.single i (d i)
  have hδ_add : δ + Finsupp.single i (d i) = α.val := tsub_add_cancel_of_le (single_pivot_le hd α)
  have hpoly : C (c i) * (X i : MvPolynomial (Fin n) R) ^ d i =
      monomial (Finsupp.single i (d i)) (c i) := by rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [hpoly]
  by_cases hαγ : α = γ
  · subst hαγ; have hle : δ ≤ α.val := tsub_le_self
    have hsub : α.val - δ = Finsupp.single i (d i) := by rw [← hδ_add]; ext k; simp
    rw [ite_eq_left hle, hsub]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαγ]; split_ifs with hle
    · rw [coeff_monomial, ite_eq_right_iff]; intro heq; exfalso; refine hαγ (Subtype.ext ?_)
      calc α.val = δ + Finsupp.single i (d i) := hδ_add.symm
        _ = δ + (γ.val - δ) := by rw [heq]
        _ = γ.val := add_tsub_cancel_of_le hle
    · rfl

/-- At the pure-power system $F_i = X_i^{d_i}$, the Macaulay matrix has determinant `1`. -/
@[simp, grind =]
theorem det_macaulayMatrix_X_pow {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (R : Type*) [CommRing R] :
    (macaulayMatrix hd (fun i ↦ (X i : MvPolynomial (Fin n) R) ^ d i)).det = 1 := by
  have h1 : (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) R) ^ d i) =
      fun i ↦ C (1 : R) * (X i : MvPolynomial (Fin n) R) ^ d i := by funext i; simp
  rw [h1, macaulayMatrix_diagonal, Matrix.det_diagonal, Finset.prod_const_one]

/-- At the pure-power system $F_i = X_i^{d_i}$, `macaulaySubmatrix` also has determinant `1`. -/
@[simp, grind =]
theorem det_macaulaySubmatrix_X_pow {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (R : Type*) [CommRing R] :
    (macaulaySubmatrix hd (fun i ↦ (X i : MvPolynomial (Fin n) R) ^ d i)).det = 1 := by
  have h1 : (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) R) ^ d i) =
      fun i ↦ C (1 : R) * (X i : MvPolynomial (Fin n) R) ^ d i := by funext i; simp
  dsimp only [macaulaySubmatrix]
  rw [h1, macaulayMatrix_diagonal,
    Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]; simp

/-- Canonical equivalence `Fin n ≃ HomogMonomial n 1` sending `i ↦ single i 1`. -/
noncomputable def finEquivHomogMonomialOne (n : ℕ) : Fin n ≃ HomogMonomial n 1 where
  toFun i := ⟨Finsupp.single i 1, by simp⟩
  invFun α := macaulayPivot (d := fun _ ↦ 1) (fun _ ↦ le_rfl) ⟨α.val, by simp [α.property]⟩
  left_inv i := (macaulayPivot_eq_iff _ _ i).mpr
    ⟨by simp, fun j hj ↦ by rw [Finsupp.single_eq_of_ne (ne_of_lt hj)]; exact Nat.zero_lt_one⟩
  right_inv α := by
    set α' : HomogMonomial n (macaulayCritDeg fun _ : Fin n ↦ 1) := ⟨α.val, by simp [α.property]⟩
    set i := macaulayPivot (d := fun _ ↦ 1) (fun _ ↦ le_rfl) α'
    have hi : 1 ≤ α.val i := le_apply_macaulayPivot (d := fun _ ↦ 1) (fun _ ↦ le_rfl) α'
    have hsum : α.val i + ∑ j ∈ Finset.univ.erase i, α.val j = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), α.sum_apply]
    apply Subtype.ext; ext k; by_cases hki : k = i
    · subst hki; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hki]
      have hk_le := Finset.single_le_sum (f := fun j ↦ α.val j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
      omega

/-- Underlying multi-index of `finEquivHomogMonomialOne n i`. -/
@[simp, grind =] theorem coe_finEquivHomogMonomialOne_apply {n : ℕ} (i : Fin n) :
    (finEquivHomogMonomialOne n i).val = Finsupp.single i 1 := by rfl

/-- When all degrees equal `1`, the determinant of `macaulayMatrix` equals the classical
`n × n` linear coefficient determinant. -/
theorem det_macaulayMatrix_linear_eq_det {n : ℕ}
    (hd : ∀ _ : Fin n, 1 ≤ (1 : ℕ)) {R : Type*} [CommRing R] (F : Fin n → MvPolynomial (Fin n) R) :
    (macaulayMatrix (d := fun _ ↦ 1) hd F).det =
      (Matrix.of fun i j : Fin n ↦ (F i).coeff (Finsupp.single j 1)).det := by
  let e : Fin n ≃ HomogMonomial n (macaulayCritDeg (fun _ : Fin n ↦ 1)) :=
    (finEquivHomogMonomialOne n).trans
      (Equiv.subtypeEquivRight fun _ ↦ by simp [macaulayCritDeg_const_one])
  rw [← Matrix.det_submatrix_equiv_self e]; congr 1; ext i j
  have he_val : ∀ k : Fin n, (e k).val = Finsupp.single k 1 := fun _ ↦ rfl
  have hpiv : macaulayPivot hd (e i) = i := (macaulayPivot_eq_iff hd _ i).mpr
    ⟨by simp [he_val], fun k hk ↦ by
      rw [he_val, Finsupp.single_eq_of_ne (ne_of_lt hk)]; exact Nat.zero_lt_one⟩
  simp [Matrix.submatrix_apply, macaulayMatrix_apply, hpiv, he_val]

/-- **General Cramer annihilation for the Macaulay matrix**: over any commutative ring `R`, if
`F` is a tuple of homogeneous polynomials of degrees `d i ≥ 1` vanishing at `x : Fin n → R`, then
`(∏ j, x j ^ μ.1 j) * (macaulayMatrix hd F).det = 0` for every `μ : HomogMonomial n D`. -/
theorem det_macaulayMatrix_mul_monomial_eq_zero_of_eval_eq_zero {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) {R : Type*} [CommRing R] {F : Fin n → MvPolynomial (Fin n) R}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) {x : Fin n → R} (hx : ∀ i, eval x (F i) = 0)
    (μ : HomogMonomial n (macaulayCritDeg d)) :
    (∏ j : Fin n, x j ^ μ.val j) * (macaulayMatrix hd F).det = 0 := by
  let D := macaulayCritDeg d; set M := macaulayMatrix hd F
  let v : HomogMonomial n D → R := fun γ ↦ ∏ j : Fin n, x j ^ γ.val j
  have hMv : M *ᵥ v = 0 := by
    ext α; rw [Pi.zero_apply, macaulayMatrix_mulVec_monomialVec hd hF x α, hx, mul_zero]
  have hadj : M.det • v = 0 := by
    calc M.det • v = (M.det • (1 : Matrix (HomogMonomial n D) (HomogMonomial n D) R)) *ᵥ v := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = M.adjugate *ᵥ (M *ᵥ v) := by rw [← Matrix.adjugate_mul, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  simpa [v, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hadj μ

/-- **Cramer annihilation for pure powers**: over any commutative ring `R`, if `F` is a tuple of
homogeneous polynomials of degrees `d i ≥ 1` vanishing at `x : Fin n → R`, then
`(x k ^ macaulayCritDeg d) * (macaulayMatrix hd F).det = 0` for every `k : Fin n`. -/
theorem det_macaulayMatrix_eq_zero_of_eval_eq_zero {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommRing R] {F : Fin n → MvPolynomial (Fin n) R}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) {x : Fin n → R} (hx : ∀ i, eval x (F i) = 0)
    (k : Fin n) : (x k ^ macaulayCritDeg d) * (macaulayMatrix hd F).det = 0 := by
  let αk : HomogMonomial n (macaulayCritDeg d) := ⟨Finsupp.single k (macaulayCritDeg d), by simp⟩
  have h := det_macaulayMatrix_mul_monomial_eq_zero_of_eval_eq_zero hd hF hx αk
  have hv_αk : (∏ j : Fin n, x j ^ αk.val j) = x k ^ macaulayCritDeg d := by
    dsimp only [αk]; rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hj; rw [Finsupp.single_eq_of_ne hj, pow_zero]
    · exact fun habs ↦ absurd (Finset.mem_univ k) habs
  rwa [hv_αk] at h

end MacaulayMatrix

/-! ### 3. Affine incidence chart and finite generic extension -/

section IncidenceChartDefs

variable {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)

/-- The last variable index `⟨n - 1, _⟩ : Fin n` when `1 ≤ n`. -/
@[expose] def lastIdx : Fin n := ⟨n - 1, by omega⟩

/-- Underlying natural value of `lastIdx hn`. -/
@[simp, grind =] theorem val_lastIdx : (lastIdx hn).val = n - 1 := rfl

/-- The pure last-variable corner monomial $X_{n - 1}^{d_i}$ of degree `d i`. -/
noncomputable def cornerMonomial (i : Fin n) : HomogMonomial n (d i) :=
  ⟨Finsupp.single (lastIdx hn) (d i), by simp⟩

/-- Underlying multi-index of `cornerMonomial hn d i`. -/
@[simp, grind =] theorem coe_cornerMonomial (i : Fin n) :
    (cornerMonomial hn d i).val = Finsupp.single (lastIdx hn) (d i) := by rfl

/-- The distinguished last-equation corner variable
`⟨lastIdx hn, cornerMonomial hn d (lastIdx hn)⟩` eliminated on $x_{n - 1} = 1$. -/
@[expose] noncomputable def lastCornerVar : ResultantVar n d :=
  ⟨lastIdx hn, cornerMonomial hn d (lastIdx hn)⟩

/-- Equation index of `lastCornerVar hn d`. -/
@[simp, grind =] theorem fst_lastCornerVar : (lastCornerVar hn d).1 = lastIdx hn := rfl

/-- Monomial component of `lastCornerVar hn d`. -/
@[simp, grind =]
theorem snd_lastCornerVar : (lastCornerVar hn d).2 = cornerMonomial hn d (lastIdx hn) := rfl

/-- Base coefficient variables obtained by omitting `lastCornerVar hn d`. -/
abbrev ResultantBaseVar : Type := {v : ResultantVar n d // v ≠ lastCornerVar hn d}

/-- Off-corner coefficient variables `⟨i, β⟩` with `β ≠ cornerMonomial hn d i`. -/
abbrev ResultantOffCornerVar : Type := {v : ResultantVar n d // v.2 ≠ cornerMonomial hn d v.1}

/-- Incidence chart variables on $x_{n - 1} = 1$: the $n - 1$ affine coordinates `Fin (n - 1)`
together with all off-corner coefficient variables `ResultantOffCornerVar hn d`. -/
abbrev ResultantIncVar : Type := Fin (n - 1) ⊕ ResultantOffCornerVar hn d

/-- Every off-corner variable `v : ResultantOffCornerVar hn d` is distinct from `lastCornerVar`. -/
theorem offCorner_ne_lastCornerVar {hn : 1 ≤ n} {d : Fin n → ℕ}
    (v : ResultantOffCornerVar hn d) : v.val ≠ lastCornerVar hn d := fun heq ↦ by
  apply v.property; rcases v with ⟨⟨i, β⟩,
    _⟩; injection heq with hi hmem; subst hi; exact eq_of_heq hmem

/-- Equivalence splitting `ResultantVar n d` into `none` (`lastCornerVar hn d`) and `some v`
(`v : ResultantBaseVar hn d`). -/
noncomputable def resultantVarEquivOption :
    ResultantVar n d ≃ Option (ResultantBaseVar hn d) where
  toFun v := if hv : v = lastCornerVar hn d then none else some ⟨v, hv⟩
  invFun | none => lastCornerVar hn d | some v => v.val
  left_inv v := by by_cases hv : v = lastCornerVar hn d <;> simp [hv]
  right_inv | none => by simp | some v => by simp [v.property]

/-- `resultantVarEquivOption` sends `lastCornerVar` to `none`. -/
@[simp, grind =] theorem resultantVarEquivOption_lastCornerVar :
    resultantVarEquivOption hn d (lastCornerVar hn d) = none := by simp [resultantVarEquivOption]

/-- `resultantVarEquivOption` sends every `v ≠ lastCornerVar` to `some ⟨v, hv⟩`. -/
@[simp, grind =] theorem resultantVarEquivOption_of_ne {v : ResultantVar n d}
    (hv : v ≠ lastCornerVar hn d) : resultantVarEquivOption hn d v = some ⟨v, hv⟩ := by
  simp [resultantVarEquivOption, hv]

/-- Inverse of `resultantVarEquivOption` at `none`. -/
@[simp, grind =] theorem resultantVarEquivOption_symm_none :
    (resultantVarEquivOption hn d).symm none = lastCornerVar hn d := by rfl

/-- Inverse of `resultantVarEquivOption` at `some v`. -/
@[simp, grind =] theorem resultantVarEquivOption_symm_some (v : ResultantBaseVar hn d) :
    (resultantVarEquivOption hn d).symm (some v) = v.val := by rfl

end IncidenceChartDefs

section IncidenceChartRing

variable {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ) (R : Type*) [CommRing R]

/-- Solving $F_i(z_0, \dots, z_{n-2}, 1) = 0$ for the corner coefficient $u_{i, d_i e_{n-1}}$ on
the affine incidence chart. -/
noncomputable def chartCornerFormula (i : Fin n) : MvPolynomial (ResultantIncVar hn d) R :=
  -∑ β : {m : HomogMonomial n (d i) // m ≠ cornerMonomial hn d i},
    X (Sum.inr ⟨⟨i, β.val⟩, β.property⟩) * ∏ j : Fin (n -
      1), X (Sum.inl j) ^ (β.val.val ⟨j.val, by omega⟩)

/-- Evaluation of `chartCornerFormula` under an `R`-algebra homomorphism `aeval f`. -/
theorem aeval_chartCornerFormula {S : Type*} [CommRing S] [Algebra R S]
    (f : ResultantIncVar hn d → S) (i : Fin n) :
    aeval f (chartCornerFormula hn d R i) =
      -∑ β : {m : HomogMonomial n (d i) // m ≠ cornerMonomial hn d i},
        f (Sum.inr ⟨⟨i, β.val⟩, β.property⟩) *
          ∏ j : Fin (n - 1), f (Sum.inl j) ^ (β.val.val ⟨j.val, by omega⟩) := by
  simp [chartCornerFormula]

/-- Algebra homomorphism from `MvPolynomial (ResultantVar n d) R` to
`MvPolynomial (ResultantIncVar hn d) R` substituting `chartCornerFormula` for each corner
variable `⟨i, cornerMonomial hn d i⟩`. -/
noncomputable def resultantIncHom :
    MvPolynomial (ResultantVar n d) R →ₐ[R] MvPolynomial (ResultantIncVar hn d) R :=
  aeval fun v ↦
    if hv : v.2 = cornerMonomial hn d v.1 then chartCornerFormula hn d R v.1
    else X (Sum.inr ⟨v, hv⟩)

/-- Action of `resultantIncHom` on a corner variable `X ⟨i, cornerMonomial hn d i⟩`. -/
@[simp, grind =] theorem resultantIncHom_X_corner (i : Fin n) :
    resultantIncHom hn d R (X ⟨i, cornerMonomial hn d i⟩) = chartCornerFormula hn d R i := by
  simp [resultantIncHom]

/-- Action of `resultantIncHom` on an off-corner variable `v : ResultantOffCornerVar hn d`. -/
@[simp, grind =] theorem resultantIncHom_X_offCorner (v : ResultantOffCornerVar hn d) :
    resultantIncHom hn d R (X v.val) = X (Sum.inr v) := by simp [resultantIncHom, v.property]

/-- Action of `resultantIncHom` on `X v` when `v.2 ≠ cornerMonomial hn d v.1`. -/
theorem resultantIncHom_X_of_ne {v : ResultantVar n d} (hv : v.2 ≠ cornerMonomial hn d v.1) :
    resultantIncHom hn d R (X v) = X (Sum.inr ⟨v, hv⟩) := by simp [resultantIncHom, hv]

/-- Restriction of `resultantIncHom` to `MvPolynomial (ResultantBaseVar hn d) R`. -/
noncomputable def resultantBaseIncHom :
    MvPolynomial (ResultantBaseVar hn d) R →ₐ[R] MvPolynomial (ResultantIncVar hn d) R :=
  (resultantIncHom hn d R).comp (rename Subtype.val)

/-- Action of `resultantBaseIncHom` on a base variable `X v`. -/
@[simp, grind =] theorem resultantBaseIncHom_X (v : ResultantBaseVar hn d) :
    resultantBaseIncHom hn d R (X v) = resultantIncHom hn d R (X v.val) := by
  simp [resultantBaseIncHom]

/-- The tautological point $(z_0, \dots, z_{n - 2}, 1)$ on the affine chart $x_{n - 1} = 1$. -/
noncomputable def chartVec (k : Fin n) : MvPolynomial (ResultantIncVar hn d) R :=
  if hk : k.val < n - 1 then X (Sum.inl ⟨k.val, hk⟩) else 1

/-- Coordinate `k < n - 1` of `chartVec` is the affine coordinate indeterminate `X (Sum.inl k)`. -/
@[simp, grind =] theorem chartVec_of_lt {k : Fin n} (hk : k.val < n - 1) :
    chartVec hn d R k = X (Sum.inl ⟨k.val, hk⟩) := by simp [chartVec, hk]

/-- Last coordinate `lastIdx hn` of `chartVec` equals `1`. -/
@[simp, grind =]
theorem chartVec_lastIdx : chartVec hn d R (lastIdx hn) = 1 := by simp [chartVec, lastIdx]

/-- Every universal polynomial `univHomogPoly n d R i`, mapped into the incidence chart via
`resultantIncHom hn d R`, vanishes identically at `chartVec hn d R`. -/
@[grind =]
theorem eval_chartVec_map_resultantIncHom_univHomogPoly (i : Fin n) :
    eval (chartVec hn d R)
      (MvPolynomial.map (resultantIncHom hn d R) (univHomogPoly n d R i)) = 0 := by
  let φ := (resultantIncHom hn d R).toRingHom
  change eval (chartVec hn d R) (MvPolynomial.map φ (univHomogPoly n d R i)) = 0
  dsimp only [univHomogPoly]; rw [map_sum, map_sum]
  have hterm : ∀ β : HomogMonomial n (d i),
      eval (chartVec hn d R)
        (MvPolynomial.map φ (C (X (⟨i, β⟩ : ResultantVar n d)) * monomial β.val 1)) =
      resultantIncHom hn d R (X (⟨i, β⟩ : ResultantVar n d)) *
        ∏ j : Fin (n - 1), X (Sum.inl j) ^ (β.val ⟨j.val, by omega⟩) := fun β ↦ by
    rw [map_mul, map_C, map_monomial, map_one, eval_mul, eval_C, eval_monomial, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (lastIdx hn)),
      chartVec_lastIdx, one_pow, one_mul, ← Finset.prod_coe_sort (Finset.univ.erase (lastIdx hn))]
    let eFin : Fin (n - 1) ≃ {k : Fin n // k ∈ Finset.univ.erase (lastIdx hn)} :=
      { toFun := fun j ↦ ⟨⟨j.val, by omega⟩,
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩⟩
        invFun := fun k ↦ ⟨k.val.val, by
          have hval : k.val.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp k.property).1 (Fin.ext h)
          omega⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    refine Fintype.prod_equiv eFin.symm _ _ fun k ↦ ?_
    have hk_lt : k.val.val < n - 1 := by
      have hval : k.val.val ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp k.property).1 (Fin.ext h)
      omega
    simp [eFin, chartVec_of_lt hn d R hk_lt]
  rw [Finset.sum_congr rfl fun β _ ↦ hterm β,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (cornerMonomial hn d i))]
  have hcorner :
      resultantIncHom hn d R (X ⟨i, cornerMonomial hn d i⟩) *
        (∏ j : Fin (n - 1), X (Sum.inl j) ^ ((cornerMonomial hn d i).val ⟨j.val, by omega⟩)) =
      chartCornerFormula hn d R i := by
    rw [resultantIncHom_X_corner]
    have h1 : (∏ j : Fin (n - 1), (X (Sum.inl j) : MvPolynomial (ResultantIncVar hn d) R) ^
        ((cornerMonomial hn d i).val ⟨j.val, by omega⟩)) = 1 := Finset.prod_eq_one fun j _ ↦ by
      rw [coe_cornerMonomial, Finsupp.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)),
        pow_zero]
    rw [h1, mul_one]
  have hoff :
      (∑ β ∈ Finset.univ.erase (cornerMonomial hn d i),
        resultantIncHom hn d R (X ⟨i, β⟩) *
          ∏ j : Fin (n - 1), X (Sum.inl j) ^ (β.val ⟨j.val, by omega⟩)) =
      ∑ β : {m : HomogMonomial n (d i) // m ≠ cornerMonomial hn d i},
        X (Sum.inr ⟨⟨i, β.val⟩, β.property⟩) *
          ∏ j : Fin (n - 1), X (Sum.inl j) ^ (β.val.val ⟨j.val, by omega⟩) := by
    rw [Finset.sum_subtype (Finset.univ.erase (cornerMonomial hn d i))
      (p := fun m ↦ m ≠ cornerMonomial hn d i) (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [resultantIncHom_X_of_ne hn d R β.property]
  rw [hcorner, hoff]; dsimp only [chartCornerFormula]; rw [neg_add_cancel]

end IncidenceChartRing

section IncidenceChartMap

/-- Base-change functoriality of `chartCornerFormula` along `φ : R →+* S`. -/
@[simp, grind =] theorem map_chartCornerFormula {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin n) :
    MvPolynomial.map φ (chartCornerFormula hn d R i) = chartCornerFormula hn d S i := by
  simp [chartCornerFormula]

/-- Base-change functoriality of `resultantIncHom` along `φ : R →+* S`. -/
@[simp, grind =] theorem map_resultantIncHom {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : MvPolynomial (ResultantVar n d) R) :
    MvPolynomial.map φ (resultantIncHom hn d R P) =
      resultantIncHom hn d S (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [resultantIncHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, map_X, hp]; congr 1
    by_cases hv : v.2 = cornerMonomial hn d v.1
    · rcases v with ⟨i, β⟩; dsimp at hv; subst hv; simp
    · rw [resultantIncHom_X_of_ne hn d R hv, resultantIncHom_X_of_ne hn d S hv, map_X]

/-- Base-change functoriality of `resultantBaseIncHom` along `φ : R →+* S`. -/
@[simp, grind =] theorem map_resultantBaseIncHom {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (ResultantBaseVar hn d) R) :
    MvPolynomial.map φ (resultantBaseIncHom hn d R P) =
      resultantBaseIncHom hn d S (MvPolynomial.map φ P) := by
  dsimp only [resultantBaseIncHom]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, map_resultantIncHom, map_rename]

/-- The determinant of the universal Macaulay matrix vanishes identically under
`resultantIncHom`. -/
theorem resultantIncHom_det_macaulayMatrix_eq_zero {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (R : Type*) [CommRing R] :
    resultantIncHom hn d R (macaulayMatrix hd (univHomogPoly n d R)).det = 0 := by
  let φ := (resultantIncHom hn d R).toRingHom
  change φ (macaulayMatrix hd (univHomogPoly n d R)).det = 0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_macaulayMatrix]
  have hhom : ∀ i : Fin n,
      (MvPolynomial.map φ (univHomogPoly n d R i)).IsHomogeneous (d i) :=
    fun i ↦ (isHomogeneous_univHomogPoly n d R i).map φ
  have hev : ∀ i : Fin n,
      eval (chartVec hn d R) (MvPolynomial.map φ (univHomogPoly n d R i)) = 0 :=
    fun i ↦ eval_chartVec_map_resultantIncHom_univHomogPoly hn d R i
  simpa [chartVec_lastIdx] using
    det_macaulayMatrix_eq_zero_of_eval_eq_zero hd hhom hev (lastIdx hn)

end IncidenceChartMap

/-! ### 3a. Jacobian injectivity and generic finite extension -/

section IncidenceChartField

private noncomputable def headCornerBaseVar {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    (r : Fin (n - 1)) : ResultantBaseVar hn d :=
  ⟨⟨⟨r.val, by omega⟩, cornerMonomial hn d ⟨r.val, by omega⟩⟩, fun h ↦ by
    have := congrArg (fun v : ResultantVar n d ↦ v.1.val) h
    dsimp [lastIdx] at this; omega⟩

private lemma headCornerBaseVar_injective {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ) :
    Function.Injective (headCornerBaseVar hn d) :=
  fun _ _ h ↦ Fin.ext (congrArg (fun v : ResultantBaseVar hn d ↦ v.val.1.val) h)

private lemma exists_headCornerBaseVar_of_eq_cornerMonomial {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → ℕ) {v : ResultantBaseVar hn d} (hv : v.val.2 = cornerMonomial hn d v.val.1) :
    ∃ r : Fin (n - 1), v = headCornerBaseVar hn d r := by
  have hlt : v.val.1.val < n - 1 := by
    have hne_idx : v.val.1 ≠ lastIdx hn := fun hidx ↦ v.property (by
      rcases v with ⟨⟨i, β⟩, _⟩; dsimp at hv hidx; subst hidx hv; rfl)
    have hval : v.val.1.val ≠ n - 1 := fun h ↦ hne_idx (Fin.ext h)
    omega
  refine ⟨⟨v.val.1.val, hlt⟩, Subtype.ext ?_⟩
  rcases v with ⟨⟨i, β⟩, _⟩; dsimp at hv; subst hv; rfl

private lemma pderiv_inl_resultantBaseIncHom {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    {R : Type*} [CommRing R] (j : Fin (n - 1)) (P : MvPolynomial (ResultantBaseVar hn d) R) :
    pderiv (Sum.inl j) (resultantBaseIncHom hn d R P) =
      ∑ r : Fin (n - 1),
        resultantBaseIncHom hn d R (pderiv (headCornerBaseVar hn d r) P) *
          pderiv (Sum.inl j) (chartCornerFormula hn d R ⟨r.val, by omega⟩) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hC : resultantBaseIncHom hn d R (C c) = C c := by simp [MvPolynomial.algebraMap_eq]
    simp [hC]
  | add A B hA hB =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, hA, hB]
  | mul_X A v hA =>
    rw [map_mul, pderiv_mul, hA, Finset.sum_mul]
    have hrhs :
        (∑ r : Fin (n - 1),
          resultantBaseIncHom hn d R (pderiv (headCornerBaseVar hn d r) (A * X v)) *
            pderiv (Sum.inl j) (chartCornerFormula hn d R ⟨r.val, by omega⟩)) =
        (∑ r : Fin (n - 1),
          resultantBaseIncHom hn d R (pderiv (headCornerBaseVar hn d r) A) *
            pderiv (Sum.inl j) (chartCornerFormula hn d R ⟨r.val, by omega⟩) *
              resultantBaseIncHom hn d R (X v)) +
        ∑ r : Fin (n - 1),
          resultantBaseIncHom hn d R A *
            resultantBaseIncHom hn d R (pderiv (headCornerBaseVar hn d r) (X v)) *
              pderiv (Sum.inl j) (chartCornerFormula hn d R ⟨r.val, by omega⟩) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pderiv_mul, map_add, map_mul, map_mul]; ring
    rw [hrhs]; congr 1
    by_cases hv : v.val.2 = cornerMonomial hn d v.val.1
    · obtain ⟨r₀, rfl⟩ := exists_headCornerBaseVar_of_eq_cornerMonomial hn d hv
      have hφX : resultantBaseIncHom hn d R (X (headCornerBaseVar hn d r₀)) =
          chartCornerFormula hn d R ⟨r₀.val, by omega⟩ := by simp [headCornerBaseVar]
      rw [hφX, Finset.sum_eq_single r₀]
      · simp
      · intro r _ hr
        have hne_v : headCornerBaseVar hn d r₀ ≠ headCornerBaseVar hn d r :=
          fun h ↦ hr (headCornerBaseVar_injective hn d h.symm)
        simp [pderiv_X_of_ne hne_v]
      · exact fun habs ↦ absurd (Finset.mem_univ r₀) habs
    · have hφX : resultantBaseIncHom hn d R (X v) = X (Sum.inr ⟨v.val, hv⟩) := by
        rw [resultantBaseIncHom_X, resultantIncHom_X_of_ne hn d R hv]
      rw [hφX, pderiv_X_of_ne (by simp), mul_zero]
      symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne_v : v ≠ headCornerBaseVar hn d r := fun heq ↦ hv (by rw [heq]; rfl)
      simp [pderiv_X_of_ne hne_v]

private lemma det_jacobian_chartCornerFormula_ne_zero {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] :
    (Matrix.of fun r j : Fin (n - 1) ↦
      pderiv (Sum.inl j) (chartCornerFormula hn d K ⟨r.val, by omega⟩)).det ≠ 0 := by
  let μ (r : Fin (n - 1)) : Fin n →₀ ℕ :=
    Finsupp.single ⟨r.val, by omega⟩ 1 +
      Finsupp.single (lastIdx hn) (d ⟨r.val, by omega⟩ - 1)
  have hμ_apply_self : ∀ r : Fin (n - 1), μ r ⟨r.val, by omega⟩ = 1 := fun r ↦ by
    have hr_ne : (⟨r.val, by omega⟩ : Fin n) ≠ lastIdx hn := Fin.ne_of_val_ne (by dsimp; omega)
    rw [add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hr_ne, add_zero]
  have hμ_apply_other : ∀ {r j : Fin (n - 1)}, j ≠ r → μ r ⟨j.val, by omega⟩ = 0 :=
    fun {r j} hjr ↦ by
      have hj_ne_r : (⟨j.val, by omega⟩ : Fin n) ≠ ⟨r.val, by omega⟩ :=
        fun h ↦ hjr (Fin.ext (Fin.mk.inj h))
      have hj_ne_last : (⟨j.val, by omega⟩ : Fin n) ≠ lastIdx hn :=
        Fin.ne_of_val_ne (by dsimp; omega)
      rw [add_apply, Finsupp.single_eq_of_ne hj_ne_r,
        Finsupp.single_eq_of_ne hj_ne_last, add_zero]
  have hμ_deg : ∀ r : Fin (n - 1), (μ r).degree = d ⟨r.val, by omega⟩ := fun r ↦ by
    simp only [μ, map_add, Finsupp.degree_single]
    exact Nat.add_sub_of_le (hd ⟨r.val, by omega⟩)
  have hμ_ne_corner : ∀ r : Fin (n - 1),
      (⟨μ r, hμ_deg r⟩ : HomogMonomial n (d ⟨r.val, by omega⟩)) ≠
        cornerMonomial hn d ⟨r.val, by omega⟩ := fun r heq ↦ by
    have hval := congrArg (fun m : HomogMonomial n (d ⟨r.val, by omega⟩) ↦
      m.val ⟨r.val, by omega⟩) heq
    have hr_ne : (⟨r.val, by omega⟩ : Fin n) ≠ lastIdx hn := Fin.ne_of_val_ne (by dsimp; omega)
    change μ r ⟨r.val, by omega⟩ = (Finsupp.single (lastIdx hn) _) ⟨r.val, by omega⟩ at hval
    rw [hμ_apply_self r, Finsupp.single_eq_of_ne hr_ne] at hval
    exact one_ne_zero hval
  let f : ResultantOffCornerVar hn d → K := fun w ↦
    if hw : w.val.1.val < n - 1 then if w.val.2.val = μ ⟨w.val.1.val, hw⟩ then -1 else 0 else 0
  let ψ : MvPolynomial (ResultantIncVar hn d) K →ₐ[K] MvPolynomial (Fin (n - 1)) K :=
    aeval (Sum.elim X (C ∘ f))
  have hψ_formula : ∀ r : Fin (n - 1), ψ (chartCornerFormula hn d K ⟨r.val, by omega⟩) = X r := by
    intro r; dsimp only [ψ, chartCornerFormula]; rw [map_neg, map_sum]
    let β₀ : {m : HomogMonomial n (d ⟨r.val, by omega⟩) //
        m ≠ cornerMonomial hn d ⟨r.val, by omega⟩} := ⟨⟨μ r, hμ_deg r⟩, hμ_ne_corner r⟩
    rw [Finset.sum_eq_single β₀]
    · rw [map_mul, aeval_X, Sum.elim_inr, Function.comp_apply]
      have hf₀ : f ⟨⟨⟨r.val, by omega⟩, β₀.val⟩, β₀.property⟩ = -1 := by simp [f, β₀, r.isLt]
      rw [hf₀, map_neg, map_one, map_prod]
      have hprod : (∏ j : Fin (n - 1), aeval (Sum.elim X (C ∘ f))
          ((X (Sum.inl j) : MvPolynomial (ResultantIncVar hn d) K) ^
            (β₀.val.val ⟨j.val, by omega⟩))) = X r := by
        rw [Finset.prod_eq_single r]
        · dsimp only [β₀]; rw [hμ_apply_self r, pow_one, aeval_X, Sum.elim_inl]
        · intro j _ hjr; dsimp only [β₀]; rw [hμ_apply_other hjr, pow_zero, map_one]
        · exact fun habs ↦ absurd (Finset.mem_univ r) habs
      rw [hprod, neg_one_mul, neg_neg]
    · intro β _ hne
      rw [map_mul, aeval_X, Sum.elim_inr, Function.comp_apply]
      have hne_μ : β.val.val ≠ μ r := fun h ↦ hne (Subtype.ext (Subtype.ext h))
      have hf0 : f ⟨⟨⟨r.val, by omega⟩, β.val⟩, β.property⟩ = 0 := by simp [f, r.isLt, hne_μ]
      rw [hf0, map_zero, zero_mul]
    · exact fun habs ↦ absurd (Finset.mem_univ β₀) habs
  let J := Matrix.of fun r j : Fin (n - 1) ↦
    pderiv (Sum.inl j) (chartCornerFormula hn d K ⟨r.val, by omega⟩)
  have hmapJ : ψ.toRingHom.mapMatrix J = 1 := by
    ext r j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, J, Matrix.of_apply, Matrix.one_apply]
    dsimp only [ψ]; rw [aeval_sumElim_pderiv_inl, hψ_formula r]
    by_cases hrj : r = j
    · subst hrj; simp
    · rw [pderiv_X_of_ne hrj, ite_eq_right_iff.mpr fun h ↦ absurd h hrj]
  intro hdet0
  have h1 : ψ.toRingHom J.det = 0 := by rw [hdet0, map_zero]
  have h2 : ψ.toRingHom J.det = 1 := by rw [RingHom.map_det, hmapJ, Matrix.det_one]
  exact one_ne_zero (h2.symm.trans h1)

private lemma totalDegree_pderiv_lt {σ R : Type*} [CommSemiring R] {c : σ}
    {H : MvPolynomial σ R} (h : pderiv c H ≠ 0) : (pderiv c H).totalDegree < H.totalDegree := by
  obtain ⟨e₀, he₀⟩ := support_nonempty.mpr h
  have hmem_add : ∀ e ∈ (pderiv c H).support, e + Finsupp.single c 1 ∈ H.support := fun e he ↦ by
    have hce := mem_support_iff.mp he; rw [coeff_pderiv] at hce
    exact mem_support_iff.mpr (left_ne_zero_of_mul hce)
  have hsum_inc : ∀ e : σ →₀ ℕ,
      ((e + Finsupp.single c 1).sum fun _ k ↦ k) = (e.sum fun _ k ↦ k) + 1 := fun e ↦ by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  have hpos : 0 < H.totalDegree := by
    have hle := le_totalDegree (hmem_add e₀ he₀); rw [hsum_inc] at hle; omega
  rw [totalDegree, Finset.sup_lt_iff hpos]
  intro e he; have hle := le_totalDegree (hmem_add e he); rw [hsum_inc] at hle; omega

private lemma apply_eq_zero_of_pderiv_eq_zero {σ K : Type*} [Field K] [CharZero K]
    {c : σ} {H : MvPolynomial σ K} (hp : pderiv c H = 0) {s : σ →₀ ℕ} (hs : s ∈ H.support) :
    s c = 0 := by
  by_contra hsc
  let e := s - Finsupp.single c 1
  have hle : Finsupp.single c 1 ≤ s := fun x ↦ by
    by_cases hxc : x = c
    · subst hxc; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hxc]; exact Nat.zero_le _
  have hadd : e + Finsupp.single c 1 = s := tsub_add_cancel_of_le hle
  have hec : (e c : K) + 1 = (s c : K) := by
    exact_mod_cast (by simpa using congrArg (fun m : σ →₀ ℕ ↦ m c) hadd : e c + 1 = s c)
  have h0 : (pderiv c H).coeff e = 0 := by rw [hp]; rfl
  rw [coeff_pderiv, hadd, hec] at h0
  exact mul_ne_zero (mem_support_iff.mp hs) (Nat.cast_ne_zero.mpr hsc) h0

private lemma eq_zero_of_transpose_mulVec_eq_zero {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] {J : Matrix ι ι R} (hdet : J.det ≠ 0) {u : ι → R}
    (hu : ∀ j : ι, ∑ r : ι, u r * J r j = 0) (r : ι) : u r = 0 := by
  have hJtu : Jᵀ *ᵥ u = 0 := funext fun j ↦ by
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, ← hu j]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm (J k j) (u k)
  have hadj : J.det • u = 0 := by
    calc J.det • u = (Jᵀ.det • (1 : Matrix ι ι R)) *ᵥ u := by
          rw [Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = Jᵀ.adjugate *ᵥ (Jᵀ *ᵥ u) := by rw [← Matrix.adjugate_mul, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hJtu, Matrix.mulVec_zero]
  have hur : J.det * u r = 0 := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hadj r
  exact (mul_eq_zero.mp hur).resolve_left hdet

/-- **Injectivity of `resultantBaseIncHom` in characteristic zero**: when `1 ≤ n` and
`1 ≤ d i` for all `i`, `resultantBaseIncHom hn d K` is injective over any field `K` of
characteristic `0`. -/
theorem resultantBaseIncHom_injective {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [CharZero K] :
    Function.Injective (resultantBaseIncHom hn d K) := by
  by_cases hn2 : 2 ≤ n
  · rw [injective_iff_map_eq_zero]
    by_contra! hnot
    obtain ⟨H₀, hH₀_ker, hH₀_ne⟩ := hnot
    let p : ℕ → Prop := fun m ↦ ∃ H : MvPolynomial (ResultantBaseVar hn d) K,
      H ≠ 0 ∧ resultantBaseIncHom hn d K H = 0 ∧ H.totalDegree = m
    let _ : DecidablePred p := Classical.decPred p
    have hex : ∃ m : ℕ, p m := ⟨H₀.totalDegree, H₀, hH₀_ne, hH₀_ker, rfl⟩
    obtain ⟨H, hH_ne, hH_zero, hH_deg⟩ := Nat.find_spec hex
    have hlin : ∀ j : Fin (n - 1), ∑ r : Fin (n - 1),
        resultantBaseIncHom hn d K (pderiv (headCornerBaseVar hn d r) H) *
          (Matrix.of fun r j : Fin (n - 1) ↦
            pderiv (Sum.inl j) (chartCornerFormula hn d K ⟨r.val, by omega⟩)) r j = 0 := fun j ↦ by
      have h0 : pderiv (Sum.inl j) (resultantBaseIncHom hn d K H) = 0 := by rw [hH_zero, map_zero]
      rwa [pderiv_inl_resultantBaseIncHom] at h0
    have hpderiv_zero : ∀ r : Fin (n - 1), pderiv (headCornerBaseVar hn d r) H = 0 := fun r ↦ by
      have hu0 := eq_zero_of_transpose_mulVec_eq_zero
        (det_jacobian_chartCornerFormula_ne_zero hn hd K) hlin r
      by_contra hne
      exact Nat.find_min hex (hH_deg ▸ totalDegree_pderiv_lt hne) ⟨_, hne, hu0, rfl⟩
    let ρ : MvPolynomial (ResultantIncVar hn d) K →ₐ[K] MvPolynomial (ResultantBaseVar hn d) K :=
      aeval (Sum.elim (fun _ ↦ 0) (fun w ↦ X ⟨w.val, offCorner_ne_lastCornerVar w⟩))
    have hρH : ρ (resultantBaseIncHom hn d K H) = H := by
      conv_rhs => rw [H.as_sum]
      conv_lhs => rw [H.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [monomial_eq, map_mul, map_mul]
      have hC : ρ (resultantBaseIncHom hn d K (C (H.coeff s))) = C (H.coeff s) := by
        simp [MvPolynomial.algebraMap_eq]
      rw [hC]; congr 1; rw [Finsupp.prod, map_prod, map_prod]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [map_pow, map_pow]; congr 1
      have hsv : s v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hv_off : v.val.2 ≠ cornerMonomial hn d v.val.1 := fun hcorner ↦ by
        obtain ⟨r, rfl⟩ := exists_headCornerBaseVar_of_eq_cornerMonomial hn d hcorner
        exact hsv (apply_eq_zero_of_pderiv_eq_zero (hpderiv_zero r) hs)
      rw [resultantBaseIncHom_X, resultantIncHom_X_of_ne hn d K hv_off]; simp [ρ]
    rw [hH_zero, map_zero] at hρH; exact hH_ne hρH.symm
  · have hn1 : n = 1 := by omega
    subst hn1
    have _ : IsEmpty (ResultantBaseVar hn d) := ⟨fun ⟨⟨i, β⟩, hne⟩ ↦ hne (by
      have hi : i = lastIdx hn := Fin.ext (by omega)
      subst hi; dsimp only [lastCornerVar]; congr 1; apply Subtype.ext; apply Finsupp.ext; intro k
      have hk : k = lastIdx hn := Fin.ext (by omega)
      subst hk; have hsum := β.sum_apply
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
      simp [lastIdx, hsum])⟩
    intro P Q hPQ; rw [eq_C_of_isEmpty P, eq_C_of_isEmpty Q] at hPQ ⊢
    have hC : ∀ c : K, resultantBaseIncHom hn d K (C c) = C c := fun _ ↦ by
      simp [MvPolynomial.algebraMap_eq]
    rw [hC, hC] at hPQ; rw [C_injective _ K hPQ]

/-- Injectivity of `resultantBaseIncHom` over `ℤ`, deduced from `resultantBaseIncHom_injective`
over `ℚ` via scalar extension along `Int.castRingHom ℚ`. -/
theorem resultantBaseIncHom_int_injective {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) : Function.Injective (resultantBaseIncHom hn d ℤ) := fun _ _ hPQ ↦ by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply resultantBaseIncHom_injective hn hd ℚ
  rw [← map_resultantBaseIncHom, ← map_resultantBaseIncHom, hPQ]

private lemma det_eq_prod_diag_of_weight {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) (w : ι → ℕ)
    (htri : ∀ α γ : ι, α ≠ γ → w γ ≥ w α → M α γ = 0) : M.det = ∏ α : ι, M α α := by
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hσ1
    have hzero : ∃ α : ι, M (σ α) α = 0 := by
      by_contra! hne
      have hle : ∀ α : ι, w α ≤ w (σ α) := fun α ↦ by
        by_cases hα : σ α = α
        · rw [hα]
        · exact le_of_lt (lt_of_not_ge fun hge ↦ hne α (htri (σ α) α hα hge))
      obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ι, σ α₀ ≠ α₀ := by by_contra! hall; exact hσ1 (Equiv.ext hall)
      have hlt₀ : w α₀ < w (σ α₀) := lt_of_not_ge fun hge ↦ hne α₀ (htri (σ α₀) α₀ hα₀ hge)
      have hsum_lt := Finset.sum_lt_sum (fun α _ ↦ hle α) ⟨α₀, Finset.mem_univ α₀, hlt₀⟩
      have hsum_eq := Equiv.Perm.sum_comp σ Finset.univ w (by simp)
      omega
    obtain ⟨α, hα⟩ := hzero
    have hprod0 : (∏ i : ι, M (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ α) hα
    simp [hprod0]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma det_macaulayMatrix_lastLinear_ne_zero {n : ℕ} (hn : 1 ≤ n) {d' : Fin n → ℕ}
    (hd' : ∀ i, 1 ≤ d' i) (hd'last : d' (lastIdx hn) = 1) {jFin : Fin n}
    (hj_ne_last : jFin ≠ lastIdx hn) {K : Type*} [Field K]
    {Gsp : Fin n → MvPolynomial (Fin n) (Polynomial K)}
    (hGsp_ne : ∀ (i : Fin n), i ≠ lastIdx hn → Gsp i = monomial (Finsupp.single i (d' i)) 1)
    (hGsp_last : Gsp (lastIdx hn) =
      monomial (Finsupp.single jFin 1) 1 -
        monomial (Finsupp.single (lastIdx hn) 1) Polynomial.X) :
    (macaulayMatrix hd' Gsp).det ≠ 0 := by
  let Msp := macaulayMatrix hd' Gsp
  have htri : ∀ α γ : HomogMonomial n (macaulayCritDeg d'),
      α ≠ γ → γ.val (lastIdx hn) ≥ α.val (lastIdx hn) → Msp α γ = 0 := fun α γ hαγ hw ↦ by
    dsimp only [Msp]; rw [macaulayMatrix_apply]
    set i := macaulayPivot hd' α; set δ := α.val - Finsupp.single i (d' i)
    have hδ_add : δ + Finsupp.single i (d' i) = α.val :=
      tsub_add_cancel_of_le (single_pivot_le hd' α)
    split_ifs with hle
    · by_cases hi : i = lastIdx hn
      · rw [hi, hGsp_last, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial,
          coeff_monomial]
        have hne1 : γ.val - δ ≠ Finsupp.single (lastIdx hn) 1 := fun heq ↦ hαγ (Subtype.ext (by
          calc α.val = δ + Finsupp.single (lastIdx hn) 1 := by rw [← hd'last, ← hi, hδ_add]
            _ = δ + (γ.val - δ) := by rw [heq]
            _ = γ.val := add_tsub_cancel_of_le hle))
        have hne2 : γ.val - δ ≠ Finsupp.single jFin 1 := fun heq ↦ by
          have hγ_eq : γ.val = δ + Finsupp.single jFin 1 := by
            rw [← heq, add_tsub_cancel_of_le hle]
          have hlast_α : 1 ≤ α.val (lastIdx hn) := by
            have h1 := le_apply_macaulayPivot hd' α
            rwa [show macaulayPivot hd' α = lastIdx hn from hi, hd'last] at h1
          have hlast_δ : δ (lastIdx hn) = α.val (lastIdx hn) - 1 := by simp [δ, hi, hd'last]
          have hlast_γ : γ.val (lastIdx hn) = α.val (lastIdx hn) - 1 := by
            rw [hγ_eq, add_apply, hlast_δ, Finsupp.single_eq_of_ne' hj_ne_last, add_zero]
          omega
        simp [hne1, hne2]
      · rw [hGsp_ne i hi, coeff_monomial, ite_eq_right_iff]; intro heq; exfalso
        refine hαγ (Subtype.ext ?_)
        calc α.val = δ + Finsupp.single i (d' i) := hδ_add.symm
          _ = δ + (γ.val - δ) := by rw [heq]
          _ = γ.val := add_tsub_cancel_of_le hle
    · rfl
  have hdiag_ne : ∀ α : HomogMonomial n (macaulayCritDeg d'), Msp α α ≠ 0 := fun α ↦ by
    dsimp only [Msp]; rw [macaulayMatrix_apply]
    set i := macaulayPivot hd' α; set δ := α.val - Finsupp.single i (d' i)
    have hδ_add : δ + Finsupp.single i (d' i) = α.val :=
      tsub_add_cancel_of_le (single_pivot_le hd' α)
    have hle : δ ≤ α.val := tsub_le_self
    have hsub : α.val - δ = Finsupp.single i (d' i) := by rw [← hδ_add]; ext k; simp
    rw [ite_eq_left hle, hsub]
    by_cases hi : i = lastIdx hn
    · rw [hi, hd'last, hGsp_last, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial,
        coeff_monomial]
      have hne_s : Finsupp.single jFin 1 ≠ Finsupp.single (lastIdx hn) 1 :=
        fun h ↦ hj_ne_last (Finsupp.single_left_injective one_ne_zero h)
      simp [hne_s.symm, Polynomial.X_ne_zero]
    · rw [hGsp_ne i hi, coeff_monomial, ite_eq_left rfl]; exact one_ne_zero
  rw [det_eq_prod_diag_of_weight Msp (fun α ↦ α.val (lastIdx hn)) htri]
  exact Finset.prod_ne_zero_iff.mpr fun α _ ↦ hdiag_ne α

/-- Every affine chart coordinate `X (Sum.inl j)` (`j : Fin (n - 1)`) is a root of a nonzero
univariate polynomial over `MvPolynomial (ResultantBaseVar hn d) K` mapped via
`resultantBaseIncHom`. -/
theorem exists_poly_root_resultantIncVar {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] (j : Fin (n - 1)) :
    ∃ P : Polynomial (MvPolynomial (ResultantBaseVar hn d) K), P ≠ 0 ∧
      Polynomial.eval₂ (resultantBaseIncHom hn d K).toRingHom (X (Sum.inl j)) P = 0 := by
  let B := MvPolynomial (ResultantBaseVar hn d) K
  let d' : Fin n → ℕ := fun i ↦ if i = lastIdx hn then 1 else d i
  have hd' : ∀ i : Fin n, 1 ≤ d' i := fun i ↦ by dsimp only [d']; split_ifs; exacts [le_rfl, hd i]
  let jFin : Fin n := ⟨j.val, by omega⟩
  have hj_ne_last : jFin ≠ lastIdx hn := Fin.ne_of_val_ne (by dsimp [jFin, lastIdx]; omega)
  let Gbase (i : Fin n) (hi : i ≠ lastIdx hn) : MvPolynomial (Fin n) B :=
    ∑ β : HomogMonomial n (d i),
      C (X ⟨⟨i, β⟩, fun h ↦ hi (congrArg Sigma.fst h)⟩) * monomial β.val 1
  let G : Fin n → MvPolynomial (Fin n) (Polynomial B) := fun i ↦
    if hi : i = lastIdx hn then X jFin - C Polynomial.X * X (lastIdx hn)
    else MvPolynomial.map Polynomial.C (Gbase i hi)
  have hG_hom : ∀ i : Fin n, (G i).IsHomogeneous (d' i) := fun i ↦ by
    dsimp only [G, d']; split_ifs with hi
    · exact (isHomogeneous_X (Polynomial B) jFin).sub
        (isHomogeneous_C_mul_X Polynomial.X (lastIdx hn))
    · refine IsHomogeneous.map (IsHomogeneous.sum _ _ _ fun β _ ↦ ?_) Polynomial.C
      rw [C_mul_monomial, mul_one]; exact isHomogeneous_monomial _ β.property
  let P : Polynomial B := (macaulayMatrix hd' G).det
  refine ⟨P, ?_, ?_⟩
  · let spB : B →ₐ[K] K :=
      aeval fun v ↦ if v.val.2.val = Finsupp.single v.val.1 (d v.val.1) then 1 else 0
    have hspB_X : ∀ v : ResultantBaseVar hn d, spB (X v) =
        if v.val.2.val = Finsupp.single v.val.1 (d v.val.1) then 1 else 0 := aeval_X _
    let spPoly : Polynomial B →+* Polynomial K := Polynomial.mapRingHom spB.toRingHom
    intro hP0
    have hsp0 : (macaulayMatrix hd' (fun i ↦ MvPolynomial.map spPoly (G i))).det = 0 := by
      rw [← map_macaulayMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        show (macaulayMatrix hd' G).det = P from rfl, hP0, map_zero]
    refine det_macaulayMatrix_lastLinear_ne_zero hn hd' (ite_eq_left rfl) hj_ne_last
      (fun i hi ↦ ?_) ?_ hsp0
    · rw [show d' i = d i from ite_eq_right hi]; dsimp only [G]
      rw [dite_eq_right hi, MvPolynomial.map_map, map_sum]
      let β₀ : HomogMonomial n (d i) := ⟨Finsupp.single i (d i), by simp⟩
      rw [Finset.sum_eq_single β₀]
      · rw [C_mul_monomial, mul_one, map_monomial]; congr 1; simp [spPoly, hspB_X, β₀]
      · intro β _ hβ
        have hne_s : β.val ≠ Finsupp.single i (d i) := fun h ↦ hβ (Subtype.ext h)
        rw [C_mul_monomial, mul_one, map_monomial]
        have hc0 : (spPoly.comp Polynomial.C)
            (X ⟨⟨i, β⟩, fun h ↦ hi (congrArg Sigma.fst h)⟩) = 0 := by
          simp [spPoly, hspB_X, hne_s]
        rw [hc0, monomial_zero]
      · exact fun habs ↦ absurd (Finset.mem_univ β₀) habs
    · dsimp only [G]; rw [dite_eq_left rfl]; simp [spPoly, X, C_mul_monomial]
  · let ev : Polynomial B →+* MvPolynomial (ResultantIncVar hn d) K :=
      Polynomial.eval₂RingHom (resultantBaseIncHom hn d K).toRingHom (X (Sum.inl j))
    change ev P = 0; dsimp only [P]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_macaulayMatrix]
    have hhom : ∀ i : Fin n, (MvPolynomial.map ev (G i)).IsHomogeneous (d' i) :=
      fun i ↦ (hG_hom i).map ev
    have hev0 : ∀ i : Fin n, eval (chartVec hn d K) (MvPolynomial.map ev (G i)) = 0 := fun i ↦ by
      dsimp only [G]; split_ifs with hi
      · have hmap : MvPolynomial.map ev (X jFin - C Polynomial.X * X (lastIdx hn)) =
            X jFin - C (X (Sum.inl j)) * X (lastIdx hn) := by simp [ev]
        rw [hmap, map_sub, map_mul, eval_X, eval_C, eval_X,
          chartVec_of_lt hn d K j.isLt, chartVec_lastIdx, mul_one, sub_self]
      · rw [MvPolynomial.map_map]
        have hcomp : ev.comp Polynomial.C = (resultantBaseIncHom hn d K).toRingHom := by
          ext p <;> simp [ev]
        rw [hcomp]
        have hGeq : MvPolynomial.map (resultantBaseIncHom hn d K).toRingHom (Gbase i hi) =
            MvPolynomial.map (resultantIncHom hn d K) (univHomogPoly n d K i) := by
          dsimp only [Gbase, univHomogPoly]
          simp only [map_sum, map_mul, map_C, map_monomial, map_one, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, resultantBaseIncHom_X]
        rw [hGeq]; exact eval_chartVec_map_resultantIncHom_univHomogPoly hn d K i
    simpa [chartVec_lastIdx] using
      det_macaulayMatrix_eq_zero_of_eval_eq_zero hd' hhom hev0 (lastIdx hn)

/-- Induced field embedding from `FractionRing (MvPolynomial (ResultantBaseVar hn d) K)` into
`FractionRing (MvPolynomial (ResultantIncVar hn d) K)` lifted from
`resultantBaseIncHom_injective`. -/
noncomputable def resultantBaseIncFracHom {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [CharZero K] :
    FractionRing (MvPolynomial (ResultantBaseVar hn d) K) →+*
      FractionRing (MvPolynomial (ResultantIncVar hn d) K) :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial (ResultantIncVar hn d) K)
      (FractionRing (MvPolynomial (ResultantIncVar hn d) K))).comp
      (resultantBaseIncHom hn d K).toRingHom)
    ((IsFractionRing.injective (MvPolynomial (ResultantIncVar hn d) K)
        (FractionRing (MvPolynomial (ResultantIncVar hn d) K))).comp
      (resultantBaseIncHom_injective hn hd K))

/-- Action of `resultantBaseIncFracHom` on embedded base polynomials. -/
@[simp, grind =] theorem resultantBaseIncFracHom_algebraMap {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [CharZero K]
    (P : MvPolynomial (ResultantBaseVar hn d) K) :
    resultantBaseIncFracHom hn hd K
        (algebraMap (MvPolynomial (ResultantBaseVar hn d) K)
          (FractionRing (MvPolynomial (ResultantBaseVar hn d) K)) P) =
      algebraMap (MvPolynomial (ResultantIncVar hn d) K)
        (FractionRing (MvPolynomial (ResultantIncVar hn d) K))
        (resultantBaseIncHom hn d K P) :=
  IsFractionRing.lift_algebraMap _ P

/-- **Finiteness of the generic incidence function-field extension**: equipping
`L := FractionRing (MvPolynomial (ResultantIncVar hn d) K)` as an algebra over
`E := FractionRing (MvPolynomial (ResultantBaseVar hn d) K)` via `resultantBaseIncFracHom`,
the extension `L / E` is finite (`Module.Finite E L`). -/
theorem finite_fractionRing_resultantIncVar {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℕ}
    (hd : ∀ i, 1 ≤ d i) (K : Type*) [Field K] [CharZero K] :
    let E := FractionRing (MvPolynomial (ResultantBaseVar hn d) K)
    let L := FractionRing (MvPolynomial (ResultantIncVar hn d) K)
    let alg : Algebra E L := (resultantBaseIncFracHom hn hd K).toAlgebra
    @Module.Finite E L _ _ alg.toModule := by
  let B := MvPolynomial (ResultantBaseVar hn d) K
  let I := MvPolynomial (ResultantIncVar hn d) K
  let E := FractionRing B; let L := FractionRing I
  let φ : E →+* L := resultantBaseIncFracHom hn hd K
  let _ : Algebra E L := φ.toAlgebra
  have halg : algebraMap E L = φ := rfl
  let z : Fin (n - 1) → L := fun j ↦ algebraMap I L (X (Sum.inl j))
  have hz_int : ∀ j : Fin (n - 1), IsIntegral E (z j) := fun j ↦ by
    rw [← isAlgebraic_iff_isIntegral]
    obtain ⟨P, hP_ne, hP_root⟩ := exists_poly_root_resultantIncVar hn hd K j
    refine ⟨P.map (algebraMap B E),
      (Polynomial.map_ne_zero_iff (IsFractionRing.injective B E)).mpr hP_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, halg]
    have hcomp : φ.comp (algebraMap B E) =
        (algebraMap I L).comp (resultantBaseIncHom hn d K).toRingHom :=
      RingHom.ext fun p ↦ resultantBaseIncFracHom_algebraMap hn hd K p
    rw [hcomp, ← Polynomial.hom_eval₂ P (resultantBaseIncHom hn d K).toRingHom
      (algebraMap I L) (X (Sum.inl j)), hP_root, map_zero]
  let F : IntermediateField E L := IntermediateField.adjoin E (Set.range z)
  have hF_fin : FiniteDimensional E F := by
    refine IntermediateField.finiteDimensional_adjoin ?_; rintro _ ⟨j, rfl⟩; exact hz_int j
  have hpoly_mem : ∀ Q : I, algebraMap I L Q ∈ F := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap I L (C c) = algebraMap E L (algebraMap B E (C c)) := by
        rw [halg, resultantBaseIncFracHom_algebraMap]; congr 1; simp [MvPolynomial.algebraMap_eq]
      rw [hc]; exact F.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact F.add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]; refine F.mul_mem hp ?_
      rcases v with j | w
      · exact IntermediateField.subset_adjoin E (Set.range z) ⟨j, rfl⟩
      · have hw : algebraMap I L (X (Sum.inr w)) =
            algebraMap E L (algebraMap B E (X ⟨w.val, offCorner_ne_lastCornerVar w⟩)) := by
          rw [halg, resultantBaseIncFracHom_algebraMap, resultantBaseIncHom_X,
            resultantIncHom_X_offCorner]
        rw [hw]; exact F.algebraMap_mem _
  have hF_top : F = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨num, den, _, rfl⟩ := IsFractionRing.div_surjective I y
    exact F.div_mem (hpoly_mem num) (hpoly_mem den)
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hF_top).trans IntermediateField.topEquiv).toLinearEquiv

end IncidenceChartField

/-! ### 4. Binary Sylvester matrix correspondence and concrete `Fin 2` witness -/

section SylvesterWitness

private lemma finTwo_single_add_zero (a b : ℕ) :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) 0 = a := by
  rw [add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]

private lemma finTwo_single_add_one (a b : ℕ) :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) 1 = b := by
  rw [add_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_same, zero_add]

private lemma finTwo_ext {m₁ m₂ : Fin 2 →₀ ℕ} (h0 : m₁ 0 = m₂ 0) (h1 : m₁ 1 = m₂ 1) : m₁ = m₂ := by
  ext ⟨k, hk⟩; rcases k with _ | _ | k; exacts [h0, h1, by omega]

private lemma finTwo_le_iff {m₁ m₂ : Fin 2 →₀ ℕ} : m₁ ≤ m₂ ↔ m₁ 0 ≤ m₂ 0 ∧ m₁ 1 ≤ m₂ 1 := by
  rw [Finsupp.le_def]; refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ ⟨k, hk⟩ ↦ ?_⟩
  rcases k with _ | _ | k; exacts [h0, h1, by omega]

private noncomputable def homogMonomialFinTwoEquiv (D : ℕ) :
    Fin (D + 1) ≃ HomogMonomial 2 D where
  toFun r :=
    ⟨Finsupp.single 0 (D - r.val) + Finsupp.single 1 r.val, by
      have hr : r.val ≤ D := Nat.lt_succ_iff.mp r.isLt
      simp only [map_add, Finsupp.degree_single]; omega⟩
  invFun α := ⟨α.val 1, Nat.lt_succ_of_le (α.apply_le 1)⟩
  left_inv r := Fin.ext (finTwo_single_add_one (D - r.val) r.val)
  right_inv α := by
    dsimp only
    have hsum : α.val 0 + α.val 1 = D := by simpa [Fin.sum_univ_two] using α.sum_apply
    exact Subtype.ext (finTwo_ext
      (by rw [finTwo_single_add_zero]; omega)
      (finTwo_single_add_one (D - α.val 1) (α.val 1)))

/-- For two binary homogeneous forms $F_0, F_1 \in R[X_0, X_1]$ of degrees $d_0, d_1 \ge 1$ with
dehomogenizations $f(T) = F_0(1, T)$ and $g(T) = F_1(1, T)$, the determinant of
`macaulayMatrix hd F` equals `Polynomial.resultant g f (d 1) (d 0)`. -/
theorem det_macaulayMatrix_fin_two_eq_resultant {d : Fin 2 → ℕ} (hd : ∀ i, 1 ≤ d i)
    {R : Type*} [CommRing R] {F : Fin 2 → MvPolynomial (Fin 2) R}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) :
    (macaulayMatrix hd F).det =
      Polynomial.resultant
        (eval₂ Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X) (F 1))
        (eval₂ Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X) (F 0))
        (d 1) (d 0) := by
  set D := macaulayCritDeg d
  have h0 := hd 0; have h1 := hd 1
  have hD_succ : d 1 + d 0 = D + 1 := by
    have hD : D = (d 0 - 1) + (d 1 - 1) + 1 := by simp [D, macaulayCritDeg, Fin.sum_univ_two]
    omega
  have hcoeff_dehom : ∀ (i : Fin 2) (k : ℕ), k ≤ d i →
      (eval₂ Polynomial.C (fun m : Fin 2 ↦ if m = 0 then 1 else Polynomial.X) (F i)).coeff k =
        (F i).coeff (Finsupp.single 0 (d i - k) + Finsupp.single 1 k) := by
    intro i k hk
    let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (d i - k) + Finsupp.single 1 k
    have hm_eq : ∀ m ∈ (F i).support, m 1 = k → m = m₀ := fun m hm hm1 ↦ by
      have hm_deg : m 0 + m 1 = d i := by
        have hdeg : m.degree = d i := by
          rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hF i (mem_support_iff.mp hm)
        simpa [finsupp_degree_eq_sum_univ, Fin.sum_univ_two] using hdeg
      exact finTwo_ext (by rw [finTwo_single_add_zero]; omega)
        (by rw [finTwo_single_add_one, hm1])
    rw [eval₂_eq', ← Polynomial.lcoeff_apply, map_sum]
    have hterm : ∀ m : Fin 2 →₀ ℕ,
        (Polynomial.lcoeff R k)
          (Polynomial.C ((F i).coeff m) *
            ∏ j : Fin 2, (if j = 0 then (1 : Polynomial R) else Polynomial.X) ^ m j) =
        if m 1 = k then (F i).coeff m else 0 := fun m ↦ by
      rw [Polynomial.lcoeff_apply, Fin.prod_univ_two]
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, eq_comm]
    simp_rw [hterm]
    by_cases hm₀ : m₀ ∈ (F i).support
    · rw [Finset.sum_eq_single m₀]
      · rw [ite_eq_left (finTwo_single_add_one (d i - k) k)]
      · exact fun m hm hne ↦ ite_eq_right fun hm1 ↦ hne (hm_eq m hm hm1)
      · exact fun habs ↦ absurd hm₀ habs
    · rw [notMem_support_iff.mp hm₀]
      exact Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun hm1 ↦ hm₀ (hm_eq m hm hm1 ▸ hm)
  let e : Fin (d 1 + d 0) ≃ HomogMonomial 2 D :=
    (finCongr hD_succ).trans (homogMonomialFinTwoEquiv D)
  rw [← Matrix.det_submatrix_equiv_self e]
  conv_rhs => rw [Polynomial.resultant, ← Matrix.det_transpose]
  congr 1; ext r s
  have he0 : ∀ t : Fin (d 1 + d 0), (e t).val 0 = D - t.val := fun t ↦
    finTwo_single_add_zero (D - t.val) t.val
  have he1 : ∀ t : Fin (d 1 + d 0), (e t).val 1 = t.val := fun t ↦
    finTwo_single_add_one (D - t.val) t.val
  have hs_lt : s.val < d 1 + d 0 := s.isLt
  rw [Matrix.submatrix_apply, Matrix.transpose_apply, macaulayMatrix_apply]
  induction r using Fin.addCases with
  | left r₁ =>
    have hr₁_lt : r₁.val < d 1 := r₁.isLt
    have hpiv : macaulayPivot hd (e (Fin.castAdd (d 0) r₁)) = 0 :=
      (macaulayPivot_eq_iff hd _ 0).mpr
        ⟨by rw [he0, Fin.val_castAdd]; omega, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
    rw [hpiv, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    set δ := (e (Fin.castAdd (d 0) r₁)).val - Finsupp.single 0 (d 0)
    have hδ0 : δ 0 = D - r₁.val - d 0 := by
      rw [Finsupp.tsub_apply, he0, Fin.val_castAdd, Finsupp.single_eq_same]
    have hδ1 : δ 1 = r₁.val := by
      rw [Finsupp.tsub_apply, he1, Fin.val_castAdd,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero]
    have hle_iff : δ ≤ (e s).val ↔ (s : ℕ) ∈ Set.Icc (r₁ : ℕ) (r₁ + d 0) := by
      rw [finTwo_le_iff, hδ0, hδ1, he0, he1, Set.mem_Icc]; omega
    by_cases hmem : (s : ℕ) ∈ Set.Icc (r₁ : ℕ) (r₁ + d 0)
    · rw [ite_eq_left (hle_iff.mpr hmem), ite_eq_left hmem]
      rcases hmem with ⟨hL, hR⟩
      rw [hcoeff_dehom 0 (s.val - r₁.val) (by omega)]
      exact congrArg (F 0).coeff (finTwo_ext
        (by rw [Finsupp.tsub_apply, he0, hδ0, finTwo_single_add_zero]; omega)
        (by rw [Finsupp.tsub_apply, he1, hδ1, finTwo_single_add_one]))
    · rw [ite_eq_right (mt hle_iff.mp hmem), ite_eq_right hmem]
  | right r₀ =>
    have hr₀_lt : r₀.val < d 0 := r₀.isLt
    have hpiv : macaulayPivot hd (e (Fin.natAdd (d 1) r₀)) = 1 :=
      (macaulayPivot_eq_iff hd _ 1).mpr ⟨by rw [he1, Fin.val_natAdd]; omega, fun j hj ↦ by
        have hj0 : j = 0 := Fin.ext (by omega); subst hj0; rw [he0, Fin.val_natAdd]; omega⟩
    rw [hpiv, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    set δ := (e (Fin.natAdd (d 1) r₀)).val - Finsupp.single 1 (d 1)
    have hδ0 : δ 0 = D - (d 1 + r₀.val) := by
      rw [Finsupp.tsub_apply, he0, Fin.val_natAdd,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), tsub_zero]
    have hδ1 : δ 1 = r₀.val := by
      rw [Finsupp.tsub_apply, he1, Fin.val_natAdd, Finsupp.single_eq_same]; omega
    have hle_iff : δ ≤ (e s).val ↔ (s : ℕ) ∈ Set.Icc (r₀ : ℕ) (r₀ + d 1) := by
      rw [finTwo_le_iff, hδ0, hδ1, he0, he1, Set.mem_Icc]; omega
    by_cases hmem : (s : ℕ) ∈ Set.Icc (r₀ : ℕ) (r₀ + d 1)
    · rw [ite_eq_left (hle_iff.mpr hmem), ite_eq_left hmem]
      rcases hmem with ⟨hL, hR⟩
      rw [hcoeff_dehom 1 (s.val - r₀.val) (by omega)]
      exact congrArg (F 1).coeff (finTwo_ext
        (by rw [Finsupp.tsub_apply, he0, hδ0, finTwo_single_add_zero]; omega)
        (by rw [Finsupp.tsub_apply, he1, hδ1, finTwo_single_add_one]))
    · rw [ite_eq_right (mt hle_iff.mp hmem), ite_eq_right hmem]

-- Concrete nontrivial `Fin 2` Sylvester example over `ℤ`: for the binary quadratic forms
-- $F_0 = X_0^2 - X_1^2$ and $F_1 = X_0^2 + X_1^2$ of degree $2$, the $4 \times 4$ Macaulay matrix
-- has determinant `4`.
example :
    let d : Fin 2 → ℕ := fun _ ↦ 2
    let hd : ∀ i : Fin 2, 1 ≤ d i := fun _ ↦ by decide
    let F : Fin 2 → MvPolynomial (Fin 2) ℤ :=
      fun i ↦ if i = 0 then X 0 ^ 2 - X 1 ^ 2 else X 0 ^ 2 + X 1 ^ 2
    (macaulayMatrix hd F).det = 4 := by
  let d : Fin 2 → ℕ := fun _ ↦ 2
  have hd : ∀ i : Fin 2, 1 ≤ d i := fun _ ↦ by decide
  let F : Fin 2 → MvPolynomial (Fin 2) ℤ :=
    fun i ↦ if i = 0 then X 0 ^ 2 - X 1 ^ 2 else X 0 ^ 2 + X 1 ^ 2
  have hF : ∀ i : Fin 2, (F i).IsHomogeneous (d i) := fun i ↦ by
    fin_cases i
    · exact (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).sub
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)
    · exact (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).add
        (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)
  change (macaulayMatrix hd F).det = 4
  rw [det_macaulayMatrix_fin_two_eq_resultant hd hF]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hf : eval₂ Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X) (F 0) =
      (1 - Polynomial.X) * (1 + Polynomial.X) := by
    simp only [F, ↓reduceIte, eval₂_sub, eval₂_X_pow, h10]; ring
  have hg : eval₂ Polynomial.C (fun k : Fin 2 ↦ if k = 0 then 1 else Polynomial.X) (F 1) =
      Polynomial.X ^ 2 + 1 := by
    simp only [F, h10, ↓reduceIte, eval₂_add, eval₂_X_pow, one_pow, add_comm]
  have hg_deg : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree ≤ 2 := by compute_degree!
  have hd1 : (1 - Polynomial.X : Polynomial ℤ).natDegree = 1 := by compute_degree!
  have hd2 : (1 + Polynomial.X : Polynomial ℤ).natDegree = 1 := by compute_degree!
  have hmul : Polynomial.resultant (Polynomial.X ^ 2 + 1 : Polynomial ℤ)
      ((1 - Polynomial.X) * (1 + Polynomial.X)) 2 2 =
      Polynomial.resultant (Polynomial.X ^ 2 + 1 : Polynomial ℤ) (1 - Polynomial.X) 2 1 *
        Polynomial.resultant (Polynomial.X ^ 2 + 1 : Polynomial ℤ) (1 + Polynomial.X) 2 1 := by
    have h := Polynomial.resultant_mul_right (Polynomial.X ^ 2 + 1 : Polynomial ℤ)
      (1 - Polynomial.X) (1 + Polynomial.X) 2 hg_deg
    rwa [hd1, hd2] at h
  have hr1 : Polynomial.resultant (Polynomial.X ^ 2 + 1 : Polynomial ℤ)
      (1 - Polynomial.X) 2 1 = 2 := by
    have heq : (1 - Polynomial.X : Polynomial ℤ) =
        Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1) := by ext; simp
    rw [heq, Polynomial.resultant_C_mul_right,
      Polynomial.resultant_X_sub_C_right _ 2 1 hg_deg]; norm_num
  have hr2 : Polynomial.resultant (Polynomial.X ^ 2 + 1 : Polynomial ℤ)
      (1 + Polynomial.X) 2 1 = 2 := by
    have heq : (1 + Polynomial.X : Polynomial ℤ) = Polynomial.X - Polynomial.C (-1) := by
      ext; simp [sub_neg_eq_add, add_comm]
    rw [heq, Polynomial.resultant_X_sub_C_right _ 2 (-1) hg_deg]; norm_num
  rw [hf, hg, hmul, hr1, hr2]; norm_num

end SylvesterWitness

end PaperLib.MvPolynomial
