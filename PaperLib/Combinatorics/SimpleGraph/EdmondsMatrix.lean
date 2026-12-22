module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases

/-!
# Edmonds Matrix, Edmonds' Matching Theorem, and Bounded-Degree Hall Transversals

This module develops the symbolic Edmonds matrix of a binary relation (and of a balanced bipartite
simple graph on `ι ⊕ ι`), proves **Edmonds' theorem** characterizing the existence of a perfect
matching via non-vanishing of the determinant in the multivariate polynomial ring
`MvPolynomial (ι × ι) R`, establishes matrix-evaluation and full-column-rank transversal
corollaries, and proves a bounded-degree Hall transversal theorem for finite incidence relations.

## Main declarations

- **Symbolic Edmonds matrix**:
  - `Matrix.edmondsMatrix`: the symbolic matrix over `MvPolynomial (ι × ι) R` with `(i, j)`-entry
    `MvPolynomial.X (i, j)` if `adj i j` and `0` otherwise.
  - `Matrix.edmondsMatrix_def`, `Matrix.edmondsMatrix_apply`: definitional and `@[simp, grind =]`
    entry formulas.
  - `SimpleGraph.edmondsMatrix`, `SimpleGraph.edmondsMatrix_def`,
    `SimpleGraph.edmondsMatrix_apply`: the bipartite simple-graph bridge on `ι ⊕ ι`.
- **Edmonds' theorem and determinant coefficients**:
  - `Matrix.coeff_det_edmondsMatrix`: for each `σ : Equiv.Perm ι`, the coefficient of the matching
    monomial `∑ i, Finsupp.single (i, σ i) 1` in `(Matrix.edmondsMatrix R adj).det` equals
    `(Equiv.Perm.sign σ : R)` if `∀ i, adj i (σ i)` and `0` otherwise.
  - `Matrix.det_edmondsMatrix_ne_zero_iff`: **Edmonds' theorem** over any nontrivial commutative
    ring `R`, `(Matrix.edmondsMatrix R adj).det ≠ 0 ↔ ∃ σ : Equiv.Perm ι, ∀ i, adj i (σ i)`.
  - `SimpleGraph.det_edmondsMatrix_ne_zero_iff`: Edmonds' theorem for `SimpleGraph (ι ⊕ ι)`.
- **Matrix evaluation and rectangular rank corollaries**:
  - `Matrix.exists_perm_of_det_ne_zero`: any matrix supported on `adj` with nonzero determinant
    yields a permutation `σ` with `∀ i, adj i (σ i)`.
  - `Matrix.exists_injective_of_rank_eq_card`: any `m × n` matrix over a field with full column
    rank `A.rank = Fintype.card n` admits an injection `f : n → m` with `∀ j, A (f j) j ≠ 0`.
- **Bounded-degree Hall transversal theorem**:
  - `Finset.exists_injective_of_card_filter_le`: for finite types `ι`, `κ`, a relation
    `adj : ι → κ → Prop`, and `d ≠ 0`, if every `i : ι` has at least `d` neighbors and every
    `j : κ` has at most `d` neighbors, then there exists an injection `f : ι → κ` with
    `∀ i, adj i (f i)`.
- **Non-vacuity and sharpness witnesses**:
  - `Matrix.edmondsMatrix_fin2_det_ne_zero_witness`: positive Edmonds witness on `Fin 2` over `ℤ`.
  - `Matrix.edmondsMatrix_fin2_det_eq_zero_witness`: negative Edmonds witness on `Fin 2` over `ℤ`.
  - `SimpleGraph.edmondsMatrix_fin2_witness`: positive `SimpleGraph (Fin 2 ⊕ Fin 2)` witness.
  - `Finset.boundedDegree_hall_fin3_witness`: positive bounded-degree Hall witness (`d = 2` on
    `Fin 3`).
  - `Finset.boundedDegree_hall_sharp_d_zero`: sharpness witness showing `d ≠ 0` is essential.
  - `Finset.boundedDegree_hall_sharp_right_degree`: sharpness witness showing the right-degree
    bound `≤ d` is essential.

## References

* Ghurumuruhan Ganesan, *A Schwartz-Zippel Type Estimate for Homogenous Finite Field
  Polynomials*, arXiv:2112.05618 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Symbolic Edmonds Matrix and Edmonds' Theorem -/

namespace Matrix

section EdmondsMatrixDef

variable (R : Type*) [CommSemiring R] {ι : Type*}

/-- The **Edmonds matrix** of a binary relation `adj : ι → ι → Prop` over a commutative semiring
`R`: the `ι × ι` matrix over `MvPolynomial (ι × ι) R` whose `(i, j)`-entry is the indeterminate
`X (i, j)` when `adj i j` holds and `0` otherwise. -/
noncomputable def edmondsMatrix (adj : ι → ι → Prop) [DecidableRel adj] :
    Matrix ι ι (MvPolynomial (ι × ι) R) :=
  Matrix.of fun i j ↦ if adj i j then MvPolynomial.X (i, j) else 0

/-- Definitional expansion of `Matrix.edmondsMatrix`. -/
lemma edmondsMatrix_def (adj : ι → ι → Prop) [DecidableRel adj] :
    edmondsMatrix R adj =
      Matrix.of fun i j ↦ if adj i j then MvPolynomial.X (i, j) else 0 := rfl

/-- Entry formula for `Matrix.edmondsMatrix`. -/
@[simp, grind =]
lemma edmondsMatrix_apply (adj : ι → ι → Prop) [DecidableRel adj] (i j : ι) :
    edmondsMatrix R adj i j = if adj i j then MvPolynomial.X (i, j) else 0 := rfl

end EdmondsMatrixDef

section EdmondsMatrixHelpers

private lemma sum_single_eq_sum_single_iff {ι : Type*} [Fintype ι] {σ τ : Equiv.Perm ι} :
    (∑ i : ι, Finsupp.single (i, τ i) 1 : (ι × ι) →₀ ℕ) =
      (∑ i : ι, Finsupp.single (i, σ i) 1 : (ι × ι) →₀ ℕ) ↔ τ = σ := by
  classical
  constructor
  · intro h
    ext i
    have hi := DFunLike.congr_fun h (i, τ i)
    simp only [sum_apply, Finsupp.single_apply, Prod.mk.injEq] at hi
    have hlhs : (∑ x : ι, if i = x ∧ τ i = τ x then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi
        simp [hxi.symm]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    have hrhs : (∑ x : ι, if i = x ∧ τ i = σ x then (1 : ℕ) else 0) =
        if τ i = σ i then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi
        simp [hxi.symm]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    rw [hlhs, hrhs] at hi
    by_cases hEq : τ i = σ i
    · exact hEq
    · simp [hEq] at hi
  · rintro rfl
    rfl

private lemma prod_X_eq_monomial (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (τ : Equiv.Perm ι) :
    (∏ i : ι, (MvPolynomial.X (i, τ i) : MvPolynomial (ι × ι) R)) =
      MvPolynomial.monomial (∑ i : ι, Finsupp.single (i, τ i) 1) (1 : R) := by
  classical
  have haux : ∀ s : Finset ι,
      (∏ i ∈ s, (MvPolynomial.X (i, τ i) : MvPolynomial (ι × ι) R)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (i, τ i) 1) (1 : R) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact haux Finset.univ

private lemma coeff_prod_edmondsMatrix (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (adj : ι → ι → Prop) [DecidableRel adj] (σ τ : Equiv.Perm ι) :
    (∏ i : ι, edmondsMatrix R adj i (τ i)).coeff (∑ i : ι, Finsupp.single (i, σ i) 1) =
      if τ = σ ∧ ∀ i, adj i (σ i) then (1 : R) else 0 := by
  by_cases hτ : ∀ i, adj i (τ i)
  · have hprod : (∏ i : ι, edmondsMatrix R adj i (τ i)) =
        MvPolynomial.monomial (∑ i : ι, Finsupp.single (i, τ i) 1) (1 : R) := by
      calc
        (∏ i : ι, edmondsMatrix R adj i (τ i)) =
            ∏ i : ι, (MvPolynomial.X (i, τ i) : MvPolynomial (ι × ι) R) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp [edmondsMatrix_apply, hτ i]
        _ = MvPolynomial.monomial (∑ i : ι, Finsupp.single (i, τ i) 1) (1 : R) :=
            prod_X_eq_monomial R τ
    rw [hprod, MvPolynomial.coeff_monomial]
    simp only [sum_single_eq_sum_single_iff]
    by_cases hEq : τ = σ
    · subst hEq
      simp [hτ]
    · simp [hEq, Ne.symm hEq]
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hτ
    have hzero : (∏ i : ι, edmondsMatrix R adj i (τ i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [edmondsMatrix_apply, hi₀])
    have hnot : ¬ (τ = σ ∧ ∀ i, adj i (σ i)) := by
      rintro ⟨rfl, hσ⟩
      exact hi₀ (hσ i₀)
    rw [hzero]
    simp [hnot]

end EdmondsMatrixHelpers

section EdmondsTheorem

variable (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficient extraction for the determinant of the Edmonds matrix: for every permutation
`σ : Equiv.Perm ι`, the coefficient of the matching monomial `∏ i, X (i, σ i)` in
`(edmondsMatrix R adj).det` is `(Equiv.Perm.sign σ : R)` if `∀ i, adj i (σ i)`, and `0`
otherwise. -/
theorem coeff_det_edmondsMatrix (adj : ι → ι → Prop) [DecidableRel adj] (σ : Equiv.Perm ι) :
    (edmondsMatrix R adj).det.coeff (∑ i : ι, Finsupp.single (i, σ i) 1) =
      if ∀ i, adj i (σ i) then (Equiv.Perm.sign σ : R) else 0 := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp_rw [Matrix.transpose_apply, MvPolynomial.coeff_sum]
  have hterm : ∀ τ : Equiv.Perm ι,
      (((Equiv.Perm.sign τ : ℤ) : MvPolynomial (ι × ι) R) *
          ∏ i : ι, edmondsMatrix R adj i (τ i)).coeff
          (∑ i : ι, Finsupp.single (i, σ i) 1) =
        if τ = σ ∧ ∀ i, adj i (σ i) then (Equiv.Perm.sign σ : R) else 0 := by
    intro τ
    rw [← zsmul_eq_mul, AddMonoidAlgebra.coeff_smul, smul_apply, coeff_prod_edmondsMatrix]
    split_ifs with h
    · rcases h with ⟨rfl, _⟩
      simp
    · simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτσ
    simp [hτσ]
  · intro hσ
    exact absurd (Finset.mem_univ σ) hσ

/-- **Edmonds' Theorem** (relational form): over any nontrivial commutative ring `R`, the
determinant of the symbolic Edmonds matrix `edmondsMatrix R adj` is nonzero if and only if
`adj` admits a permutation transversal `σ : Equiv.Perm ι` satisfying `∀ i, adj i (σ i)`. -/
theorem det_edmondsMatrix_ne_zero_iff [Nontrivial R] (adj : ι → ι → Prop) [DecidableRel adj] :
    (edmondsMatrix R adj).det ≠ 0 ↔ ∃ σ : Equiv.Perm ι, ∀ i, adj i (σ i) := by
  constructor
  · intro hdet
    by_contra hno
    push Not at hno
    apply hdet
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    obtain ⟨i, hi⟩ := hno σ
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    simp [edmondsMatrix_apply, hi]
  · rintro ⟨σ, hσ⟩ hdet
    have hcoeff := coeff_det_edmondsMatrix R adj σ
    simp [hdet, hσ] at hcoeff
    have hsign : ((Equiv.Perm.sign σ : ℤ) : R) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    exact hsign hcoeff.symm

end EdmondsTheorem

/-! ### 2. Matrix Evaluation and Rectangular Rank Corollaries -/

section MatrixCorollaries

/-- If a square matrix `A` over a commutative ring `R` vanishes outside a relation `adj` and has
nonzero determinant, then `adj` admits a permutation transversal `σ` with `∀ i, adj i (σ i)`. -/
theorem exists_perm_of_det_ne_zero {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (adj : ι → ι → Prop) {A : Matrix ι ι R}
    (hsupp : ∀ i j, ¬ adj i j → A i j = 0) (hdet : A.det ≠ 0) :
    ∃ σ : Equiv.Perm ι, ∀ i, adj i (σ i) := by
  by_contra hno
  push Not at hno
  apply hdet
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  obtain ⟨i, hi⟩ := hno σ
  rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
  exact hsupp i (σ i) hi

/-- Full-column-rank transversal theorem: if an `m × n` matrix `A` over a field `K` has full
column rank `A.rank = Fintype.card n`, then there exists an injective map `f : n → m` such that
`A (f j) j ≠ 0` for every column `j : n`. -/
theorem exists_injective_of_rank_eq_card {K m n : Type*} [Field K]
    [Finite m] [Fintype n] {A : Matrix m n K} (hrank : A.rank = Fintype.card n) :
    ∃ f : n → m, Function.Injective f ∧ ∀ j : n, A (f j) j ≠ 0 := by
  classical
  have hspan_top : Submodule.span K (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_row, hrank, Module.finrank_pi K]
  obtain ⟨κ, r, hr_inj, hr_span, hr_li⟩ := exists_linearIndependent' K A.row
  rw [hspan_top] at hr_span
  have : Finite κ := Finite.of_injective r hr_inj
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card n := by
    have h1 := finrank_span_eq_card hr_li
    rw [hr_span, finrank_top, Module.finrank_pi K] at h1
    exact h1.symm
  let e : n ≃ κ := (Fintype.equivOfCardEq hcard).symm
  let B : Matrix n n K := A.submatrix (r ∘ e) id
  have hB_li : LinearIndependent K B.row := by
    have hrow : B.row = (A.row ∘ r) ∘ e := by
      ext i j
      rfl
    rw [hrow]
    exact hr_li.comp e e.injective
  have hB_det : B.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hvB⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    have hzero : v = 0 := by
      have hinj := Matrix.vecMul_injective_iff.mpr hB_li
      exact hinj (hvB.trans (Matrix.zero_vecMul B).symm)
    exact hv_ne hzero
  obtain ⟨σ, hσ⟩ := exists_perm_of_det_ne_zero (fun i j ↦ B i j ≠ 0)
    (fun i j h ↦ not_not.mp h) hB_det
  refine ⟨fun j ↦ r (e (σ.symm j)), ?_, ?_⟩
  · exact hr_inj.comp (e.injective.comp σ.symm.injective)
  · intro j
    simpa [B] using hσ (σ.symm j)

end MatrixCorollaries

end Matrix

/-! ### 3. SimpleGraph Bipartite Bridge -/

namespace SimpleGraph

section EdmondsMatrixDef

variable (R : Type*) [CommSemiring R] {ι : Type*}

/-- The **Edmonds matrix** of a simple graph `G` on `ι ⊕ ι` over a commutative semiring `R`,
built from the cross-adjacency relation `fun i j ↦ G.Adj (Sum.inl i) (Sum.inr j)` between the
left and right parts. -/
noncomputable def edmondsMatrix (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    Matrix ι ι (MvPolynomial (ι × ι) R) :=
  Matrix.edmondsMatrix R fun i j ↦ G.Adj (Sum.inl i) (Sum.inr j)

/-- Definitional expansion of `SimpleGraph.edmondsMatrix`. -/
lemma edmondsMatrix_def (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    G.edmondsMatrix R =
      Matrix.edmondsMatrix R fun i j ↦ G.Adj (Sum.inl i) (Sum.inr j) := rfl

/-- Entry formula for `SimpleGraph.edmondsMatrix`. -/
@[simp, grind =]
lemma edmondsMatrix_apply (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] (i j : ι) :
    G.edmondsMatrix R i j =
      if G.Adj (Sum.inl i) (Sum.inr j) then MvPolynomial.X (i, j) else 0 := rfl

end EdmondsMatrixDef

section EdmondsTheorem

variable (R : Type*) [CommRing R] [Nontrivial R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Edmonds' Theorem** (bipartite simple-graph form): over any nontrivial commutative ring `R`,
the determinant of `G.edmondsMatrix R` is nonzero if and only if there exists a permutation
`σ : Equiv.Perm ι` matching each left vertex `Sum.inl i` to an adjacent right vertex
`Sum.inr (σ i)`. -/
theorem det_edmondsMatrix_ne_zero_iff (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj] :
    (G.edmondsMatrix R).det ≠ 0 ↔
      ∃ σ : Equiv.Perm ι, ∀ i, G.Adj (Sum.inl i) (Sum.inr (σ i)) :=
  Matrix.det_edmondsMatrix_ne_zero_iff R fun i j ↦ G.Adj (Sum.inl i) (Sum.inr j)

end EdmondsTheorem

end SimpleGraph

/-! ### 4. Bounded-Degree Hall Transversal Corollary -/

namespace Finset

/-- **Bounded-degree Hall transversal theorem**: for finite types `ι` and `κ`, a decidable
incidence relation `adj : ι → κ → Prop`, and a positive natural number `d` (`hd : d ≠ 0`), if
every left element `i : ι` is incident to at least `d` elements of `κ` and every right element
`j : κ` is incident to at most `d` elements of `ι`, then there exists an injective map
`f : ι → κ` such that `adj i (f i)` for all `i : ι`. -/
theorem exists_injective_of_card_filter_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (adj : ι → κ → Prop) [DecidableRel adj] {d : ℕ} (hd : d ≠ 0)
    (hleft : ∀ i : ι, d ≤ (Finset.univ.filter fun j ↦ adj i j).card)
    (hright : ∀ j : κ, (Finset.univ.filter fun i ↦ adj i j).card ≤ d) :
    ∃ f : ι → κ, Function.Injective f ∧ ∀ i : ι, adj i (f i) := by
  classical
  let N : ι → Finset κ := fun i ↦ Finset.univ.filter fun j ↦ adj i j
  suffices hhall : ∀ S : Finset ι, S.card ≤ (S.biUnion N).card by
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hhall
    refine ⟨f, hfinj, fun i ↦ ?_⟩
    have hmem := hfmem i
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  intro S
  have hlow : d * S.card ≤ ∑ i ∈ S, (N i).card := by
    calc
      d * S.card = ∑ _i ∈ S, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ S, (N i).card := Finset.sum_le_sum fun i _ ↦ hleft i
  have hcount :
      (∑ i ∈ S, (N i).card) = ∑ j ∈ S.biUnion N, (S.filter fun i ↦ adj i j).card := by
    simp_rw [Finset.card_eq_sum_ones]
    have hlhs :
        (∑ i ∈ S, ∑ _j ∈ N i, (1 : ℕ)) =
          ∑ i ∈ S, ∑ j ∈ S.biUnion N, if adj i j then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_biUnion, N, Finset.mem_univ, true_and]
      exact ⟨fun hij ↦ ⟨⟨i, hi, hij⟩, hij⟩, fun h ↦ h.2⟩
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_filter]
  have hhigh :
      (∑ j ∈ S.biUnion N, (S.filter fun i ↦ adj i j).card) ≤ d * (S.biUnion N).card := by
    calc
      (∑ j ∈ S.biUnion N, (S.filter fun i ↦ adj i j).card)
          ≤ ∑ j ∈ S.biUnion N, (Finset.univ.filter fun i ↦ adj i j).card := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.card_le_card ?_
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi.2
      _ ≤ ∑ _j ∈ S.biUnion N, d := Finset.sum_le_sum fun j _ ↦ hright j
      _ = d * (S.biUnion N).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  exact Nat.le_of_mul_le_mul_left (hlow.trans (hcount.le.trans hhigh)) hdpos

end Finset

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace Matrix

/-- Positive non-vacuity witness for Edmonds' theorem on `Fin 2` over `ℤ`: the swap relation
`i ≠ j` admits a perfect matching (`Equiv.swap 0 1`), so its Edmonds matrix has nonzero
determinant. -/
theorem edmondsMatrix_fin2_det_ne_zero_witness :
    (edmondsMatrix ℤ (fun i j : Fin 2 ↦ i ≠ j)).det ≠ 0 := by
  rw [det_edmondsMatrix_ne_zero_iff]
  refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
  fin_cases i <;> decide

/-- Negative non-vacuity witness for Edmonds' theorem on `Fin 2` over `ℤ`: the relation
`j = 0` admits no permutation transversal, so its Edmonds matrix has determinant `0`. -/
theorem edmondsMatrix_fin2_det_eq_zero_witness :
    (edmondsMatrix ℤ (fun (_ : Fin 2) (j : Fin 2) ↦ j = 0)).det = 0 := by
  by_contra hne
  obtain ⟨σ, hσ⟩ := (det_edmondsMatrix_ne_zero_iff ℤ (fun (_ : Fin 2) (j : Fin 2) ↦ j = 0)).mp hne
  have h01 : σ 0 = σ 1 := (hσ 0).trans (hσ 1).symm
  have : (0 : Fin 2) = 1 := σ.injective h01
  exact Fin.zero_ne_one this

end Matrix

namespace SimpleGraph

/-- Positive non-vacuity witness for `SimpleGraph.edmondsMatrix` on `Fin 2 ⊕ Fin 2` over `ℤ`:
the complete graph `⊤` has a cross-matching (`Equiv.refl`), so its Edmonds matrix has nonzero
determinant. -/
theorem edmondsMatrix_fin2_witness :
    ((⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).edmondsMatrix ℤ).det ≠ 0 := by
  rw [det_edmondsMatrix_ne_zero_iff]
  exact ⟨Equiv.refl (Fin 2), fun _ ↦ Sum.inl_ne_inr⟩

end SimpleGraph

namespace Finset

/-- Positive non-vacuity witness for `Finset.exists_injective_of_card_filter_le` with `d = 2` on
`Fin 3`: the non-equality relation `i ≠ j` is `2`-regular on both sides and admits an injective
transversal. -/
theorem boundedDegree_hall_fin3_witness :
    ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ ∀ i : Fin 3, i ≠ f i := by
  refine exists_injective_of_card_filter_le (fun i j : Fin 3 ↦ i ≠ j) (d := 2) (by decide) ?_ ?_
  · intro i
    fin_cases i <;> decide
  · intro j
    fin_cases j <;> decide

/-- Sharpness witness for `Finset.exists_injective_of_card_filter_le`: dropping `d ≠ 0` fails,
since the empty relation on `Fin 2` satisfies both degree bounds for `d = 0` yet admits no
transversal. -/
theorem boundedDegree_hall_sharp_d_zero :
    (∀ _ : Fin 2, 0 ≤ (Finset.univ.filter fun _ : Fin 2 ↦ False).card) ∧
      (∀ _ : Fin 2, (Finset.univ.filter fun _ : Fin 2 ↦ False).card ≤ 0) ∧
      ¬ ∃ f : Fin 2 → Fin 2, Function.Injective f ∧ ∀ _ : Fin 2, False := by
  refine ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ by simp, ?_⟩
  rintro ⟨_, _, hf⟩
  exact hf 0

/-- Sharpness witness for `Finset.exists_injective_of_card_filter_le`: relaxing the right-degree
bound from `≤ d` to `≤ d + 1` fails for `d = 1` on `Fin 2` with the relation `j = 0`, where every
left vertex has degree `1` and vertex `0` on the right has degree `2`, yet no injective transversal
exists. -/
theorem boundedDegree_hall_sharp_right_degree :
    (∀ _ : Fin 2, 1 ≤ (Finset.univ.filter fun j : Fin 2 ↦ j = 0).card) ∧
      (∀ j : Fin 2, (Finset.univ.filter fun _ : Fin 2 ↦ j = 0).card ≤ 2) ∧
      ¬ ∃ f : Fin 2 → Fin 2, Function.Injective f ∧ ∀ i : Fin 2, f i = 0 := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun j ↦ by fin_cases j <;> decide, ?_⟩
  rintro ⟨f, hfinj, hf⟩
  exact Fin.zero_ne_one (hfinj ((hf 0).trans (hf 1).symm))

end Finset
