module

public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

/-!
# Generic Initial Ideals, Greedy Pivot Columns, and Prefix Count Maximality

This module develops the general theory of generic initial ideals
`MonomialOrder.genericInitialIdeal` for homogeneous ideals `I` in `MvPolynomial (Fin n) K` over a
field `K` with respect to an arbitrary monomial order `m : MonomialOrder (Fin n)`.

## Main declarations

- Coordinate changes & graded pieces: `MvPolynomial.linearSubstEquiv`, `Ideal.homogeneousPiece`,
  `Ideal.linearSubstMap`, `Ideal.IsHomogeneous.linearSubstMap`,
  `Ideal.finrank_homogeneous_linearSubstMap`, `MvPolynomial.degreeMonomials`,
  `MonomialOrder.leadingExponentsOfDeg`, `MonomialOrder.card_leadingExponentsOfDeg`.
- Greedy descending pivots & maximal minors: `MonomialOrder.greedyPivotCols`,
  `MonomialOrder.FinsetLexLt`, `MonomialOrder.card_greedyPivotCols`,
  `MonomialOrder.card_filter_greedyPivotCols_eq_rank`,
  `MonomialOrder.card_le_card_filter_greedyPivotCols_of_linearIndependent`,
  `MonomialOrder.image_greedyPivotCols_eq_leadingExponentsOfDeg`,
  `MonomialOrder.finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent`,
  `MonomialOrder.eq_greedyPivotCols_iff_lexMax`,
  `MonomialOrder.exists_minor_ne_zero_generic_greedyPivotCols`,
  `MonomialOrder.greedyPivotCols_map_aeval_eq_iff`.
- Generic initial ideal & prefix count maximality (Galligo, Bayer–Stillman):
  `MonomialOrder.genericMatrix`, `MonomialOrder.genericDegreeMatrix`,
  `MonomialOrder.genericPivotCols`, `MonomialOrder.genericPivotExponents`,
  `MonomialOrder.genericInitialIdeal`, `MonomialOrder.isMonomialIdeal_genericInitialIdeal`,
  `MonomialOrder.isHomogeneous_genericInitialIdeal`,
  `MonomialOrder.leadingExponentsOfDeg_genericInitialIdeal`,
  `MonomialOrder.finrank_homogeneous_genericInitialIdeal_eq`,
  `MonomialOrder.card_filter_leadingExponentsOfDeg_le_genericInitialIdeal`,
  `MonomialOrder.exists_poly_initialIdeal_linearSubstMap_eq_genericInitialIdeal`,
  `MonomialOrder.exists_matrix_initialIdeal_eq_genericInitialIdeal`,
  `MonomialOrder.genericInitialIdeal_unique`.
-/

@[expose] public section

open MvPolynomial
open scoped MonomialOrder Matrix

/-! ### 1. Linear change of coordinates, graded pieces, and leading exponents -/

namespace MvPolynomial

section LinearSubstEquiv
variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Invertible linear change of variables `X i ↦ ∑ j, A i j • X j` as an `R`-algebra
automorphism of `MvPolynomial σ R`. -/
noncomputable def linearSubstEquiv (A : Matrix σ σ R) (hA : IsUnit A.det) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (linearSubst A) (linearSubst A⁻¹)
    (by rw [← linearSubst_mul, Matrix.nonsing_inv_mul A hA, linearSubst_one])
    (by rw [← linearSubst_mul, Matrix.mul_nonsing_inv A hA, linearSubst_one])

/-- Definitional unfolding of `MvPolynomial.linearSubstEquiv`. -/
theorem linearSubstEquiv_def (A : Matrix σ σ R) (hA : IsUnit A.det) :
    linearSubstEquiv A hA =
      AlgEquiv.ofAlgHom (linearSubst A) (linearSubst A⁻¹)
        (by rw [← linearSubst_mul, Matrix.nonsing_inv_mul A hA, linearSubst_one])
        (by rw [← linearSubst_mul, Matrix.mul_nonsing_inv A hA, linearSubst_one]) := rfl

@[simp, grind =] theorem linearSubstEquiv_apply (A : Matrix σ σ R) (hA : IsUnit A.det)
    (p : MvPolynomial σ R) : linearSubstEquiv A hA p = linearSubst A p := rfl

@[simp, grind =] theorem linearSubstEquiv_symm_apply (A : Matrix σ σ R) (hA : IsUnit A.det)
    (p : MvPolynomial σ R) : (linearSubstEquiv A hA).symm p = linearSubst A⁻¹ p := rfl

end LinearSubstEquiv

/-- The finite set of all exponent vectors `α : Fin n →₀ ℕ` of total degree `q`. -/
def degreeMonomials (n q : ℕ) : Finset (Fin n →₀ ℕ) := Finset.univ.finsuppAntidiag q

/-- Definitional unfolding of `MvPolynomial.degreeMonomials`. -/
theorem degreeMonomials_def (n q : ℕ) : degreeMonomials n q = Finset.univ.finsuppAntidiag q := rfl

@[simp, grind =] theorem mem_degreeMonomials {n q : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ degreeMonomials n q ↔ α.degree = q := by
  rw [degreeMonomials_def, Finset.mem_finsuppAntidiag']; simp [Finsupp.degree_apply, Finsupp.sum]

end MvPolynomial

namespace Ideal

section HomogeneousPiece
variable {σ R : Type*} [CommSemiring R]

/-- The degree-`q` homogeneous piece `I ∩ H_q` of an ideal `I` in `MvPolynomial σ R`, viewed as
an `R`-submodule of `MvPolynomial σ R`. -/
noncomputable def homogeneousPiece (I : Ideal (MvPolynomial σ R)) (q : ℕ) :
    Submodule R (MvPolynomial σ R) :=
  I.restrictScalars R ⊓ MvPolynomial.homogeneousSubmodule σ R q

/-- Definitional unfolding of `Ideal.homogeneousPiece`. -/
theorem homogeneousPiece_def (I : Ideal (MvPolynomial σ R)) (q : ℕ) :
    I.homogeneousPiece q = I.restrictScalars R ⊓ MvPolynomial.homogeneousSubmodule σ R q := rfl

@[simp, grind =] theorem mem_homogeneousPiece {I : Ideal (MvPolynomial σ R)} {q : ℕ}
    {f : MvPolynomial σ R} : f ∈ I.homogeneousPiece q ↔ f ∈ I ∧ f.IsHomogeneous q := Iff.rfl

end HomogeneousPiece

section LinearSubstMap
variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- Image of an ideal `I` in `MvPolynomial σ R` under `MvPolynomial.linearSubst A`. -/
noncomputable def linearSubstMap (A : Matrix σ σ R) (I : Ideal (MvPolynomial σ R)) :
    Ideal (MvPolynomial σ R) :=
  I.map (MvPolynomial.linearSubst A).toRingHom

/-- Definitional unfolding of `Ideal.linearSubstMap`. -/
theorem linearSubstMap_def (A : Matrix σ σ R) (I : Ideal (MvPolynomial σ R)) :
    I.linearSubstMap A = I.map (MvPolynomial.linearSubst A).toRingHom := rfl

@[simp, grind =] theorem linearSubstMap_one [DecidableEq σ] (I : Ideal (MvPolynomial σ R)) :
    I.linearSubstMap (1 : Matrix σ σ R) = I := by
  rw [linearSubstMap_def, MvPolynomial.linearSubst_one]; exact Ideal.map_id I

/-- `Ideal.linearSubstMap` is a right action of the matrix monoid:
`I.linearSubstMap (A * B) = (I.linearSubstMap A).linearSubstMap B`. -/
theorem linearSubstMap_mul (A B : Matrix σ σ R) (I : Ideal (MvPolynomial σ R)) :
    I.linearSubstMap (A * B) = (I.linearSubstMap A).linearSubstMap B := by
  rw [linearSubstMap_def, linearSubstMap_def, linearSubstMap_def, Ideal.map_map]
  exact congrArg (Ideal.map · I) (congrArg AlgHom.toRingHom (MvPolynomial.linearSubst_mul A B))

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra in
/-- Linear changes of variables preserve homogeneity of ideals. -/
theorem IsHomogeneous.linearSubstMap {A : Matrix σ σ R} {I : Ideal (MvPolynomial σ R)}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R)) :
    (I.linearSubstMap A).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R) := by
  have hIeq : I = Ideal.span {f : MvPolynomial σ R | f ∈ I ∧ ∃ d, f.IsHomogeneous d} := by
    refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr fun _ h ↦ h.1)
    rw [← MvPolynomial.sum_homogeneousComponent f]
    exact Submodule.sum_mem _ fun d _ ↦ Ideal.subset_span
      ⟨weightedHomogeneousComponent_mem_of_mem R 1 hI hf d, d,
        homogeneousComponent_isHomogeneous d f⟩
  rw [linearSubstMap_def, hIeq, Ideal.map_span]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨p, ⟨_, d, hd⟩, rfl⟩; exact ⟨d, hd.linearSubst A⟩

end LinearSubstMap

section LinearSubstMapRing
variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Membership in `I.linearSubstMap A` for an invertible matrix `A`:
`f ∈ I.linearSubstMap A ↔ linearSubst A⁻¹ f ∈ I`. -/
theorem mem_linearSubstMap_iff {A : Matrix σ σ R} (hA : IsUnit A.det)
    {I : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R} :
    f ∈ I.linearSubstMap A ↔ MvPolynomial.linearSubst A⁻¹ f ∈ I := by
  let e := MvPolynomial.linearSubstEquiv A hA
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · refine Submodule.span_induction (p := fun y _ ↦ e.symm y ∈ I)
      (by rintro _ ⟨g, hg, rfl⟩; change e.symm (e g) ∈ I; rwa [e.symm_apply_apply]) (by simp)
      (fun _ _ _ _ hx hy ↦ by simpa [map_add] using I.add_mem hx hy)
      (fun r _ _ hy ↦ by simpa [smul_eq_mul, map_mul] using I.mul_mem_left (e.symm r) hy) hf
  · rw [show f = e (e.symm f) from (e.apply_symm_apply f).symm, linearSubstMap_def]
    exact Ideal.mem_map_of_mem _ hf

/-- An invertible linear change of variables preserves the `K`-dimension of every homogeneous
piece `I.homogeneousPiece q`. -/
theorem finrank_homogeneous_linearSubstMap {K : Type*} [Field K]
    {A : Matrix σ σ K} (hA : IsUnit A.det) (I : Ideal (MvPolynomial σ K)) (q : ℕ) :
    Module.finrank K ((I.linearSubstMap A).homogeneousPiece q) =
      Module.finrank K (I.homogeneousPiece q) := by
  let e := (MvPolynomial.linearSubstEquiv A hA).toLinearEquiv
  let eSub : I.homogeneousPiece q ≃ₗ[K] (I.linearSubstMap A).homogeneousPiece q :=
    LinearEquiv.ofLinearMap
      (LinearMap.codRestrict _ (e.toLinearMap.comp (Submodule.subtype _)) fun x ↦
        ⟨Ideal.mem_map_of_mem _ x.property.1, x.property.2.linearSubst A⟩)
      (LinearMap.codRestrict _ (e.symm.toLinearMap.comp (Submodule.subtype _)) fun y ↦
        ⟨(mem_linearSubstMap_iff hA).mp y.property.1, y.property.2.linearSubst A⁻¹⟩)
      (LinearMap.ext fun y ↦ Subtype.ext (e.apply_symm_apply y.val))
      (LinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x.val))
  exact eSub.finrank_eq.symm

end LinearSubstMapRing

end Ideal

namespace MonomialOrder

section LeadingExponents
variable {n : ℕ} {K : Type*} [Field K]

/-- Linear combination of degree-`q` monic monomials indexed by `degreeMonomials n q`. -/
noncomputable def degreeRowPoly {q : ℕ} (v : degreeMonomials n q → K) : MvPolynomial (Fin n) K :=
  ∑ α : degreeMonomials n q, monomial α.val (v α)

/-- Definitional unfolding of `MonomialOrder.degreeRowPoly`. -/
theorem degreeRowPoly_def {q : ℕ} (v : degreeMonomials n q → K) :
    degreeRowPoly v = ∑ α : degreeMonomials n q, monomial α.val (v α) := rfl

@[simp, grind =] theorem coeff_degreeRowPoly {q : ℕ} (v : degreeMonomials n q → K)
    (α : degreeMonomials n q) :
    (degreeRowPoly v).coeff α.val = v α := by
  classical
  rw [degreeRowPoly_def, coeff_sum, Finset.sum_eq_single α
    (fun β _ h ↦ by rw [coeff_monomial, ite_eq_right fun e ↦ h (Subtype.ext e.symm)])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp

/-- `degreeRowPoly v` is homogeneous of degree `q`. -/
theorem degreeRowPoly_isHomogeneous {q : ℕ} (v : degreeMonomials n q → K) :
    (degreeRowPoly v).IsHomogeneous q :=
  IsHomogeneous.sum _ _ _ fun α _ ↦ isHomogeneous_monomial (v α) (mem_degreeMonomials.mp α.property)

/-- Every degree-`q` homogeneous polynomial is reconstructed from its coefficients on
`degreeMonomials n q`. -/
theorem degreeRowPoly_coeff_eq {q : ℕ} {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous q) :
    degreeRowPoly (fun α : degreeMonomials n q ↦ p.coeff α.val) = p := by
  classical
  ext β
  by_cases hβ : β ∈ degreeMonomials n q
  · exact coeff_degreeRowPoly _ ⟨β, hβ⟩
  · rw [(degreeRowPoly_isHomogeneous _).coeff_eq_zero (by simpa using hβ),
      hp.coeff_eq_zero (by simpa using hβ)]

/-- Over a field, the initial ideal of any monomial ideal is itself. -/
theorem initialIdeal_eq_self_of_isMonomialIdeal {J : Ideal (MvPolynomial (Fin n) K)}
    (hJ : IsMonomialIdeal J) (m : MonomialOrder (Fin n)) : m.initialIdeal J = J := by
  classical
  refine le_antisymm (initialIdeal_le_iff.mpr fun f hf ↦ ?_) fun f hf ↦ ?_
  · rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · rw [leadingTerm, ← mul_one (m.leadingCoeff f), ← C_mul_monomial]
      exact J.mul_mem_left _ (hJ.mem_iff.mp hf _ (m.degree_mem_support hf0))
  · rw [mem_initialIdeal_iff_forall_monomial]; intro α hα
    have h0 : monomial α (1 : K) ≠ 0 := by simp
    simpa [m.degree_monomial] using
      monomial_degree_mem_initialIdeal (m := m) (hJ.mem_iff.mp hf α hα) h0

/-- The finite set of degree-`q` exponents whose monic monomial lies in `m.initialIdeal I`. -/
noncomputable def leadingExponentsOfDeg (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) : Finset (Fin n →₀ ℕ) :=
  @Finset.filter _ (fun α ↦ monomial α (1 : K) ∈ m.initialIdeal I)
    (fun _ ↦ Classical.propDecidable _) (degreeMonomials n q)

/-- Definitional unfolding of `MonomialOrder.leadingExponentsOfDeg`. -/
theorem leadingExponentsOfDeg_def (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) :
    leadingExponentsOfDeg m I q =
      @Finset.filter _ (fun α ↦ monomial α (1 : K) ∈ m.initialIdeal I)
        (fun _ ↦ Classical.propDecidable _) (degreeMonomials n q) := rfl

@[simp, grind =] theorem mem_leadingExponentsOfDeg {m : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) K)} {q : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ leadingExponentsOfDeg m I q ↔
      α.degree = q ∧ monomial α (1 : K) ∈ m.initialIdeal I := by
  simp only [leadingExponentsOfDeg_def, Finset.mem_filter, mem_degreeMonomials]

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra in
/-- For a homogeneous ideal `I` and an exponent `α` of degree `q`, `monomial α 1 ∈ m.initialIdeal I`
if and only if `I` contains a nonzero homogeneous polynomial of degree `q` with leading exponent
`α`. -/
theorem monomial_mem_initialIdeal_iff_exists_homogeneous {m : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    {q : ℕ} {α : Fin n →₀ ℕ} (hα : α.degree = q) :
    monomial α (1 : K) ∈ m.initialIdeal I ↔
      ∃ f ∈ I, f.IsHomogeneous q ∧ f ≠ 0 ∧ m.degree f = α := by
  classical
  constructor
  · intro hmem
    obtain ⟨g, hgI, hg0, hgα⟩ := monomial_mem_initialIdeal_iff.mp hmem
    let g' := weightedHomogeneousComponent (1 : Fin n → ℕ) (Finsupp.weight 1 (m.degree g)) g
    have hg'lt : m.leadingTerm g' = m.leadingTerm g :=
      m.leadingTerm_weightedHomogeneousComponent_weight_degree (1 : Fin n → ℕ) g
    have hg'0 : g' ≠ 0 := fun h0 ↦
      hg0 ((m.leadingTerm_eq_zero_iff g).mp (by rw [← hg'lt, h0]; simp))
    have hg'deg : m.degree g' = m.degree g :=
      m.degree_weightedHomogeneousComponent_weight_degree 1 g
    have hg'hom : g'.IsHomogeneous (m.degree g).degree := by
      have hwh := m.isWeightedHomogeneous_weightedHomogeneousComponent_weight_degree
        (1 : Fin n → ℕ) g
      rw [hg'deg] at hwh
      have hdw : (m.degree g).degree = Finsupp.weight (1 : Fin n → ℕ) (m.degree g) := by
        rw [Finsupp.degree_eq_weight_one]; rfl
      rwa [hdw]
    have hmon0 : monomial (α - m.degree g) (1 : K) ≠ 0 := by simp
    refine ⟨monomial (α - m.degree g) (1 : K) * g',
      I.mul_mem_left _ (weightedHomogeneousComponent_mem_of_mem K 1 hI hgI _), ?_,
      mul_ne_zero hmon0 hg'0, ?_⟩
    · have hsum : (α - m.degree g).degree + (m.degree g).degree = q := by
        rw [← map_add, tsub_add_cancel_of_le hgα, hα]
      exact hsum ▸ (isHomogeneous_monomial 1 rfl).mul hg'hom
    · simp [m.degree_mul hmon0 hg'0, m.degree_monomial, hg'deg, tsub_add_cancel_of_le hgα]
  · rintro ⟨f, hfI, _, hf0, rfl⟩
    exact monomial_degree_mem_initialIdeal hfI hf0

/-- The degree-`q` homogeneous piece of an ideal in `MvPolynomial (Fin n) K` is
finite-dimensional over `K`. -/
instance instFiniteHomogeneousPiece (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) :
    Module.Finite K (I.homogeneousPiece q) :=
  Module.Finite.of_injective
    (LinearMap.codRestrict (homogeneousSubmodule (Fin n) K q)
        (Submodule.subtype _) fun x ↦ x.property.2)
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : homogeneousSubmodule (Fin n) K q ↦ z.val) h)

end LeadingExponents

/-! ### 2. Greedy descending pivot columns, lex-maximality, and specialization criterion -/

section GreedyPivots
variable {n q : ℕ} {ι : Type*} {K : Type*} [Field K]

/-- The greedy descending pivot column set of a matrix `B : Matrix ι (degreeMonomials n q) K`
with respect to a monomial order `m`: column `α` is a pivot iff `B.col α` does not lie in the
`K`-span of all strictly `m`-larger columns `{B.col β | α ≺[m] β}`. -/
noncomputable def greedyPivotCols (m : MonomialOrder (Fin n))
    (B : Matrix ι (degreeMonomials n q) K) : Finset (degreeMonomials n q) :=
  @Finset.filter _
    (fun α : degreeMonomials n q ↦
      B.col α ∉ Submodule.span K
          (B.col '' {β : degreeMonomials n q | m.toSyn α.val < m.toSyn β.val}))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `MonomialOrder.greedyPivotCols`. -/
theorem greedyPivotCols_def (m : MonomialOrder (Fin n))
    (B : Matrix ι (degreeMonomials n q) K) :
    greedyPivotCols m B =
      @Finset.filter _
        (fun α : degreeMonomials n q ↦
          B.col α ∉ Submodule.span K
            (B.col '' {β : degreeMonomials n q | m.toSyn α.val < m.toSyn β.val}))
        (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

@[simp, grind =] theorem mem_greedyPivotCols {m : MonomialOrder (Fin n)}
    {B : Matrix ι (degreeMonomials n q) K} {α : degreeMonomials n q} :
    α ∈ greedyPivotCols m B ↔
      B.col α ∉ Submodule.span K
        (B.col '' {β : degreeMonomials n q | m.toSyn α.val < m.toSyn β.val}) := by
  simp only [greedyPivotCols_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Strict descending `m`-lexicographic order on finite sets of exponents: `S` is strictly smaller
than `T` iff there is a largest differing element `γ ∈ T \ S` above which `S` and `T` agree. -/
def FinsetLexLt (m : MonomialOrder (Fin n)) (S T : Finset (Fin n →₀ ℕ)) : Prop :=
  ∃ γ ∈ T, γ ∉ S ∧ ∀ δ, m.toSyn γ < m.toSyn δ → (δ ∈ S ↔ δ ∈ T)

/-- Definitional unfolding of `MonomialOrder.FinsetLexLt`. -/
theorem finsetLexLt_def (m : MonomialOrder (Fin n)) (S T : Finset (Fin n →₀ ℕ)) :
    FinsetLexLt m S T ↔
      ∃ γ ∈ T, γ ∉ S ∧ ∀ δ, m.toSyn γ < m.toSyn δ → (δ ∈ S ↔ δ ∈ T) := Iff.rfl

theorem finsetLexLt_irrefl (m : MonomialOrder (Fin n)) (S : Finset (Fin n →₀ ℕ)) :
    ¬ FinsetLexLt m S S := fun ⟨_, h1, h2, _⟩ ↦ h2 h1

theorem finsetLexLt_asymm {m : MonomialOrder (Fin n)} {S T : Finset (Fin n →₀ ℕ)}
    (h : FinsetLexLt m S T) : ¬ FinsetLexLt m T S := by
  rintro ⟨γ₂, hγ₂S, hγ₂T, h2⟩; obtain ⟨γ₁, hγ₁T, hγ₁S, h1⟩ := h
  rcases lt_trichotomy (m.toSyn γ₁) (m.toSyn γ₂) with hlt | heq | hgt
  · exact hγ₂T ((h1 γ₂ hlt).mp hγ₂S)
  · exact hγ₁S (m.toSyn.injective heq ▸ hγ₂S)
  · exact hγ₁S ((h2 γ₁ hgt).mp hγ₁T)

theorem finsetLexLt_trans {m : MonomialOrder (Fin n)} {S T U : Finset (Fin n →₀ ℕ)}
    (hST : FinsetLexLt m S T) (hTU : FinsetLexLt m T U) : FinsetLexLt m S U := by
  obtain ⟨γ₁, hγ₁T, hγ₁S, h1⟩ := hST; obtain ⟨γ₂, hγ₂U, hγ₂T, h2⟩ := hTU
  rcases lt_trichotomy (m.toSyn γ₁) (m.toSyn γ₂) with hlt | heq | hgt
  · exact ⟨γ₂, hγ₂U, fun h ↦ hγ₂T ((h1 γ₂ hlt).mp h),
      fun δ hδ ↦ (h1 δ (hlt.trans hδ)).trans (h2 δ hδ)⟩
  · exact False.elim (hγ₂T (m.toSyn.injective heq ▸ hγ₁T))
  · exact ⟨γ₁, (h2 γ₁ hgt).mp hγ₁T, hγ₁S, fun δ hδ ↦ (h1 δ hδ).trans (h2 δ (hgt.trans hδ))⟩

theorem finsetLexLt_trichotomous (m : MonomialOrder (Fin n)) (S T : Finset (Fin n →₀ ℕ)) :
    FinsetLexLt m S T ∨ S = T ∨ FinsetLexLt m T S := by
  classical
  by_cases hST : S = T
  · exact Or.inr (Or.inl hST)
  · have hne : (symmDiff S T).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp fun h ↦ hST (symmDiff_eq_bot.mp h)
    obtain ⟨γ, hγ, hmax⟩ := Finset.exists_max_image (symmDiff S T) m.toSyn hne
    have hagree : ∀ δ, m.toSyn γ < m.toSyn δ → (δ ∈ S ↔ δ ∈ T) := fun δ hδ ↦ by
      by_contra hiff
      exact not_le_of_gt hδ (hmax δ (by rw [Finset.mem_symmDiff]; tauto))
    rcases Finset.mem_symmDiff.mp hγ with ⟨hγS, hγT⟩ | ⟨hγT, hγS⟩
    · exact Or.inr (Or.inr ⟨γ, hγS, hγT, fun δ hδ ↦ (hagree δ hδ).symm⟩)
    · exact Or.inl ⟨γ, hγT, hγS, hagree⟩

private theorem col_mem_span_greedyPivotCols_pred (m : MonomialOrder (Fin n))
    (B : Matrix ι (degreeMonomials n q) K) (P : degreeMonomials n q → Prop)
    (hP : ∀ α β, P α → m.toSyn α.val < m.toSyn β.val → P β) :
    ∀ α : degreeMonomials n q, P α → B.col α ∈ Submodule.span K (B.col '' {δ |
      δ ∈ greedyPivotCols m B ∧ P δ}) := by
  classical
  have hwf : WellFounded (fun a b : degreeMonomials n q ↦ m.toSyn b.val < m.toSyn a.val) :=
    Finite.wellFounded_of_trans_of_irrefl _
  intro α; induction α using hwf.induction with
  | h α ih =>
    intro hαP
    by_cases hα : α ∈ greedyPivotCols m B
    · exact Submodule.subset_span ⟨α, ⟨hα, hαP⟩, rfl⟩
    · rw [mem_greedyPivotCols, not_not] at hα
      exact Submodule.span_le.mpr (by rintro _ ⟨β, hβ, rfl⟩; exact ih β hβ (hP α β hαP hβ)) hα

/-- The columns of `B` indexed by `greedyPivotCols m B` are linearly independent over `K`. -/
theorem linearIndependent_cols_greedyPivotCols (m : MonomialOrder (Fin n))
    (B : Matrix ι (degreeMonomials n q) K) :
    LinearIndependent K (fun α : greedyPivotCols m B ↦ B.col α.val) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
  have hsupp : (Finset.univ.filter fun α : greedyPivotCols m B ↦ c α ≠ 0).Nonempty := by
    obtain ⟨α, hα⟩ : ∃ α, c α ≠ 0 := by by_contra h; push Not at h; exact hne h
    exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
  obtain ⟨α₀, hα₀mem, hα₀min⟩ :=
    Finset.exists_min_image _ (fun α : greedyPivotCols m B ↦ m.toSyn α.val.val) hsupp
  have hcα₀ : c α₀ ≠ 0 := (Finset.mem_filter.mp hα₀mem).2
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun β : greedyPivotCols m B ↦ c β • B.col β.val) (Finset.mem_univ α₀)).trans hc
  have hcol : B.col α₀.val = ∑ β ∈ Finset.univ.erase α₀, (-(c α₀)⁻¹ * c β) • B.col β.val := by
    have h2 := congrArg ((c α₀)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsplit)
    rw [smul_smul, inv_mul_cancel₀ hcα₀, one_smul, smul_neg, Finset.smul_sum,
      ← Finset.sum_neg_distrib] at h2
    exact h2.trans (Finset.sum_congr rfl fun β _ ↦ by rw [smul_smul, neg_mul, neg_smul])
  refine (mem_greedyPivotCols.mp α₀.property) (hcol ▸ Submodule.sum_mem _ fun β hβ ↦ ?_)
  by_cases hcβ : c β = 0
  · simp [hcβ]
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨β.val, ?_, rfl⟩)
    exact lt_of_le_of_ne (hα₀min β (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcβ⟩)) fun heq ↦
      (Finset.mem_erase.mp hβ).1 (Subtype.ext (Subtype.ext (m.toSyn.injective heq))).symm

private theorem linearIndependent_cols_of_subset {S T : Finset (degreeMonomials n q)}
    (B : Matrix ι (degreeMonomials n q) K) (hTS : T ⊆ S)
    (hS : LinearIndependent K (fun α : S ↦ B.col α.val)) :
    LinearIndependent K (fun α : T ↦ B.col α.val) := by
  let f : T → S := fun α ↦ ⟨α.val, hTS α.property⟩
  have hf : Function.Injective f := fun a b h ↦ by
    apply Subtype.ext
    exact congrArg (fun x : S ↦ x.val) h
  exact hS.comp f hf

/-- For any upper-closed predicate `P` on `Fin n →₀ ℕ` with respect to `m`, the greedy pivot
columns of `B` satisfying `P` form a basis for the column space of `B` restricted to `P`, so their
count equals the rank of that submatrix. -/
theorem card_filter_greedyPivotCols_eq_rank (m : MonomialOrder (Fin n))
    (B : Matrix ι (degreeMonomials n q) K) (P : (Fin n →₀ ℕ) → Prop) [DecidablePred P]
    (hP : ∀ α β, P α → m.toSyn α ≤ m.toSyn β → P β) :
    ((greedyPivotCols m B).filter (fun α ↦ P α.val)).card =
      (B.submatrix id (Subtype.val : {α : degreeMonomials n q // P α.val} → _)).rank := by
  let S := (greedyPivotCols m B).filter fun α ↦ P α.val
  have hli : LinearIndependent K (fun α : S ↦ B.col α.val) :=
    linearIndependent_cols_of_subset B (Finset.filter_subset _ _)
      (linearIndependent_cols_greedyPivotCols m B)
  have hspan : Submodule.span K (Set.range fun α : S ↦ B.col α.val) =
      Submodule.span K (Set.range
        (B.submatrix id (Subtype.val : {α : degreeMonomials n q // P α.val} → _)).col) := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨α, rfl⟩
      exact ⟨⟨α.val, (Finset.mem_filter.mp α.property).2⟩, rfl⟩
    · rintro _ ⟨⟨α, hαP⟩, rfl⟩
      exact Submodule.span_mono
        (by rintro _ ⟨δ, ⟨hδ, hδP⟩, rfl⟩; exact ⟨⟨δ, Finset.mem_filter.mpr ⟨hδ, hδP⟩⟩, rfl⟩)
        (col_mem_span_greedyPivotCols_pred m B (fun δ ↦ P δ.val)
          (fun a b ha hlt ↦ hP a.val b.val ha (le_of_lt hlt)) α hαP)
  rw [← Matrix.finrank_span_range_col, ← hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-- Any linearly independent subset `T` of columns of `B` all satisfying an upper-closed predicate
`P` has cardinality at most `((greedyPivotCols m B).filter (fun α ↦ P α.1)).card`. -/
theorem card_le_card_filter_greedyPivotCols_of_linearIndependent (m : MonomialOrder (Fin n))
    (B : Matrix ι (degreeMonomials n q) K) (P : (Fin n →₀ ℕ) → Prop) [DecidablePred P]
    (hP : ∀ α β, P α → m.toSyn α ≤ m.toSyn β → P β)
    {T : Finset (degreeMonomials n q)} (hTP : ∀ α ∈ T, P α.val)
    (hT : LinearIndependent K (fun α : T ↦ B.col α.val)) :
    T.card ≤ ((greedyPivotCols m B).filter (fun α ↦ P α.val)).card := by
  let S := (greedyPivotCols m B).filter fun α ↦ P α.val
  have hspan_le : Submodule.span K (Set.range fun α : T ↦ B.col α.val) ≤
      Submodule.span K (Set.range fun α : S ↦ B.col α.val) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, rfl⟩
    exact Submodule.span_mono
      (by rintro _ ⟨δ, ⟨hδ, hδP⟩, rfl⟩; exact ⟨⟨δ, Finset.mem_filter.mpr ⟨hδ, hδP⟩⟩, rfl⟩)
      (col_mem_span_greedyPivotCols_pred m B (fun δ ↦ P δ.val)
        (fun a b ha hlt ↦ hP a.val b.val ha (le_of_lt hlt)) α.val (hTP α.val α.property))
  have hli_S : LinearIndependent K (fun α : S ↦ B.col α.val) :=
    linearIndependent_cols_of_subset B (Finset.filter_subset _ _)
      (linearIndependent_cols_greedyPivotCols m B)
  have _ : Module.Finite K (Submodule.span K (Set.range fun α : S ↦ B.col α.val)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have hle := Submodule.finrank_mono hspan_le
  rwa [finrank_span_eq_card hT, Fintype.card_coe, finrank_span_eq_card hli_S, Fintype.card_coe]
    at hle

/-- The cardinality of `greedyPivotCols m B` equals `Matrix.rank B`. -/
theorem card_greedyPivotCols (m : MonomialOrder (Fin n))
    (B : Matrix ι (degreeMonomials n q) K) : (greedyPivotCols m B).card = B.rank := by
  have hspan : Submodule.span K (Set.range fun α : greedyPivotCols m B ↦ B.col α.val) =
      Submodule.span K (Set.range B.col) :=
    le_antisymm (Submodule.span_mono fun _ ⟨α, h⟩ ↦ ⟨α.val, h⟩)
      (Submodule.span_le.mpr fun _ ⟨α, h⟩ ↦ h ▸ Submodule.span_mono
        (by rintro _ ⟨δ, ⟨hδ, _⟩, rfl⟩; exact ⟨⟨δ, hδ⟩, rfl⟩)
        (col_mem_span_greedyPivotCols_pred m B (fun _ ↦ True) (fun _ _ _ _ ↦ trivial) α trivial))
  rw [← Matrix.finrank_span_range_col, ← hspan,
    finrank_span_eq_card (linearIndependent_cols_greedyPivotCols m B), Fintype.card_coe]

/-- Any column subset `S` whose columns are linearly independent in `B` is `≤_lex` the greedy
pivot column set `greedyPivotCols m B`. -/
theorem finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent (m : MonomialOrder (Fin n))
    (B : Matrix ι (degreeMonomials n q) K) {S : Finset (degreeMonomials n q)}
    (hS : LinearIndependent K (fun α : S ↦ B.col α.val)) :
    FinsetLexLt m (S.image Subtype.val) ((greedyPivotCols m B).image Subtype.val) ∨
      S = greedyPivotCols m B := by
  classical
  rcases finsetLexLt_trichotomous m (S.image Subtype.val)
      ((greedyPivotCols m B).image Subtype.val) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Finset.image_injective Subtype.val_injective heq)
  · exfalso
    obtain ⟨γ, hγS, hγP, hagree⟩ := hgt
    obtain ⟨γ', hγ'S, rfl⟩ := Finset.mem_image.mp hγS
    have hγ'notP : γ' ∉ greedyPivotCols m B := fun h ↦ hγP (Finset.mem_image_of_mem _ h)
    rw [mem_greedyPivotCols, not_not] at hγ'notP
    have hspan_gt := Submodule.span_le.mpr (by
      rintro _ ⟨β, hβ, rfl⟩
      exact col_mem_span_greedyPivotCols_pred m B (fun δ ↦ m.toSyn γ'.val < m.toSyn δ.val)
        (fun _ _ h1 h2 ↦ h1.trans h2) β hβ) hγ'notP
    have hsub : B.col '' {δ | δ ∈ greedyPivotCols m B ∧ m.toSyn γ'.val < m.toSyn δ.val} ⊆
        (fun α : S ↦ B.col α.val) '' (Set.univ \ ({⟨γ', hγ'S⟩} : Set S)) := by
      rintro _ ⟨δ, ⟨hδP, hlt⟩, rfl⟩
      obtain ⟨δ', hδ'S, hδeq⟩ :=
        Finset.mem_image.mp ((hagree δ.val hlt).mp (Finset.mem_image_of_mem _ hδP))
      cases Subtype.ext hδeq
      exact ⟨⟨δ, hδ'S⟩, ⟨Set.mem_univ _, fun h ↦
        lt_irrefl _ (congrArg (fun x : S ↦ m.toSyn x.val.val) h ▸ hlt)⟩, rfl⟩
    exact (linearIndependent_iff_notMem_span.mp hS ⟨γ', hγ'S⟩) (Submodule.span_mono hsub hspan_gt)

/-- A column subset `S` of cardinality `B.rank` equals `greedyPivotCols m B` iff `S` has linearly
independent columns and is `m`-lex-largest among all such subsets. -/
theorem eq_greedyPivotCols_iff_lexMax (m : MonomialOrder (Fin n))
    (B : Matrix ι (degreeMonomials n q) K) {S : Finset (degreeMonomials n q)}
    (hcard : S.card = B.rank) :
    S = greedyPivotCols m B ↔
      LinearIndependent K (fun α : S ↦ B.col α.val) ∧
        ∀ T : Finset (degreeMonomials n q), T.card = B.rank →
          LinearIndependent K (fun α : T ↦ B.col α.val) →
          FinsetLexLt m (T.image Subtype.val) (S.image Subtype.val) ∨ T = S := by
  refine ⟨by rintro rfl; exact ⟨linearIndependent_cols_greedyPivotCols m B,
      fun _ _ hT ↦ finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent m B hT⟩,
    fun ⟨hS, hmax⟩ ↦ ?_⟩
  rcases finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent m B hS with hlt | heq
  · rcases hmax _ (card_greedyPivotCols m B) (linearIndependent_cols_greedyPivotCols m B) with
      hgt | heq'
    · exact False.elim (finsetLexLt_asymm hlt hgt)
    · exact heq'.symm
  · exact heq

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- If the rows of `B : Matrix ι (degreeMonomials n q) K` span `I.homogeneousPiece q` for a
homogeneous ideal `I`, then the image of `greedyPivotCols m B` in `Fin n →₀ ℕ` equals
`leadingExponentsOfDeg m I q`. -/
theorem image_greedyPivotCols_eq_leadingExponentsOfDeg [Finite ι] (m : MonomialOrder (Fin n))
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    (B : Matrix ι (degreeMonomials n q) K)
    (hspan : Submodule.span K (Set.range fun i : ι ↦
        ∑ α : degreeMonomials n q, monomial α.val (B i α)) = I.homogeneousPiece q) :
    (greedyPivotCols m B).image Subtype.val = leadingExponentsOfDeg m I q := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have hlin_coeff : ∀ (c : ι → K) (δ : degreeMonomials n q),
      (∑ i : ι, c i • degreeRowPoly (B.row i)).coeff δ.val = ∑ i : ι, c i * B.col δ i :=
          fun c δ ↦ by
    simp [coeff_degreeRowPoly]
  ext α; rw [Finset.mem_image, mem_leadingExponentsOfDeg]
  constructor
  · rintro ⟨⟨β, hβdeg⟩, hβpiv, rfl⟩
    have hdeg : β.degree = q := mem_degreeMonomials.mp hβdeg
    refine ⟨hdeg, (monomial_mem_initialIdeal_iff_exists_homogeneous hI hdeg).mpr ?_⟩
    obtain ⟨φ, hφne, hφW⟩ :=
      Submodule.exists_dual_map_eq_bot_of_notMem (mem_greedyPivotCols.mp hβpiv) inferInstance
    let c : ι → K := fun i ↦ φ (Pi.single i 1)
    have hφ_eq : ∀ v : ι → K, φ v = ∑ i : ι, c i * v i := fun v ↦ by
      conv_lhs => rw [show v = ∑ i : ι, v i • Pi.single i (1 : K) by ext j; simp [Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let f : MvPolynomial (Fin n) K := ∑ i : ι, c i • degreeRowPoly (B.row i)
    have hf_mem : f ∈ I.homogeneousPiece q :=
      hspan ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hf_c : ∀ δ : degreeMonomials n q, f.coeff δ.val = φ (B.col δ) := fun δ ↦ by
      rw [hφ_eq]; exact hlin_coeff c δ
    have hfβ : f.coeff β ≠ 0 := (hf_c ⟨β, hβdeg⟩).symm ▸ hφne
    refine ⟨f, hf_mem.1, hf_mem.2, fun h ↦ hfβ (by simp [h]),
      m.toSyn.injective (le_antisymm (m.degree_le_iff.mpr fun δ hδ ↦ ?_)
        (m.le_degree (mem_support_iff.mpr hfβ)))⟩
    have hδdeg : δ ∈ degreeMonomials n q := by
      rw [mem_degreeMonomials, Finsupp.degree_eq_weight_one]; exact hf_mem.2 (mem_support_iff.mp hδ)
    by_contra hlt; rw [not_le] at hlt
    have h0 : φ (B.col ⟨δ, hδdeg⟩) = 0 := by
      have hm : φ (B.col ⟨δ, hδdeg⟩) ∈
          (Submodule.span K (B.col '' {γ : degreeMonomials n q | m.toSyn β < m.toSyn γ.val})).map
              φ :=
        ⟨_, Submodule.subset_span ⟨⟨δ, hδdeg⟩, hlt, rfl⟩, rfl⟩
      rwa [hφW, Submodule.mem_bot] at hm
    exact (mem_support_iff.mp hδ) (by rw [hf_c ⟨δ, hδdeg⟩, h0])
  · rintro ⟨hdeg, hmem⟩
    have hαdeg : α ∈ degreeMonomials n q := mem_degreeMonomials.mpr hdeg
    refine ⟨⟨α, hαdeg⟩, ?_, rfl⟩
    obtain ⟨f, hfI, hfhom, hf0, hfdeg⟩ :=
      (monomial_mem_initialIdeal_iff_exists_homogeneous hI hdeg).mp hmem
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (hspan.symm ▸ ⟨hfI, hfhom⟩ :
        f ∈ Submodule.span K (Set.range fun i ↦ degreeRowPoly (B.row i)))
    rw [mem_greedyPivotCols]; intro hcol
    let φ : (ι → K) →ₗ[K] K :=
      { toFun := fun v ↦ ∑ i : ι, c i * v i
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    have hker : Submodule.span K
        (B.col '' {δ : degreeMonomials n q | m.toSyn α < m.toSyn δ.val}) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]; rintro _ ⟨δ, hδ, rfl⟩
      change ∑ i, c i * B.col δ i = 0; rw [← hlin_coeff c δ]
      by_contra hne; exact not_lt_of_ge (hfdeg ▸ m.le_degree (mem_support_iff.mpr hne)) hδ
    have hlc : (∑ i : ι, c i • degreeRowPoly (B.row i)).coeff α ≠ 0 :=
      hfdeg ▸ m.leadingCoeff_ne_zero_iff.mpr hf0
    exact hlc (by rw [hlin_coeff c ⟨α, hαdeg⟩]; exact LinearMap.mem_ker.mp (hker hcol))

/-- A subset `S` of columns of a matrix `B : Matrix ι κ K` (over a field `K` with `[Finite ι]`)
is linearly independent iff there exists a square `S × S` submatrix of `B` on columns `S` with
nonzero determinant. -/
theorem exists_minor_ne_zero_iff_linearIndependent_cols [Finite ι] {κ : Type*} [DecidableEq κ]
    (B : Matrix ι κ K) (S : Finset κ) :
    (∃ rowIdx : S → ι, (B.submatrix rowIdx (Subtype.val : S → κ)).det ≠ 0) ↔
      LinearIndependent K (fun j : S ↦ B.col j.val) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun ⟨rowIdx, hdet⟩ ↦
      (Matrix.linearIndependent_cols_of_det_ne_zero hdet).of_comp (LinearMap.funLeft K K rowIdx),
    fun hli ↦ ?_⟩
  let M : Matrix ι S K := B.submatrix id Subtype.val
  have hspan_top : Submodule.span K (Set.range M.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_span_range_row,
        ← Matrix.finrank_span_range_col]
      exact finrank_span_eq_card hli
  obtain ⟨R, hRsub, hRspan, hRli⟩ := exists_linearIndependent K (Set.range M.row)
  let _ : Fintype R := (Set.Finite.subset (Set.finite_range M.row) hRsub).fintype
  have hRcard : Fintype.card R = Fintype.card S := by
    have h1 : Module.finrank K (Submodule.span K R) = Fintype.card R := by
      rw [← finrank_span_eq_card hRli, Subtype.range_coe]
    rw [hRspan, hspan_top, finrank_top, Module.finrank_fintype_fun_eq_card] at h1; exact h1.symm
  let e : S ≃ R := Fintype.equivOfCardEq hRcard.symm
  choose rowIdx hrowIdx using fun s : S ↦ hRsub (e s).property
  refine ⟨rowIdx, ?_⟩
  have hrows_li : LinearIndependent K (B.submatrix rowIdx (Subtype.val : S → κ)).row := by
    have heq : (B.submatrix rowIdx (Subtype.val : S → κ)).row = fun s : S ↦ (e s).val := by
      ext s j; simpa [M, Matrix.row_apply] using congrFun (hrowIdx s) j
    exact heq ▸ hRli.comp e e.injective
  have hinj : Function.Injective (B.submatrix rowIdx (Subtype.val : S → κ)).mulVecLin :=
    LinearMap.injective_iff_surjective.mpr
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrows_li.rank_matrix)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

/-- Determinant of a submatrix commutes with entrywise ring homomorphisms. -/
theorem det_submatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {α β : Type*} [Fintype β] [DecidableEq β] (M : Matrix ι α R) (r : β → ι) (c : β → α) :
    ((M.map f).submatrix r c).det = f (M.submatrix r c).det := by
  change ((M.submatrix r c).map f).det = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- Over the fraction field of `MvPolynomial σ K`, there always exists a nonzero polynomial
maximal minor of `B_gen` on the generic pivot column set `S*`. -/
theorem exists_minor_ne_zero_generic_greedyPivotCols [Finite ι] {σ : Type*}
    (m : MonomialOrder (Fin n))
    (B_gen : Matrix ι (degreeMonomials n q) (MvPolynomial σ K)) :
    let F := FractionRing (MvPolynomial σ K)
    let S := greedyPivotCols m (B_gen.map (algebraMap (MvPolynomial σ K) F))
    ∃ rowIdx : S → ι, (B_gen.submatrix rowIdx (Subtype.val : S → _)).det ≠ 0 := by
  intro F S
  obtain ⟨rowIdx, hdet⟩ := (exists_minor_ne_zero_iff_linearIndependent_cols _ S).mpr
    (linearIndependent_cols_greedyPivotCols m (B_gen.map (algebraMap (MvPolynomial σ K) F)))
  exact ⟨rowIdx, fun h0 ↦ hdet (by rw [det_submatrix_map, h0, map_zero])⟩

/-- **Specialization Criterion.** For `B_gen` over `MvPolynomial σ K` with generic pivot set `S*`
over `FractionRing (MvPolynomial σ K)` and any specialization `ev : σ → K`, the specialized pivot
set equals `S*` iff some maximal minor on columns `S*` does not vanish at `ev`. -/
theorem greedyPivotCols_map_aeval_eq_iff [Finite ι] {σ : Type*}
    (m : MonomialOrder (Fin n))
    (B_gen : Matrix ι (degreeMonomials n q) (MvPolynomial σ K))
    (ev : σ → K) :
    let F := FractionRing (MvPolynomial σ K)
    let S := greedyPivotCols m (B_gen.map (algebraMap (MvPolynomial σ K) F))
    greedyPivotCols m (B_gen.map (aeval ev)) = S ↔
      ∃ rowIdx : S → ι, aeval ev (B_gen.submatrix rowIdx (Subtype.val : S → _)).det ≠ 0 := by
  intro F S
  let B_F := B_gen.map (algebraMap (MvPolynomial σ K) F)
  let B_ev := B_gen.map (aeval ev)
  refine ⟨fun heq ↦ ?_, fun ⟨rowIdx, hne⟩ ↦ ?_⟩
  · obtain ⟨r, hdet⟩ := (exists_minor_ne_zero_iff_linearIndependent_cols B_ev S).mpr
      (heq ▸ linearIndependent_cols_greedyPivotCols m B_ev)
    exact ⟨r, (det_submatrix_map (aeval ev).toRingHom B_gen r Subtype.val) ▸ hdet⟩
  · have hle1 := finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent m B_ev <|
      (exists_minor_ne_zero_iff_linearIndependent_cols B_ev S).mp
        ⟨rowIdx, by
          rw [show B_ev = B_gen.map (aeval ev).toRingHom from rfl, det_submatrix_map]; exact hne⟩
    let T := greedyPivotCols m B_ev
    obtain ⟨rT, hrT⟩ := (exists_minor_ne_zero_iff_linearIndependent_cols B_ev T).mpr
      (linearIndependent_cols_greedyPivotCols m B_ev)
    have hpoly_ne : (B_gen.submatrix rT (Subtype.val : T → _)).det ≠ 0 := fun h0 ↦
      hrT (by rw [show B_ev = B_gen.map (aeval ev).toRingHom from rfl, det_submatrix_map, h0]; simp)
    have hT_det_F : (B_F.submatrix rT (Subtype.val : T → _)).det ≠ 0 := fun h0 ↦
      hpoly_ne (IsFractionRing.injective (MvPolynomial σ K) F <| by
        rw [← det_submatrix_map (algebraMap (MvPolynomial σ K) F) B_gen rT Subtype.val, h0]; simp)
    have hle2 := finsetLexLt_or_eq_greedyPivotCols_of_linearIndependent m B_F
      ((exists_minor_ne_zero_iff_linearIndependent_cols B_F T).mp ⟨rT, hT_det_F⟩)
    rcases hle1 with hlt1 | heq1
    · rcases hle2 with hlt2 | heq2
      · exact False.elim (finsetLexLt_asymm hlt1 hlt2)
      · exact heq2
    · exact heq1.symm

end GreedyPivots

/-! ### 3. Generic initial ideal, prefix count maximality, and Zariski-open existence -/

section GenericMatrixSemiring

/-- The generic `n × n` matrix of indeterminates `X (i, j)` in `MvPolynomial (Fin n × Fin n) R`. -/
noncomputable def genericMatrix (n : ℕ) (R : Type*) [CommSemiring R] :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  Matrix.of fun i j ↦ X (i, j)

/-- Definitional unfolding of `MonomialOrder.genericMatrix`. -/
theorem genericMatrix_def (n : ℕ) (R : Type*) [CommSemiring R] :
    genericMatrix n R = Matrix.of fun i j ↦ X (i, j) := rfl

@[simp, grind =] theorem genericMatrix_apply (n : ℕ) (R : Type*) [CommSemiring R] (i j : Fin n) :
    genericMatrix n R i j = X (i, j) := rfl

end GenericMatrixSemiring

section GenericInitialIdeal
variable {n : ℕ} {K : Type*} [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra in
/-- Extending scalars of a homogeneous ideal `I` along `φ : K →+* L` preserves homogeneity. -/
theorem isHomogeneous_map_field {L : Type*} [Field L] (φ : K →+* L)
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) :
    (I.map (MvPolynomial.map φ)).IsHomogeneous (homogeneousSubmodule (Fin n) L) := by
  have hIeq : I = Ideal.span {f : MvPolynomial (Fin n) K | f ∈ I ∧ ∃ d, f.IsHomogeneous d} :=
    le_antisymm (fun f hf ↦ by
      rw [← MvPolynomial.sum_homogeneousComponent f]
      exact Submodule.sum_mem _ fun d _ ↦ Ideal.subset_span
        ⟨weightedHomogeneousComponent_mem_of_mem K 1 hI hf d, d,
          homogeneousComponent_isHomogeneous d f⟩) (Ideal.span_le.mpr fun _ h ↦ h.1)
  rw [hIeq, Ideal.map_span]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨p, ⟨_, d, hd⟩, rfl⟩
  exact ⟨d, fun α hα ↦ hd fun h0 ↦ hα (by rw [coeff_map, h0, map_zero])⟩

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra in
private theorem span_map_basis_eq_homogeneous_map {L : Type*} [Field L] (φ : K →+* L)
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (q : ℕ) :
    Submodule.span L (Set.range fun k ↦ MvPolynomial.map φ
      (Module.finBasis K (I.homogeneousPiece q) k : MvPolynomial (Fin n) K)) =
      (I.map (MvPolynomial.map φ)).homogeneousPiece q := by
  classical
  have hmem_span : ∀ (d : ℕ) (h : MvPolynomial (Fin n) K), h ∈ I.homogeneousPiece d →
      MvPolynomial.map φ h ∈ Submodule.span L (Set.range fun k ↦ MvPolynomial.map φ
        (Module.finBasis K (I.homogeneousPiece d) k : MvPolynomial (Fin n) K)) := fun d h hh ↦ by
    let bd := Module.finBasis K (I.homogeneousPiece d)
    rw [show h = ((⟨h, hh⟩ : I.homogeneousPiece d) : MvPolynomial (Fin n) K) from rfl,
      ← bd.sum_repr ⟨h, hh⟩, Submodule.coe_sum, map_sum]
    exact Submodule.sum_mem _ fun k _ ↦ by
      rw [Submodule.coe_smul_of_tower, smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨k, h⟩ ↦ h ▸
      ⟨Ideal.mem_map_of_mem _ (Module.finBasis K (I.homogeneousPiece q) k).property.1,
        fun α hα ↦ (Module.finBasis K (I.homogeneousPiece q) k).property.2 fun h0 ↦
          hα (by rw [coeff_map, h0, map_zero])⟩) fun f ⟨hfI, hfhom⟩ ↦ ?_
  have hgen : ∀ g ∈ I.map (MvPolynomial.map φ), ∀ d : ℕ,
      homogeneousComponent d g ∈ Submodule.span L (Set.range fun k ↦ MvPolynomial.map φ
        (Module.finBasis K (I.homogeneousPiece d) k : MvPolynomial (Fin n) K)) := fun g hg ↦
    Submodule.span_induction
      (p := fun g _ ↦ ∀ d : ℕ, homogeneousComponent d g ∈ Submodule.span L (Set.range fun k ↦
        MvPolynomial.map φ (Module.finBasis K (I.homogeneousPiece d) k : MvPolynomial (Fin n) K)))
      (by
        rintro _ ⟨h, hhI, rfl⟩ d
        have hcomp : homogeneousComponent d (MvPolynomial.map φ h) =
            MvPolynomial.map φ (homogeneousComponent d h) := by
          ext α; rw [coeff_homogeneousComponent, coeff_map, coeff_map, coeff_homogeneousComponent]
          split_ifs <;> simp
        rw [hcomp]
        exact hmem_span d _ ⟨weightedHomogeneousComponent_mem_of_mem K 1 hI hhI d,
          homogeneousComponent_isHomogeneous d h⟩)
      (fun _ ↦ by simp)
      (fun _ _ _ _ hx hy d ↦ by rw [map_add]; exact Submodule.add_mem _ (hx d) (hy d))
      (fun r x _ ih d ↦ by
        have hrx : homogeneousComponent d (r * x) =
            ∑ α ∈ r.support, r.coeff α • homogeneousComponent d (x * monomial α (1 : L)) := by
          conv_lhs => rw [r.as_sum, Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [show monomial α (r.coeff α) * x = r.coeff α • (x * monomial α 1) by
            rw [smul_eq_C_mul, mul_comm x, ← mul_assoc, C_mul_monomial, mul_one], map_smul]
        rw [smul_eq_mul, hrx]
        refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ ?_
        rw [(isHomogeneous_monomial (1 : L) rfl).homogeneousComponent_mul_right x d]
        split_ifs with hαd
        · refine Submodule.span_induction
            (p := fun y _ ↦ y * monomial α (1 : L) ∈ Submodule.span L (Set.range fun k ↦
              MvPolynomial.map φ (Module.finBasis K (I.homogeneousPiece d) k :
                MvPolynomial (Fin n) K)))
            (by
              rintro _ ⟨k, rfl⟩
              rw [show monomial α (1 : L) = MvPolynomial.map φ (monomial α (1 : K)) by simp,
                ← map_mul]
              have hhom : ((Module.finBasis K (I.homogeneousPiece (d - α.degree)) k :
                  MvPolynomial (Fin n) K) * monomial α (1 : K)).IsHomogeneous d := by
                have h := (Module.finBasis K (I.homogeneousPiece (d - α.degree)) k).property.2.mul
                  (isHomogeneous_monomial (1 : K) (n := α.degree) rfl)
                rwa [Nat.sub_add_cancel hαd] at h
              exact hmem_span d _ ⟨I.mul_mem_right _ (Module.finBasis K _ k).property.1, hhom⟩)
            (by simp) (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
            (fun _ _ _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha)
            (ih (d - α.degree))
        · exact Submodule.zero_mem _) hg
  rw [← homogeneousComponent_eq_self hfhom]; exact hgen f hfI q

/-- Degree-`q` coefficient matrix of `I` after scalar extension `φ : K →+* L` and coordinate
change `A : Matrix (Fin n) (Fin n) L`, with respect to `Module.finBasis K (I.homogeneousPiece q)`.
-/
noncomputable def evalDegreeMatrix {L : Type*} [Field L]
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) (φ : K →+* L)
    (A : Matrix (Fin n) (Fin n) L) :
    Matrix (Fin (Module.finrank K (I.homogeneousPiece q))) (degreeMonomials n q) L :=
  Matrix.of fun k α ↦
    (linearSubst A (MvPolynomial.map φ
      (Module.finBasis K (I.homogeneousPiece q) k : MvPolynomial (Fin n) K))).coeff α.val

/-- Definitional unfolding of `MonomialOrder.evalDegreeMatrix`. -/
theorem evalDegreeMatrix_def {L : Type*} [Field L]
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) (φ : K →+* L)
    (A : Matrix (Fin n) (Fin n) L) :
    evalDegreeMatrix I q φ A =
      Matrix.of fun k α ↦
        (linearSubst A (MvPolynomial.map φ
          (Module.finBasis K (I.homogeneousPiece q) k : MvPolynomial (Fin n) K))).coeff α.val := rfl

@[simp, grind =] theorem evalDegreeMatrix_apply {L : Type*} [Field L]
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) (φ : K →+* L)
    (A : Matrix (Fin n) (Fin n) L)
    (k : Fin (Module.finrank K (I.homogeneousPiece q))) (α : degreeMonomials n q) :
    evalDegreeMatrix I q φ A k α =
      (linearSubst A (MvPolynomial.map φ
        (Module.finBasis K (I.homogeneousPiece q) k : MvPolynomial (Fin n) K))).coeff α.val := rfl

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra in
/-- For an invertible matrix `A` over an extension field `L`, the rows of
`evalDegreeMatrix I q φ A` span the degree-`q` homogeneous piece of
`(I.map (MvPolynomial.map φ)).linearSubstMap A` and have full row rank
`Module.finrank K (I.homogeneousPiece q)`. -/
theorem evalDegreeMatrix_span_and_rank {L : Type*} [Field L]
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (q : ℕ) (φ : K →+* L)
    {A : Matrix (Fin n) (Fin n) L} (hA : IsUnit A.det) :
    let B := evalDegreeMatrix I q φ A
    Submodule.span L (Set.range fun k ↦ ∑ α : degreeMonomials n q, monomial α.val (B k α)) =
      ((I.map (MvPolynomial.map φ)).linearSubstMap A).homogeneousPiece q ∧
    B.rank = Module.finrank K (I.homogeneousPiece q) := by
  classical
  intro B
  let b := Module.finBasis K (I.homogeneousPiece q)
  have hrow : ∀ k, ∑ α : degreeMonomials n q, monomial α.val (B k α) =
      linearSubst A (MvPolynomial.map φ (b k : MvPolynomial (Fin n) K)) := fun k ↦
    degreeRowPoly_coeff_eq <| IsHomogeneous.linearSubst
      (fun β hβ ↦ (b k).property.2 fun h0 ↦ hβ (by rw [coeff_map, h0, map_zero])) _
  have hsp := span_map_basis_eq_homogeneous_map φ hI q
  refine ⟨?_, ?_⟩
  · simp_rw [hrow]
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨k, h⟩ ↦ h ▸ by
        have hk : MvPolynomial.map φ (b k : MvPolynomial (Fin n) K) ∈
            (I.map (MvPolynomial.map φ)).homogeneousPiece q := hsp ▸ Submodule.subset_span ⟨k, rfl⟩
        exact ⟨Ideal.mem_map_of_mem _ hk.1, hk.2.linearSubst A⟩) fun f ⟨hfI, hfhom⟩ ↦ ?_
    have hinv : linearSubst A⁻¹ f ∈ Submodule.span L (Set.range fun k ↦
        MvPolynomial.map φ (b k : MvPolynomial (Fin n) K)) :=
      hsp.symm ▸ ⟨(Ideal.mem_linearSubstMap_iff hA).mp hfI, hfhom.linearSubst A⁻¹⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hinv
    rw [show f = linearSubst A (linearSubst A⁻¹ f) from
      ((linearSubstEquiv A hA).apply_symm_apply f).symm, ← hc, map_sum]
    exact Submodule.sum_mem _ fun k _ ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · let M0 : Matrix (Fin (Module.finrank K (I.homogeneousPiece q))) (degreeMonomials n q) K :=
      Matrix.of fun k α ↦ (b k : MvPolynomial (Fin n) K).coeff α.val
    have hM0 : LinearIndependent K M0.row :=
      Fintype.linearIndependent_iff.mpr fun c hc ↦
        Fintype.linearIndependent_iff.mp b.linearIndependent c <| Subtype.ext <| by
          ext β; rw [Submodule.coe_sum, ZeroMemClass.coe_zero, coeff_sum]
          simp only [Submodule.coe_smul_of_tower, AddMonoidAlgebra.coeff_smul, smul_apply,
            AddMonoidAlgebra.coeff_zero, zero_apply]
          by_cases hβ : β ∈ degreeMonomials n q
          · have hβc := congrFun hc ⟨β, hβ⟩
            simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, M0, Matrix.of_apply,
              smul_eq_mul, Pi.zero_apply] at hβc; exact hβc
          · exact Finset.sum_eq_zero fun k _ ↦ by
              rw [(b k).property.2.coeff_eq_zero (by simpa using hβ), smul_zero]
    choose g hg using fun j ↦ hM0.mulVec_surjective (Pi.single j 1)
    let N : Matrix (degreeMonomials n q) (Fin (Module.finrank K (I.homogeneousPiece q))) K :=
      Matrix.of fun α j ↦ g j α
    have hMN : M0 * N = 1 := Matrix.ext fun i j ↦ by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, N, Matrix.one_apply, Pi.single_apply,
        eq_comm] using congrFun (hg j) i
    have hMN_L : M0.map φ * N.map φ = 1 := by
      rw [← Matrix.map_mul, hMN, Matrix.map_one φ (map_zero φ) (map_one φ)]
    have hli_L : LinearIndependent L (fun k ↦ MvPolynomial.map φ (b k : MvPolynomial (Fin n) K)) :=
      Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
        have hvec : c ᵥ* M0.map φ = 0 := funext fun α ↦ by
          have hcoeff := congrArg (fun p : MvPolynomial (Fin n) L ↦ p.coeff α.val) hc
          simp only [coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
            AddMonoidAlgebra.coeff_zero, zero_apply, coeff_map] at hcoeff
          simpa [M0, Matrix.vecMul, dotProduct] using hcoeff
        simpa [Matrix.vecMul_vecMul, hMN_L] using congrFun (congrArg (· ᵥ* N.map φ) hvec) j
    have hli_B : LinearIndependent L B.row := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      refine Fintype.linearIndependent_iff.mp hli_L c <| (linearSubstEquiv A hA).injective ?_
      rw [map_zero, linearSubstEquiv_apply, map_sum]; simp_rw [map_smul]
      ext β; rw [coeff_sum]; simp only [AddMonoidAlgebra.coeff_smul, smul_apply,
        AddMonoidAlgebra.coeff_zero, zero_apply]
      by_cases hβ : β ∈ degreeMonomials n q
      · have hβc := congrFun hc ⟨β, hβ⟩
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, B, evalDegreeMatrix_apply,
          smul_eq_mul, Pi.zero_apply] at hβc
        exact hβc
      · exact Finset.sum_eq_zero fun k _ ↦ by
          have hhom : (linearSubst A (MvPolynomial.map φ
              (b k : MvPolynomial (Fin n) K))).IsHomogeneous q :=
            IsHomogeneous.linearSubst
              (fun γ hγ ↦ (b k).property.2 fun h0 ↦ hγ (by rw [coeff_map, h0, map_zero])) _
          rw [hhom.coeff_eq_zero (by simpa using hβ), smul_zero]
    simpa using hli_B.rank_matrix

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For a homogeneous ideal `I`, the number of degree-`q` leading monomials equals the
`K`-dimension of `I.homogeneousPiece q`. -/
theorem card_leadingExponentsOfDeg (m : MonomialOrder (Fin n))
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (q : ℕ) :
    (leadingExponentsOfDeg m I q).card = Module.finrank K (I.homogeneousPiece q) := by
  have h1 : IsUnit (1 : Matrix (Fin n) (Fin n) K).det := by rw [Matrix.det_one]; exact isUnit_one
  have hsp := evalDegreeMatrix_span_and_rank hI q (RingHom.id K) h1
  have hI1 : (I.map (MvPolynomial.map (RingHom.id K))).linearSubstMap 1 = I := by
    rw [show MvPolynomial.map (RingHom.id K) = RingHom.id (MvPolynomial (Fin n) K) from
      RingHom.ext MvPolynomial.map_id, Ideal.map_id, Ideal.linearSubstMap_one]
  rw [hI1] at hsp
  rw [← image_greedyPivotCols_eq_leadingExponentsOfDeg m hI _ hsp.1,
    Finset.card_image_of_injective _ Subtype.val_injective, card_greedyPivotCols, hsp.2]

private theorem genericMatrix_map_aeval (A : Matrix (Fin n) (Fin n) K) :
    (genericMatrix n K).map (aeval (Function.uncurry A)) = A := by
  ext i j; simp [Function.uncurry]

variable (n K) in
private theorem det_genericMatrix_ne_zero :
    (genericMatrix n K).det ≠ 0 := fun h0 ↦ by
  let ev1 : MvPolynomial (Fin n × Fin n) K →ₐ[K] K :=
    aeval (Function.uncurry (1 : Matrix (Fin n) (Fin n) K))
  have h2 : ev1 (genericMatrix n K).det = 1 := by
    change ev1.toRingHom (genericMatrix n K).det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    change ((genericMatrix n K).map ev1).det = 1
    rw [genericMatrix_map_aeval, Matrix.det_one]
  exact one_ne_zero (h2.symm.trans (by rw [h0, map_zero]))

/-- Generic degree-`q` coefficient matrix for an ideal `I` under `genericMatrix n K`. -/
noncomputable def genericDegreeMatrix (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) :
    Matrix (Fin (Module.finrank K (I.homogeneousPiece q)))
      (degreeMonomials n q) (MvPolynomial (Fin n × Fin n) K) :=
  let b := Module.finBasis K (I.homogeneousPiece q)
  Matrix.of fun k α ↦
    (linearSubst (genericMatrix n K) (MvPolynomial.map C (b k : MvPolynomial
        (Fin n) K))).coeff α.val

/-- Definitional unfolding of `MonomialOrder.genericDegreeMatrix`. -/
theorem genericDegreeMatrix_def (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) :
    genericDegreeMatrix I q =
      Matrix.of fun k α ↦
        (linearSubst (genericMatrix n K)
          (MvPolynomial.map C
            (Module.finBasis K (I.homogeneousPiece q) k : MvPolynomial (Fin n) K))).coeff α.val :=
  rfl

@[simp, grind =] theorem genericDegreeMatrix_apply (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ)
    (k : Fin (Module.finrank K (I.homogeneousPiece q))) (α : degreeMonomials n q) :
    genericDegreeMatrix I q k α =
      (linearSubst (genericMatrix n K)
        (MvPolynomial.map C
          (Module.finBasis K (I.homogeneousPiece q) k : MvPolynomial (Fin n) K))).coeff α.val := rfl

/-- The generic pivot column subtype set in `degreeMonomials n q` of `I` with respect to `m`,
computed over `FractionRing (MvPolynomial (Fin n × Fin n) K)`. -/
noncomputable def genericPivotCols (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) : Finset (degreeMonomials n q) :=
  greedyPivotCols m ((genericDegreeMatrix I q).map
    (algebraMap (MvPolynomial (Fin n × Fin n) K)
      (FractionRing (MvPolynomial (Fin n × Fin n) K))))

/-- Definitional unfolding of `MonomialOrder.genericPivotCols`. -/
theorem genericPivotCols_def (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) :
    genericPivotCols m I q =
      greedyPivotCols m ((genericDegreeMatrix I q).map
        (algebraMap (MvPolynomial (Fin n × Fin n) K)
          (FractionRing (MvPolynomial (Fin n × Fin n) K)))) := rfl

/-- The generic pivot exponents in degree `q` of `I` with respect to `m`, computed over
`FractionRing (MvPolynomial (Fin n × Fin n) K)`. -/
noncomputable def genericPivotExponents (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) : Finset (Fin n →₀ ℕ) :=
  (genericPivotCols m I q).image Subtype.val

/-- Definitional unfolding of `MonomialOrder.genericPivotExponents`. -/
theorem genericPivotExponents_def (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) :
    genericPivotExponents m I q = (genericPivotCols m I q).image Subtype.val := rfl

/-- The **generic initial ideal** `Gin_m(I)` of an ideal `I` in `MvPolynomial (Fin n) K` with
respect to a monomial order `m`: the monomial ideal generated by all generic pivot monomials
across all degrees `q`. -/
noncomputable def genericInitialIdeal (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (⋃ q : ℕ, (fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) ''
    (genericPivotExponents m I q : Set (Fin n →₀ ℕ)))

/-- Definitional unfolding of `MonomialOrder.genericInitialIdeal`. -/
theorem genericInitialIdeal_def (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) :
    m.genericInitialIdeal I =
      Ideal.span (⋃ q : ℕ, (fun α : Fin n →₀ ℕ ↦ monomial α (1 : K)) ''
        (genericPivotExponents m I q : Set (Fin n →₀ ℕ))) := rfl

/-- `m.genericInitialIdeal I` is a monomial ideal. -/
theorem isMonomialIdeal_genericInitialIdeal (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) : IsMonomialIdeal (m.genericInitialIdeal I) := by
  rw [genericInitialIdeal_def, ← Set.image_iUnion]; exact isMonomialIdeal_span_monomial_image _

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `m.genericInitialIdeal I` is homogeneous. -/
theorem isHomogeneous_genericInitialIdeal (m : MonomialOrder (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) :
    (m.genericInitialIdeal I).IsHomogeneous (homogeneousSubmodule (Fin n) K) :=
  (isMonomialIdeal_genericInitialIdeal m I).isHomogeneous

/-- Specialization of `genericDegreeMatrix I q` at `A` equals `evalDegreeMatrix I q id A`. -/
theorem genericDegreeMatrix_map_aeval (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    (genericDegreeMatrix I q).map (aeval (Function.uncurry A)) =
      evalDegreeMatrix I q (RingHom.id K) A := by
  ext k α
  simp only [Matrix.map_apply, genericDegreeMatrix_apply, evalDegreeMatrix_apply]
  change (aeval (Function.uncurry A)).toRingHom
    ((linearSubst (genericMatrix n K) (MvPolynomial.map C _)).coeff α.val) = _
  rw [← MvPolynomial.coeff_map, MvPolynomial.map_linearSubst, MvPolynomial.map_map]
  have hcomp : (aeval (Function.uncurry A)).toRingHom.comp C = RingHom.id K := by ext; simp
  have hmat : (genericMatrix n K).map (aeval (Function.uncurry A)).toRingHom = A :=
    genericMatrix_map_aeval A
  rw [hcomp, hmat]

private theorem genericDegreeMatrix_map_fractionRing (I : Ideal (MvPolynomial (Fin n) K)) (q : ℕ) :
    let R := MvPolynomial (Fin n × Fin n) K
    let F := FractionRing R
    (genericDegreeMatrix I q).map (algebraMap R F) =
      evalDegreeMatrix I q ((algebraMap R F).comp C)
        ((genericMatrix n K).map (algebraMap R F)) := by
  intro R F; ext k α
  simp only [Matrix.map_apply, genericDegreeMatrix_apply, evalDegreeMatrix_apply]
  rw [← MvPolynomial.coeff_map, MvPolynomial.map_linearSubst, MvPolynomial.map_map]

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem genericPivotExponents_eq_leadingExponentsOfDeg_generic
    (m : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (q : ℕ) :
    let R := MvPolynomial (Fin n × Fin n) K
    let F := FractionRing R
    let φ : K →+* F := (algebraMap R F).comp C
    let A_F : Matrix (Fin n) (Fin n) F := (genericMatrix n K).map (algebraMap R F)
    genericPivotExponents m I q =
      leadingExponentsOfDeg m ((I.map (MvPolynomial.map φ)).linearSubstMap A_F) q ∧
    ((genericDegreeMatrix I q).map (algebraMap R F)).rank =
      Module.finrank K (I.homogeneousPiece q) := by
  intro R F φ A_F
  have hA_F : IsUnit A_F.det := IsUnit.mk0 _ fun h0 ↦ by
    have hdet : A_F.det = algebraMap R F (genericMatrix n K).det := by
      change ((genericMatrix n K).map (algebraMap R F)).det = _
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact det_genericMatrix_ne_zero n K
      (IsFractionRing.injective R F (by rw [← hdet, h0, map_zero]))
  have hsp := evalDegreeMatrix_span_and_rank hI q φ hA_F
  rw [← genericDegreeMatrix_map_fractionRing I q] at hsp
  exact ⟨image_greedyPivotCols_eq_leadingExponentsOfDeg m
      (isHomogeneous_map_field φ hI).linearSubstMap _ hsp.1, hsp.2⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For a homogeneous ideal `I`, the degree-`q` leading exponents of `m.genericInitialIdeal I` are
precisely `genericPivotExponents m I q`. -/
theorem leadingExponentsOfDeg_genericInitialIdeal (m : MonomialOrder (Fin n))
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (q : ℕ) :
    leadingExponentsOfDeg m (m.genericInitialIdeal I) q = genericPivotExponents m I q := by
  have hgen := fun d ↦ (genericPivotExponents_eq_leadingExponentsOfDeg_generic m hI d).1
  ext α
  rw [mem_leadingExponentsOfDeg,
    initialIdeal_eq_self_of_isMonomialIdeal (isMonomialIdeal_genericInitialIdeal m I) m,
    genericInitialIdeal_def, ← Set.image_iUnion, mem_ideal_span_monomial_image]
  constructor
  · rintro ⟨hdeg, hmem⟩
    obtain ⟨β, hβmem, hβα⟩ := hmem α (by simp [mem_support_iff, coeff_monomial])
    obtain ⟨d, hβd⟩ := Set.mem_iUnion.mp hβmem
    rw [Finset.mem_coe, hgen d, mem_leadingExponentsOfDeg] at hβd
    rw [hgen q, mem_leadingExponentsOfDeg]; exact ⟨hdeg, monomial_one_mem_of_le hβα hβd.2⟩
  · intro hα
    have hα' := hα; rw [hgen q, mem_leadingExponentsOfDeg] at hα'
    refine ⟨hα'.1, fun β hβ ↦ ?_⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hβ)]
    exact ⟨α, Set.mem_iUnion.mpr ⟨q, hα⟩, le_rfl⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Membership of a degree-`q` exponent `α` in `genericPivotCols m I q` is equivalent to
`monomial α.1 1 ∈ m.genericInitialIdeal I`. -/
theorem mem_genericPivotCols_iff {m : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    {q : ℕ} {α : degreeMonomials n q} :
    α ∈ genericPivotCols m I q ↔ monomial α.val (1 : K) ∈ m.genericInitialIdeal I := by
  have h1 := Finset.ext_iff.mp (leadingExponentsOfDeg_genericInitialIdeal m hI q) α.val
  rw [mem_leadingExponentsOfDeg,
    initialIdeal_eq_self_of_isMonomialIdeal (isMonomialIdeal_genericInitialIdeal m I) m,
    genericPivotExponents_def, Finset.mem_image] at h1
  refine ⟨fun h ↦ (h1.mpr ⟨α, h, rfl⟩).2, fun h ↦ ?_⟩
  obtain ⟨β, hβS, hβα⟩ := h1.mp ⟨mem_degreeMonomials.mp α.property, h⟩
  exact Subtype.ext hβα ▸ hβS

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The generic initial ideal has the same Hilbert function as `I`:
`dim_K ((m.genericInitialIdeal I).homogeneousPiece q) = dim_K (I.homogeneousPiece q)`. -/
theorem finrank_homogeneous_genericInitialIdeal_eq (m : MonomialOrder (Fin n))
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (q : ℕ) :
    Module.finrank K ((m.genericInitialIdeal I).homogeneousPiece q) =
      Module.finrank K (I.homogeneousPiece q) := by
  rw [← card_leadingExponentsOfDeg m (isHomogeneous_genericInitialIdeal m I) q,
    leadingExponentsOfDeg_genericInitialIdeal m hI q, genericPivotExponents_def,
    genericPivotCols_def, Finset.card_image_of_injective _ Subtype.val_injective,
    card_greedyPivotCols, (genericPivotExponents_eq_leadingExponentsOfDeg_generic m hI q).2]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Prefix count maximality of the generic initial ideal.** For any predicate
`P : (Fin n →₀ ℕ) → Prop` that is upper-closed with respect to `m`
(`∀ α β, P α → m.toSyn α ≤ m.toSyn β → P β`), any homogeneous ideal `I`, any invertible matrix `A`
(`IsUnit A.det`), and any degree `q`, the number of degree-`q` leading exponents of
`I.linearSubstMap A` satisfying `P` is at most that of `m.genericInitialIdeal I`. -/
theorem card_filter_leadingExponentsOfDeg_le_genericInitialIdeal
    (m : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A.det) (q : ℕ)
    (P : (Fin n →₀ ℕ) → Prop) [DecidablePred P]
    (hP : ∀ α β, P α → m.toSyn α ≤ m.toSyn β → P β) :
    ((m.leadingExponentsOfDeg (I.linearSubstMap A) q).filter P).card ≤
      ((m.leadingExponentsOfDeg (m.genericInitialIdeal I) q).filter P).card := by
  let R := MvPolynomial (Fin n × Fin n) K
  let F := FractionRing R
  let B_gen := genericDegreeMatrix I q
  let B_F := B_gen.map (algebraMap R F)
  let B_A := B_gen.map (aeval (Function.uncurry A))
  have hsp := evalDegreeMatrix_span_and_rank hI q (RingHom.id K) hA
  rw [show MvPolynomial.map (RingHom.id K) = RingHom.id (MvPolynomial (Fin n) K) from
    RingHom.ext MvPolynomial.map_id, Ideal.map_id,
    ← genericDegreeMatrix_map_aeval I q A] at hsp
  have hlead_A : leadingExponentsOfDeg m (I.linearSubstMap A) q =
      (greedyPivotCols m B_A).image Subtype.val :=
    (image_greedyPivotCols_eq_leadingExponentsOfDeg m hI.linearSubstMap B_A hsp.1).symm
  let T := (greedyPivotCols m B_A).filter fun α ↦ P α.val
  have hcard_A : ((m.leadingExponentsOfDeg (I.linearSubstMap A) q).filter P).card = T.card := by
    rw [hlead_A, Finset.filter_image, Finset.card_image_of_injective _ Subtype.val_injective]
  have hcard_gin : ((m.leadingExponentsOfDeg (m.genericInitialIdeal I) q).filter P).card =
      ((greedyPivotCols m B_F).filter fun α ↦ P α.val).card := by
    rw [leadingExponentsOfDeg_genericInitialIdeal m hI q, genericPivotExponents_def,
      genericPivotCols_def, Finset.filter_image,
      Finset.card_image_of_injective _ Subtype.val_injective]
  rw [hcard_A, hcard_gin]
  have hT_li_A : LinearIndependent K (fun α : T ↦ B_A.col α.val) :=
    linearIndependent_cols_of_subset B_A (Finset.filter_subset _ _)
      (linearIndependent_cols_greedyPivotCols m B_A)
  obtain ⟨rT, hrT⟩ := (exists_minor_ne_zero_iff_linearIndependent_cols B_A T).mpr hT_li_A
  have hpoly_ne : (B_gen.submatrix rT (Subtype.val : T → _)).det ≠ 0 := fun h0 ↦
    hrT (by
      rw [show B_A = B_gen.map (aeval (Function.uncurry A)).toRingHom from rfl,
        det_submatrix_map, h0, map_zero])
  have hF_ne : (B_F.submatrix rT (Subtype.val : T → _)).det ≠ 0 := fun h0 ↦
    hpoly_ne (IsFractionRing.injective R F (by
      rw [← det_submatrix_map (algebraMap R F) B_gen rT Subtype.val, h0, map_zero]))
  have hT_li_F : LinearIndependent F (fun α : T ↦ B_F.col α.val) :=
    (exists_minor_ne_zero_iff_linearIndependent_cols B_F T).mp ⟨rT, hF_ne⟩
  exact card_le_card_filter_greedyPivotCols_of_linearIndependent m B_F P hP
    (fun α hα ↦ (Finset.mem_filter.mp hα).2) hT_li_F

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Existence on a non-empty Zariski-open set** (Galligo 1974, Bayer–Stillman 1987).
For any homogeneous ideal `I` in `MvPolynomial (Fin n) K` and monomial order `m`, there exists a
nonzero `P ∈ MvPolynomial (Fin n × Fin n) K` such that every `A : Matrix (Fin n) (Fin n) K` with
`aeval (Function.uncurry A) P ≠ 0` is invertible and satisfies
`m.initialIdeal (I.linearSubstMap A) = m.genericInitialIdeal I`. -/
theorem exists_poly_initialIdeal_linearSubstMap_eq_genericInitialIdeal
    (m : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) :
    ∃ P : MvPolynomial (Fin n × Fin n) K, P ≠ 0 ∧
      ∀ A : Matrix (Fin n) (Fin n) K, aeval (Function.uncurry A) P ≠ 0 →
        IsUnit A.det ∧ m.initialIdeal (I.linearSubstMap A) = m.genericInitialIdeal I := by
  classical
  let M : Finset (Fin n →₀ ℕ) := minimalMonomialFinset (m.genericInitialIdeal I)
  have hminor : ∀ q : ℕ, ∃ P_q : MvPolynomial (Fin n × Fin n) K, P_q ≠ 0 ∧
      ∀ A : Matrix (Fin n) (Fin n) K, IsUnit A.det → aeval (Function.uncurry A) P_q ≠ 0 →
        leadingExponentsOfDeg m (I.linearSubstMap A) q = genericPivotExponents m I q := fun q ↦ by
    obtain ⟨r, hr⟩ := exists_minor_ne_zero_generic_greedyPivotCols m (genericDegreeMatrix I q)
    refine ⟨((genericDegreeMatrix I q).submatrix r Subtype.val).det, hr, fun A hA hP ↦ ?_⟩
    have hsp := evalDegreeMatrix_span_and_rank hI q (RingHom.id K) hA
    rw [show MvPolynomial.map (RingHom.id K) = RingHom.id (MvPolynomial (Fin n) K) from
      RingHom.ext MvPolynomial.map_id, Ideal.map_id,
      ← genericDegreeMatrix_map_aeval I q A] at hsp
    have hpiv := (greedyPivotCols_map_aeval_eq_iff m (genericDegreeMatrix I q)
      (Function.uncurry A)).mpr ⟨r, hP⟩
    rw [← image_greedyPivotCols_eq_leadingExponentsOfDeg m hI.linearSubstMap _ hsp.1, hpiv]; rfl
  choose P_q hP_q_ne hP_q_spec using hminor
  let P : MvPolynomial (Fin n × Fin n) K :=
    (genericMatrix n K).det * ∏ q ∈ M.image Finsupp.degree, P_q q
  refine ⟨P, mul_ne_zero (det_genericMatrix_ne_zero n K)
      (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hP_q_ne q), fun A hPA ↦ ?_⟩
  rw [map_mul, map_prod] at hPA
  have hdetA : IsUnit A.det := IsUnit.mk0 _ <| by
    have heq : aeval (Function.uncurry A) (genericMatrix n K).det = A.det := by
      change (aeval (Function.uncurry A)).toRingHom (genericMatrix n K).det = A.det
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      exact congrArg Matrix.det (genericMatrix_map_aeval A)
    exact heq ▸ left_ne_zero_of_mul hPA
  refine ⟨hdetA, ?_⟩
  have hle : m.genericInitialIdeal I ≤ m.initialIdeal (I.linearSubstMap A) := by
    rw [(isMonomialIdeal_genericInitialIdeal m I).eq_span_minimalMonomialFinset, Ideal.span_le]
    rintro _ ⟨α, hαM, rfl⟩
    have hlead := hP_q_spec α.degree A hdetA
      ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hPA)) α.degree
        (Finset.mem_image_of_mem _ hαM))
    have hα_gin : α ∈ leadingExponentsOfDeg m (m.genericInitialIdeal I) α.degree := by
      rw [mem_leadingExponentsOfDeg,
        initialIdeal_eq_self_of_isMonomialIdeal (isMonomialIdeal_genericInitialIdeal m I) m]
      exact ⟨rfl, (mem_minimalMonomialFinset_iff.mp hαM).prop⟩
    rw [leadingExponentsOfDeg_genericInitialIdeal m hI α.degree, ← hlead,
      mem_leadingExponentsOfDeg] at hα_gin
    exact hα_gin.2
  ext p
  rw [mem_initialIdeal_iff_forall_monomial, (isMonomialIdeal_genericInitialIdeal m I).mem_iff]
  refine forall₂_congr fun α _ ↦ ?_
  have hsub : leadingExponentsOfDeg m (m.genericInitialIdeal I) α.degree ⊆
      leadingExponentsOfDeg m (I.linearSubstMap A) α.degree := fun β hβ ↦ by
    rw [mem_leadingExponentsOfDeg,
      initialIdeal_eq_self_of_isMonomialIdeal (isMonomialIdeal_genericInitialIdeal m I) m] at hβ
    rw [mem_leadingExponentsOfDeg]; exact ⟨hβ.1, hle hβ.2⟩
  have hcard : (leadingExponentsOfDeg m (I.linearSubstMap A) α.degree).card ≤
      (leadingExponentsOfDeg m (m.genericInitialIdeal I) α.degree).card := by
    rw [card_leadingExponentsOfDeg m hI.linearSubstMap,
      Ideal.finrank_homogeneous_linearSubstMap hdetA,
      card_leadingExponentsOfDeg m (isHomogeneous_genericInitialIdeal m I),
      finrank_homogeneous_genericInitialIdeal_eq m hI]
  have hiff := Finset.ext_iff.mp (Finset.eq_of_subset_of_card_le hsub hcard) α
  rw [mem_leadingExponentsOfDeg, mem_leadingExponentsOfDeg,
    initialIdeal_eq_self_of_isMonomialIdeal (isMonomialIdeal_genericInitialIdeal m I) m] at hiff
  exact ⟨fun h ↦ (hiff.mpr ⟨rfl, h⟩).2, fun h ↦ (hiff.mp ⟨rfl, h⟩).2⟩

/-- Over an infinite field `K`, any nonzero multivariate polynomial has a nonvanishing evaluation
point. -/
theorem exists_aeval_ne_zero_of_ne_zero [Infinite K] {σ : Type*}
    {P : MvPolynomial σ K} (hP : P ≠ 0) : ∃ x : σ → K, aeval x P ≠ 0 := by
  by_contra hall; push Not at hall
  exact hP (MvPolynomial.funext fun x ↦ hall x)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Over an infinite field `K`, there exists an invertible matrix `A` whose coordinate change
attains `m.genericInitialIdeal I`. -/
theorem exists_matrix_initialIdeal_eq_genericInitialIdeal [Infinite K]
    (m : MonomialOrder (Fin n)) {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K)) :
    ∃ A : Matrix (Fin n) (Fin n) K,
      IsUnit A.det ∧ m.initialIdeal (I.linearSubstMap A) = m.genericInitialIdeal I := by
  obtain ⟨P, hP0, hP⟩ := exists_poly_initialIdeal_linearSubstMap_eq_genericInitialIdeal m hI
  obtain ⟨x, hx⟩ := exists_aeval_ne_zero_of_ne_zero hP0
  exact ⟨Matrix.of fun i j ↦ x (i, j), hP _ (show aeval x P ≠ 0 from hx)⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Uniqueness of the generic initial ideal.** Over an infinite field `K`, any ideal `J` that
coincides with `m.initialIdeal (I.linearSubstMap A)` on a non-empty Zariski-open subset of
`Matrix (Fin n) (Fin n) K` must equal `m.genericInitialIdeal I`. -/
theorem genericInitialIdeal_unique [Infinite K] (m : MonomialOrder (Fin n))
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) K))
    {Q : MvPolynomial (Fin n × Fin n) K} (hQ : Q ≠ 0)
    (hJ : ∀ A : Matrix (Fin n) (Fin n) K, aeval (Function.uncurry A) Q ≠ 0 →
      m.initialIdeal (I.linearSubstMap A) = J) :
    J = m.genericInitialIdeal I := by
  obtain ⟨P, hP0, hP⟩ := exists_poly_initialIdeal_linearSubstMap_eq_genericInitialIdeal m hI
  obtain ⟨x, hx⟩ := exists_aeval_ne_zero_of_ne_zero (mul_ne_zero hP0 hQ)
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ x (i, j)
  have hA : Function.uncurry A = x := by ext ⟨i, j⟩; rfl
  rw [← hA, map_mul] at hx
  exact (hJ A (right_ne_zero_of_mul hx)).symm.trans (hP A (left_ne_zero_of_mul hx)).2

end GenericInitialIdeal

end MonomialOrder
