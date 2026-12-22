module

public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.LinearAlgebra.Grassmannian.PluckerEquivariance
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Order.Hom.PowersetCard

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Plücker Equivalence, the Open Torus Grassmannian, and $\mathrm{Gr}(3, 6)$ Syzygies

This module develops Plücker equivalence modulo `Module.Grassmannian.pluckerIdealOfRank`, proves
minor-evaluation invariance and non-cancelling binomial valuation formulas for arbitrary additive
valuations, establishes homogeneous projective equivariance of `Matrix.pluckerEval` under left row
operations, constructs the matrix and subspace open torus Grassmannian loci
`Matrix.InOpenTorusPlucker` and `Grassmannian.InOpenTorus` together with Vandermonde
characteristic-zero non-vacuity and coordinate-subspace non-tautology witnesses, and specializes the
quadratic Plücker relations to three-term exchange trinomials, double-trinomial binomial syzygies,
and the degree-$4$ Cox–Nagata binomial equivalences on $\mathrm{Gr}(3, 6)$.

## Main declarations

- `Module.Grassmannian.IsPluckerEquiv`, `Module.Grassmannian.IsPluckerEquiv.pluckerEval_eq`,
  `Module.Grassmannian.IsPluckerEquiv.addValuation_pluckerEval_eq`,
  `Module.Grassmannian.IsPluckerEquiv.addValuation_pluckerEval_eq_min_of_sub`: Plücker equivalence
  modulo `Module.Grassmannian.pluckerIdealOfRank`, ring congruence laws, signed permutation
  invariance `Module.Grassmannian.isPluckerEquiv_pluckerPermAlgHom_iff`, and non-cancelling
  binomial valuation formulas.
- `Matrix.pluckerEval_mul_of_isHomogeneous`, `Grassmannian.exists_matrix_rowSpan_eq`,
  `Matrix.exists_generalLinearGroup_mul_eq_of_rowSpan_eq`,
  `Matrix.pluckerEval_eq_zero_iff_of_rowSpan_eq`: projective determinant scaling of homogeneous
  Plücker polynomials and row-span invariance of homogeneous vanishing over a field.
- `Matrix.InOpenTorusPlucker`, `Grassmannian.InOpenTorus`, `Matrix.vandermondePowerMatrix`,
  `Matrix.inOpenTorusPlucker_vandermondePowerMatrix`,
  `Grassmannian.exists_inOpenTorus_of_charZero`, `Grassmannian.exists_not_inOpenTorus`: the matrix
  and subspace open torus Grassmannian loci $\mathrm{Gr}_0(d, n)$, basis-independent subspace
  characterization, and Vandermonde / coordinate-plane witnesses.
- `Fin.snocTwo`, `Fin.snocThree`, `Module.Grassmannian.pluckerTrinomial`,
  `Module.Grassmannian.pluckerQuadric_snoc_snocThree`,
  `Ideal.binomial_sub_mem_of_trinomial_left`, `Ideal.binomial_sub_mem_of_trinomial_right`:
  three-term Plücker exchange trinomials and abstract double-trinomial binomial syzygies.
- `Module.Grassmannian.card_powersetCard_three_six`, `Module.Grassmannian.pluckerVar36`,
  `Module.Grassmannian.pluckerTrinomial36`, `Module.Grassmannian.coxNagataBinomial36`,
  `Module.Grassmannian.coxNagataBinomial36Alt1`, `Module.Grassmannian.coxNagataBinomial36Alt2`,
  `Module.Grassmannian.isPluckerEquiv_coxNagataBinomial36_first`,
  `Module.Grassmannian.isPluckerEquiv_coxNagataBinomial36_second`,
  `Module.Grassmannian.exists_isPluckerEquiv_coxNagata36_int`,
  `Module.Grassmannian.exists_not_isPluckerEquiv_36_int`: $\mathrm{Gr}(3, 6)$ trinomials, Cox–Nagata
  degree-$4$ binomial equivalences, and integer separation witnesses.
-/

@[expose] public section

/-! ### Plücker equivalence and non-cancelling binomial valuations -/

namespace Module.Grassmannian

section PluckerEquivalence

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {d : ℕ}

/-- Two Plücker polynomials `f₁, f₂ : MvPolynomial (Set.powersetCard ι d) R` are Plücker-equivalent
if their difference `f₁ - f₂` belongs to `Module.Grassmannian.pluckerIdealOfRank R ι d`. -/
def IsPluckerEquiv (f₁ f₂ : MvPolynomial (Set.powersetCard ι d) R) : Prop :=
  f₁ - f₂ ∈ pluckerIdealOfRank R ι d

/-- Characterization of `Module.Grassmannian.IsPluckerEquiv` via ideal membership of `f₁ - f₂`. -/
@[simp, grind =]
theorem isPluckerEquiv_iff {f₁ f₂ : MvPolynomial (Set.powersetCard ι d) R} :
    IsPluckerEquiv f₁ f₂ ↔ f₁ - f₂ ∈ pluckerIdealOfRank R ι d := Iff.rfl

/-- Characterization of `Module.Grassmannian.IsPluckerEquiv` via equality of cosets in
`Module.Grassmannian.PluckerCoordRing R ι d`. -/
theorem isPluckerEquiv_iff_quotient_mk_eq {f₁ f₂ : MvPolynomial (Set.powersetCard ι d) R} :
    IsPluckerEquiv f₁ f₂ ↔
      Ideal.Quotient.mk (pluckerIdealOfRank R ι d) f₁ =
        Ideal.Quotient.mk (pluckerIdealOfRank R ι d) f₂ :=
  Ideal.Quotient.eq.symm

namespace IsPluckerEquiv

/-- Reflexivity of `Module.Grassmannian.IsPluckerEquiv`. -/
@[refl]
theorem refl (f : MvPolynomial (Set.powersetCard ι d) R) : IsPluckerEquiv f f := by
  rw [isPluckerEquiv_iff, sub_self]; exact Ideal.zero_mem _

/-- Symmetry of `Module.Grassmannian.IsPluckerEquiv`. -/
@[symm]
theorem symm {f₁ f₂ : MvPolynomial (Set.powersetCard ι d) R} (h : IsPluckerEquiv f₁ f₂) :
    IsPluckerEquiv f₂ f₁ := by
  rw [isPluckerEquiv_iff, ← neg_sub]; exact (pluckerIdealOfRank R ι d).neg_mem h

/-- Transitivity of `Module.Grassmannian.IsPluckerEquiv`. -/
@[trans]
theorem trans {f₁ f₂ f₃ : MvPolynomial (Set.powersetCard ι d) R}
    (h₁₂ : IsPluckerEquiv f₁ f₂) (h₂₃ : IsPluckerEquiv f₂ f₃) : IsPluckerEquiv f₁ f₃ := by
  rw [isPluckerEquiv_iff, show f₁ - f₃ = (f₁ - f₂) + (f₂ - f₃) by ring]
  exact (pluckerIdealOfRank R ι d).add_mem h₁₂ h₂₃

/-- Addition congruence for `Module.Grassmannian.IsPluckerEquiv`. -/
theorem add {f₁ f₂ g₁ g₂ : MvPolynomial (Set.powersetCard ι d) R}
    (hf : IsPluckerEquiv f₁ f₂) (hg : IsPluckerEquiv g₁ g₂) :
    IsPluckerEquiv (f₁ + g₁) (f₂ + g₂) := by
  rw [isPluckerEquiv_iff, show (f₁ + g₁) - (f₂ + g₂) = (f₁ - f₂) + (g₁ - g₂) by ring]
  exact (pluckerIdealOfRank R ι d).add_mem hf hg

/-- Negation congruence for `Module.Grassmannian.IsPluckerEquiv`. -/
theorem neg {f₁ f₂ : MvPolynomial (Set.powersetCard ι d) R} (hf : IsPluckerEquiv f₁ f₂) :
    IsPluckerEquiv (-f₁) (-f₂) := by
  rw [isPluckerEquiv_iff, show -f₁ - -f₂ = -(f₁ - f₂) by ring]
  exact (pluckerIdealOfRank R ι d).neg_mem hf

/-- Subtraction congruence for `Module.Grassmannian.IsPluckerEquiv`. -/
theorem sub {f₁ f₂ g₁ g₂ : MvPolynomial (Set.powersetCard ι d) R}
    (hf : IsPluckerEquiv f₁ f₂) (hg : IsPluckerEquiv g₁ g₂) :
    IsPluckerEquiv (f₁ - g₁) (f₂ - g₂) := by
  rw [isPluckerEquiv_iff, show (f₁ - g₁) - (f₂ - g₂) = (f₁ - f₂) - (g₁ - g₂) by ring]
  exact (pluckerIdealOfRank R ι d).sub_mem hf hg

/-- Multiplication congruence for `Module.Grassmannian.IsPluckerEquiv`. -/
theorem mul {f₁ f₂ g₁ g₂ : MvPolynomial (Set.powersetCard ι d) R}
    (hf : IsPluckerEquiv f₁ f₂) (hg : IsPluckerEquiv g₁ g₂) :
    IsPluckerEquiv (f₁ * g₁) (f₂ * g₂) := by
  rw [isPluckerEquiv_iff, show f₁ * g₁ - f₂ * g₂ = (f₁ - f₂) * g₁ + f₂ * (g₁ - g₂) by ring]
  exact (pluckerIdealOfRank R ι d).add_mem
    ((pluckerIdealOfRank R ι d).mul_mem_right g₁ hf)
    ((pluckerIdealOfRank R ι d).mul_mem_left f₂ hg)

/-- Plücker-equivalent polynomials take equal values under `Matrix.pluckerEval`. -/
theorem pluckerEval_eq {f₁ f₂ : MvPolynomial (Set.powersetCard ι d) R}
    (h : IsPluckerEquiv f₁ f₂) (A : Matrix (Fin d) ι R) :
    A.pluckerEval f₁ = A.pluckerEval f₂ :=
  sub_eq_zero.mp (by rw [← map_sub]; exact A.pluckerEval_eq_zero_of_mem_pluckerIdealOfRank h)

/-- Plücker-equivalent polynomials have equal additive valuations after `Matrix.pluckerEval`. -/
theorem addValuation_pluckerEval_eq {Γ₀ : Type*} [LinearOrderedAddCommMonoidWithTop Γ₀]
    {f₁ f₂ : MvPolynomial (Set.powersetCard ι d) R} (h : IsPluckerEquiv f₁ f₂)
    (v : AddValuation R Γ₀) (A : Matrix (Fin d) ι R) :
    v (A.pluckerEval f₁) = v (A.pluckerEval f₂) :=
  congrArg v (h.pluckerEval_eq A)

/-- Non-cancelling binomial valuation formula: if `IsPluckerEquiv f (u - w)` and `u, w` evaluate to
elements of distinct additive valuation at `A`, then
`v (A.pluckerEval f) = min (v (A.pluckerEval u)) (v (A.pluckerEval w))`. -/
theorem addValuation_pluckerEval_eq_min_of_sub {Γ₀ : Type*} [LinearOrderedAddCommMonoidWithTop Γ₀]
    {f u w : MvPolynomial (Set.powersetCard ι d) R} (h : IsPluckerEquiv f (u - w))
    (v : AddValuation R Γ₀) (A : Matrix (Fin d) ι R)
    (hne : v (A.pluckerEval u) ≠ v (A.pluckerEval w)) :
    v (A.pluckerEval f) = min (v (A.pluckerEval u)) (v (A.pluckerEval w)) := by
  rw [h.addValuation_pluckerEval_eq v A, map_sub, sub_eq_add_neg]
  have hne_neg : v (A.pluckerEval u) ≠ v (-A.pluckerEval w) := by rwa [v.map_neg]
  rw [v.map_add_of_distinct_val hne_neg, v.map_neg]

end IsPluckerEquiv

/-- Invariance of `Module.Grassmannian.IsPluckerEquiv` under `pluckerPermAlgHom`. -/
@[grind =]
theorem isPluckerEquiv_pluckerPermAlgHom_iff (σ : Equiv.Perm ι)
    (f₁ f₂ : MvPolynomial (Set.powersetCard ι d) R) :
    IsPluckerEquiv (pluckerPermAlgHom σ f₁) (pluckerPermAlgHom σ f₂) ↔ IsPluckerEquiv f₁ f₂ := by
  rw [isPluckerEquiv_iff, isPluckerEquiv_iff, ← map_sub,
    mem_pluckerIdealOfRank_pluckerPermAlgHom_iff]

end PluckerEquivalence

end Module.Grassmannian

/-! ### Projective homogeneity and the open torus Grassmannian $\mathrm{Gr}_0(d, n)$ -/

namespace Matrix

section HomogeneousAndOpenTorus

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {d : ℕ}

/-- Homogeneity of `Matrix.pluckerEval` under left row operations: for a homogeneous polynomial `f`
of degree `m` and `g : Matrix (Fin d) (Fin d) R`,
`(g * A).pluckerEval f = g.det ^ m * A.pluckerEval f`. -/
theorem pluckerEval_mul_of_isHomogeneous {m : ℕ} (g : Matrix (Fin d) (Fin d) R)
    (A : Matrix (Fin d) ι R) {f : MvPolynomial (Set.powersetCard ι d) R}
    (hf : f.IsHomogeneous m) :
    (g * A).pluckerEval f = g.det ^ m * A.pluckerEval f := by
  change f ∈ MvPolynomial.homogeneousSubmodule (Set.powersetCard ι d) R m at hf
  rw [← MvPolynomial.weightedHomogeneousSubmodule_one] at hf
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, mul_add]
  | monomial s c hs =>
    have hdeg : (∑ x ∈ s.support, s x) = m := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hs
    have hmul_plucker : ∀ x : Set.powersetCard ι d,
        TauCeti.plucker (g * A).row x = g.det * TauCeti.plucker A.row x := fun x ↦ by
      rw [← pluckerMinor_ofFinEmbEquiv_symm, ← pluckerMinor_ofFinEmbEquiv_symm, pluckerMinor_mul]
    simp only [pluckerEval_def, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
      RingHom.id_apply, hmul_plucker]
    rw [Finsupp.prod, Finsupp.prod]
    have hprod :
        (∏ x ∈ s.support, (g.det * TauCeti.plucker A.row x) ^ s x) =
          (∏ x ∈ s.support, g.det ^ s x) * ∏ x ∈ s.support, TauCeti.plucker A.row x ^ s x := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ mul_pow _ _ _
    rw [hprod, Finset.prod_pow_eq_pow_sum s.support s g.det, hdeg]
    ring

/-- Matrix open torus Plücker locus: `TauCeti.plucker A.row I` is a unit in `R` for every
`I : Set.powersetCard ι d`. -/
def InOpenTorusPlucker (A : Matrix (Fin d) ι R) : Prop :=
  ∀ I : Set.powersetCard ι d, IsUnit (TauCeti.plucker A.row I)

/-- Characterization of `Matrix.InOpenTorusPlucker` via unit Plücker coordinates. -/
@[simp, grind =]
theorem inOpenTorusPlucker_iff {A : Matrix (Fin d) ι R} :
    A.InOpenTorusPlucker ↔ ∀ I : Set.powersetCard ι d, IsUnit (TauCeti.plucker A.row I) := Iff.rfl

/-- Every matrix in `Matrix.InOpenTorusPlucker` belongs to `Matrix.InPluckerChart` along
`Set.powersetCard.ofFinEmbEquiv.symm I` for every `I : Set.powersetCard ι d`. -/
theorem InOpenTorusPlucker.inPluckerChart {A : Matrix (Fin d) ι R}
    (hA : A.InOpenTorusPlucker) (I : Set.powersetCard ι d) :
    A.InPluckerChart (Set.powersetCard.ofFinEmbEquiv.symm I) := by
  rw [inPluckerChart_iff, pluckerMinor_ofFinEmbEquiv_symm]; exact hA I

/-- Left invariance of `Matrix.InOpenTorusPlucker` under multiplication by any
`g : Matrix (Fin d) (Fin d) R` with invertible determinant. -/
@[grind =]
theorem inOpenTorusPlucker_mul_iff (g : Matrix (Fin d) (Fin d) R) (hg : IsUnit g.det)
    (A : Matrix (Fin d) ι R) :
    (g * A).InOpenTorusPlucker ↔ A.InOpenTorusPlucker := by
  rw [inOpenTorusPlucker_iff, inOpenTorusPlucker_iff]
  refine forall_congr' fun I ↦ ?_
  rw [← pluckerMinor_ofFinEmbEquiv_symm, ← pluckerMinor_ofFinEmbEquiv_symm]
  exact isUnit_pluckerMinor_mul_iff g hg A _

/-- Right column-permutation invariance of `Matrix.InOpenTorusPlucker` under `Equiv.Perm ι`. -/
@[grind =]
theorem inOpenTorusPlucker_submatrix_perm_iff (A : Matrix (Fin d) ι R) (σ : Equiv.Perm ι) :
    (A.submatrix id σ).InOpenTorusPlucker ↔ A.InOpenTorusPlucker := by
  have hstep : ∀ I : Set.powersetCard ι d,
      TauCeti.plucker (A.submatrix id σ).row I =
        (Set.powersetCard.permSign σ I : ℤ) * TauCeti.plucker A.row (σ • I) := fun I ↦ by
    rw [← pluckerMinor_ofFinEmbEquiv_symm, pluckerMinor_submatrix_perm_ofFinEmbEquiv_symm,
      pluckerMinor_ofFinEmbEquiv_symm]
  constructor
  · intro h I
    have hσ := h (σ⁻¹ • I)
    rw [hstep, smul_inv_smul] at hσ
    exact ((Set.powersetCard.permSign σ (σ⁻¹ • I)).isUnit.map (Int.castRingHom R)).mul_left_iff.mp
      hσ
  · intro h I
    rw [hstep]
    exact ((Set.powersetCard.permSign σ I).isUnit.map (Int.castRingHom R)).mul (h (σ • I))

/-- Over any nontrivial commutative ring `R`, the zero `d × n` matrix does not belong to
`Matrix.InOpenTorusPlucker` whenever `1 ≤ d` and `d ≤ n`. -/
theorem not_inOpenTorusPlucker_zero [Nontrivial R] {n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ¬(0 : Matrix (Fin d) (Fin n) R).InOpenTorusPlucker := by
  intro h
  have hI₀ := h (Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hdn))
  rw [← pluckerMinor_ofFinEmbEquiv_symm, pluckerMinor_def, pluckerSubmatrix_zero,
    det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ fun _ ↦ rfl] at hI₀
  exact not_isUnit_zero hI₀

end HomogeneousAndOpenTorus

section VandermondePower

/-- The `d × n` Vandermonde power matrix over a commutative ring `R` with `(r, c)`-entry
`((c : ℕ) : R) ^ (r : ℕ)`. -/
def vandermondePowerMatrix (R : Type*) [CommRing R] (d n : ℕ) : Matrix (Fin d) (Fin n) R :=
  Matrix.of fun r c ↦ ((c : ℕ) : R) ^ (r : ℕ)

/-- Definitional equation for `Matrix.vandermondePowerMatrix`. -/
theorem vandermondePowerMatrix_def (R : Type*) [CommRing R] (d n : ℕ) :
    vandermondePowerMatrix R d n =
      Matrix.of fun (r : Fin d) (c : Fin n) ↦ ((c : ℕ) : R) ^ (r : ℕ) := rfl

/-- Entrywise evaluation of `Matrix.vandermondePowerMatrix`. -/
@[simp, grind =]
theorem vandermondePowerMatrix_apply {R : Type*} [CommRing R] {d n : ℕ} (r : Fin d) (c : Fin n) :
    vandermondePowerMatrix R d n r c = ((c : ℕ) : R) ^ (r : ℕ) := rfl

end VandermondePower

section FieldRowSpan

variable {K : Type*} [Field K] {d : ℕ}

/-- Over a field `K`, `Matrix.InOpenTorusPlucker` holds if and only if every Plücker coordinate
`TauCeti.plucker B.row I` is nonzero. -/
theorem inOpenTorusPlucker_iff_forall_ne_zero {ι : Type*} [LinearOrder ι]
    {B : Matrix (Fin d) ι K} :
    B.InOpenTorusPlucker ↔ ∀ I : Set.powersetCard ι d, TauCeti.plucker B.row I ≠ 0 := by
  simp [inOpenTorusPlucker_iff]

/-- Two `(Fin d × ι)`-matrices `A₁, A₂` over a field `K` with linearly independent rows and equal
row spans lie in the same left `Matrix.GeneralLinearGroup (Fin d) K` orbit. -/
theorem exists_generalLinearGroup_mul_eq_of_rowSpan_eq {ι : Type*} {A₁ A₂ : Matrix (Fin d) ι K}
    (h₁ : LinearIndependent K A₁.row)
    (hspan : Submodule.span K (Set.range A₁.row) = Submodule.span K (Set.range A₂.row)) :
    ∃ g : Matrix.GeneralLinearGroup (Fin d) K, A₁ = (g : Matrix (Fin d) (Fin d) K) * A₂ := by
  have hm₁ : ∀ i, ∃ c : Fin d → K, ∑ k, c k • A₂.row k = A₁.row i := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun K).mp (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hm₂ : ∀ i, ∃ c : Fin d → K, ∑ k, c k • A₁.row k = A₂.row i := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun K).mp (hspan.symm ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose c₁ hc₁ using hm₁
  choose c₂ hc₂ using hm₂
  let M₁ : Matrix (Fin d) (Fin d) K := Matrix.of c₁
  let M₂ : Matrix (Fin d) (Fin d) K := Matrix.of c₂
  have hM₁ : M₁ * A₂ = A₁ := by
    ext i j; simpa [M₁, Matrix.mul_apply, Finset.sum_apply] using congrFun (hc₁ i) j
  have hM₂ : M₂ * A₁ = A₂ := by
    ext i j; simpa [M₂, Matrix.mul_apply, Finset.sum_apply] using congrFun (hc₂ i) j
  have hmul₁ : M₁ * M₂ = 1 := by
    have hprod : (M₁ * M₂) * A₁ = A₁ := by rw [Matrix.mul_assoc, hM₂, hM₁]
    ext i j
    have hlin :
        ∑ k : Fin d, ((M₁ * M₂) i k - (1 : Matrix (Fin d) (Fin d) K) i k) • A₁.row k = 0 := by
      ext col
      have hcol := congrFun (congrFun hprod i) col
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.row_apply] at hcol ⊢
      exact sub_eq_zero.mpr hcol
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h₁ _ hlin j)
  exact ⟨⟨M₁, M₂, hmul₁, mul_eq_one_comm.mp hmul₁⟩, hM₁.symm⟩

/-- Vanishing of a homogeneous Plücker polynomial at a matrix with linearly independent rows over a
field `K` depends only on its row span. -/
theorem pluckerEval_eq_zero_iff_of_rowSpan_eq {ι : Type*} [LinearOrder ι] {m : ℕ}
    {A₁ A₂ : Matrix (Fin d) ι K} (h₁ : LinearIndependent K A₁.row)
    (hspan : Submodule.span K (Set.range A₁.row) = Submodule.span K (Set.range A₂.row))
    {f : MvPolynomial (Set.powersetCard ι d) K} (hf : f.IsHomogeneous m) :
    A₁.pluckerEval f = 0 ↔ A₂.pluckerEval f = 0 := by
  obtain ⟨g, rfl⟩ := exists_generalLinearGroup_mul_eq_of_rowSpan_eq h₁ hspan
  rw [pluckerEval_mul_of_isHomogeneous (g : Matrix (Fin d) (Fin d) K) A₂ hf, mul_eq_zero]
  exact or_iff_right (pow_ne_zero m (Matrix.GeneralLinearGroup.det g).ne_zero)

/-- Over any field `K` of characteristic zero, `Matrix.vandermondePowerMatrix K d n` belongs to
`Matrix.InOpenTorusPlucker` for all `d, n : ℕ`. -/
theorem inOpenTorusPlucker_vandermondePowerMatrix [CharZero K] (d n : ℕ) :
    (vandermondePowerMatrix K d n).InOpenTorusPlucker := by
  intro I
  let τ := Set.powersetCard.ofFinEmbEquiv.symm I
  have hsub :
      (vandermondePowerMatrix K d n).pluckerSubmatrix τ =
        (vandermonde fun k : Fin d ↦ ((τ k : ℕ) : K))ᵀ := by
    ext r c; simp [pluckerSubmatrix_apply, vandermonde]
  rw [← pluckerMinor_ofFinEmbEquiv_symm, pluckerMinor_def, hsub, det_transpose, det_vandermonde]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr ?_)
  intro j hj
  exact sub_ne_zero.mpr (Nat.cast_injective.ne (ne_of_gt (τ.strictMono (Finset.mem_Ioi.mp hj))))

/-- Non-vacuity witness for `Matrix.InOpenTorusPlucker` over any field of characteristic zero. -/
theorem exists_inOpenTorusPlucker_of_charZero [CharZero K] (d n : ℕ) :
    ∃ A : Matrix (Fin d) (Fin n) K, A.InOpenTorusPlucker :=
  ⟨vandermondePowerMatrix K d n, inOpenTorusPlucker_vandermondePowerMatrix d n⟩

end FieldRowSpan

end Matrix

namespace Grassmannian

section SubspaceOpenTorus

variable {K : Type*} [Field K] {d n : ℕ}

/-- Every point `G : Grassmannian K d (Fin n → K)` is the row span of a `d × n` matrix over `K`
with linearly independent rows. -/
theorem exists_matrix_rowSpan_eq (G : Grassmannian K d (Fin n → K)) :
    ∃ A : Matrix (Fin d) (Fin n) K,
      LinearIndependent K A.row ∧ Submodule.span K (Set.range A.row) = G.submodule := by
  let b : Module.Basis (Fin d) K G.submodule :=
    (Module.finBasis K G.submodule).reindex (finCongr G.finrank_submodule)
  let A : Matrix (Fin d) (Fin n) K := Matrix.of fun i j ↦ (b i : Fin n → K) j
  have hrow : A.row = fun i ↦ (b i : Fin n → K) := by ext i j; rfl
  refine ⟨A, ?_, ?_⟩
  · rw [hrow]; exact b.linearIndependent.map' G.submodule.subtype G.submodule.ker_subtype
  · have hrange : Set.range (fun i : Fin d ↦ (b i : Fin n → K)) =
        G.submodule.subtype '' Set.range b := by ext x; simp
    rw [hrow, hrange, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Subspace open torus Grassmannian locus $\mathrm{Gr}_0(d, n)$: `G` is spanned by the rows of a
matrix `A` in `Matrix.InOpenTorusPlucker`. -/
def InOpenTorus (G : Grassmannian K d (Fin n → K)) : Prop :=
  ∃ A : Matrix (Fin d) (Fin n) K,
    Submodule.span K (Set.range A.row) = G.submodule ∧ A.InOpenTorusPlucker

/-- Characterization of `Grassmannian.InOpenTorus`. -/
@[simp, grind =]
theorem inOpenTorus_iff {G : Grassmannian K d (Fin n → K)} :
    G.InOpenTorus ↔
      ∃ A : Matrix (Fin d) (Fin n) K,
        Submodule.span K (Set.range A.row) = G.submodule ∧ A.InOpenTorusPlucker := Iff.rfl

/-- Basis-independent characterization of `Grassmannian.InOpenTorus`: `G` belongs to the open torus
locus if and only if every `d × n` basis matrix spanning `G` has all Plücker coordinates nonzero. -/
theorem inOpenTorus_iff_forall_matrix {G : Grassmannian K d (Fin n → K)} :
    G.InOpenTorus ↔
      ∀ A : Matrix (Fin d) (Fin n) K,
        LinearIndependent K A.row →
        Submodule.span K (Set.range A.row) = G.submodule →
        ∀ I : Set.powersetCard (Fin n) d, TauCeti.plucker A.row I ≠ 0 := by
  constructor
  · rintro ⟨A₀, hspan₀, htorus₀⟩ A hlin hspan I
    obtain ⟨g, rfl⟩ :=
      Matrix.exists_generalLinearGroup_mul_eq_of_rowSpan_eq hlin (hspan.trans hspan₀.symm)
    exact ((Matrix.inOpenTorusPlucker_mul_iff (g : Matrix (Fin d) (Fin d) K)
      (Matrix.GeneralLinearGroup.det g).isUnit A₀).mpr htorus₀ I).ne_zero
  · intro hall
    obtain ⟨A, hlin, hspan⟩ := G.exists_matrix_rowSpan_eq
    exact ⟨A, hspan, fun I ↦ (hall A hlin hspan I).isUnit⟩

private theorem isGrassmannianSubspace_rowSpan_of_linearIndependent {A : Matrix (Fin d) (Fin n) K}
    (hlin : LinearIndependent K A.row) :
    (Submodule.span K (Set.range A.row)).IsGrassmannianSubspace d := by
  rw [Submodule.isGrassmannianSubspace_iff]
  exact ⟨inferInstance, (finrank_span_eq_card hlin).trans (Fintype.card_fin d)⟩

/-- Non-vacuity witness for `Grassmannian.InOpenTorus` over any field `K` of characteristic zero
whenever `d ≤ n`. -/
theorem exists_inOpenTorus_of_charZero [CharZero K] (hdn : d ≤ n) :
    ∃ G : Grassmannian K d (Fin n → K), G.InOpenTorus := by
  let V := Matrix.vandermondePowerMatrix K d n
  let I₀ : Set.powersetCard (Fin n) d := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hdn)
  have htorus : V.InOpenTorusPlucker := Matrix.inOpenTorusPlucker_vandermondePowerMatrix d n
  have hlin : LinearIndependent K V.row := (htorus.inPluckerChart I₀).linearIndependent_rows
  let G : Grassmannian K d (Fin n → K) :=
    ⟨Submodule.span K (Set.range V.row), isGrassmannianSubspace_rowSpan_of_linearIndependent hlin⟩
  exact ⟨G, ⟨V, G.submodule_def.symm, htorus⟩⟩

/-- Non-tautology witness for `Grassmannian.InOpenTorus`: whenever `1 ≤ d` and `d < n`, the initial
coordinate `d`-plane in `Grassmannian K d (Fin n → K)` does not belong to the open torus locus. -/
theorem exists_not_inOpenTorus (hd : 1 ≤ d) (hdn : d < n) :
    ∃ G : Grassmannian K d (Fin n → K), ¬G.InOpenTorus := by
  let A : Matrix (Fin d) (Fin n) K := Matrix.of fun r c ↦ if (c : ℕ) = (r : ℕ) then 1 else 0
  let e₀ : Fin d ↪o Fin n := Fin.castLEOrderEmb hdn.le
  let I₀ : Set.powersetCard (Fin n) d := Set.powersetCard.ofFinEmbEquiv e₀
  have hsub₁ : A.pluckerSubmatrix (Set.powersetCard.ofFinEmbEquiv.symm I₀) = 1 := by
    rw [Equiv.symm_apply_apply]; ext r c; simp [A, e₀, Matrix.one_apply, Fin.ext_iff, eq_comm]
  have hchart : A.InPluckerChart (Set.powersetCard.ofFinEmbEquiv.symm I₀) := by
    rw [Matrix.inPluckerChart_iff, Matrix.pluckerMinor_def, hsub₁, Matrix.det_one]; exact isUnit_one
  have hlin : LinearIndependent K A.row := hchart.linearIndependent_rows
  let G : Grassmannian K d (Fin n → K) :=
    ⟨Submodule.span K (Set.range A.row), isGrassmannianSubspace_rowSpan_of_linearIndependent hlin⟩
  refine ⟨G, fun hG ↦ ?_⟩
  have hall := inOpenTorus_iff_forall_matrix.mp hG
  let J : Set.powersetCard (Fin n) d := TauCeti.topBlock (Nat.sub_add_cancel hdn.le)
  let c₀ : Fin d := ⟨d - 1, by omega⟩
  have hzero_col :
      ∀ r : Fin d, A.pluckerSubmatrix (Set.powersetCard.ofFinEmbEquiv.symm J) r c₀ = 0 :=
    fun r ↦ by
      rw [Matrix.pluckerSubmatrix_apply]
      have hval : ((Set.powersetCard.ofFinEmbEquiv.symm J c₀ : Fin n) : ℕ) = n - 1 := by
        rw [TauCeti.val_ofFinEmbEquiv_symm_topBlock]; change (n - d) + (d - 1) = n - 1; omega
      have hne : (n - 1 : ℕ) ≠ (r : ℕ) := by have := r.isLt; omega
      simp [A, hval, hne]
  have hdet0 : TauCeti.plucker A.row J = 0 := by
    rw [← Matrix.pluckerMinor_ofFinEmbEquiv_symm, Matrix.pluckerMinor_def]
    exact Matrix.det_eq_zero_of_column_eq_zero c₀ hzero_col
  exact hall A hlin G.submodule_def.symm J hdet0

end SubspaceOpenTorus

end Grassmannian

/-! ### Three-term Plücker exchange trinomials and $\mathrm{Gr}(3, 6)$ syzygies -/

namespace Fin

/-- Appending two elements `x, y` to `S : Fin r → α` via two applications of `Fin.snoc`. -/
def snocTwo {r : ℕ} {α : Type*} (S : Fin r → α) (x y : α) : Fin (r + 2) → α :=
  Fin.snoc (Fin.snoc S x) y

/-- Definitional equation for `Fin.snocTwo`. -/
theorem snocTwo_def {r : ℕ} {α : Type*} (S : Fin r → α) (x y : α) :
    snocTwo S x y = Fin.snoc (Fin.snoc S x) y := rfl

/-- Evaluating `Fin.snocTwo` on `i.castSucc.castSucc` returns `S i`. -/
@[simp, grind =]
theorem snocTwo_castSucc_castSucc {r : ℕ} {α : Type*} (S : Fin r → α) (x y : α) (i : Fin r) :
    snocTwo S x y i.castSucc.castSucc = S i := by simp [snocTwo]

/-- Evaluating `Fin.snocTwo` at `(Fin.last r).castSucc` returns `x`. -/
@[simp, grind =]
theorem snocTwo_castSucc_last {r : ℕ} {α : Type*} (S : Fin r → α) (x y : α) :
    snocTwo S x y (Fin.last r).castSucc = x := by simp [snocTwo]

/-- Evaluating `Fin.snocTwo` at `Fin.last (r + 1)` returns `y`. -/
@[simp, grind =]
theorem snocTwo_last {r : ℕ} {α : Type*} (S : Fin r → α) (x y : α) :
    snocTwo S x y (Fin.last (r + 1)) = y := by simp [snocTwo]

/-- Appending three elements `x, y, z` to `S : Fin r → α` via three applications of `Fin.snoc`. -/
def snocThree {r : ℕ} {α : Type*} (S : Fin r → α) (x y z : α) : Fin (r + 3) → α :=
  Fin.snoc (Fin.snoc (Fin.snoc S x) y) z

/-- Definitional equation for `Fin.snocThree`. -/
theorem snocThree_def {r : ℕ} {α : Type*} (S : Fin r → α) (x y z : α) :
    snocThree S x y z = Fin.snoc (Fin.snoc (Fin.snoc S x) y) z := rfl

/-- Evaluating `Fin.snocThree` on `i.castSucc.castSucc.castSucc` returns `S i`. -/
@[simp, grind =]
theorem snocThree_castSucc_castSucc_castSucc {r : ℕ} {α : Type*} (S : Fin r → α) (x y z : α)
    (i : Fin r) : snocThree S x y z i.castSucc.castSucc.castSucc = S i := by simp [snocThree]

/-- Evaluating `Fin.snocThree` at `(Fin.last r).castSucc.castSucc` returns `x`. -/
@[simp, grind =]
theorem snocThree_castSucc_castSucc_last {r : ℕ} {α : Type*} (S : Fin r → α) (x y z : α) :
    snocThree S x y z (Fin.last r).castSucc.castSucc = x := by simp [snocThree]

/-- Evaluating `Fin.snocThree` at `(Fin.last (r + 1)).castSucc` returns `y`. -/
@[simp, grind =]
theorem snocThree_castSucc_last {r : ℕ} {α : Type*} (S : Fin r → α) (x y z : α) :
    snocThree S x y z (Fin.last (r + 1)).castSucc = y := by simp [snocThree]

/-- Evaluating `Fin.snocThree` at `Fin.last (r + 2)` returns `z`. -/
@[simp, grind =]
theorem snocThree_last {r : ℕ} {α : Type*} (S : Fin r → α) (x y z : α) :
    snocThree S x y z (Fin.last (r + 2)) = z := by simp [snocThree]

end Fin

namespace Ideal

/-- First double-trinomial binomial syzygy in an ideal `I`: if `u₁ - u₂ - u₃ ∈ I` and
`v₂ - v₁ - v₃ ∈ I`, then `(u₁ * v₁ - u₂ * v₂) - (u₃ * v₁ - u₂ * v₃) ∈ I`. -/
theorem binomial_sub_mem_of_trinomial_left {R : Type*} [CommRing R] {I : Ideal R}
    {u₁ u₂ u₃ v₁ v₂ v₃ : R} (hu : u₁ - u₂ - u₃ ∈ I) (hv : v₂ - v₁ - v₃ ∈ I) :
    (u₁ * v₁ - u₂ * v₂) - (u₃ * v₁ - u₂ * v₃) ∈ I := by
  have hid : (u₁ * v₁ - u₂ * v₂) - (u₃ * v₁ - u₂ * v₃) =
      (u₁ - u₂ - u₃) * v₁ - u₂ * (v₂ - v₁ - v₃) := by ring
  rw [hid]
  exact I.sub_mem (I.mul_mem_right v₁ hu) (I.mul_mem_left u₂ hv)

/-- Second double-trinomial binomial syzygy in an ideal `I`: if `u₁ - u₂ - u₃ ∈ I` and
`v₂ - v₁ - v₃ ∈ I`, then `(u₁ * v₁ - u₂ * v₂) - (u₃ * v₂ - u₁ * v₃) ∈ I`. -/
theorem binomial_sub_mem_of_trinomial_right {R : Type*} [CommRing R] {I : Ideal R}
    {u₁ u₂ u₃ v₁ v₂ v₃ : R} (hu : u₁ - u₂ - u₃ ∈ I) (hv : v₂ - v₁ - v₃ ∈ I) :
    (u₁ * v₁ - u₂ * v₂) - (u₃ * v₂ - u₁ * v₃) ∈ I := by
  have hid : (u₁ * v₁ - u₂ * v₂) - (u₃ * v₂ - u₁ * v₃) =
      (u₁ - u₂ - u₃) * v₂ - u₁ * (v₂ - v₁ - v₃) := by ring
  rw [hid]
  exact I.sub_mem (I.mul_mem_right v₂ hu) (I.mul_mem_left u₁ hv)

end Ideal

namespace Set.powersetCard

/-- The strictly increasing enumeration `ofFinEmbEquiv.symm` of `Set.powersetCard.ofLtTriple t` is
`![t.1.1, t.1.2.1, t.1.2.2]`. -/
@[simp, grind =]
theorem coe_ofFinEmbEquiv_symm_ofLtTriple {ι : Type*} [LinearOrder ι]
    (t : {t : ι × ι × ι // t.1 < t.2.1 ∧ t.2.1 < t.2.2}) :
    ⇑(ofFinEmbEquiv.symm (ofLtTriple t)) = ![t.val.1, t.val.2.1, t.val.2.2] := by
  rw [ofFinEmbEquiv_symm_apply]
  have hmono : StrictMono (![t.val.1, t.val.2.1, t.val.2.2] : Fin 3 → ι) :=
    Fin.strictMono_iff_lt_succ.mpr fun m ↦ by fin_cases m; exacts [t.property.1, t.property.2]
  refine (Finset.orderEmbOfFin_unique (ofLtTriple t).prop (fun a ↦ ?_) hmono).symm
  rw [val_ofLtTriple]; fin_cases a <;> simp

end Set.powersetCard

namespace Module.Grassmannian

section TrinomialGeneral

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {r : ℕ}

/-- The three-term quadratic Plücker exchange trinomial associated to `S : Fin r → ι` and
`a, b, c, d : ι`. -/
noncomputable def pluckerTrinomial (S : Fin r → ι) (a b c d : ι) :
    MvPolynomial (Set.powersetCard ι (r + 2)) R :=
  signedPluckerVar R (Fin.snocTwo S a b) * signedPluckerVar R (Fin.snocTwo S c d) -
    signedPluckerVar R (Fin.snocTwo S a c) * signedPluckerVar R (Fin.snocTwo S b d) +
    signedPluckerVar R (Fin.snocTwo S a d) * signedPluckerVar R (Fin.snocTwo S b c)

/-- Definitional equation for `Module.Grassmannian.pluckerTrinomial`. -/
theorem pluckerTrinomial_def (S : Fin r → ι) (a b c d : ι) :
    pluckerTrinomial (R := R) S a b c d =
      signedPluckerVar R (Fin.snocTwo S a b) * signedPluckerVar R (Fin.snocTwo S c d) -
        signedPluckerVar R (Fin.snocTwo S a c) * signedPluckerVar R (Fin.snocTwo S b d) +
        signedPluckerVar R (Fin.snocTwo S a d) * signedPluckerVar R (Fin.snocTwo S b c) := rfl

/-- Evaluating `Module.Grassmannian.pluckerQuadric` on `Fin.snoc S a` and `Fin.snocThree S b c d`
collapses to `(-1 : ℤ) ^ r • pluckerTrinomial S a b c d`. -/
theorem pluckerQuadric_snoc_snocThree (S : Fin r → ι) (a b c d : ι) :
    pluckerQuadric R (Fin.snoc S a) (Fin.snocThree S b c d) =
      (-1 : ℤ) ^ r • pluckerTrinomial (R := R) S a b c d := by
  rw [pluckerQuadric_def, pluckerTrinomial_def]
  simp only [← Fin.snocTwo_def]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hzero : ∑ i : Fin r,
      (-1) ^ (i.castSucc.castSucc.castSucc : ℕ) *
        signedPluckerVar R
          (Fin.snocTwo S a (Fin.snocThree S b c d i.castSucc.castSucc.castSucc)) *
        signedPluckerVar R
          (Fin.snocThree S b c d ∘ i.castSucc.castSucc.castSucc.succAbove) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Fin.snocThree_castSucc_castSucc_castSucc]
    have hdup : signedPluckerVar R (Fin.snocTwo S a (S i)) = 0 :=
      signedPluckerVar_eq_zero_of_eq R
        (a := i.castSucc.castSucc) (b := Fin.last (r + 1))
        (Fin.ne_last_of_lt (Fin.castSucc_lt_last i.castSucc)) (by simp)
    rw [hdup, mul_zero, zero_mul]
  rw [hzero, zero_add, Fin.snocThree_castSucc_castSucc_last, Fin.snocThree_castSucc_last,
    Fin.snocThree_last]
  have hs0 : Fin.snocThree S b c d ∘ (Fin.last r).castSucc.castSucc.succAbove =
      Fin.snocTwo S c d := by
    ext j
    refine Fin.lastCases ?_ (fun j' ↦ Fin.lastCases ?_ (fun j'' ↦ ?_) j') j
    · simp [Fin.snocThree, Fin.snocTwo]
    · have hle : (Fin.last r).castSucc.castSucc ≤ (Fin.last r).castSucc.castSucc := le_rfl
      rw [Function.comp_apply, Fin.succAbove_of_le_castSucc _ _ hle]
      have hsucc : (Fin.last r).castSucc.succ = (Fin.last (r + 1)).castSucc := by ext; simp
      rw [hsucc]; simp
    · have hlt : j''.castSucc.castSucc.castSucc < (Fin.last r).castSucc.castSucc := by
        rw [Fin.lt_def]; simp
      rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]; simp
  have hs1 : Fin.snocThree S b c d ∘ (Fin.last (r + 1)).castSucc.succAbove =
      Fin.snocTwo S b d := by
    ext j
    refine Fin.lastCases ?_ (fun j' ↦ Fin.lastCases ?_ (fun j'' ↦ ?_) j') j
    · simp [Fin.snocThree, Fin.snocTwo]
    · have hlt : (Fin.last r).castSucc.castSucc < (Fin.last (r + 1)).castSucc := by
        rw [Fin.lt_def]; simp
      rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]; simp
    · have hlt : j''.castSucc.castSucc.castSucc < (Fin.last (r + 1)).castSucc := by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_last]; omega
      rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]; simp
  have hs2 : Fin.snocThree S b c d ∘ (Fin.last (r + 2)).succAbove = Fin.snocTwo S b c := by
    ext j; rw [Function.comp_apply, Fin.succAbove_last]; simp [Fin.snocThree, Fin.snocTwo]
  rw [hs0, hs1, hs2, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

/-- Every three-term Plücker exchange trinomial belongs to `Module.Grassmannian.pluckerIdeal`. -/
@[simp]
theorem pluckerTrinomial_mem_pluckerIdeal (S : Fin r → ι) (a b c d : ι) :
    pluckerTrinomial (R := R) S a b c d ∈ pluckerIdeal R ι (r + 1) := by
  have hmem := pluckerQuadric_mem_pluckerIdeal (R := R) (Fin.snoc S a) (Fin.snocThree S b c d)
  rw [pluckerQuadric_snoc_snocThree] at hmem
  rcases Nat.even_or_odd r with hr | hr
  · rwa [hr.neg_one_pow, one_smul] at hmem
  · rw [hr.neg_one_pow, neg_one_smul] at hmem
    simpa using (pluckerIdeal R ι (r + 1)).neg_mem hmem

/-- Every three-term Plücker exchange trinomial belongs to
`Module.Grassmannian.pluckerIdealOfRank`. -/
@[simp]
theorem pluckerTrinomial_mem_pluckerIdealOfRank (S : Fin r → ι) (a b c d : ι) :
    pluckerTrinomial (R := R) S a b c d ∈ pluckerIdealOfRank R ι (r + 2) := by
  rw [pluckerIdealOfRank_succ]; exact pluckerTrinomial_mem_pluckerIdeal S a b c d

end TrinomialGeneral

end Module.Grassmannian

namespace Matrix

/-- Evaluating `Matrix.pluckerEval` on `Module.Grassmannian.pluckerTrinomial` vanishes identically
for every `(Fin (r + 2) × ι)`-matrix `A`. -/
@[simp, grind =]
theorem pluckerEval_pluckerTrinomial {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {r : ℕ}
    (A : Matrix (Fin (r + 2)) ι R) (S : Fin r → ι) (a b c d : ι) :
    A.pluckerEval (Module.Grassmannian.pluckerTrinomial S a b c d) = 0 :=
  A.pluckerEval_eq_zero_of_mem_pluckerIdealOfRank
    (Module.Grassmannian.pluckerTrinomial_mem_pluckerIdealOfRank S a b c d)

end Matrix

namespace Module.Grassmannian

section Gr36Syzygies

/-- The index set `Set.powersetCard (Fin 6) 3` of Plücker coordinates on $\mathrm{Gr}(3, 6)$ has
cardinality $\binom{6}{3} = 20$. -/
@[grind =]
theorem card_powersetCard_three_six : Fintype.card (Set.powersetCard (Fin 6) 3) = 20 := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

variable {R : Type*} [CommRing R]

/-- Signed Plücker variable `signedPluckerVar R ![i, j, k]` on $\mathrm{Gr}(3, 6)$. -/
noncomputable def pluckerVar36 (i j k : Fin 6) : MvPolynomial (Set.powersetCard (Fin 6) 3) R :=
  signedPluckerVar R ![i, j, k]

/-- Definitional equation for `Module.Grassmannian.pluckerVar36`. -/
theorem pluckerVar36_def (i j k : Fin 6) :
    pluckerVar36 (R := R) i j k = signedPluckerVar R ![i, j, k] := rfl

/-- On any strictly increasing triple `i < j < k` in `Fin 6`, `pluckerVar36 i j k` equals the
generator `MvPolynomial.X (Set.powersetCard.ofLtTriple ⟨(i, j, k), hij, hjk⟩)`. -/
theorem pluckerVar36_of_lt {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    pluckerVar36 (R := R) i j k =
      MvPolynomial.X (Set.powersetCard.ofLtTriple ⟨(i, j, k), hij, hjk⟩) := by
  rw [pluckerVar36_def, ← Set.powersetCard.coe_ofFinEmbEquiv_symm_ofLtTriple ⟨(i, j, k), hij, hjk⟩,
    signedPluckerVar_ofFinEmbEquiv_symm]

/-- Three-term quadratic Plücker trinomial on $\mathrm{Gr}(3, 6)$ with shared index `s : Fin 6`. -/
noncomputable def pluckerTrinomial36 (s a b c d : Fin 6) :
    MvPolynomial (Set.powersetCard (Fin 6) 3) R :=
  pluckerVar36 s a b * pluckerVar36 s c d -
    pluckerVar36 s a c * pluckerVar36 s b d +
    pluckerVar36 s a d * pluckerVar36 s b c

/-- Definitional equation for `Module.Grassmannian.pluckerTrinomial36`. -/
theorem pluckerTrinomial36_def (s a b c d : Fin 6) :
    pluckerTrinomial36 (R := R) s a b c d =
      pluckerVar36 s a b * pluckerVar36 s c d -
        pluckerVar36 s a c * pluckerVar36 s b d +
        pluckerVar36 s a d * pluckerVar36 s b c := rfl

/-- Every three-term Plücker trinomial `pluckerTrinomial36` belongs to
`pluckerIdealOfRank R (Fin 6) 3`. -/
@[simp]
theorem pluckerTrinomial36_mem_pluckerIdealOfRank (s a b c d : Fin 6) :
    pluckerTrinomial36 (R := R) s a b c d ∈ pluckerIdealOfRank R (Fin 6) 3 := by
  have hsnoc : ∀ x y : Fin 6, Fin.snocTwo ![s] x y = ![s, x, y] := fun x y ↦ by
    ext idx; fin_cases idx <;> rfl
  have heq : pluckerTrinomial36 (R := R) s a b c d = pluckerTrinomial ![s] a b c d := by
    simp only [pluckerTrinomial36_def, pluckerTrinomial_def, pluckerVar36_def, hsnoc]
  rw [heq]; exact pluckerTrinomial_mem_pluckerIdealOfRank ![s] a b c d

private theorem neg_pluckerTrinomial36_mem (s a b c d : Fin 6) :
    pluckerVar36 (R := R) s a c * pluckerVar36 s b d -
        pluckerVar36 s a b * pluckerVar36 s c d -
        pluckerVar36 s a d * pluckerVar36 s b c ∈
      pluckerIdealOfRank R (Fin 6) 3 := by
  have h := (pluckerIdealOfRank R (Fin 6) 3).neg_mem
    (pluckerTrinomial36_mem_pluckerIdealOfRank (R := R) s a b c d)
  convert h using 1; rw [pluckerTrinomial36_def]; ring

/-- First general degree-$4$ Plücker binomial equivalence on $\mathrm{Gr}(3, 6)$. -/
theorem isPluckerEquiv_doubleTrinomial36_first (s₁ s₂ a b c d : Fin 6) :
    IsPluckerEquiv (R := R)
      (pluckerVar36 s₁ a c * pluckerVar36 s₁ b d *
          (pluckerVar36 s₂ a b * pluckerVar36 s₂ c d) -
        pluckerVar36 s₁ a b * pluckerVar36 s₁ c d *
          (pluckerVar36 s₂ a c * pluckerVar36 s₂ b d))
      (pluckerVar36 s₁ a d * pluckerVar36 s₁ b c *
          (pluckerVar36 s₂ a b * pluckerVar36 s₂ c d) -
        pluckerVar36 s₁ a b * pluckerVar36 s₁ c d *
          (pluckerVar36 s₂ a d * pluckerVar36 s₂ b c)) :=
  Ideal.binomial_sub_mem_of_trinomial_left
    (neg_pluckerTrinomial36_mem s₁ a b c d) (neg_pluckerTrinomial36_mem s₂ a b c d)

/-- Second general degree-$4$ Plücker binomial equivalence on $\mathrm{Gr}(3, 6)$. -/
theorem isPluckerEquiv_doubleTrinomial36_second (s₁ s₂ a b c d : Fin 6) :
    IsPluckerEquiv (R := R)
      (pluckerVar36 s₁ a c * pluckerVar36 s₁ b d *
          (pluckerVar36 s₂ a b * pluckerVar36 s₂ c d) -
        pluckerVar36 s₁ a b * pluckerVar36 s₁ c d *
          (pluckerVar36 s₂ a c * pluckerVar36 s₂ b d))
      (pluckerVar36 s₁ a d * pluckerVar36 s₁ b c *
          (pluckerVar36 s₂ a c * pluckerVar36 s₂ b d) -
        pluckerVar36 s₁ a c * pluckerVar36 s₁ b d *
          (pluckerVar36 s₂ a d * pluckerVar36 s₂ b c)) :=
  Ideal.binomial_sub_mem_of_trinomial_right
    (neg_pluckerTrinomial36_mem s₁ a b c d) (neg_pluckerTrinomial36_mem s₂ a b c d)

/-- The symmetric degree-$4$ Cox–Nagata binomial
`p_{124} p_{135} p_{023} p_{045} - p_{123} p_{145} p_{024} p_{035}` on $\mathrm{Gr}(3, 6)$. -/
noncomputable def coxNagataBinomial36 : MvPolynomial (Set.powersetCard (Fin 6) 3) R :=
  pluckerVar36 1 2 4 * pluckerVar36 1 3 5 * (pluckerVar36 0 2 3 * pluckerVar36 0 4 5) -
    pluckerVar36 1 2 3 * pluckerVar36 1 4 5 * (pluckerVar36 0 2 4 * pluckerVar36 0 3 5)

/-- Definitional equation for `Module.Grassmannian.coxNagataBinomial36`. -/
theorem coxNagataBinomial36_def :
    coxNagataBinomial36 (R := R) =
      pluckerVar36 1 2 4 * pluckerVar36 1 3 5 * (pluckerVar36 0 2 3 * pluckerVar36 0 4 5) -
        pluckerVar36 1 2 3 * pluckerVar36 1 4 5 * (pluckerVar36 0 2 4 * pluckerVar36 0 3 5) := rfl

/-- First alternative Plücker-equivalent degree-$4$ Cox–Nagata binomial on $\mathrm{Gr}(3, 6)$. -/
noncomputable def coxNagataBinomial36Alt1 : MvPolynomial (Set.powersetCard (Fin 6) 3) R :=
  pluckerVar36 1 2 5 * pluckerVar36 1 3 4 * (pluckerVar36 0 2 3 * pluckerVar36 0 4 5) -
    pluckerVar36 1 2 3 * pluckerVar36 1 4 5 * (pluckerVar36 0 2 5 * pluckerVar36 0 3 4)

/-- Definitional equation for `Module.Grassmannian.coxNagataBinomial36Alt1`. -/
theorem coxNagataBinomial36Alt1_def :
    coxNagataBinomial36Alt1 (R := R) =
      pluckerVar36 1 2 5 * pluckerVar36 1 3 4 * (pluckerVar36 0 2 3 * pluckerVar36 0 4 5) -
        pluckerVar36 1 2 3 * pluckerVar36 1 4 5 * (pluckerVar36 0 2 5 * pluckerVar36 0 3 4) := rfl

/-- Second alternative Plücker-equivalent degree-$4$ Cox–Nagata binomial on $\mathrm{Gr}(3, 6)$. -/
noncomputable def coxNagataBinomial36Alt2 : MvPolynomial (Set.powersetCard (Fin 6) 3) R :=
  pluckerVar36 1 2 5 * pluckerVar36 1 3 4 * (pluckerVar36 0 2 4 * pluckerVar36 0 3 5) -
    pluckerVar36 1 2 4 * pluckerVar36 1 3 5 * (pluckerVar36 0 2 5 * pluckerVar36 0 3 4)

/-- Definitional equation for `Module.Grassmannian.coxNagataBinomial36Alt2`. -/
theorem coxNagataBinomial36Alt2_def :
    coxNagataBinomial36Alt2 (R := R) =
      pluckerVar36 1 2 5 * pluckerVar36 1 3 4 * (pluckerVar36 0 2 4 * pluckerVar36 0 3 5) -
        pluckerVar36 1 2 4 * pluckerVar36 1 3 5 * (pluckerVar36 0 2 5 * pluckerVar36 0 3 4) := rfl

/-- Plücker equivalence between `coxNagataBinomial36` and `coxNagataBinomial36Alt1`. -/
theorem isPluckerEquiv_coxNagataBinomial36_first :
    IsPluckerEquiv (R := R) coxNagataBinomial36 coxNagataBinomial36Alt1 :=
  isPluckerEquiv_doubleTrinomial36_first (R := R) 1 0 2 3 4 5

/-- Plücker equivalence between `coxNagataBinomial36` and `coxNagataBinomial36Alt2`. -/
theorem isPluckerEquiv_coxNagataBinomial36_second :
    IsPluckerEquiv (R := R) coxNagataBinomial36 coxNagataBinomial36Alt2 :=
  isPluckerEquiv_doubleTrinomial36_second (R := R) 1 0 2 3 4 5

end Gr36Syzygies

end Module.Grassmannian

namespace Matrix

section EvalGr36

variable {R : Type*} [CommRing R]

/-- Evaluating `Matrix.pluckerEval` on `Module.Grassmannian.pluckerVar36` yields
`A.pluckerMinor ![i, j, k]`. -/
@[simp, grind =]
theorem pluckerEval_pluckerVar36 (A : Matrix (Fin 3) (Fin 6) R) (i j k : Fin 6) :
    A.pluckerEval (Module.Grassmannian.pluckerVar36 i j k) = A.pluckerMinor ![i, j, k] :=
  A.pluckerEval_signedPluckerVar ![i, j, k]

/-- Evaluating `Matrix.pluckerEval` on `Module.Grassmannian.pluckerTrinomial36` vanishes identically
on every `3 × 6` matrix `A`. -/
@[simp, grind =]
theorem pluckerEval_pluckerTrinomial36 (A : Matrix (Fin 3) (Fin 6) R) (s a b c d : Fin 6) :
    A.pluckerEval (Module.Grassmannian.pluckerTrinomial36 s a b c d) = 0 :=
  A.pluckerEval_eq_zero_of_mem_pluckerIdealOfRank
    (Module.Grassmannian.pluckerTrinomial36_mem_pluckerIdealOfRank s a b c d)

/-- Minor evaluation of `Module.Grassmannian.coxNagataBinomial36` on any `3 × 6` matrix `A`. -/
@[simp, grind =]
theorem pluckerEval_coxNagataBinomial36 (A : Matrix (Fin 3) (Fin 6) R) :
    A.pluckerEval Module.Grassmannian.coxNagataBinomial36 =
      A.pluckerMinor ![1, 2, 4] * A.pluckerMinor ![1, 3, 5] *
          (A.pluckerMinor ![0, 2, 3] * A.pluckerMinor ![0, 4, 5]) -
        A.pluckerMinor ![1, 2, 3] * A.pluckerMinor ![1, 4, 5] *
          (A.pluckerMinor ![0, 2, 4] * A.pluckerMinor ![0, 3, 5]) := by
  simp [Module.Grassmannian.coxNagataBinomial36_def]

/-- Minor evaluation of `Module.Grassmannian.coxNagataBinomial36Alt1` on any `3 × 6` matrix `A`. -/
@[simp, grind =]
theorem pluckerEval_coxNagataBinomial36Alt1 (A : Matrix (Fin 3) (Fin 6) R) :
    A.pluckerEval Module.Grassmannian.coxNagataBinomial36Alt1 =
      A.pluckerMinor ![1, 2, 5] * A.pluckerMinor ![1, 3, 4] *
          (A.pluckerMinor ![0, 2, 3] * A.pluckerMinor ![0, 4, 5]) -
        A.pluckerMinor ![1, 2, 3] * A.pluckerMinor ![1, 4, 5] *
          (A.pluckerMinor ![0, 2, 5] * A.pluckerMinor ![0, 3, 4]) := by
  simp [Module.Grassmannian.coxNagataBinomial36Alt1_def]

/-- Minor evaluation of `Module.Grassmannian.coxNagataBinomial36Alt2` on any `3 × 6` matrix `A`. -/
@[simp, grind =]
theorem pluckerEval_coxNagataBinomial36Alt2 (A : Matrix (Fin 3) (Fin 6) R) :
    A.pluckerEval Module.Grassmannian.coxNagataBinomial36Alt2 =
      A.pluckerMinor ![1, 2, 5] * A.pluckerMinor ![1, 3, 4] *
          (A.pluckerMinor ![0, 2, 4] * A.pluckerMinor ![0, 3, 5]) -
        A.pluckerMinor ![1, 2, 4] * A.pluckerMinor ![1, 3, 5] *
          (A.pluckerMinor ![0, 2, 5] * A.pluckerMinor ![0, 3, 4]) := by
  simp [Module.Grassmannian.coxNagataBinomial36Alt2_def]

end EvalGr36

end Matrix

/-! ### Integer separation witnesses on $\mathrm{Gr}(3, 6)$ -/

namespace Module.Grassmannian

/-- Over `ℤ`, `MvPolynomial.X (Set.powersetCard.ofLtTriple ⟨(0, 1, 2), _, _⟩)` is not
Plücker-equivalent to `0` modulo `pluckerIdealOfRank ℤ (Fin 6) 3`. -/
theorem not_isPluckerEquiv_X_012_zero :
    ¬IsPluckerEquiv
      (MvPolynomial.X
        (Set.powersetCard.ofLtTriple ⟨((0 : Fin 6), 1, 2), by decide, by decide⟩) :
        MvPolynomial (Set.powersetCard (Fin 6) 3) ℤ) 0 := by
  intro h
  let A : Matrix (Fin 3) (Fin 6) ℤ := Matrix.of fun r c ↦ if (c : ℕ) = (r : ℕ) then 1 else 0
  have hev := h.pluckerEval_eq A
  rw [Matrix.pluckerEval_X_eq_pluckerMinor, Set.powersetCard.coe_ofFinEmbEquiv_symm_ofLtTriple,
    map_zero] at hev
  have hsub : A.pluckerSubmatrix ![0, 1, 2] = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> decide
  rw [Matrix.pluckerMinor_def, hsub, Matrix.det_one] at hev
  exact one_ne_zero hev

/-- Non-vacuity witness for distinct Plücker-equivalent polynomials on $\mathrm{Gr}(3, 6)$ over
`ℤ`. -/
theorem exists_isPluckerEquiv_coxNagata36_int :
    ∃ f₁ f₂ : MvPolynomial (Set.powersetCard (Fin 6) 3) ℤ, f₁ ≠ f₂ ∧ IsPluckerEquiv f₁ f₂ := by
  refine ⟨coxNagataBinomial36, coxNagataBinomial36Alt1, ?_,
    isPluckerEquiv_coxNagataBinomial36_first⟩
  intro heq
  let S₀ : Finset (Finset (Fin 6)) := {{1, 2, 4}, {1, 3, 5}, {0, 2, 3}, {0, 4, 5}}
  let ev₀ : MvPolynomial (Set.powersetCard (Fin 6) 3) ℤ →ₐ[ℤ] ℤ :=
    MvPolynomial.aeval fun I ↦ if I.val ∈ S₀ then 1 else 0
  have hval := congrArg ev₀ heq
  have hlt : ∀ {i j k : Fin 6} (hij : i < j) (hjk : j < k),
      ev₀ (pluckerVar36 i j k) = if ({i, j, k} : Finset (Fin 6)) ∈ S₀ then 1 else 0 := by
    intro i j k hij hjk
    rw [pluckerVar36_of_lt hij hjk]
    dsimp only [ev₀]
    rw [MvPolynomial.aeval_X, Set.powersetCard.val_ofLtTriple]
  have h1 : ev₀ coxNagataBinomial36 = 1 := by
    rw [coxNagataBinomial36_def]
    simp only [map_sub, map_mul,
      hlt (by decide : (1 : Fin 6) < 2) (by decide : (2 : Fin 6) < 4),
      hlt (by decide : (1 : Fin 6) < 3) (by decide : (3 : Fin 6) < 5),
      hlt (by decide : (0 : Fin 6) < 2) (by decide : (2 : Fin 6) < 3),
      hlt (by decide : (0 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5),
      hlt (by decide : (1 : Fin 6) < 2) (by decide : (2 : Fin 6) < 3),
      hlt (by decide : (1 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5),
      hlt (by decide : (0 : Fin 6) < 2) (by decide : (2 : Fin 6) < 4),
      hlt (by decide : (0 : Fin 6) < 3) (by decide : (3 : Fin 6) < 5)]
    decide
  have h2 : ev₀ coxNagataBinomial36Alt1 = 0 := by
    rw [coxNagataBinomial36Alt1_def]
    simp only [map_sub, map_mul,
      hlt (i := 1) (j := 2) (k := 5) (by decide) (by decide),
      hlt (i := 1) (j := 3) (k := 4) (by decide) (by decide),
      hlt (i := 0) (j := 2) (k := 3) (by decide) (by decide),
      hlt (i := 0) (j := 4) (k := 5) (by decide) (by decide),
      hlt (i := 1) (j := 2) (k := 3) (by decide) (by decide),
      hlt (i := 1) (j := 4) (k := 5) (by decide) (by decide),
      hlt (i := 0) (j := 2) (k := 5) (by decide) (by decide),
      hlt (i := 0) (j := 3) (k := 4) (by decide) (by decide)]
    decide
  rw [h1, h2] at hval
  exact one_ne_zero hval

/-- Non-tautology witness for `Module.Grassmannian.IsPluckerEquiv` on $\mathrm{Gr}(3, 6)$ over
`ℤ`. -/
theorem exists_not_isPluckerEquiv_36_int :
    ∃ f₁ f₂ : MvPolynomial (Set.powersetCard (Fin 6) 3) ℤ, ¬IsPluckerEquiv f₁ f₂ :=
  ⟨MvPolynomial.X (Set.powersetCard.ofLtTriple ⟨((0 : Fin 6), 1, 2), by decide, by decide⟩),
    0, not_isPluckerEquiv_X_012_zero⟩

end Module.Grassmannian
