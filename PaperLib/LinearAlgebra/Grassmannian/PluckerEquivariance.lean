module

public import PaperLib.AlgebraicGeometry.FlagVarieties.PluckerIdeal

import PaperLib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.MaximalMinor

/-!
# Maximal Plücker Minors, Chart Loci, and Signed Permutation Equivariance

This module develops column-indexed maximal Plücker submatrices and minors over arbitrary
commutative rings, bridges them to `TauCeti.plucker` and the Cauchy–Binet determinant expansion,
establishes row-span invariance and the standard Plücker chart locus `Matrix.InPluckerChart`,
packages the rank-uniform universal Plücker ideal `Module.Grassmannian.pluckerIdealOfRank`, the
homogeneous Plücker coordinate ring `Module.Grassmannian.PluckerCoordRing`, and universal minor
evaluation `Matrix.pluckerEval`, and constructs the signed symmetric group action of
`Equiv.Perm ι` on `Set.powersetCard ι d`, Plücker polynomial rings, and the Plücker coordinate
quotient over any linearly ordered index type `ι`.

## Main declarations

- `Matrix.pluckerSubmatrix`, `Matrix.pluckerMinor`, `Matrix.pluckerMinor_ofFinEmbEquiv_symm`,
  `Matrix.det_mul_eq_sum_pluckerMinor`: column submatrices `A.submatrix id I`, maximal Plücker
  minors `(A.pluckerSubmatrix I).det`, alternating column-permutation symmetry
  `Matrix.pluckerMinor_comp_perm`, left row-operation equivariance `Matrix.pluckerMinor_mul`,
  agreement with `TauCeti.plucker`, and the Cauchy–Binet expansion.
- `Matrix.rowSpan_mul_le`, `Matrix.rowSpan_mul_eq`, `Matrix.InPluckerChart`,
  `Matrix.InPluckerChart.linearIndependent_rows`: row-span invariance under invertible left
  factors, the standard unit-minor chart locus, and linear independence of rows on any Plücker
  chart.
- `Module.Grassmannian.pluckerIdealOfRank`, `Module.Grassmannian.PluckerCoordRing`,
  `Matrix.pluckerEval`, `Matrix.pluckerCoordEval`: the rank-uniform Plücker ideal, homogeneous
  Plücker coordinate algebra, polynomial minor evaluation, and descended coordinate-ring
  evaluation.
- `Set.powersetCard.instSMulPerm`, `Set.powersetCard.instMulActionPerm`,
  `Set.powersetCard.permSign`, `Module.Grassmannian.pluckerPermAlgHom`,
  `Module.Grassmannian.pluckerPermAlgEquiv`, `Module.Grassmannian.pluckerCoordPermAlgEquiv`:
  the left `Equiv.Perm ι` action on `Set.powersetCard ι d`, its sorting sign cocycle, signed
  equivariant polynomial automorphisms, Plücker ideal invariance, and descended automorphisms on
  `Module.Grassmannian.PluckerCoordRing`.
- `Matrix.exists_inPluckerChart_and_not_inPluckerChart_int`,
  `Set.powersetCard.exists_permSign_eq_one_and_neg_one`: concrete integer chart and sorting-sign
  witnesses.

## References

* Michael Cuntz, *Grassmannians over rings and subpolygons*, arXiv:2207.09359 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Column submatrices, maximal Plücker minors, and the standard chart locus -/

section PluckerSubmatrix

variable {κ ν R S : Type*}

/-- The `κ × κ` column submatrix `A.submatrix id I` of a `κ × ν` matrix `A` selected by a column
tuple `I : κ → ν`. -/
def pluckerSubmatrix (A : Matrix κ ν R) (I : κ → ν) : Matrix κ κ R := A.submatrix id I

/-- Definitional equation for `Matrix.pluckerSubmatrix` as `A.submatrix id I`. -/
theorem pluckerSubmatrix_def (A : Matrix κ ν R) (I : κ → ν) :
    A.pluckerSubmatrix I = A.submatrix id I := rfl

/-- Entrywise evaluation of `Matrix.pluckerSubmatrix`: the `(r, c)`-entry is `A r (I c)`. -/
@[simp, grind =]
theorem pluckerSubmatrix_apply (A : Matrix κ ν R) (I : κ → ν) (r c : κ) :
    A.pluckerSubmatrix I r c = A r (I c) := rfl

/-- Evaluating `Matrix.pluckerSubmatrix` along `id` returns the original square matrix. -/
@[simp]
theorem pluckerSubmatrix_id (A : Matrix κ κ R) : A.pluckerSubmatrix id = A := submatrix_id_id A

/-- Applying `Matrix.pluckerSubmatrix` to the zero matrix yields zero. -/
@[simp, grind =]
theorem pluckerSubmatrix_zero [Zero R] (I : κ → ν) :
    (0 : Matrix κ ν R).pluckerSubmatrix I = 0 := rfl

/-- Applying `Matrix.pluckerSubmatrix` along `id` to the identity matrix yields `1`. -/
theorem pluckerSubmatrix_one [DecidableEq κ] [Zero R] [One R] :
    (1 : Matrix κ κ R).pluckerSubmatrix id = 1 := submatrix_id_id 1

/-- Addition compatibility for `Matrix.pluckerSubmatrix`. -/
@[simp, grind =]
theorem pluckerSubmatrix_add [Add R] (A B : Matrix κ ν R) (I : κ → ν) :
    (A + B).pluckerSubmatrix I = A.pluckerSubmatrix I + B.pluckerSubmatrix I := rfl

/-- Negation compatibility for `Matrix.pluckerSubmatrix`. -/
@[simp, grind =]
theorem pluckerSubmatrix_neg [Neg R] (A : Matrix κ ν R) (I : κ → ν) :
    (-A).pluckerSubmatrix I = -A.pluckerSubmatrix I := rfl

/-- Subtraction compatibility for `Matrix.pluckerSubmatrix`. -/
@[simp, grind =]
theorem pluckerSubmatrix_sub [Sub R] (A B : Matrix κ ν R) (I : κ → ν) :
    (A - B).pluckerSubmatrix I = A.pluckerSubmatrix I - B.pluckerSubmatrix I := rfl

/-- Scalar multiplication compatibility for `Matrix.pluckerSubmatrix`. -/
@[simp, grind =]
theorem pluckerSubmatrix_smul [SMul S R] (c : S) (A : Matrix κ ν R) (I : κ → ν) :
    (c • A).pluckerSubmatrix I = c • A.pluckerSubmatrix I := rfl

/-- Entrywise map compatibility for `Matrix.pluckerSubmatrix` along `φ : R → S`. -/
@[simp, grind =]
theorem pluckerSubmatrix_map (A : Matrix κ ν R) (I : κ → ν) (φ : R → S) :
    (A.map φ).pluckerSubmatrix I = (A.pluckerSubmatrix I).map φ := rfl

/-- Precomposing the column tuple `I` with `σ : κ → κ` reindexes columns via `Matrix.submatrix`. -/
theorem pluckerSubmatrix_comp (A : Matrix κ ν R) (I : κ → ν) (σ : κ → κ) :
    A.pluckerSubmatrix (I ∘ σ) = (A.pluckerSubmatrix I).submatrix id σ := rfl

/-- Left multiplication by a `κ × κ` matrix `g` commutes with `Matrix.pluckerSubmatrix`. -/
@[simp]
theorem pluckerSubmatrix_mul [Fintype κ] [Mul R] [AddCommMonoid R]
    (g : Matrix κ κ R) (A : Matrix κ ν R) (I : κ → ν) :
    (g * A).pluckerSubmatrix I = g * A.pluckerSubmatrix I := by
  ext r c
  simp [Matrix.mul_apply]

end PluckerSubmatrix

section PluckerMinor

variable {κ ν : Type*} [Fintype κ] [DecidableEq κ] {R : Type*} [CommRing R]

/-- The maximal Plücker minor `(A.pluckerSubmatrix I).det` of a `κ × ν` matrix `A` over a
commutative ring `R` along a column tuple `I : κ → ν`. -/
def pluckerMinor (A : Matrix κ ν R) (I : κ → ν) : R := (A.pluckerSubmatrix I).det

/-- Definitional equation for `Matrix.pluckerMinor` as `(A.pluckerSubmatrix I).det`. -/
theorem pluckerMinor_def (A : Matrix κ ν R) (I : κ → ν) :
    A.pluckerMinor I = (A.pluckerSubmatrix I).det := rfl

/-- Evaluating `Matrix.pluckerMinor` along `id` on a square matrix `A` yields `A.det`. -/
@[simp]
theorem pluckerMinor_id (A : Matrix κ κ R) : A.pluckerMinor id = A.det := by
  rw [pluckerMinor_def, pluckerSubmatrix_id]

/-- Base change of `Matrix.pluckerMinor` along a ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem pluckerMinor_map {S : Type*} [CommRing S] (A : Matrix κ ν R) (I : κ → ν) (φ : R →+* S) :
    (A.map φ).pluckerMinor I = φ (A.pluckerMinor I) := by
  rw [pluckerMinor_def, pluckerSubmatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    pluckerMinor_def]

/-- Alternating symmetry of `Matrix.pluckerMinor` under column permutations `σ : Equiv.Perm κ`. -/
theorem pluckerMinor_comp_perm (A : Matrix κ ν R) (I : κ → ν) (σ : Equiv.Perm κ) :
    A.pluckerMinor (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) * A.pluckerMinor I := by
  rw [pluckerMinor_def, pluckerSubmatrix_comp, det_permute', pluckerMinor_def]

/-- If two distinct indices `i ≠ j` select the same column `I i = I j`, then `A.pluckerMinor I`
vanishes. -/
theorem pluckerMinor_eq_zero_of_column_eq (A : Matrix κ ν R) (I : κ → ν) {i j : κ}
    (hij : i ≠ j) (hI : I i = I j) : A.pluckerMinor I = 0 :=
  det_zero_of_column_eq hij fun r ↦ congrArg (A r) hI

/-- If the column tuple `I : κ → ν` is not injective, then `A.pluckerMinor I = 0`. -/
theorem pluckerMinor_eq_zero_of_not_injective (A : Matrix κ ν R) (I : κ → ν)
    (hI : ¬Function.Injective I) : A.pluckerMinor I = 0 := by
  obtain ⟨i, j, hIij, hij⟩ := Function.not_injective_iff.mp hI
  exact A.pluckerMinor_eq_zero_of_column_eq I hij hIij

/-- Equivariance of `Matrix.pluckerMinor` under left multiplication by `g : Matrix κ κ R`:
`(g * A).pluckerMinor I = g.det * A.pluckerMinor I`. -/
theorem pluckerMinor_mul (g : Matrix κ κ R) (A : Matrix κ ν R) (I : κ → ν) :
    (g * A).pluckerMinor I = g.det * A.pluckerMinor I := by
  rw [pluckerMinor_def, pluckerSubmatrix_def, det_submatrix_mul_left, ← pluckerSubmatrix_def,
    ← pluckerMinor_def]

/-- Equivariance of `Matrix.pluckerMinor` under the left action of `Matrix.GeneralLinearGroup`. -/
theorem pluckerMinor_generalLinearGroup_mul (g : Matrix.GeneralLinearGroup κ R)
    (A : Matrix κ ν R) (I : κ → ν) :
    ((g : Matrix κ κ R) * A).pluckerMinor I =
      ↑(Matrix.GeneralLinearGroup.det g) * A.pluckerMinor I :=
  pluckerMinor_mul (g : Matrix κ κ R) A I

/-- Left multiplication by `g : Matrix κ κ R` with invertible determinant preserves unit status of
`Matrix.pluckerMinor`. -/
theorem isUnit_pluckerMinor_mul_iff (g : Matrix κ κ R) (hg : IsUnit g.det)
    (A : Matrix κ ν R) (I : κ → ν) :
    IsUnit ((g * A).pluckerMinor I) ↔ IsUnit (A.pluckerMinor I) := by
  rw [pluckerMinor_mul, hg.mul_left_iff]

/-- Over a commutative ring without zero divisors, if `g.det ≠ 0`, then
`(g * A).pluckerMinor I ≠ 0 ↔ A.pluckerMinor I ≠ 0`. -/
theorem pluckerMinor_mul_ne_zero_iff [NoZeroDivisors R] (g : Matrix κ κ R) (hg : g.det ≠ 0)
    (A : Matrix κ ν R) (I : κ → ν) :
    (g * A).pluckerMinor I ≠ 0 ↔ A.pluckerMinor I ≠ 0 := by
  rw [pluckerMinor_mul, mul_ne_zero_iff, and_iff_right hg]

end PluckerMinor

section PluckerMinorBridges

variable {R : Type*} [CommRing R]

/-- On the strictly increasing enumeration `Set.powersetCard.ofFinEmbEquiv.symm I` of a `d`-element
subset `I : Set.powersetCard ι d`, `Matrix.pluckerMinor` agrees with `TauCeti.plucker A.row I`. -/
@[simp, grind =]
theorem pluckerMinor_ofFinEmbEquiv_symm {d : ℕ} {ι : Type*} [LinearOrder ι]
    (A : Matrix (Fin d) ι R) (I : Set.powersetCard ι d) :
    A.pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) = TauCeti.plucker A.row I := by
  rw [TauCeti.plucker_apply, pluckerMinor_def, pluckerSubmatrix_def]
  rfl

/-- **Cauchy–Binet formula in `Matrix.pluckerMinor` notation.** For `A : Matrix m α R` and
`B : Matrix α m R` indexed by finite linearly ordered types `m` and `α` over a commutative ring `R`,
`(A * B).det` equals the sum over all `I : m ↪o α` of `A.pluckerMinor I * Bᵀ.pluckerMinor I`. -/
theorem det_mul_eq_sum_pluckerMinor {m α : Type*} [Fintype m] [LinearOrder m]
    [Fintype α] [LinearOrder α] (A : Matrix m α R) (B : Matrix α m R) :
    (A * B).det = ∑ I : m ↪o α, A.pluckerMinor I * Bᵀ.pluckerMinor I := by
  rw [det_mul_eq_sum_orderEmb]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [pluckerMinor_def, pluckerSubmatrix_def, pluckerMinor_def, pluckerSubmatrix_def,
    ← det_transpose (B.submatrix I id)]
  rfl

end PluckerMinorBridges

section RowSpanAndChart

/-- Over any semiring `R`, the `Submodule.span` of the rows of `g * A` is contained in the
`Submodule.span` of the rows of `A`. -/
theorem rowSpan_mul_le {κ ν R : Type*} [Fintype κ] [Semiring R]
    (g : Matrix κ κ R) (A : Matrix κ ν R) :
    Submodule.span R (Set.range (g * A).row) ≤ Submodule.span R (Set.range A.row) := by
  rw [Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  have hrow : (g * A).row r = ∑ s : κ, g r s • A.row s := by
    ext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hrow]
  exact Submodule.sum_mem _ fun s _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- Over a commutative ring `R`, left multiplication by `g : Matrix κ κ R` with invertible
determinant preserves the `Submodule.span` of the rows of `A`. -/
theorem rowSpan_mul_eq {κ ν R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (g : Matrix κ κ R) (hg : IsUnit g.det) (A : Matrix κ ν R) :
    Submodule.span R (Set.range (g * A).row) = Submodule.span R (Set.range A.row) := by
  refine le_antisymm (rowSpan_mul_le g A) ?_
  have hinv : A = g⁻¹ * (g * A) := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul g hg, Matrix.one_mul]
  conv_lhs => rw [hinv]
  exact rowSpan_mul_le g⁻¹ (g * A)

/-- A `κ × ν` matrix `A` over a commutative ring `R` belongs to the `I`-th standard Plücker chart
if its Plücker minor `A.pluckerMinor I` is a unit in `R`. -/
def InPluckerChart {κ ν R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (I : κ → ν) (A : Matrix κ ν R) : Prop :=
  IsUnit (A.pluckerMinor I)

/-- Characterization of `Matrix.InPluckerChart` via invertibility of `A.pluckerMinor I`. -/
@[simp, grind =]
theorem inPluckerChart_iff {κ ν R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (I : κ → ν) (A : Matrix κ ν R) :
    A.InPluckerChart I ↔ IsUnit (A.pluckerMinor I) := Iff.rfl

/-- Every matrix `A` in `Matrix.InPluckerChart I` has invertible `I`-th Plücker submatrix
determinant. -/
theorem InPluckerChart.isUnit_det {κ ν R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    {I : κ → ν} {A : Matrix κ ν R} (hA : A.InPluckerChart I) :
    IsUnit (A.pluckerSubmatrix I).det := hA

/-- Over a field `K`, `A.InPluckerChart I` holds if and only if `A.pluckerMinor I ≠ 0`. -/
theorem inPluckerChart_iff_ne_zero {κ ν K : Type*} [Fintype κ] [DecidableEq κ] [Field K]
    (I : κ → ν) (A : Matrix κ ν K) :
    A.InPluckerChart I ↔ A.pluckerMinor I ≠ 0 := isUnit_iff_ne_zero

/-- Membership in `Matrix.InPluckerChart` is invariant under left multiplication by any matrix
`g : Matrix κ κ R` with invertible determinant. -/
theorem inPluckerChart_mul_iff {κ ν R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]
    (g : Matrix κ κ R) (hg : IsUnit g.det) (I : κ → ν) (A : Matrix κ ν R) :
    (g * A).InPluckerChart I ↔ A.InPluckerChart I :=
  isUnit_pluckerMinor_mul_iff g hg A I

/-- For any matrix `A` in `Matrix.InPluckerChart I` over a commutative ring `R`, the rows of `A`
are `R`-linearly independent. -/
theorem InPluckerChart.linearIndependent_rows {κ ν R : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing R] {I : κ → ν} {A : Matrix κ ν R} (hA : A.InPluckerChart I) :
    LinearIndependent R A.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvec : c ᵥ* A.pluckerSubmatrix I = 0 := by
    ext j
    simpa [vecMul, dotProduct, Finset.sum_apply] using congrFun hc (I j)
  have hinv : c = (c ᵥ* A.pluckerSubmatrix I) ᵥ* (A.pluckerSubmatrix I)⁻¹ := by
    rw [vecMul_vecMul, mul_nonsing_inv _ hA.isUnit_det, vecMul_one]
  rw [hinv, hvec, zero_vecMul]
  exact fun _ ↦ rfl

end RowSpanAndChart

end Matrix

/-! ### Rank-uniform Plücker ideal, coordinate algebra, and universal minor evaluation -/

namespace Module.Grassmannian

/-- The rank-uniform universal Plücker ideal in `MvPolynomial (Set.powersetCard ι d) R`: equal to
`⊥` at rank `d = 0`, and equal to `Module.Grassmannian.pluckerIdeal R ι m` at rank `d = m + 1`. -/
noncomputable def pluckerIdealOfRank (R : Type*) [CommRing R] (ι : Type*) [LinearOrder ι] :
    (d : ℕ) → Ideal (MvPolynomial (Set.powersetCard ι d) R)
  | 0 => ⊥
  | m + 1 => pluckerIdeal R ι m

/-- At rank `0`, `Module.Grassmannian.pluckerIdealOfRank` is the bottom ideal `⊥`. -/
@[simp, grind =]
theorem pluckerIdealOfRank_zero (R : Type*) [CommRing R] (ι : Type*) [LinearOrder ι] :
    pluckerIdealOfRank R ι 0 = ⊥ := rfl

/-- At rank `m + 1`, `Module.Grassmannian.pluckerIdealOfRank` equals
`Module.Grassmannian.pluckerIdeal R ι m`. -/
@[grind =]
theorem pluckerIdealOfRank_succ (R : Type*) [CommRing R] (ι : Type*) [LinearOrder ι] (m : ℕ) :
    pluckerIdealOfRank R ι (m + 1) = pluckerIdeal R ι m := rfl

/-- Every quadratic Plücker polynomial `pluckerQuadric R S T` belongs to
`pluckerIdealOfRank R ι (m + 1)`. -/
@[simp]
theorem pluckerQuadric_mem_pluckerIdealOfRank {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι]
    {m : ℕ} (S : Fin m → ι) (T : Fin (m + 2) → ι) :
    pluckerQuadric R S T ∈ pluckerIdealOfRank R ι (m + 1) :=
  pluckerQuadric_mem_pluckerIdeal S T

/-- The homogeneous Plücker coordinate algebra
`MvPolynomial (Set.powersetCard ι d) R ⧸ pluckerIdealOfRank R ι d` over a commutative ring `R` and
linearly ordered index type `ι`. -/
abbrev PluckerCoordRing (R : Type*) [CommRing R] (ι : Type*) [LinearOrder ι] (d : ℕ) : Type _ :=
  MvPolynomial (Set.powersetCard ι d) R ⧸ pluckerIdealOfRank R ι d

end Module.Grassmannian

namespace Matrix

section PluckerEval

variable {d : ℕ} {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

/-- The Plücker evaluation `R`-algebra homomorphism sending each polynomial generator `X I` in
`MvPolynomial (Set.powersetCard ι d) R` to `TauCeti.plucker A.row I`. -/
noncomputable def pluckerEval (A : Matrix (Fin d) ι R) :
    MvPolynomial (Set.powersetCard ι d) R →ₐ[R] R :=
  MvPolynomial.aeval (TauCeti.plucker A.row)

/-- Definitional equation for `Matrix.pluckerEval`. -/
theorem pluckerEval_def (A : Matrix (Fin d) ι R) :
    A.pluckerEval = MvPolynomial.aeval (TauCeti.plucker A.row) := rfl

/-- Evaluating `Matrix.pluckerEval` on a generator `MvPolynomial.X I` yields
`TauCeti.plucker A.row I`. -/
@[simp, grind =]
theorem pluckerEval_X (A : Matrix (Fin d) ι R) (I : Set.powersetCard ι d) :
    A.pluckerEval (MvPolynomial.X I) = TauCeti.plucker A.row I :=
  MvPolynomial.aeval_X _ I

/-- Evaluating `Matrix.pluckerEval` on `MvPolynomial.X I` equals the maximal Plücker minor of `A`
on the strictly increasing enumeration `Set.powersetCard.ofFinEmbEquiv.symm I`. -/
theorem pluckerEval_X_eq_pluckerMinor (A : Matrix (Fin d) ι R) (I : Set.powersetCard ι d) :
    A.pluckerEval (MvPolynomial.X I) = A.pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) := by
  rw [pluckerEval_X, pluckerMinor_ofFinEmbEquiv_symm]

/-- Evaluating `Matrix.pluckerEval` on `Module.Grassmannian.signedPluckerVar R f` recovers the
signed maximal minor `A.pluckerMinor f`. -/
@[simp, grind =]
theorem pluckerEval_signedPluckerVar (A : Matrix (Fin d) ι R) (f : Fin d → ι) :
    A.pluckerEval (Module.Grassmannian.signedPluckerVar R f) = A.pluckerMinor f := by
  rw [pluckerEval_def, Module.Grassmannian.aeval_plucker_signedPluckerVar, pluckerMinor_def,
    pluckerSubmatrix_def]
  rfl

/-- Universal quadratic Plücker vanishing under `Matrix.pluckerEval`. -/
@[simp, grind =]
theorem pluckerEval_pluckerQuadric {m : ℕ} (A : Matrix (Fin (m + 1)) ι R)
    (S : Fin m → ι) (T : Fin (m + 2) → ι) :
    A.pluckerEval (Module.Grassmannian.pluckerQuadric R S T) = 0 := by
  rw [pluckerEval_def, Module.Grassmannian.aeval_plucker_pluckerQuadric]

/-- The rank-uniform Plücker ideal `Module.Grassmannian.pluckerIdealOfRank R ι d` lies in the
kernel of `Matrix.pluckerEval` for every `(Fin d × ι)`-matrix `A`. -/
theorem pluckerIdealOfRank_le_ker_pluckerEval (A : Matrix (Fin d) ι R) :
    Module.Grassmannian.pluckerIdealOfRank R ι d ≤ RingHom.ker A.pluckerEval.toRingHom := by
  cases d with
  | zero =>
    rw [Module.Grassmannian.pluckerIdealOfRank_zero]
    exact bot_le
  | succ m =>
    rw [Module.Grassmannian.pluckerIdealOfRank_succ, pluckerEval_def]
    exact Module.Grassmannian.pluckerIdeal_le_ker_aeval_plucker A.row

/-- Every polynomial in `Module.Grassmannian.pluckerIdealOfRank R ι d` evaluates to `0` under
`Matrix.pluckerEval`. -/
theorem pluckerEval_eq_zero_of_mem_pluckerIdealOfRank (A : Matrix (Fin d) ι R)
    {f : MvPolynomial (Set.powersetCard ι d) R}
    (hf : f ∈ Module.Grassmannian.pluckerIdealOfRank R ι d) :
    A.pluckerEval f = 0 :=
  A.pluckerIdealOfRank_le_ker_pluckerEval hf

/-- The descended Plücker evaluation `R`-algebra homomorphism on
`Module.Grassmannian.PluckerCoordRing R ι d`. -/
noncomputable def pluckerCoordEval (A : Matrix (Fin d) ι R) :
    Module.Grassmannian.PluckerCoordRing R ι d →ₐ[R] R :=
  Ideal.Quotient.liftₐ (Module.Grassmannian.pluckerIdealOfRank R ι d) A.pluckerEval
    fun _ hf ↦ A.pluckerEval_eq_zero_of_mem_pluckerIdealOfRank hf

/-- Definitional equation for `Matrix.pluckerCoordEval`. -/
theorem pluckerCoordEval_def (A : Matrix (Fin d) ι R) :
    A.pluckerCoordEval =
      Ideal.Quotient.liftₐ (Module.Grassmannian.pluckerIdealOfRank R ι d) A.pluckerEval
        fun _ hf ↦ A.pluckerEval_eq_zero_of_mem_pluckerIdealOfRank hf := rfl

/-- Evaluating `Matrix.pluckerCoordEval` on a quotient coset agrees with `Matrix.pluckerEval`. -/
@[simp, grind =]
theorem pluckerCoordEval_mk (A : Matrix (Fin d) ι R)
    (f : MvPolynomial (Set.powersetCard ι d) R) :
    A.pluckerCoordEval
        (Ideal.Quotient.mk (Module.Grassmannian.pluckerIdealOfRank R ι d) f) =
      A.pluckerEval f := rfl

end PluckerEval

end Matrix

/-! ### Permutation action and sorting sign cocycle on `Set.powersetCard` -/

namespace Set.powersetCard

section PermAction

variable {ι : Type*} {d : ℕ}

/-- Left action of `Equiv.Perm ι` on `Set.powersetCard ι d` by mapping subsets along
`σ.toEmbedding`. -/
instance instSMulPerm : SMul (Equiv.Perm ι) (Set.powersetCard ι d) where
  smul σ I := Set.powersetCard.map d σ.toEmbedding I

/-- The underlying `Finset ι` of `σ • I` is `I.val.map σ.toEmbedding`. -/
@[simp, grind =]
theorem val_smul (σ : Equiv.Perm ι) (I : Set.powersetCard ι d) :
    (σ • I).val = I.val.map σ.toEmbedding := rfl

/-- Membership in `σ • I` is equivalent to membership of `σ⁻¹ x` in `I`. -/
@[simp, grind =]
theorem mem_perm_smul_iff (σ : Equiv.Perm ι) (I : Set.powersetCard ι d) (x : ι) :
    x ∈ σ • I ↔ σ⁻¹ x ∈ I := by
  rw [← Set.powersetCard.mem_coe_iff, val_smul, Finset.mem_map_equiv, ← Equiv.Perm.inv_def,
    Set.powersetCard.mem_coe_iff]

/-- Multiplicative left group action of `Equiv.Perm ι` on `Set.powersetCard ι d`. -/
instance instMulActionPerm : MulAction (Equiv.Perm ι) (Set.powersetCard ι d) where
  one_smul I := SetLike.ext fun x ↦ by simp
  mul_smul σ τ I := SetLike.ext fun x ↦ by simp [mul_inv_rev]

end PermAction

section PermSign

variable {ι : Type*} [LinearOrder ι] {d : ℕ}

/-- The sorting cocycle sign `ε(σ, I) ∈ ℤˣ` of the permutation sorting
`⇑σ ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I)` into strictly increasing order. -/
noncomputable def permSign (σ : Equiv.Perm ι) (I : Set.powersetCard ι d) : ℤˣ :=
  Equiv.Perm.sign
    (Module.Grassmannian.pluckerSortingPerm
      (σ.injective.comp (Set.powersetCard.ofFinEmbEquiv.symm I).injective))

/-- Definitional equation for `Set.powersetCard.permSign`. -/
theorem permSign_def (σ : Equiv.Perm ι) (I : Set.powersetCard ι d) :
    permSign σ I =
      Equiv.Perm.sign
        (Module.Grassmannian.pluckerSortingPerm
          (σ.injective.comp (Set.powersetCard.ofFinEmbEquiv.symm I).injective)) := rfl

private theorem ofFinEmb_perm_comp_ofFinEmbEquiv_symm (σ : Equiv.Perm ι)
    (I : Set.powersetCard ι d) :
    Set.powersetCard.ofFinEmb d ι
        ⟨⇑σ ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I),
          σ.injective.comp (Set.powersetCard.ofFinEmbEquiv.symm I).injective⟩ =
      σ • I := by
  refine SetLike.ext fun x ↦ ?_
  rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range, Set.powersetCard.mem_perm_smul_iff,
    ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
  change (∃ j : Fin d, σ (Set.powersetCard.ofFinEmbEquiv.symm I j) = x) ↔
    ∃ j : Fin d, Set.powersetCard.ofFinEmbEquiv.symm I j = σ⁻¹ x
  exact exists_congr fun _ ↦ (Equiv.eq_symm_apply σ).symm

/-- The strictly increasing enumeration of `σ • I` composed with `pluckerSortingPerm` recovers
`⇑σ ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I)`. -/
theorem ofFinEmbEquiv_symm_smul_comp_pluckerSortingPerm (σ : Equiv.Perm ι)
    (I : Set.powersetCard ι d) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm (σ • I)) ∘
        ⇑(Module.Grassmannian.pluckerSortingPerm
          (σ.injective.comp (Set.powersetCard.ofFinEmbEquiv.symm I).injective)) =
      ⇑σ ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I) := by
  have h := Module.Grassmannian.ofFinEmbEquiv_symm_comp_pluckerSortingPerm
    (σ.injective.comp (Set.powersetCard.ofFinEmbEquiv.symm I).injective)
  rwa [ofFinEmb_perm_comp_ofFinEmbEquiv_symm] at h

/-- If `⇑σ ∘ ⇑(ofFinEmbEquiv.symm I) = ⇑(ofFinEmbEquiv.symm J) ∘ ⇑π`, then `permSign σ I` equals
`Equiv.Perm.sign π`. -/
theorem permSign_eq_sign_of_comp_eq {σ : Equiv.Perm ι} {I J : Set.powersetCard ι d}
    {π : Equiv.Perm (Fin d)}
    (h : ⇑σ ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I) =
      ⇑(Set.powersetCard.ofFinEmbEquiv.symm J) ∘ ⇑π) :
    permSign σ I = Equiv.Perm.sign π := by
  have hJ : σ • I = J := by
    rw [← ofFinEmb_perm_comp_ofFinEmbEquiv_symm]
    refine SetLike.ext fun x ↦ ?_
    rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range,
      ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
    change x ∈ Set.range (⇑σ ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I)) ↔ _
    rw [h, Set.range_comp, π.surjective.range_eq, Set.image_univ]
  have hsort :
      Module.Grassmannian.pluckerSortingPerm
          (σ.injective.comp (Set.powersetCard.ofFinEmbEquiv.symm I).injective) = π := by
    rw [Module.Grassmannian.pluckerSortingPerm_eq_iff, ofFinEmb_perm_comp_ofFinEmbEquiv_symm, hJ]
    exact h.symm
  rw [permSign_def, hsort]

/-- Identity law for `Set.powersetCard.permSign`: `permSign 1 I = 1`. -/
@[simp, grind =]
theorem permSign_one (I : Set.powersetCard ι d) : permSign (1 : Equiv.Perm ι) I = 1 := by
  rw [permSign_eq_sign_of_comp_eq (J := I) (π := 1) rfl, Equiv.Perm.sign_one]

/-- Multiplicative cocycle law for `Set.powersetCard.permSign`:
`permSign (σ * τ) I = permSign σ (τ • I) * permSign τ I`. -/
theorem permSign_mul (σ τ : Equiv.Perm ι) (I : Set.powersetCard ι d) :
    permSign (σ * τ) I = permSign σ (τ • I) * permSign τ I := by
  let π₁ := Module.Grassmannian.pluckerSortingPerm
    (τ.injective.comp (Set.powersetCard.ofFinEmbEquiv.symm I).injective)
  let π₂ := Module.Grassmannian.pluckerSortingPerm
    (σ.injective.comp (Set.powersetCard.ofFinEmbEquiv.symm (τ • I)).injective)
  have hcomp :
      ⇑(σ * τ) ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I) =
        ⇑(Set.powersetCard.ofFinEmbEquiv.symm ((σ * τ) • I)) ∘ ⇑(π₂ * π₁) := by
    ext j
    have h₁ := congrFun (ofFinEmbEquiv_symm_smul_comp_pluckerSortingPerm τ I) j
    have h₂ := congrFun (ofFinEmbEquiv_symm_smul_comp_pluckerSortingPerm σ (τ • I)) (π₁ j)
    simp only [Function.comp_apply, Equiv.Perm.coe_mul, mul_smul] at h₁ h₂ ⊢
    rw [← h₁, ← h₂]
  rw [permSign_eq_sign_of_comp_eq hcomp, map_mul, permSign_def, permSign_def]

end PermSign

end Set.powersetCard

/-! ### Signed permutation automorphisms of Plücker polynomials and coordinate rings -/

namespace Module.Grassmannian

section PluckerPermAction

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R] {d : ℕ}

/-- The signed `Equiv.Perm ι` action `R`-algebra endomorphism on
`MvPolynomial (Set.powersetCard ι d) R` sending each generator `X I` to
`(Set.powersetCard.permSign σ I : ℤ) • X (σ • I)`. -/
noncomputable def pluckerPermAlgHom (σ : Equiv.Perm ι) :
    MvPolynomial (Set.powersetCard ι d) R →ₐ[R] MvPolynomial (Set.powersetCard ι d) R :=
  MvPolynomial.aeval fun I ↦ (Set.powersetCard.permSign σ I : ℤ) • MvPolynomial.X (σ • I)

/-- Definitional equation for `Module.Grassmannian.pluckerPermAlgHom`. -/
theorem pluckerPermAlgHom_def (σ : Equiv.Perm ι) :
    pluckerPermAlgHom (R := R) (d := d) σ =
      MvPolynomial.aeval fun I : Set.powersetCard ι d ↦
        (Set.powersetCard.permSign σ I : ℤ) • MvPolynomial.X (σ • I) := rfl

/-- Action of `Module.Grassmannian.pluckerPermAlgHom` on a generator `MvPolynomial.X I`. -/
@[simp, grind =]
theorem pluckerPermAlgHom_X (σ : Equiv.Perm ι) (I : Set.powersetCard ι d) :
    pluckerPermAlgHom (R := R) σ (MvPolynomial.X I) =
      (Set.powersetCard.permSign σ I : ℤ) • MvPolynomial.X (σ • I) :=
  MvPolynomial.aeval_X _ I

/-- For every `σ : Equiv.Perm ι` and `I : Set.powersetCard ι d`, `pluckerPermAlgHom σ (X I)` equals
`signedPluckerVar R (⇑σ ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I))`. -/
theorem pluckerPermAlgHom_X_eq_signedPluckerVar (σ : Equiv.Perm ι) (I : Set.powersetCard ι d) :
    pluckerPermAlgHom (R := R) σ (MvPolynomial.X I) =
      signedPluckerVar R (⇑σ ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I)) := by
  have h := (Set.powersetCard.ofFinEmbEquiv_symm_smul_comp_pluckerSortingPerm σ I).symm
  rw [signedPluckerVar_eq_sign_smul_X R h, pluckerPermAlgHom_X, Set.powersetCard.permSign_def]

/-- Identity law for `Module.Grassmannian.pluckerPermAlgHom`. -/
@[simp, grind =]
theorem pluckerPermAlgHom_one :
    pluckerPermAlgHom (R := R) (d := d) (1 : Equiv.Perm ι) =
      AlgHom.id R (MvPolynomial (Set.powersetCard ι d) R) := by
  refine MvPolynomial.algHom_ext fun I ↦ ?_
  simp

/-- Group homomorphism law for `Module.Grassmannian.pluckerPermAlgHom`:
`pluckerPermAlgHom (σ * τ) = (pluckerPermAlgHom σ).comp (pluckerPermAlgHom τ)`. -/
theorem pluckerPermAlgHom_mul (σ τ : Equiv.Perm ι) :
    pluckerPermAlgHom (R := R) (d := d) (σ * τ) =
      (pluckerPermAlgHom (R := R) (d := d) σ).comp (pluckerPermAlgHom (R := R) (d := d) τ) := by
  refine MvPolynomial.algHom_ext fun I ↦ ?_
  simp only [pluckerPermAlgHom_X, AlgHom.comp_apply, map_zsmul, Set.powersetCard.permSign_mul,
    mul_smul, Units.val_mul]
  rw [smul_comm]

/-- The signed `Equiv.Perm ι` action `R`-algebra automorphism on
`MvPolynomial (Set.powersetCard ι d) R`. -/
noncomputable def pluckerPermAlgEquiv (σ : Equiv.Perm ι) :
    MvPolynomial (Set.powersetCard ι d) R ≃ₐ[R] MvPolynomial (Set.powersetCard ι d) R :=
  AlgEquiv.ofAlgHom (pluckerPermAlgHom σ) (pluckerPermAlgHom σ⁻¹)
    (by rw [← pluckerPermAlgHom_mul, mul_inv_cancel, pluckerPermAlgHom_one])
    (by rw [← pluckerPermAlgHom_mul, inv_mul_cancel, pluckerPermAlgHom_one])

/-- Definitional equation for `Module.Grassmannian.pluckerPermAlgEquiv`. -/
theorem pluckerPermAlgEquiv_def (σ : Equiv.Perm ι) :
    pluckerPermAlgEquiv (R := R) (d := d) σ =
      AlgEquiv.ofAlgHom (pluckerPermAlgHom σ) (pluckerPermAlgHom σ⁻¹)
        (by rw [← pluckerPermAlgHom_mul, mul_inv_cancel, pluckerPermAlgHom_one])
        (by rw [← pluckerPermAlgHom_mul, inv_mul_cancel, pluckerPermAlgHom_one]) := rfl

/-- Applying `Module.Grassmannian.pluckerPermAlgEquiv` agrees with `pluckerPermAlgHom`. -/
@[simp, grind =]
theorem pluckerPermAlgEquiv_apply (σ : Equiv.Perm ι)
    (f : MvPolynomial (Set.powersetCard ι d) R) :
    pluckerPermAlgEquiv (R := R) σ f = pluckerPermAlgHom (R := R) σ f := rfl

/-- The inverse of `pluckerPermAlgEquiv σ` applies `pluckerPermAlgHom σ⁻¹`. -/
@[simp, grind =]
theorem pluckerPermAlgEquiv_symm_apply (σ : Equiv.Perm ι)
    (f : MvPolynomial (Set.powersetCard ι d) R) :
    (pluckerPermAlgEquiv (R := R) σ).symm f = pluckerPermAlgHom (R := R) σ⁻¹ f := rfl

/-- Identity law for `Module.Grassmannian.pluckerPermAlgEquiv`. -/
@[simp, grind =]
theorem pluckerPermAlgEquiv_one :
    pluckerPermAlgEquiv (R := R) (d := d) (1 : Equiv.Perm ι) = AlgEquiv.refl := by
  refine AlgEquiv.ext fun f ↦ ?_
  simp [pluckerPermAlgHom_one]

/-- Multiplication law for `Module.Grassmannian.pluckerPermAlgEquiv`:
`pluckerPermAlgEquiv (σ * τ) = (pluckerPermAlgEquiv τ).trans (pluckerPermAlgEquiv σ)`. -/
theorem pluckerPermAlgEquiv_mul (σ τ : Equiv.Perm ι) :
    pluckerPermAlgEquiv (R := R) (d := d) (σ * τ) =
      (pluckerPermAlgEquiv (R := R) (d := d) τ).trans
        (pluckerPermAlgEquiv (R := R) (d := d) σ) := by
  refine AlgEquiv.ext fun f ↦ ?_
  simp [pluckerPermAlgHom_mul]

/-- `Module.Grassmannian.pluckerPermAlgHom` preserves homogeneous degree. -/
theorem isHomogeneous_pluckerPermAlgHom {n : ℕ} (σ : Equiv.Perm ι)
    {f : MvPolynomial (Set.powersetCard ι d) R} (hf : f.IsHomogeneous n) :
    (pluckerPermAlgHom σ f).IsHomogeneous n := by
  rw [pluckerPermAlgHom_def]
  have hg : ∀ I : Set.powersetCard ι d,
      ((Set.powersetCard.permSign σ I : ℤ) • MvPolynomial.X (σ • I) :
        MvPolynomial (Set.powersetCard ι d) R).IsHomogeneous 1 := fun I ↦ by
    rw [← pluckerPermAlgHom_X, pluckerPermAlgHom_X_eq_signedPluckerVar]
    exact isHomogeneous_signedPluckerVar R _
  simpa only [one_mul] using hf.aeval _ hg

/-- Equivariance of `Module.Grassmannian.signedPluckerVar` under `pluckerPermAlgHom`:
`pluckerPermAlgHom σ (signedPluckerVar R f) = signedPluckerVar R (⇑σ ∘ f)`. -/
@[simp, grind =]
theorem pluckerPermAlgHom_signedPluckerVar (σ : Equiv.Perm ι) (f : Fin d → ι) :
    pluckerPermAlgHom σ (signedPluckerVar R f) = signedPluckerVar R (⇑σ ∘ f) := by
  by_cases hf : Function.Injective f
  · let I := Set.powersetCard.ofFinEmb d ι ⟨f, hf⟩
    let π := pluckerSortingPerm hf
    have hf_eq : f = ⇑(Set.powersetCard.ofFinEmbEquiv.symm I) ∘ ⇑π :=
      (ofFinEmbEquiv_symm_comp_pluckerSortingPerm hf).symm
    have hcomp : ⇑σ ∘ f = (⇑σ ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I)) ∘ ⇑π := by
      rw [hf_eq, Function.comp_assoc]
    rw [signedPluckerVar_eq_sign_smul_X R hf_eq, map_zsmul,
      pluckerPermAlgHom_X_eq_signedPluckerVar, hcomp, signedPluckerVar_comp_perm]
  · have hσf : ¬Function.Injective (⇑σ ∘ f) := fun h ↦
      hf fun i j hij ↦ h (congrArg σ hij)
    rw [signedPluckerVar_of_not_injective R hf, map_zero, signedPluckerVar_of_not_injective R hσf]

end PluckerPermAction

end Module.Grassmannian

namespace Matrix

section PermEquivariance

variable {d : ℕ} {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

/-- Column-reindexing equivariance of `Matrix.pluckerMinor` along
`Set.powersetCard.ofFinEmbEquiv.symm`: permuting ambient columns by `σ : Equiv.Perm ι` multiplies
the `(σ • I)`-th Plücker minor by `Set.powersetCard.permSign σ I`. -/
theorem pluckerMinor_submatrix_perm_ofFinEmbEquiv_symm (A : Matrix (Fin d) ι R)
    (σ : Equiv.Perm ι) (I : Set.powersetCard ι d) :
    (A.submatrix id σ).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) =
      (Set.powersetCard.permSign σ I : ℤ) *
        A.pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm (σ • I)) := by
  have hsub : (A.submatrix id σ).pluckerMinor (Set.powersetCard.ofFinEmbEquiv.symm I) =
      A.pluckerMinor (⇑σ ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm I)) := rfl
  rw [hsub, ← Set.powersetCard.ofFinEmbEquiv_symm_smul_comp_pluckerSortingPerm σ I,
    pluckerMinor_comp_perm, Set.powersetCard.permSign_def]

/-- Column-reindexing equivariance of `Matrix.pluckerEval`:
`(A.submatrix id σ).pluckerEval = A.pluckerEval.comp (Module.Grassmannian.pluckerPermAlgHom σ)`. -/
theorem pluckerEval_submatrix_perm (A : Matrix (Fin d) ι R) (σ : Equiv.Perm ι) :
    (A.submatrix id σ).pluckerEval =
      A.pluckerEval.comp (Module.Grassmannian.pluckerPermAlgHom σ) := by
  refine MvPolynomial.algHom_ext fun I ↦ ?_
  rw [AlgHom.comp_apply, Module.Grassmannian.pluckerPermAlgHom_X, map_zsmul,
    pluckerEval_X_eq_pluckerMinor, pluckerEval_X_eq_pluckerMinor,
    pluckerMinor_submatrix_perm_ofFinEmbEquiv_symm, zsmul_eq_mul]

end PermEquivariance

end Matrix

namespace Module.Grassmannian

section PluckerIdealPermInvariance

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

/-- Equivariance of `Module.Grassmannian.pluckerQuadric` under `pluckerPermAlgHom`:
`pluckerPermAlgHom σ (pluckerQuadric R S T) = pluckerQuadric R (⇑σ ∘ S) (⇑σ ∘ T)`. -/
@[simp, grind =]
theorem pluckerPermAlgHom_pluckerQuadric {m : ℕ} (σ : Equiv.Perm ι)
    (S : Fin m → ι) (T : Fin (m + 2) → ι) :
    pluckerPermAlgHom σ (pluckerQuadric R S T) = pluckerQuadric R (⇑σ ∘ S) (⇑σ ∘ T) := by
  rw [pluckerQuadric_def, pluckerQuadric_def, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, pluckerPermAlgHom_signedPluckerVar,
    pluckerPermAlgHom_signedPluckerVar]
  have hsnoc : ⇑σ ∘ Fin.snoc S (T r) = Fin.snoc (⇑σ ∘ S) ((⇑σ ∘ T) r) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [hsnoc, Function.comp_assoc]

/-- `Module.Grassmannian.pluckerPermAlgHom` maps `pluckerIdeal R ι m` into itself. -/
theorem pluckerIdeal_map_pluckerPermAlgHom_le {m : ℕ} (σ : Equiv.Perm ι) :
    (pluckerIdeal R ι m).map (pluckerPermAlgHom σ).toRingHom ≤ pluckerIdeal R ι m := by
  rw [Ideal.map_le_iff_le_comap, pluckerIdeal_le_iff]
  intro S T
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pluckerPermAlgHom_pluckerQuadric]
  exact pluckerQuadric_mem_pluckerIdeal (⇑σ ∘ S) (⇑σ ∘ T)

/-- Invariance of `Module.Grassmannian.pluckerIdeal` under `pluckerPermAlgEquiv`. -/
@[simp]
theorem pluckerIdeal_map_pluckerPermAlgEquiv {m : ℕ} (σ : Equiv.Perm ι) :
    (pluckerIdeal R ι m).map
        (↑(pluckerPermAlgEquiv (R := R) (d := m + 1) σ) :
          MvPolynomial (Set.powersetCard ι (m + 1)) R →+*
            MvPolynomial (Set.powersetCard ι (m + 1)) R) =
      pluckerIdeal R ι m := by
  refine le_antisymm (pluckerIdeal_map_pluckerPermAlgHom_le σ) fun f hf ↦ ?_
  rw [← (pluckerPermAlgEquiv σ).apply_symm_apply f]
  exact Ideal.mem_map_of_mem _
    (pluckerIdeal_map_pluckerPermAlgHom_le σ⁻¹ (Ideal.mem_map_of_mem _ hf))

/-- `Module.Grassmannian.pluckerPermAlgHom` maps `pluckerIdealOfRank R ι d` into itself. -/
theorem pluckerIdealOfRank_map_pluckerPermAlgHom_le {d : ℕ} (σ : Equiv.Perm ι) :
    (pluckerIdealOfRank R ι d).map (pluckerPermAlgHom σ).toRingHom ≤
      pluckerIdealOfRank R ι d := by
  cases d with
  | zero => rw [pluckerIdealOfRank_zero, Ideal.map_bot]
  | succ m =>
    rw [pluckerIdealOfRank_succ]
    exact pluckerIdeal_map_pluckerPermAlgHom_le σ

/-- Invariance of `Module.Grassmannian.pluckerIdealOfRank` under `pluckerPermAlgEquiv`. -/
@[simp]
theorem pluckerIdealOfRank_map_pluckerPermAlgEquiv {d : ℕ} (σ : Equiv.Perm ι) :
    (pluckerIdealOfRank R ι d).map
        (↑(pluckerPermAlgEquiv (R := R) (d := d) σ) :
          MvPolynomial (Set.powersetCard ι d) R →+* MvPolynomial (Set.powersetCard ι d) R) =
      pluckerIdealOfRank R ι d := by
  refine le_antisymm (pluckerIdealOfRank_map_pluckerPermAlgHom_le σ) fun f hf ↦ ?_
  rw [← (pluckerPermAlgEquiv σ).apply_symm_apply f]
  exact Ideal.mem_map_of_mem _
    (pluckerIdealOfRank_map_pluckerPermAlgHom_le σ⁻¹ (Ideal.mem_map_of_mem _ hf))

/-- Membership in `Module.Grassmannian.pluckerIdeal` is invariant under `pluckerPermAlgHom`. -/
@[simp, grind =]
theorem mem_pluckerIdeal_pluckerPermAlgHom_iff {m : ℕ} (σ : Equiv.Perm ι)
    (f : MvPolynomial (Set.powersetCard ι (m + 1)) R) :
    pluckerPermAlgHom σ f ∈ pluckerIdeal R ι m ↔ f ∈ pluckerIdeal R ι m := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ pluckerIdeal_map_pluckerPermAlgHom_le σ (Ideal.mem_map_of_mem _ hf)⟩
  rw [← (pluckerPermAlgEquiv σ).symm_apply_apply f]
  exact pluckerIdeal_map_pluckerPermAlgHom_le σ⁻¹ (Ideal.mem_map_of_mem _ hf)

/-- Membership in `Module.Grassmannian.pluckerIdealOfRank` is invariant under
`pluckerPermAlgHom`. -/
@[simp, grind =]
theorem mem_pluckerIdealOfRank_pluckerPermAlgHom_iff {d : ℕ} (σ : Equiv.Perm ι)
    (f : MvPolynomial (Set.powersetCard ι d) R) :
    pluckerPermAlgHom σ f ∈ pluckerIdealOfRank R ι d ↔ f ∈ pluckerIdealOfRank R ι d := by
  refine ⟨fun hf ↦ ?_,
    fun hf ↦ pluckerIdealOfRank_map_pluckerPermAlgHom_le σ (Ideal.mem_map_of_mem _ hf)⟩
  rw [← (pluckerPermAlgEquiv σ).symm_apply_apply f]
  exact pluckerIdealOfRank_map_pluckerPermAlgHom_le σ⁻¹ (Ideal.mem_map_of_mem _ hf)

/-- Descended signed `Equiv.Perm ι` action `R`-algebra automorphism on
`Module.Grassmannian.PluckerCoordRing R ι d`. -/
noncomputable def pluckerCoordPermAlgEquiv {d : ℕ} (σ : Equiv.Perm ι) :
    PluckerCoordRing R ι d ≃ₐ[R] PluckerCoordRing R ι d :=
  Ideal.quotientEquivAlg (pluckerIdealOfRank R ι d) (pluckerIdealOfRank R ι d)
    (pluckerPermAlgEquiv σ) (pluckerIdealOfRank_map_pluckerPermAlgEquiv σ).symm

/-- Definitional equation for `Module.Grassmannian.pluckerCoordPermAlgEquiv`. -/
theorem pluckerCoordPermAlgEquiv_def {d : ℕ} (σ : Equiv.Perm ι) :
    pluckerCoordPermAlgEquiv (R := R) (d := d) σ =
      Ideal.quotientEquivAlg (pluckerIdealOfRank R ι d) (pluckerIdealOfRank R ι d)
        (pluckerPermAlgEquiv σ) (pluckerIdealOfRank_map_pluckerPermAlgEquiv σ).symm := rfl

/-- Action of `Module.Grassmannian.pluckerCoordPermAlgEquiv` on quotient cosets. -/
@[simp, grind =]
theorem pluckerCoordPermAlgEquiv_mk {d : ℕ} (σ : Equiv.Perm ι)
    (f : MvPolynomial (Set.powersetCard ι d) R) :
    pluckerCoordPermAlgEquiv σ (Ideal.Quotient.mk (pluckerIdealOfRank R ι d) f) =
      Ideal.Quotient.mk (pluckerIdealOfRank R ι d) (pluckerPermAlgHom σ f) := rfl

/-- Identity law for `Module.Grassmannian.pluckerCoordPermAlgEquiv`. -/
@[simp, grind =]
theorem pluckerCoordPermAlgEquiv_one {d : ℕ} :
    pluckerCoordPermAlgEquiv (R := R) (d := d) (1 : Equiv.Perm ι) = AlgEquiv.refl := by
  refine AlgEquiv.ext ?_
  rintro ⟨f⟩
  exact congrArg (Ideal.Quotient.mk _) (by simp)

/-- Multiplication law for `Module.Grassmannian.pluckerCoordPermAlgEquiv`:
`pluckerCoordPermAlgEquiv (σ * τ) =
(pluckerCoordPermAlgEquiv τ).trans (pluckerCoordPermAlgEquiv σ)`. -/
theorem pluckerCoordPermAlgEquiv_mul {d : ℕ} (σ τ : Equiv.Perm ι) :
    pluckerCoordPermAlgEquiv (R := R) (d := d) (σ * τ) =
      (pluckerCoordPermAlgEquiv (R := R) (d := d) τ).trans
        (pluckerCoordPermAlgEquiv (R := R) (d := d) σ) := by
  refine AlgEquiv.ext ?_
  rintro ⟨f⟩
  exact congrArg (Ideal.Quotient.mk _) (by simp [pluckerPermAlgHom_mul])

end PluckerIdealPermInvariance

end Module.Grassmannian

/-! ### Concrete `[Nontrivial]` witnesses for `Matrix.InPluckerChart` and `permSign` -/

namespace Matrix

/-- Concrete `2 × 4` integer witness demonstrating both positive and negative chart membership for
`Matrix.InPluckerChart` on a single full-rank matrix over `ℤ`: its `{0, 1}` Plücker minor is `1`
(a unit in `ℤ`), whereas its `{0, 2}` Plücker minor is `5` (nonzero, hence in the `{0, 2}` chart
over `ℚ`, but not a unit in `ℤ`). -/
theorem exists_inPluckerChart_and_not_inPluckerChart_int :
    ∃ A : Matrix (Fin 2) (Fin 4) ℤ,
      A.InPluckerChart ![0, 1] ∧
        A.pluckerMinor ![0, 2] ≠ 0 ∧
        ¬A.InPluckerChart ![0, 2] := by
  let A : Matrix (Fin 2) (Fin 4) ℤ := Matrix.of fun
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 4
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 5 | 1, 3 => 6
  have h01 : A.pluckerMinor ![0, 1] = 1 := by
    rw [pluckerMinor_def, det_fin_two]
    decide
  have h02 : A.pluckerMinor ![0, 2] = 5 := by
    rw [pluckerMinor_def, det_fin_two]
    decide
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [inPluckerChart_iff, h01]
    exact isUnit_one
  · rw [h02]
    decide
  · rw [inPluckerChart_iff, h02, Int.isUnit_iff]
    decide

end Matrix

namespace Set.powersetCard

/-- Concrete witness on `Set.powersetCard (Fin 4) 2` exhibiting nontrivial permutations
`σ₁, σ₂ : Equiv.Perm (Fin 4)` with `σ₁ ≠ 1`, `permSign σ₁ I = 1`, and `permSign σ₂ I = -1`. -/
theorem exists_permSign_eq_one_and_neg_one :
    ∃ (I : Set.powersetCard (Fin 4) 2) (σ₁ σ₂ : Equiv.Perm (Fin 4)),
      σ₁ ≠ 1 ∧ permSign σ₁ I = 1 ∧ permSign σ₂ I = -1 := by
  let e₀₁ : Fin 2 ↪o Fin 4 := Fin.castLEOrderEmb (by decide : 2 ≤ 4)
  let I₀₁ : Set.powersetCard (Fin 4) 2 := ofFinEmbEquiv e₀₁
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hσ₁_ne : σ₁ ≠ 1 := by decide
  have hpos : permSign σ₁ I₀₁ = 1 := by
    have hcomp :
        ⇑σ₁ ∘ ⇑(ofFinEmbEquiv.symm I₀₁) =
          ⇑(ofFinEmbEquiv.symm I₀₁) ∘ ⇑(1 : Equiv.Perm (Fin 2)) := by
      rw [Equiv.symm_apply_apply]
      funext i
      fin_cases i <;> decide
    rw [permSign_eq_sign_of_comp_eq hcomp, Equiv.Perm.sign_one]
  have hneg : permSign σ₂ I₀₁ = -1 := by
    have hcomp :
        ⇑σ₂ ∘ ⇑(ofFinEmbEquiv.symm I₀₁) =
          ⇑(ofFinEmbEquiv.symm I₀₁) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
      rw [Equiv.symm_apply_apply]
      funext i
      fin_cases i <;> decide
    rw [permSign_eq_sign_of_comp_eq hcomp, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  exact ⟨I₀₁, σ₁, σ₂, hσ₁_ne, hpos, hneg⟩

end Set.powersetCard
