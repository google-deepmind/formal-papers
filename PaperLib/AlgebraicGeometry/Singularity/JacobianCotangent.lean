module

public import PaperLib.AlgebraicGeometry.RegularLocus.Basic
public import PaperLib.RingTheory.Jacobian.Smoothness

import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Polynomial Jacobian Cotangent Spaces, Hypersurface Pencils, and Row and Koszul Syzygies

This module develops the polynomial Jacobian matrix `PaperLib.MvPolynomial.jacobianMatrix`, its
specialization `MvPolynomial.jacobianMatrixOver` over `MvPolynomial σ K`-algebras, the Kähler
presentation of `MvPolynomial.JacobianCotangentSpace`, linear duality with
`MvPolynomial.zariskiTangentSubspace`, the cotangent defect `MvPolynomial.cotangentDefect`,
`MvPolynomial.IsJacobianSmoothOfDim`, the closed subscheme `MvPolynomial.affineZeroScheme`,
hypersurface pencil singularities, matrix row syzygies over integral domains, and ternary Koszul
Jacobian syzygies with Saito's `2 × 2` Koszul minor identity.

## Main declarations

- `PaperLib.MvPolynomial.jacobianMatrix`, `MvPolynomial.jacobianMatrixOver`,
  `MvPolynomial.jacobianCotangentSubmodule`, `MvPolynomial.JacobianCotangentSpace`,
  `MvPolynomial.kaehlerBaseChangeBasis`, `MvPolynomial.kaehlerBaseChangeEquiv`,
  `MvPolynomial.kaehlerJacobianSubmodule`, `MvPolynomial.kaehlerJacobianQuotientEquiv`,
  `MvPolynomial.jacobianCotangentDualEquivKer`,
  `MvPolynomial.jacobianCotangentDualEquivZariskiTangentSubspace`.
- `MvPolynomial.finrank_jacobianCotangentSpace_add_rank`, `MvPolynomial.cotangentDefect`,
  `MvPolynomial.IsJacobianSmoothOfDim`, `MvPolynomial.affineZeroScheme`,
  `MvPolynomial.affineZeroSchemeι`, `MvPolynomial.coordHyperplaneQuotientAlgEquiv`,
  `MvPolynomial.coordHyperplaneSchemeIso`.
- `MvPolynomial.pencilBaseLocus`, `MvPolynomial.pencilPoint`, `MvPolynomial.pencilTotalPoly`,
  `MvPolynomial.pencilTotalSpace`, `MvPolynomial.IsPencilSingularPoint`,
  `MvPolynomial.isPencilSingularPoint_iff_mem_baseLocus_and_pderiv`.
- `Matrix.rowSyzygySubmodule`, `Matrix.rowSyzygyMap`, `Matrix.isLocalizedModule_rowSyzygyMap`,
  `Matrix.finrank_rowSyzygySubmodule_add_rank`,
  `Matrix.finrank_rowSyzygySubmodule_add_rank_fractionRing`.
- `MvPolynomial.jacobianLinearMap`, `MvPolynomial.jacobianSyzygySubmodule`,
  `MvPolynomial.koszulJacobianSyzygy`, `MvPolynomial.sum_koszulJacobianSyzygy_mul_pderiv`,
  `MvPolynomial.sum_pderiv_smul_koszulJacobianSyzygy`, `MvPolynomial.koszul_minor_mul_eq_pderiv_sq`.

## References

* Mario DeFranco, *On the Jacobian Conjecture and ideal membership for degree $d$-linear maps*,
  arXiv:2111.03771 (2021) (source licensed under CC BY 4.0).
-/

public section
open scoped TensorProduct nonZeroDivisors
open _root_.AlgebraicGeometry CategoryTheory Matrix

section JacobianCotangentPresentation
namespace MvPolynomial
variable {K σ ι : Type*} [CommRing K]
/-- The polynomial Jacobian matrix `J(f) : Matrix ι σ (MvPolynomial σ K)` of a polynomial family
`f : ι → MvPolynomial σ K`, with `(i, j)`-entry `pderiv j (f i)`. -/
@[expose]
noncomputable def _root_.PaperLib.MvPolynomial.jacobianMatrix (f : ι
  → MvPolynomial σ K) : Matrix ι σ (MvPolynomial σ K) :=
  Matrix.of fun i j ↦ pderiv j (f i)

/-- Definitional expansion of `PaperLib.MvPolynomial.jacobianMatrix`. -/
theorem jacobianMatrix_def (f : ι → MvPolynomial σ K) :
    PaperLib.MvPolynomial.jacobianMatrix f = Matrix.of fun i j ↦ pderiv j (f i) := rfl

/-- The `(i, j)`-entry of `MvPolynomial.jacobianMatrix f` is `pderiv j (f i)`. -/
@[simp, grind =] theorem jacobianMatrix_apply (f : ι → MvPolynomial σ K) (i : ι) (j : σ) :
    PaperLib.MvPolynomial.jacobianMatrix f i j = pderiv j (f i) := rfl

/-- The Jacobian matrix of the zero polynomial family is the zero matrix. -/
@[simp]
theorem jacobianMatrix_zero : PaperLib.MvPolynomial.jacobianMatrix (0 : ι → MvPolynomial σ K) = 0 :=
  by ext i j; simp

/-- The Jacobian matrix of the coordinate variable family `X : σ → MvPolynomial σ K` is the
identity matrix. -/
@[simp] theorem jacobianMatrix_X [DecidableEq σ] :
    PaperLib.MvPolynomial.jacobianMatrix (X : σ → MvPolynomial σ K) = 1 := by
  ext i j; simp [pderiv_X, Matrix.one_apply, Pi.single_apply]

/-- Specialization `J_L(f) : Matrix ι σ L` of `MvPolynomial.jacobianMatrix f` along the structure
homomorphism `algebraMap (MvPolynomial σ K) L` into a commutative `MvPolynomial σ K`-algebra `L`. -/
@[expose]
noncomputable def jacobianMatrixOver (L : Type*) [CommRing L] [Algebra (MvPolynomial σ K) L]
    (f : ι → MvPolynomial σ K) : Matrix ι σ L :=
  (PaperLib.MvPolynomial.jacobianMatrix f).map (algebraMap (MvPolynomial σ K) L)

/-- Definitional expansion of `MvPolynomial.jacobianMatrixOver`. -/
theorem jacobianMatrixOver_def (L : Type*) [CommRing L] [Algebra (MvPolynomial σ K) L]
    (f : ι → MvPolynomial σ K) :
    jacobianMatrixOver L f = (PaperLib.MvPolynomial.jacobianMatrix f).map (algebraMap
      (MvPolynomial σ K) L) := rfl

/-- The `(i, j)`-entry of `MvPolynomial.jacobianMatrixOver L f` is the image of `pderiv j (f i)`
in `L`. -/
@[simp, grind =]
theorem jacobianMatrixOver_apply (L : Type*) [CommRing L] [Algebra (MvPolynomial σ K) L]
    (f : ι → MvPolynomial σ K) (i : ι) (j : σ) :
    jacobianMatrixOver L f i j = algebraMap (MvPolynomial σ K) L (pderiv j (f i)) := rfl

/-- The specialized Jacobian matrix of the zero polynomial family is the zero matrix. -/
@[simp] theorem jacobianMatrixOver_zero (L : Type*) [CommRing L] [Algebra (MvPolynomial σ K) L] :
    jacobianMatrixOver L (0 : ι → MvPolynomial σ K) = 0 := by ext i j; simp

/-- The specialized Jacobian matrix of the coordinate variable family `X : σ → MvPolynomial σ K` is
the identity matrix over `L`. -/
@[simp] theorem jacobianMatrixOver_X [DecidableEq σ] (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] :
    jacobianMatrixOver L (X : σ → MvPolynomial σ K) = 1 := by
  rw [jacobianMatrixOver_def, jacobianMatrix_X, Matrix.map_one _ (map_zero _) (map_one _)]

/-- Tower functoriality of `MvPolynomial.jacobianMatrixOver` along `algebraMap L L'` for a scalar
tower `[IsScalarTower (MvPolynomial σ K) L L']`. -/
theorem map_jacobianMatrixOver {L L' : Type*} [CommRing L] [CommRing L']
    [Algebra (MvPolynomial σ K) L] [Algebra (MvPolynomial σ K) L'] [Algebra L L']
    [IsScalarTower (MvPolynomial σ K) L L'] (f : ι → MvPolynomial σ K) :
    (jacobianMatrixOver L f).map (algebraMap L L') = jacobianMatrixOver L' f := by
  ext i j; simp [← IsScalarTower.algebraMap_apply (MvPolynomial σ K) L L']

/-- Entrywise evaluation of `MvPolynomial.jacobianMatrix f` at `x : σ → K` coincides with
`TauCeti.jacobiMatrixAt f x`. -/
theorem map_eval_jacobianMatrix (f : ι → MvPolynomial σ K) (x : σ → K) :
    (PaperLib.MvPolynomial.jacobianMatrix f).map (eval x) = TauCeti.jacobiMatrixAt f x := by
      ext i j; simp

/-- When `K` carries an `MvPolynomial σ K`-algebra structure whose `algebraMap` equals `eval x`,
`MvPolynomial.jacobianMatrixOver K f` coincides with `TauCeti.jacobiMatrixAt f x`. -/
theorem jacobianMatrixOver_eq_jacobiMatrixAt [Algebra (MvPolynomial σ K) K] {x : σ → K}
    (hx : algebraMap (MvPolynomial σ K) K = eval x) (f : ι → MvPolynomial σ K) :
    jacobianMatrixOver K f = TauCeti.jacobiMatrixAt f x := by ext i j; simp [hx]

/-- When `K` acts via `eval x`, the kernel of `(jacobianMatrixOver K f).mulVecLin` coincides with
`MvPolynomial.zariskiTangentSubspace f x`. -/
theorem ker_jacobianMatrixOver_eq_zariskiTangentSubspace [Fintype σ]
    [Algebra (MvPolynomial σ K) K] {x : σ → K}
    (hx : algebraMap (MvPolynomial σ K) K = eval x) (f : ι → MvPolynomial σ K) :
    LinearMap.ker (jacobianMatrixOver K f).mulVecLin = zariskiTangentSubspace f x := by
  ext v; simp [jacobianMatrixOver_eq_jacobiMatrixAt hx f]

section CotangentModule
variable [Fintype ι]
/-- The Jacobian cotangent submodule `im(J_L(f)ᵀ) ≤ (σ → L)` spanned by the rows of
`jacobianMatrixOver L f`, defined as `LinearMap.range (jacobianMatrixOver L f).vecMulLinear`. -/
@[expose] noncomputable def jacobianCotangentSubmodule (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) : Submodule L (σ → L) :=
  LinearMap.range (jacobianMatrixOver L f).vecMulLinear

/-- Definitional expansion of `MvPolynomial.jacobianCotangentSubmodule`. -/
theorem jacobianCotangentSubmodule_def (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) :
    jacobianCotangentSubmodule L f = LinearMap.range (jacobianMatrixOver L f).vecMulLinear := rfl

/-- Equivalent transpose-column-map description of `MvPolynomial.jacobianCotangentSubmodule`. -/
theorem jacobianCotangentSubmodule_eq_range_transpose_mulVecLin (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) :
    jacobianCotangentSubmodule L f =
      LinearMap.range (jacobianMatrixOver L f).transpose.mulVecLin := by
  ext v; simp [jacobianCotangentSubmodule_def]

/-- Membership characterization for `MvPolynomial.jacobianCotangentSubmodule`: `v` lies in the
submodule iff `v = (jacobianMatrixOver L f).vecMul u` for some `u : ι → L`. -/
@[grind =] theorem mem_jacobianCotangentSubmodule_iff {L : Type*} [CommRing L]
    [Algebra (MvPolynomial σ K) L] {f : ι → MvPolynomial σ K} {v : σ → L} :
    v ∈ jacobianCotangentSubmodule L f ↔
      ∃ u : ι → L, (jacobianMatrixOver L f).vecMul u = v := Iff.rfl

/-- Every row of `jacobianMatrixOver L f` belongs to `jacobianCotangentSubmodule L f`. -/
theorem row_mem_jacobianCotangentSubmodule (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) (i : ι) :
    jacobianMatrixOver L f i ∈ jacobianCotangentSubmodule L f := by
  classical exact ⟨Pi.single i 1, by ext j; simp⟩

/-- If each `f i` maps to `0` in `L`, then for every `g ∈ Ideal.span (Set.range f)` the specialized
gradient `fun j ↦ algebraMap _ L (pderiv j g)` belongs to `jacobianCotangentSubmodule L f`. -/
theorem pderiv_mem_jacobianCotangentSubmodule_of_mem_span (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K)
    (hI : ∀ i, algebraMap (MvPolynomial σ K) L (f i) = 0)
    {g : MvPolynomial σ K} (hg : g ∈ Ideal.span (Set.range f)) :
    (fun j ↦ algebraMap (MvPolynomial σ K) L (pderiv j g)) ∈
      jacobianCotangentSubmodule L f := by
  have hker : Ideal.span (Set.range f) ≤ RingHom.ker (algebraMap (MvPolynomial σ K) L) := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hI i
  induction hg using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨i, rfl⟩; exact row_mem_jacobianCotangentSubmodule L f i
  | zero => convert Submodule.zero_mem (jacobianCotangentSubmodule L f) with j; simp
  | add x y _ _ ihx ihy =>
    convert Submodule.add_mem (jacobianCotangentSubmodule L f) ihx ihy with j; simp
  | smul a x hx ihx =>
    have hx0 : algebraMap (MvPolynomial σ K) L x = 0 := hker hx
    convert Submodule.smul_mem (jacobianCotangentSubmodule L f)
      (algebraMap (MvPolynomial σ K) L a) ihx with j
    simp [smul_eq_mul, hx0]

/-- The Jacobian cotangent space `Cot_L(f) := (σ → L) ⧸ jacobianCotangentSubmodule L f` of `f`
over a commutative `MvPolynomial σ K`-algebra `L`. -/
noncomputable abbrev JacobianCotangentSpace (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) : Type _ :=
  (σ → L) ⧸ jacobianCotangentSubmodule L f
end CotangentModule

section KaehlerAndDuality
/-- The `L`-basis `j ↦ 1 ⊗ₜ D K (MvPolynomial σ K) (X j)` of the base-changed Kähler differential
module `L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]`. -/
@[expose] noncomputable def kaehlerBaseChangeBasis (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] :
    Module.Basis σ L (L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]) :=
  (KaehlerDifferential.mvPolynomialBasis K σ).baseChange L

/-- Definitional expansion of `MvPolynomial.kaehlerBaseChangeBasis`. -/
theorem kaehlerBaseChangeBasis_def (L : Type*) [CommRing L] [Algebra (MvPolynomial σ K) L] :
    kaehlerBaseChangeBasis (K := K) (σ := σ) L =
      (KaehlerDifferential.mvPolynomialBasis K σ).baseChange L := rfl

/-- The `j`-th element of `MvPolynomial.kaehlerBaseChangeBasis L` is
`1 ⊗ₜ KaehlerDifferential.D K (MvPolynomial σ K) (X j)`. -/
@[simp, grind =] theorem kaehlerBaseChangeBasis_apply (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (j : σ) :
    kaehlerBaseChangeBasis (K := K) (σ := σ) L j =
      (1 : L) ⊗ₜ[MvPolynomial σ K] KaehlerDifferential.D K (MvPolynomial σ K) (X j) := by
  simp [kaehlerBaseChangeBasis_def]
variable [Fintype σ]
/-- Canonical `L`-linear coordinate isomorphism
`(L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]) ≃ₗ[L] (σ → L)` induced by
`MvPolynomial.kaehlerBaseChangeBasis`. -/
@[expose] noncomputable def kaehlerBaseChangeEquiv (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] :
    (L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]) ≃ₗ[L] (σ → L) :=
  (kaehlerBaseChangeBasis (K := K) (σ := σ) L).equivFun

/-- Definitional expansion of `MvPolynomial.kaehlerBaseChangeEquiv`. -/
theorem kaehlerBaseChangeEquiv_def (L : Type*) [CommRing L] [Algebra (MvPolynomial σ K) L] :
    kaehlerBaseChangeEquiv (K := K) (σ := σ) L =
      (kaehlerBaseChangeBasis (K := K) (σ := σ) L).equivFun := rfl

/-- Coordinate action of `MvPolynomial.kaehlerBaseChangeEquiv L` on a pure tensor
`c ⊗ₜ D K (MvPolynomial σ K) g`. -/
@[simp, grind =] theorem kaehlerBaseChangeEquiv_tmul_D (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (c : L) (g : MvPolynomial σ K) (j : σ) :
    kaehlerBaseChangeEquiv L (c ⊗ₜ[MvPolynomial σ K]
        KaehlerDifferential.D K (MvPolynomial σ K) g) j =
      c * algebraMap (MvPolynomial σ K) L (pderiv j g) := by
  simp [kaehlerBaseChangeEquiv_def, kaehlerBaseChangeBasis_def, Algebra.smul_def, mul_comm]

/-- Under `kaehlerBaseChangeEquiv L`, `1 ⊗ₜ D(f i)` maps to the `i`-th row of
`jacobianMatrixOver L f`. -/
theorem kaehlerBaseChangeEquiv_one_tmul_D (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) (i : ι) :
    kaehlerBaseChangeEquiv L
        ((1 : L) ⊗ₜ[MvPolynomial σ K] KaehlerDifferential.D K (MvPolynomial σ K) (f i)) =
      jacobianMatrixOver L f i := by ext j; simp

/-- Formula for `(MvPolynomial.kaehlerBaseChangeEquiv L).symm` on a coordinate tuple `v : σ → L`. -/
@[simp, grind =] theorem kaehlerBaseChangeEquiv_symm_apply (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (v : σ → L) :
    (kaehlerBaseChangeEquiv (K := K) L).symm v =
      ∑ j : σ, v j ⊗ₜ[MvPolynomial σ K] KaehlerDifferential.D K (MvPolynomial σ K) (X j) := by
  rw [kaehlerBaseChangeEquiv_def, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kaehlerBaseChangeBasis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
variable [Fintype ι]
/-- The Kähler Jacobian submodule of `L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]`, defined as the
preimage of `jacobianCotangentSubmodule L f` under `kaehlerBaseChangeEquiv L`. -/
@[expose] noncomputable def kaehlerJacobianSubmodule (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) :
    Submodule L (L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]) :=
  (jacobianCotangentSubmodule L f).comap (kaehlerBaseChangeEquiv L).toLinearMap

/-- Definitional expansion of `MvPolynomial.kaehlerJacobianSubmodule`. -/
theorem kaehlerJacobianSubmodule_def (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) :
    kaehlerJacobianSubmodule L f =
      (jacobianCotangentSubmodule L f).comap (kaehlerBaseChangeEquiv L).toLinearMap := rfl

/-- Membership characterization for `MvPolynomial.kaehlerJacobianSubmodule` via
`MvPolynomial.kaehlerBaseChangeEquiv`. -/
@[simp, grind =] theorem mem_kaehlerJacobianSubmodule_iff {L : Type*} [CommRing L]
    [Algebra (MvPolynomial σ K) L] {f : ι → MvPolynomial σ K}
    {ω : L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]} :
    ω ∈ kaehlerJacobianSubmodule L f ↔
      kaehlerBaseChangeEquiv L ω ∈ jacobianCotangentSubmodule L f := Iff.rfl

/-- `kaehlerJacobianSubmodule L f` equals the `L`-span of `{1 ⊗ₜ D(f i) | i : ι}`. -/
theorem kaehlerJacobianSubmodule_eq_span_one_tmul_D (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) :
    kaehlerJacobianSubmodule L f =
      Submodule.span L (Set.range fun i : ι ↦
        (1 : L) ⊗ₜ[MvPolynomial σ K] KaehlerDifferential.D K (MvPolynomial σ K) (f i)) := by
  apply Submodule.map_injective_of_injective (kaehlerBaseChangeEquiv L).injective
  rw [kaehlerJacobianSubmodule_def, Submodule.map_comap_eq_of_surjective
      (kaehlerBaseChangeEquiv L).surjective, Submodule.map_span, ← Set.range_comp]
  have hfun : ((kaehlerBaseChangeEquiv L).toLinearMap ∘ fun i : ι ↦
      (1 : L) ⊗ₜ[MvPolynomial σ K] KaehlerDifferential.D K (MvPolynomial σ K) (f i)) =
      (jacobianMatrixOver L f).row := by ext i j; simp
  rw [hfun, jacobianCotangentSubmodule_def, _root_.range_vecMulLinear]

/-- Canonical `L`-linear presentation equivalence identifying the quotient of
`L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]` by `kaehlerJacobianSubmodule L f` with
`JacobianCotangentSpace L f`. -/
@[expose] noncomputable def kaehlerJacobianQuotientEquiv (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) :
    ((L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]) ⧸ kaehlerJacobianSubmodule L f) ≃ₗ[L]
      JacobianCotangentSpace L f :=
  Submodule.Quotient.equiv (kaehlerJacobianSubmodule L f) (jacobianCotangentSubmodule L f)
    (kaehlerBaseChangeEquiv L)
    (Submodule.map_comap_eq_of_surjective (kaehlerBaseChangeEquiv L).surjective
      (jacobianCotangentSubmodule L f))

/-- Action of `MvPolynomial.kaehlerJacobianQuotientEquiv` on quotient classes. -/
@[simp, grind =] theorem kaehlerJacobianQuotientEquiv_mk (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K)
    (ω : L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]) :
    kaehlerJacobianQuotientEquiv L f (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk (kaehlerBaseChangeEquiv L ω) := rfl

/-- Action of `(MvPolynomial.kaehlerJacobianQuotientEquiv L f).symm` on quotient classes. -/
@[simp, grind =] theorem kaehlerJacobianQuotientEquiv_symm_mk (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) (v : σ → L) :
    (kaehlerJacobianQuotientEquiv L f).symm (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((kaehlerBaseChangeEquiv L).symm v) := rfl

private noncomputable def piDotDualEquiv (L : Type*) [CommRing L] :
    (σ → L) ≃ₗ[L] Module.Dual L (σ → L) := by classical exact (Pi.basisFun L σ).constr L

private theorem piDotDualEquiv_apply (L : Type*) [CommRing L] (v w : σ → L) :
    piDotDualEquiv L v w = v ⬝ᵥ w := by
  classical simp [piDotDualEquiv, Module.Basis.constr_apply_fintype, dotProduct, mul_comm]

private theorem map_ker_jacobianMatrixOver_eq_dualAnnihilator (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) :
    (LinearMap.ker (jacobianMatrixOver L f).mulVecLin).map (piDotDualEquiv L).toLinearMap =
      (jacobianCotangentSubmodule L f).dualAnnihilator := by
  classical
  ext φ
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨u, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap, piDotDualEquiv_apply, Matrix.vecMulLinear_apply]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    have hv0 : (jacobianMatrixOver L f).mulVec v = 0 := hv
    rw [hv0, dotProduct_zero]
  · intro hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    refine ⟨(piDotDualEquiv L).symm φ, ?_, (piDotDualEquiv L).apply_symm_apply φ⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    have h0 := hφ _ (row_mem_jacobianCotangentSubmodule L f i)
    rw [← (piDotDualEquiv L).apply_symm_apply φ, piDotDualEquiv_apply, dotProduct_comm] at h0
    exact h0

/-- Canonical `L`-linear duality equivalence
`Module.Dual L (JacobianCotangentSpace L f) ≃ₗ[L]`
`LinearMap.ker (jacobianMatrixOver L f).mulVecLin`. -/
noncomputable def jacobianCotangentDualEquivKer (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) :
    Module.Dual L (JacobianCotangentSpace L f) ≃ₗ[L]
      LinearMap.ker (jacobianMatrixOver L f).mulVecLin :=
  (Submodule.dualQuotEquivDualAnnihilator (jacobianCotangentSubmodule L f)).trans
    (((piDotDualEquiv L).ofSubmodules
      (LinearMap.ker (jacobianMatrixOver L f).mulVecLin)
      (jacobianCotangentSubmodule L f).dualAnnihilator
      (map_ker_jacobianMatrixOver_eq_dualAnnihilator L f)).symm)

/-- Evaluation of `(MvPolynomial.jacobianCotangentDualEquivKer L f).symm v` on a quotient class is
the dot product `(v : σ → L) ⬝ᵥ w`. -/
@[simp, grind =] theorem jacobianCotangentDualEquivKer_symm_apply (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K)
    (v : LinearMap.ker (jacobianMatrixOver L f).mulVecLin) (w : σ → L) :
    (jacobianCotangentDualEquivKer L f).symm v (Submodule.Quotient.mk w) =
      (v : σ → L) ⬝ᵥ w := by
  change piDotDualEquiv L (v : σ → L) w = (v : σ → L) ⬝ᵥ w
  exact piDotDualEquiv_apply L (v : σ → L) w

/-- The `j`-th coordinate of `MvPolynomial.jacobianCotangentDualEquivKer L f ψ` is the value of `ψ`
on the `j`-th standard basis quotient class. -/
@[simp, grind =]
theorem jacobianCotangentDualEquivKer_apply [DecidableEq σ] (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K)
    (ψ : Module.Dual L (JacobianCotangentSpace L f)) (j : σ) :
    (jacobianCotangentDualEquivKer L f ψ : σ → L) j =
      ψ (Submodule.Quotient.mk (Pi.single j 1)) := by
  have h := (jacobianCotangentDualEquivKer L f).symm_apply_apply ψ
  have hj := DFunLike.congr_fun h.symm (Submodule.Quotient.mk (Pi.single j 1))
  rw [jacobianCotangentDualEquivKer_symm_apply, dotProduct_single, mul_one] at hj
  exact hj.symm

/-- Canonical `K`-linear duality equivalence between `Module.Dual K (JacobianCotangentSpace K f)`
and `MvPolynomial.zariskiTangentSubspace f x` when `algebraMap (MvPolynomial σ K) K = eval x`. -/
noncomputable def jacobianCotangentDualEquivZariskiTangentSubspace [Algebra (MvPolynomial σ K) K]
    {x : σ → K} (hx : algebraMap (MvPolynomial σ K) K = eval x) (f : ι → MvPolynomial σ K) :
    Module.Dual K (JacobianCotangentSpace K f) ≃ₗ[K] zariskiTangentSubspace f x :=
  (jacobianCotangentDualEquivKer K f).trans
    (LinearEquiv.ofEq _ _ (ker_jacobianMatrixOver_eq_zariskiTangentSubspace hx f))

/-- The `j`-th coordinate of `MvPolynomial.jacobianCotangentDualEquivZariskiTangentSubspace hx f ψ`
is the value of `ψ` on the `j`-th standard basis quotient class. -/
@[simp, grind =] theorem jacobianCotangentDualEquivZariskiTangentSubspace_apply [DecidableEq σ]
    [Algebra (MvPolynomial σ K) K] {x : σ → K}
    (hx : algebraMap (MvPolynomial σ K) K = eval x) (f : ι → MvPolynomial σ K)
    (ψ : Module.Dual K (JacobianCotangentSpace K f)) (j : σ) :
    (jacobianCotangentDualEquivZariskiTangentSubspace hx f ψ : σ → K) j =
      ψ (Submodule.Quotient.mk (Pi.single j 1)) := by
  simp [jacobianCotangentDualEquivZariskiTangentSubspace]

/-- Evaluation of `(MvPolynomial.jacobianCotangentDualEquivZariskiTangentSubspace hx f).symm v` on
a quotient class is the dot product `(v : σ → K) ⬝ᵥ w`. -/
@[simp, grind =]
theorem jacobianCotangentDualEquivZariskiTangentSubspace_symm_apply [Algebra (MvPolynomial σ K) K]
    {x : σ → K} (hx : algebraMap (MvPolynomial σ K) K = eval x) (f : ι → MvPolynomial σ K)
    (v : zariskiTangentSubspace f x) (w : σ → K) :
    (jacobianCotangentDualEquivZariskiTangentSubspace hx f).symm v (Submodule.Quotient.mk w) =
      (v : σ → K) ⬝ᵥ w := by simp [jacobianCotangentDualEquivZariskiTangentSubspace]
end KaehlerAndDuality
end MvPolynomial
end JacobianCotangentPresentation

section CotangentDimensionAndAffineZeroScheme
namespace MvPolynomial
section DefectDefs
variable {K σ ι : Type*} [CommRing K] [Fintype ι]
/-- The integer *cotangent defect*
`δ_cot(L, f, d) := (Module.finrank L (JacobianCotangentSpace L f) : ℤ) - d` of a polynomial family
`f : ι → MvPolynomial σ K` over a field `L` relative to target dimension `d : ℕ`. -/
@[expose] noncomputable def cotangentDefect (L : Type*) [Field L] [Algebra (MvPolynomial σ K) L]
    (f : ι → MvPolynomial σ K) (d : ℕ) : ℤ :=
  (Module.finrank L (JacobianCotangentSpace L f) : ℤ) - (d : ℤ)

/-- Definitional expansion of `MvPolynomial.cotangentDefect`. -/
theorem cotangentDefect_def (L : Type*) [Field L] [Algebra (MvPolynomial σ K) L]
    (f : ι → MvPolynomial σ K) (d : ℕ) :
    cotangentDefect L f d = (Module.finrank L (JacobianCotangentSpace L f) : ℤ) - (d : ℤ) := rfl

/-- Algebra-valued Jacobian smoothness of expected dimension `d : ℕ` over a field `L`:
`Module.finrank L (JacobianCotangentSpace L f) = d`. -/
@[expose] def IsJacobianSmoothOfDim (L : Type*) [Field L] [Algebra (MvPolynomial σ K) L]
    (f : ι → MvPolynomial σ K) (d : ℕ) : Prop := Module.finrank L (JacobianCotangentSpace L f) = d

/-- Definitional characterization of `MvPolynomial.IsJacobianSmoothOfDim`. -/
@[simp, grind =]
theorem isJacobianSmoothOfDim_iff (L : Type*) [Field L] [Algebra (MvPolynomial σ K) L]
    (f : ι → MvPolynomial σ K) (d : ℕ) :
    IsJacobianSmoothOfDim L f d ↔ Module.finrank L (JacobianCotangentSpace L f) = d := Iff.rfl

/-- `IsJacobianSmoothOfDim L f d` holds if and only if `cotangentDefect L f d = 0`. -/
theorem isJacobianSmoothOfDim_iff_cotangentDefect (L : Type*) [Field L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) (d : ℕ) :
    IsJacobianSmoothOfDim L f d ↔ cotangentDefect L f d = 0 := by
  rw [isJacobianSmoothOfDim_iff, cotangentDefect_def, sub_eq_zero, Nat.cast_inj]
end DefectDefs

section FieldCotangentDimension
variable {K σ ι : Type*} [CommRing K] [Fintype σ] [Fintype ι]
/-- Rank-nullity identity for the Jacobian cotangent space over a field `L`:
`Module.finrank L (JacobianCotangentSpace L f) + (jacobianMatrixOver L f).rank = Fintype.card σ`. -/
theorem finrank_jacobianCotangentSpace_add_rank (L : Type*) [Field L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) :
    Module.finrank L (JacobianCotangentSpace L f) + (jacobianMatrixOver L f).rank =
      Fintype.card σ := by
  have hquot := Submodule.finrank_quotient_add_finrank (jacobianCotangentSubmodule L f)
  have hrank : Module.finrank L (jacobianCotangentSubmodule L f) =
      (jacobianMatrixOver L f).rank := by
    rw [jacobianCotangentSubmodule_eq_range_transpose_mulVecLin, Matrix.finrank_range_mulVecLin,
      Matrix.rank_transpose]
  rwa [hrank, Module.finrank_pi] at hquot

/-- Over a field `L`, `Module.finrank L (JacobianCotangentSpace L f)` equals
`Fintype.card σ - (jacobianMatrixOver L f).rank`. -/
theorem finrank_jacobianCotangentSpace (L : Type*) [Field L] [Algebra (MvPolynomial σ K) L]
    (f : ι → MvPolynomial σ K) :
    Module.finrank L (JacobianCotangentSpace L f) =
      Fintype.card σ - (jacobianMatrixOver L f).rank :=
  eq_tsub_of_add_eq (finrank_jacobianCotangentSpace_add_rank L f)

/-- Over a field `L`, the Kähler Jacobian quotient has `L`-dimension
`Fintype.card σ - (jacobianMatrixOver L f).rank`. -/
theorem finrank_kaehlerJacobianQuotient (L : Type*) [Field L] [Algebra (MvPolynomial σ K) L]
    (f : ι → MvPolynomial σ K) :
    Module.finrank L
        ((L ⊗[MvPolynomial σ K] Ω[MvPolynomial σ K⁄K]) ⧸ kaehlerJacobianSubmodule L f) =
      Fintype.card σ - (jacobianMatrixOver L f).rank := by
  rw [(kaehlerJacobianQuotientEquiv L f).finrank_eq, finrank_jacobianCotangentSpace]

/-- Expression of `MvPolynomial.cotangentDefect` in terms of `(jacobianMatrixOver L f).rank`. -/
theorem cotangentDefect_eq_sub_rank (L : Type*) [Field L] [Algebra (MvPolynomial σ K) L]
    (f : ι → MvPolynomial σ K) (d : ℕ) :
    cotangentDefect L f d =
      ((Fintype.card σ - (jacobianMatrixOver L f).rank : ℕ) : ℤ) - (d : ℤ) := by
  rw [cotangentDefect_def, finrank_jacobianCotangentSpace]

/-- `IsJacobianSmoothOfDim L f d` holds if and only if
`Fintype.card σ - (jacobianMatrixOver L f).rank = d`. -/
theorem isJacobianSmoothOfDim_iff_sub_rank_eq (L : Type*) [Field L]
    [Algebra (MvPolynomial σ K) L] (f : ι → MvPolynomial σ K) (d : ℕ) :
    IsJacobianSmoothOfDim L f d ↔ Fintype.card σ - (jacobianMatrixOver L f).rank = d := by
  rw [isJacobianSmoothOfDim_iff, finrank_jacobianCotangentSpace]

/-- Bridge from `MvPolynomial.IsJacobianSmoothAt` (`PaperLib.RingTheory.Jacobian.Smoothness`)
to `MvPolynomial.IsJacobianSmoothOfDim` when `K` is a field acting via `eval x`: full-row-rank
Jacobian smoothness at a zero `x` implies `IsJacobianSmoothOfDim K f (card σ - card ι)`. -/
theorem IsJacobianSmoothAt.isJacobianSmoothOfDim {k : Type*} [Field k]
    [Algebra (MvPolynomial σ k) k] {x : σ → k} (hx : algebraMap (MvPolynomial σ k) k = eval x)
    {f : ι → MvPolynomial σ k} (hs : IsJacobianSmoothAt f x) :
    IsJacobianSmoothOfDim k f (Fintype.card σ - Fintype.card ι) := by
  rw [isJacobianSmoothOfDim_iff_sub_rank_eq, jacobianMatrixOver_eq_jacobiMatrixAt hx f, hs.2]

/-- The coordinate family `X : σ → MvPolynomial σ K` satisfies `IsJacobianSmoothOfDim L X 0` over
any field `L`. -/
theorem isJacobianSmoothOfDim_X_zero (L : Type*) [Field L] [Algebra (MvPolynomial σ K) L] :
    IsJacobianSmoothOfDim L (X : σ → MvPolynomial σ K) 0 := by
  classical
  rw [isJacobianSmoothOfDim_iff_sub_rank_eq, jacobianMatrixOver_X, Matrix.rank_one, tsub_self]

/-- The coordinate family `X : σ → MvPolynomial σ K` is not Jacobian-smooth of positive dimension
`d + 1` over any field `L`. -/
theorem not_isJacobianSmoothOfDim_X_succ (L : Type*) [Field L] [Algebra (MvPolynomial σ K) L]
    (d : ℕ) : ¬ IsJacobianSmoothOfDim L (X : σ → MvPolynomial σ K) (d + 1) := by
  classical
  rw [isJacobianSmoothOfDim_iff_sub_rank_eq, jacobianMatrixOver_X, Matrix.rank_one, tsub_self]
  exact Nat.succ_ne_zero d ∘ Eq.symm
end FieldCotangentDimension

section AffineZeroScheme
universe u v
/-- The affine zero-locus closed subscheme
`Z(f) := Spec (.of (MvPolynomial σ K ⧸ Ideal.span (Set.range f)))` cut out by an indexed family
`f : ι → MvPolynomial σ K`. -/
@[expose] noncomputable def affineZeroScheme {K : Type u} [CommRing K] {σ : Type v} {ι : Type*}
    (f : ι → MvPolynomial σ K) : Scheme.{max u v} :=
  Spec (.of (MvPolynomial σ K ⧸ Ideal.span (Set.range f)))

/-- Definitional expansion of `MvPolynomial.affineZeroScheme`. -/
theorem affineZeroScheme_def {K : Type u} [CommRing K] {σ : Type v} {ι : Type*}
    (f : ι → MvPolynomial σ K) :
    affineZeroScheme f = Spec (.of (MvPolynomial σ K ⧸ Ideal.span (Set.range f))) := rfl

/-- Canonical morphism `affineZeroScheme f ⟶ Spec (.of (MvPolynomial σ K))` induced by the
quotient projection `Ideal.Quotient.mk (Ideal.span (Set.range f))`. -/
@[expose] noncomputable def affineZeroSchemeι {K : Type u} [CommRing K] {σ : Type v} {ι : Type*}
    (f : ι → MvPolynomial σ K) : affineZeroScheme f ⟶ Spec (.of (MvPolynomial σ K)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range f))))

/-- Definitional expansion of `MvPolynomial.affineZeroSchemeι`. -/
theorem affineZeroSchemeι_def {K : Type u} [CommRing K] {σ : Type v} {ι : Type*}
    (f : ι → MvPolynomial σ K) :
    affineZeroSchemeι f =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range f)))) := rfl

/-- `MvPolynomial.affineZeroSchemeι f` is a closed immersion of schemes. -/
instance instIsClosedImmersionAffineZeroSchemeι {K : Type u} [CommRing K] {σ : Type v} {ι : Type*}
    (f : ι → MvPolynomial σ K) : IsClosedImmersion (affineZeroSchemeι f) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

private theorem ker_killCompl_fin_succ (K : Type u) [CommRing K] (n : ℕ) :
    RingHom.ker (killCompl (R := K) (Fin.succ_injective n)).toRingHom =
      Ideal.span {(X 0 : MvPolynomial (Fin (n + 1)) K)} := by
  ext p
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    ← Set.image_singleton, mem_ideal_span_X_image]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro hp m hm hm0
    have hsub : ↑m.support ⊆ Set.range (Fin.succ : Fin n → Fin (n + 1)) := fun i ↦
      Fin.cases (fun hi ↦ absurd hm0 (Finsupp.mem_support_iff.mp hi)) (fun j _ ↦ ⟨j, rfl⟩) i
    let s : Fin n →₀ ℕ := m.comapDomain Fin.succ (Fin.succ_injective n).injOn
    have hms : s.mapDomain Fin.succ = m :=
      Finsupp.mapDomain_comapDomain _ (Fin.succ_injective n) m hsub
    have hc := coeff_killCompl (p := p) (hf := Fin.succ_injective n) (s := s)
    simp only [hp, hms, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
    exact mem_support_iff.mp hm hc.symm
  · intro hp
    ext s
    rw [coeff_killCompl, AddMonoidAlgebra.coeff_zero, zero_apply]
    by_contra hc
    have hm : s.mapDomain Fin.succ ∈ p.support := mem_support_iff.mpr hc
    have h0 : (s.mapDomain Fin.succ) 0 = 0 :=
      Finsupp.mapDomain_of_notMem_range s 0 (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj)
    exact hp _ hm h0

/-- Canonical `K`-algebra isomorphism identifying the coordinate-hyperplane quotient
`MvPolynomial (Fin (n + 1)) K ⧸ Ideal.span (range (fun _ : Fin 1 ↦ X 0))` with
`MvPolynomial (Fin n) K`. -/
@[expose]
noncomputable def coordHyperplaneQuotientAlgEquiv (K : Type u) [CommRing K] (n : ℕ) :
    (MvPolynomial (Fin (n + 1)) K ⧸
      Ideal.span (Set.range fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin (n + 1)) K))) ≃ₐ[K]
      MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ _ (killCompl (Fin.succ_injective n)) fun p hp ↦ by
      rw [Set.range_const, ← ker_killCompl_fin_succ K n] at hp; exact hp)
    ((Ideal.Quotient.mkₐ K _).comp (rename Fin.succ))
    (AlgHom.ext fun q ↦ killCompl_rename_app (Fin.succ_injective n) q)
    (Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun p ↦ by
      change Ideal.Quotient.mk _ (rename Fin.succ (killCompl (Fin.succ_injective n) p)) =
        Ideal.Quotient.mk _ p
      refine Ideal.Quotient.eq.mpr ?_
      rw [Set.range_const, ← ker_killCompl_fin_succ K n, RingHom.mem_ker,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub,
        killCompl_rename_app (Fin.succ_injective n), sub_self])

/-- Action of `MvPolynomial.coordHyperplaneQuotientAlgEquiv K n` on quotient classes. -/
@[simp, grind =] theorem coordHyperplaneQuotientAlgEquiv_mk (K : Type u) [CommRing K] (n : ℕ)
    (p : MvPolynomial (Fin (n + 1)) K) :
    coordHyperplaneQuotientAlgEquiv K n (Ideal.Quotient.mk _ p) =
      killCompl (Fin.succ_injective n) p := rfl

/-- Action of `(MvPolynomial.coordHyperplaneQuotientAlgEquiv K n).symm` on polynomials. -/
@[simp, grind =] theorem coordHyperplaneQuotientAlgEquiv_symm_apply (K : Type u) [CommRing K]
    (n : ℕ) (q : MvPolynomial (Fin n) K) :
    (coordHyperplaneQuotientAlgEquiv K n).symm q = Ideal.Quotient.mk _ (rename Fin.succ q) := rfl

/-- Canonical scheme isomorphism between the coordinate hyperplane
`affineZeroScheme (fun _ : Fin 1 ↦ X 0)` and `Spec (.of (MvPolynomial (Fin n) K))`. -/
noncomputable def coordHyperplaneSchemeIso (K : Type u) [CommRing K] (n : ℕ) :
    affineZeroScheme (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin (n + 1)) K)) ≅
      Spec (.of (MvPolynomial (Fin n) K)) :=
  (Scheme.Spec.mapIso (coordHyperplaneQuotientAlgEquiv K n).toRingEquiv.toCommRingCatIso.op).symm

/-- Over any field `K`, the coordinate hyperplane `affineZeroScheme (fun _ : Fin 1 ↦ X 0)` in
`𝔸^{n+1}_K` is a regular scheme (`TauCeti.AlgebraicGeometry.IsRegular`), scoped to
`MvPolynomial`. -/
scoped instance instIsRegularAffineZeroSchemeCoordHyperplane (K : Type u) [Field K] (n : ℕ) :
    TauCeti.AlgebraicGeometry.IsRegular
      (affineZeroScheme (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin (n + 1)) K))) :=
  TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion (coordHyperplaneSchemeIso K n).hom

/-- Over any field `K`, the scheme regular locus of `affineZeroScheme (fun _ : Fin 1 ↦ X 0)` is
`Set.univ`. -/
theorem regularLocus_affineZeroScheme_coordHyperplane (K : Type u) [Field K] (n : ℕ) :
    (affineZeroScheme (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin (n + 1)) K))).regularLocus =
      Set.univ := Scheme.regularLocus_eq_univ

/-- Over any field `L` equipped with an `MvPolynomial (Fin (n + 1)) K`-algebra structure, the
specialized Jacobian matrix of `fun _ : Fin 1 ↦ X 0` has rank `1`. -/
theorem rank_jacobianMatrixOver_X_zero_fin_succ {n : ℕ} {K : Type*} [CommRing K]
    (L : Type*) [Field L] [Algebra (MvPolynomial (Fin (n + 1)) K) L] :
    (jacobianMatrixOver L (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin (n + 1)) K))).rank = 1 := by
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin]
  have hinj : Function.Injective
      (jacobianMatrixOver L
        (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin (n + 1)) K))).transpose.mulVecLin := by
    intro u v huv; ext i; fin_cases i
    have h0 := congr_fun huv 0
    simpa [jacobianMatrixOver_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, pderiv_X] using h0
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- Over any field `L`, the single coordinate hyperplane `fun _ : Fin 1 ↦ X 0` in `n + 1` variables
is Jacobian-smooth of dimension `n` (with zero cotangent defect). -/
theorem isJacobianSmoothOfDim_coordHyperplane {n : ℕ} {K : Type*} [CommRing K]
    (L : Type*) [Field L] [Algebra (MvPolynomial (Fin (n + 1)) K) L] :
    IsJacobianSmoothOfDim L (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin (n + 1)) K)) n := by
  rw [isJacobianSmoothOfDim_iff_sub_rank_eq, Fintype.card_fin,
    rank_jacobianMatrixOver_X_zero_fin_succ]
  omega

/-- Over any field `L`, the coordinate hyperplane `fun _ : Fin 1 ↦ X 0` in `n + 1` variables has
cotangent defect `0` at expected dimension `n`. -/
theorem cotangentDefect_coordHyperplane {n : ℕ} {K : Type*} [CommRing K]
    (L : Type*) [Field L] [Algebra (MvPolynomial (Fin (n + 1)) K) L] :
    cotangentDefect L (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin (n + 1)) K)) n = 0 :=
  (isJacobianSmoothOfDim_iff_cotangentDefect L _ n).mp (isJacobianSmoothOfDim_coordHyperplane L)

/-- Over any field `K`, the non-reduced double coordinate line `X 0 ^ 2 = 0` in `𝔸²_K` cuts out a
non-reduced affine scheme. -/
theorem not_isReduced_affineZeroScheme_doubleCoordLine (K : Type u) [Field K] :
    ¬ IsReduced (affineZeroScheme (fun _ : Fin 1 ↦ (X 0 ^ 2 : MvPolynomial (Fin 2) K))) := by
  rw [affineZeroScheme_def, affine_isReduced_iff]
  intro hred
  let f : Fin 1 → MvPolynomial (Fin 2) K := fun _ ↦ X 0 ^ 2
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span (Set.range f)
  have hnil : IsNilpotent (Ideal.Quotient.mk I (X 0)) :=
    ⟨2, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)⟩
  have hmem : (X 0 : MvPolynomial (Fin 2) K) ∈ Ideal.span {X 0 ^ 2} := by
    have hI : I = Ideal.span {X 0 ^ 2} := congrArg Ideal.span (Set.range_const (ι := Fin 1))
    exact hI ▸ Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  let φ : MvPolynomial (Fin 2) K →+* Polynomial K := eval₂Hom Polynomial.C ![Polynomial.X, 0]
  have hd := congrArg (fun p : Polynomial K ↦ (Polynomial.derivative p).eval 0) (congrArg φ hq)
  simp [φ, Polynomial.derivative_mul, sq] at hd

/-- Over any field `K`, the double coordinate line `affineZeroScheme (fun _ : Fin 1 ↦ X 0 ^ 2)` is
not a regular scheme. -/
theorem not_isRegular_affineZeroScheme_doubleCoordLine (K : Type u) [Field K] :
    ¬ TauCeti.AlgebraicGeometry.IsRegular
        (affineZeroScheme (fun _ : Fin 1 ↦ (X 0 ^ 2 : MvPolynomial (Fin 2) K))) := fun _ ↦
  not_isReduced_affineZeroScheme_doubleCoordLine K
    (Scheme.isReduced_of_regularLocus_eq_univ Scheme.regularLocus_eq_univ)

/-- Over any field `K`, the singular locus `(Z(X 0 ^ 2).regularLocus)ᶜ` of the double coordinate
line is nonempty. -/
theorem compl_regularLocus_doubleCoordLine_nonempty (K : Type u) [Field K] :
    ((affineZeroScheme
      (fun _ : Fin 1 ↦ (X 0 ^ 2 : MvPolynomial (Fin 2) K))).regularLocus)ᶜ.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
  have : IsLocallyNoetherian
      (affineZeroScheme (fun _ : Fin 1 ↦ (X 0 ^ 2 : MvPolynomial (Fin 2) K))) := by
    rw [affineZeroScheme_def]; infer_instance
  exact not_isRegular_affineZeroScheme_doubleCoordLine K ⟨Scheme.regularLocus_eq_univ_iff.mp hemp⟩

/-- Over a field `K`, `MvPolynomial.pointVanishingIdeal x` is a maximal ideal. -/
instance instIsMaximalPointVanishingIdeal {K : Type*} [Field K] {σ : Type*} (x : σ → K) :
    (pointVanishingIdeal x).IsMaximal := isMaximal_pointVanishingIdeal x

/-- At the origin of `𝔸²_K` over `(pointVanishingIdeal 0).ResidueField`, the double coordinate line
`X 0 ^ 2 = 0` has cotangent defect `1 ≠ 0` relative to curve dimension `1`. -/
theorem cotangentDefect_doubleCoordLine_origin (K : Type u) [Field K] :
    cotangentDefect (pointVanishingIdeal (0 : Fin 2 → K)).ResidueField
      (fun _ : Fin 1 ↦ (X 0 ^ 2 : MvPolynomial (Fin 2) K)) 1 = 1 := by
  have hmat0 : jacobianMatrixOver (pointVanishingIdeal (0 : Fin 2 → K)).ResidueField
      (fun _ : Fin 1 ↦ (X 0 ^ 2 : MvPolynomial (Fin 2) K)) = 0 := by
    ext i j
    rw [jacobianMatrixOver_apply, Matrix.zero_apply, Ideal.algebraMap_residueField_eq_zero,
      mem_pointVanishingIdeal_iff]
    fin_cases j <;> simp
  rw [cotangentDefect_eq_sub_rank, hmat0, Matrix.rank_zero, Fintype.card_fin]; rfl

/-- At the origin of `𝔸²_K` with `K` acting via `eval 0`, `X 0 ^ 2 = 0` has cotangent defect `1`. -/
theorem cotangentDefect_doubleCoordLine_eval_zero (K : Type u) [Field K]
    [Algebra (MvPolynomial (Fin 2) K) K]
    (hx : algebraMap (MvPolynomial (Fin 2) K) K = eval 0) :
    cotangentDefect K (fun _ : Fin 1 ↦ (X 0 ^ 2 : MvPolynomial (Fin 2) K)) 1 = 1 := by
  have hmat0 : jacobianMatrixOver K (fun _ : Fin 1 ↦ (X 0 ^ 2 : MvPolynomial (Fin 2) K)) = 0 := by
    ext i j; rw [jacobianMatrixOver_apply, hx, Matrix.zero_apply]; fin_cases j <;> simp
  rw [cotangentDefect_eq_sub_rank, hmat0, Matrix.rank_zero, Fintype.card_fin]; rfl

/-- At the origin of `𝔸²_K`, the double coordinate line `X 0 ^ 2 = 0` fails
`IsJacobianSmoothOfDim` of curve dimension `1`. -/
theorem not_isJacobianSmoothOfDim_doubleCoordLine_origin (K : Type u) [Field K] :
    ¬ IsJacobianSmoothOfDim (pointVanishingIdeal (0 : Fin 2 → K)).ResidueField
        (fun _ : Fin 1 ↦ (X 0 ^ 2 : MvPolynomial (Fin 2) K)) 1 := by
  rw [isJacobianSmoothOfDim_iff_cotangentDefect, cotangentDefect_doubleCoordLine_origin]; decide
end AffineZeroScheme
end MvPolynomial
end CotangentDimensionAndAffineZeroScheme

section HypersurfacePencilSingularity
namespace MvPolynomial
variable {R σ : Type*}
/-- Combine a base coordinate tuple `y : σ → R` and pencil parameters `uv : R × R` into a point of
`σ ⊕ Fin 2 → R`. -/
@[expose] def pencilPoint (y : σ → R) (uv : R × R) : σ ⊕ Fin 2 → R := Sum.elim y ![uv.1, uv.2]

/-- Definitional expansion of `MvPolynomial.pencilPoint`. -/
theorem pencilPoint_def (y : σ → R) (uv : R × R) : pencilPoint y uv = Sum.elim y ![uv.1, uv.2] :=
  rfl

/-- Base coordinate `Sum.inl i` of `MvPolynomial.pencilPoint y uv` is `y i`. -/
@[simp, grind =]
theorem pencilPoint_inl (y : σ → R) (uv : R × R) (i : σ) : pencilPoint y uv (Sum.inl i) = y i := rfl

/-- First pencil parameter coordinate `Sum.inr 0` of `MvPolynomial.pencilPoint y uv` is `uv.1`. -/
@[simp, grind =]
theorem pencilPoint_inr_zero (y : σ → R) (uv : R × R) : pencilPoint y uv (Sum.inr 0) = uv.1 := rfl

/-- Second pencil parameter coordinate `Sum.inr 1` of `MvPolynomial.pencilPoint y uv` is `uv.2`. -/
@[simp, grind =]
theorem pencilPoint_inr_one (y : σ → R) (uv : R × R) : pencilPoint y uv (Sum.inr 1) = uv.2 := rfl
variable [CommRing R]
/-- The base locus `B(s, s') = {y : σ → R | eval y s = 0 ∧ eval y s' = 0}` of a two-generator
hypersurface pencil `s, s' : MvPolynomial σ R`. -/
@[expose] def pencilBaseLocus (s s' : MvPolynomial σ R) : Set (σ → R) :=
  {y | eval y s = 0 ∧ eval y s' = 0}

/-- Definitional expansion of `MvPolynomial.pencilBaseLocus`. -/
theorem pencilBaseLocus_def (s s' : MvPolynomial σ R) :
    pencilBaseLocus s s' = {y | eval y s = 0 ∧ eval y s' = 0} := rfl

/-- Membership characterization for `MvPolynomial.pencilBaseLocus`: `y` belongs to the base locus
iff `eval y s = 0 ∧ eval y s' = 0`. -/
@[simp, grind =] theorem mem_pencilBaseLocus_iff {s s' : MvPolynomial σ R} {y : σ → R} :
    y ∈ pencilBaseLocus s s' ↔ eval y s = 0 ∧ eval y s' = 0 := Iff.rfl

/-- The total-space polynomial `F_{s, s'}(Y, U, V) = U * s(Y) + V * s'(Y)` in
`MvPolynomial (σ ⊕ Fin 2) R` of the hypersurface pencil generated by `s` and `s'`. -/
@[expose]
noncomputable def pencilTotalPoly (s s' : MvPolynomial σ R) : MvPolynomial (σ ⊕ Fin 2) R :=
  X (Sum.inr 0) * rename Sum.inl s + X (Sum.inr 1) * rename Sum.inl s'

/-- Definitional expansion of `MvPolynomial.pencilTotalPoly`. -/
theorem pencilTotalPoly_def (s s' : MvPolynomial σ R) :
    pencilTotalPoly s s' =
      X (Sum.inr 0) * rename Sum.inl s + X (Sum.inr 1) * rename Sum.inl s' := rfl

/-- The incidence total space `W(s, s')` of pairs `(y, uv)` vanishing on `pencilTotalPoly s s'`. -/
@[expose] def pencilTotalSpace (s s' : MvPolynomial σ R) : Set ((σ → R) × (R × R)) :=
  {p | eval (pencilPoint p.1 p.2) (pencilTotalPoly s s') = 0}

/-- Definitional expansion of `MvPolynomial.pencilTotalSpace`. -/
theorem pencilTotalSpace_def (s s' : MvPolynomial σ R) :
    pencilTotalSpace s s' = {p | eval (pencilPoint p.1 p.2) (pencilTotalPoly s s') = 0} := rfl

/-- Membership characterization for `MvPolynomial.pencilTotalSpace`. -/
@[simp, grind =]
theorem mem_pencilTotalSpace_iff {s s' : MvPolynomial σ R} {p : (σ → R) × (R × R)} :
    p ∈ pencilTotalSpace s s' ↔ eval (pencilPoint p.1 p.2) (pencilTotalPoly s s') = 0 := Iff.rfl

/-- A pair `(y, uv)` is a *pencil singular point* of `s, s'` if `pencilPoint y uv` is an affine
singular point (`MvPolynomial.IsAffineSingularPoint`) of `pencilTotalPoly s s'`. -/
@[expose] def IsPencilSingularPoint (s s' : MvPolynomial σ R) (y : σ → R) (uv : R × R) : Prop :=
  IsAffineSingularPoint (pencilTotalPoly s s') (pencilPoint y uv)

/-- Definitional characterization of `MvPolynomial.IsPencilSingularPoint`. -/
@[simp, grind =]
theorem isPencilSingularPoint_iff {s s' : MvPolynomial σ R} {y : σ → R} {uv : R × R} :
    IsPencilSingularPoint s s' y uv ↔
      IsAffineSingularPoint (pencilTotalPoly s s') (pencilPoint y uv) := Iff.rfl

private lemma pderiv_inr_rename_inl (c : Fin 2) (p : MvPolynomial σ R) :
    pderiv (Sum.inr c) (rename Sum.inl p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h ↦ ?_
  obtain ⟨a, _, ha⟩ := mem_vars_rename Sum.inl p h
  exact Sum.inl_ne_inr ha

/-- Partial derivative of `MvPolynomial.pencilTotalPoly s s'` with respect to the first parameter
variable `Sum.inr 0` is `rename Sum.inl s`. -/
@[simp, grind =] theorem pderiv_pencilTotalPoly_inr_zero (s s' : MvPolynomial σ R) :
    pderiv (Sum.inr (0 : Fin 2)) (pencilTotalPoly s s') = rename Sum.inl s := by
  classical simp [pencilTotalPoly_def, pderiv_inr_rename_inl]

/-- Partial derivative of `MvPolynomial.pencilTotalPoly s s'` with respect to the second parameter
variable `Sum.inr 1` is `rename Sum.inl s'`. -/
@[simp, grind =] theorem pderiv_pencilTotalPoly_inr_one (s s' : MvPolynomial σ R) :
    pderiv (Sum.inr (1 : Fin 2)) (pencilTotalPoly s s') = rename Sum.inl s' := by
  classical simp [pencilTotalPoly_def, pderiv_inr_rename_inl]

/-- Partial derivative of `MvPolynomial.pencilTotalPoly s s'` with respect to a base variable
`Sum.inl i`. -/
@[simp, grind =] theorem pderiv_pencilTotalPoly_inl (s s' : MvPolynomial σ R) (i : σ) :
    pderiv (Sum.inl i) (pencilTotalPoly s s') =
      X (Sum.inr 0) * rename Sum.inl (pderiv i s) +
        X (Sum.inr 1) * rename Sum.inl (pderiv i s') := by
  classical simp [pencilTotalPoly_def, pderiv_rename Sum.inl_injective]

/-- Evaluating `rename Sum.inl p` at `MvPolynomial.pencilPoint y uv` recovers `eval y p`. -/
@[simp, grind =]
theorem eval_pencilPoint_rename_inl (y : σ → R) (uv : R × R) (p : MvPolynomial σ R) :
    eval (pencilPoint y uv) (rename Sum.inl p) = eval y p := by simp [pencilPoint_def, eval_rename]

/-- Evaluating `MvPolynomial.pencilTotalPoly s s'` at `MvPolynomial.pencilPoint y uv` yields
`uv.1 * eval y s + uv.2 * eval y s'`. -/
@[simp, grind =]
theorem eval_pencilPoint_pencilTotalPoly (s s' : MvPolynomial σ R) (y : σ → R) (uv : R × R) :
    eval (pencilPoint y uv) (pencilTotalPoly s s') = uv.1 * eval y s + uv.2 * eval y s' := by
  simp [pencilTotalPoly_def]

/-- Explicit defining equation for membership in `MvPolynomial.pencilTotalSpace`. -/
theorem mk_mem_pencilTotalSpace_iff (s s' : MvPolynomial σ R) (y : σ → R) (uv : R × R) :
    (y, uv) ∈ pencilTotalSpace s s' ↔ uv.1 * eval y s + uv.2 * eval y s' = 0 := by
  rw [mem_pencilTotalSpace_iff, eval_pencilPoint_pencilTotalPoly]

/-- Every base-locus point `y ∈ pencilBaseLocus s s'` belongs to `pencilTotalSpace s s'` for all
parameters `uv : R × R`. -/
theorem mem_pencilTotalSpace_of_mem_pencilBaseLocus {s s' : MvPolynomial σ R} {y : σ → R}
    (hy : y ∈ pencilBaseLocus s s') (uv : R × R) : (y, uv) ∈ pencilTotalSpace s s' := by
  rcases mem_pencilBaseLocus_iff.mp hy with ⟨hs, hs'⟩
  rw [mk_mem_pencilTotalSpace_iff, hs, hs', mul_zero, mul_zero, add_zero]

/-- Every pencil singular point `(y, uv)` lies in `pencilTotalSpace s s'`. -/
theorem IsPencilSingularPoint.mem_pencilTotalSpace {s s' : MvPolynomial σ R} {y : σ → R}
    {uv : R × R} (h : IsPencilSingularPoint s s' y uv) : (y, uv) ∈ pencilTotalSpace s s' :=
  mem_pencilTotalSpace_iff.mpr h.1

/-- Jacobian base-locus characterization of `MvPolynomial.IsPencilSingularPoint`: `(y, (u, v))` is
a pencil singular point if and only if `eval y s = 0`, `eval y s' = 0`, and
`u * eval y (pderiv i s) + v * eval y (pderiv i s') = 0` for all `i : σ`. -/
theorem isPencilSingularPoint_iff_mem_baseLocus_and_pderiv (s s' : MvPolynomial σ R)
    (y : σ → R) (uv : R × R) :
    IsPencilSingularPoint s s' y uv ↔
      y ∈ pencilBaseLocus s s' ∧
        ∀ i : σ, uv.1 * eval y (pderiv i s) + uv.2 * eval y (pderiv i s') = 0 := by
  have hinl : ∀ i : σ, eval (pencilPoint y uv) (pderiv (Sum.inl i) (pencilTotalPoly s s')) =
      uv.1 * eval y (pderiv i s) + uv.2 * eval y (pderiv i s') := fun i ↦ by simp
  rw [isPencilSingularPoint_iff, isAffineSingularPoint_iff, mem_pencilBaseLocus_iff]
  constructor
  · rintro ⟨_, hpart⟩
    exact ⟨⟨by simpa using hpart (Sum.inr 0), by simpa using hpart (Sum.inr 1)⟩,
      fun i ↦ (hinl i).symm.trans (hpart (Sum.inl i))⟩
  · rintro ⟨⟨hs, hs'⟩, hbase⟩
    refine ⟨by simp [hs, hs'], fun l ↦ ?_⟩
    cases l with
    | inl i => exact (hinl i).trans (hbase i)
    | inr c => fin_cases c <;> [simpa using hs; simpa using hs']

/-- Affine parameter chart `(u, v) = (1, t)` specialization of
`MvPolynomial.isPencilSingularPoint_iff_mem_baseLocus_and_pderiv`. -/
theorem isPencilSingularPoint_affineChart_iff (s s' : MvPolynomial σ R) (y : σ → R) (t : R) :
    IsPencilSingularPoint s s' y (1, t) ↔
      eval y s = 0 ∧ eval y s' = 0 ∧
        ∀ i : σ, eval y (pderiv i s) + t * eval y (pderiv i s') = 0 := by
  rw [isPencilSingularPoint_iff_mem_baseLocus_and_pderiv, mem_pencilBaseLocus_iff]
  simp [and_assoc]

/-- Positive `ℤ`-witness: on `𝔸²_ℤ`, the pencil `s = X 0 ^ 2`, `s' = X 1 ^ 2` has a pencil singular
point at `(0, (1, 1))`. -/
theorem isPencilSingularPoint_int_zero :
    IsPencilSingularPoint (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) (X 1 ^ 2 : MvPolynomial (Fin 2) ℤ)
      (0 : Fin 2 → ℤ) (1, 1) := by
  rw [isPencilSingularPoint_affineChart_iff]
  exact ⟨by simp, by simp, fun i ↦ by fin_cases i <;> simp⟩

/-- Negative `ℤ`-witness: on `𝔸²_ℤ`, `((1, 0), (1, 1))` is not a pencil singular point of
`s = X 0 ^ 2`, `s' = X 1 ^ 2`. -/
theorem not_isPencilSingularPoint_int_one :
    ¬ IsPencilSingularPoint (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) (X 1 ^ 2 : MvPolynomial (Fin 2) ℤ)
      ![1, 0] (1, 1) := by rw [isPencilSingularPoint_affineChart_iff]; simp

/-- Non-vacuity and non-tautology witnesses for `MvPolynomial.IsPencilSingularPoint` over `ℤ`. -/
theorem exists_isPencilSingularPoint_and_not_int :
    (∃ (s s' : MvPolynomial (Fin 2) ℤ) (y : Fin 2 → ℤ) (uv : ℤ × ℤ),
      IsPencilSingularPoint s s' y uv) ∧
    (∃ (s s' : MvPolynomial (Fin 2) ℤ) (y : Fin 2 → ℤ) (uv : ℤ × ℤ),
      ¬ IsPencilSingularPoint s s' y uv) :=
  ⟨⟨X 0 ^ 2, X 1 ^ 2, 0, (1, 1), isPencilSingularPoint_int_zero⟩,
   ⟨X 0 ^ 2, X 1 ^ 2, ![1, 0], (1, 1), not_isPencilSingularPoint_int_one⟩⟩
end MvPolynomial
end HypersurfacePencilSingularity

section RowSyzygiesAndKoszulMinor
namespace Matrix
variable {D m σ : Type*} [CommRing D] [Fintype m]
/-- The *row-syzygy submodule* `Syz_row(M) = LinearMap.ker M.vecMulLinear ≤ (m → D)` of a matrix
`M : Matrix m σ D`, consisting of row vectors `v : m → D` satisfying `M.vecMul v = 0`. -/
@[expose]
def rowSyzygySubmodule (M : Matrix m σ D) : Submodule D (m → D) := LinearMap.ker M.vecMulLinear

/-- Definitional expansion of `Matrix.rowSyzygySubmodule`. -/
theorem rowSyzygySubmodule_def (M : Matrix m σ D) :
    M.rowSyzygySubmodule = LinearMap.ker M.vecMulLinear := rfl

/-- Membership characterization for `Matrix.rowSyzygySubmodule`: `v ∈ M.rowSyzygySubmodule` iff
`M.vecMul v = 0`. -/
@[simp, grind =] theorem mem_rowSyzygySubmodule_iff {M : Matrix m σ D} {v : m → D} :
    v ∈ M.rowSyzygySubmodule ↔ M.vecMul v = 0 := Iff.rfl

/-- Equivalent transpose-kernel characterization of `Matrix.rowSyzygySubmodule`. -/
theorem rowSyzygySubmodule_eq_ker_transpose_mulVecLin (M : Matrix m σ D) :
    M.rowSyzygySubmodule = LinearMap.ker M.transpose.mulVecLin := by ext v; simp

/-- Canonical `D`-linear scalar-extension map from `M.rowSyzygySubmodule` into the row-syzygy
submodule of `M.map (algebraMap D B)` over any commutative `D`-algebra `B`. -/
@[expose] def rowSyzygyMap (B : Type*) [CommRing B] [Algebra D B] (M : Matrix m σ D) :
    M.rowSyzygySubmodule →ₗ[D] (M.map (algebraMap D B)).rowSyzygySubmodule where
  toFun v := ⟨fun i ↦ algebraMap D B (v.val i), by
    rw [mem_rowSyzygySubmodule_iff]
    have hv : M.vecMul v.val = 0 := mem_rowSyzygySubmodule_iff.mp v.property
    ext j; simpa [Function.comp_def, hv] using ((algebraMap D B).map_vecMul M v.val j).symm⟩
  map_add' _ _ := by apply Subtype.ext; ext i; simp
  map_smul' _ _ := by apply Subtype.ext; ext i; simp [Algebra.smul_def]

/-- Coordinatewise action of `Matrix.rowSyzygyMap`. -/
@[simp, grind =]
theorem rowSyzygyMap_apply_coe (B : Type*) [CommRing B] [Algebra D B] (M : Matrix m σ D)
    (v : M.rowSyzygySubmodule) (i : m) : (M.rowSyzygyMap B v).val i =
        algebraMap D B (v.val i) := rfl

/-- Over an integral domain `D` with fraction field `Q` (`[IsFractionRing D Q]`),
`M.rowSyzygyMap Q` exhibits `(M.map (algebraMap D Q)).rowSyzygySubmodule` as the localization of
`M.rowSyzygySubmodule` at `D⁰`. -/
theorem isLocalizedModule_rowSyzygyMap [IsDomain D] (Q : Type*) [Field Q] [Algebra D Q]
    [IsFractionRing D Q] (M : Matrix m σ D) : IsLocalizedModule D⁰ (M.rowSyzygyMap Q) := by
  classical
  have hinj : Function.Injective (algebraMap D Q) := IsFractionRing.injective D Q
  refine ⟨fun s ↦ ?_, fun w ↦ ?_, fun {v₁ v₂} h ↦ ?_⟩
  · have hs0 : algebraMap D Q s.val ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors (algebraMap D Q) hinj s.property
    refine isUnit_iff_exists.mpr ⟨(algebraMap D Q s.val)⁻¹ • LinearMap.id, ?_, ?_⟩
    · ext ⟨u, _⟩ i; simp [Algebra.smul_def, hs0]
    · ext ⟨u, _⟩ i; simp [Algebra.smul_def, hs0]
  · let sec := fun i : m ↦ IsLocalization.sec D⁰ (w.val i)
    let d : D⁰ := ∏ i : m, (sec i).2
    let u : m → D := fun i ↦ (sec i).1 * ∏ k ∈ Finset.univ.erase i, ((sec k).2 : D)
    have hu_eq : ∀ i : m, algebraMap D Q (u i) = algebraMap D Q d.val * w.val i := fun i ↦ by
      have hsec : algebraMap D Q (sec i).1 = w.val i * algebraMap D Q ((sec i).2 : D) := by
        simpa [sec, mul_comm] using IsLocalization.sec_spec' D⁰ (w.val i)
      have hd_prod : (d.val : D) =
          ((sec i).2 : D) * ∏ k ∈ Finset.univ.erase i, ((sec k).2 : D) := by
        simpa [d] using
          (Finset.mul_prod_erase Finset.univ (fun k ↦ ((sec k).2 : D)) (Finset.mem_univ i)).symm
      calc algebraMap D Q (u i)
          = algebraMap D Q (sec i).1 *
              algebraMap D Q (∏ k ∈ Finset.univ.erase i, ((sec k).2 : D)) := map_mul _ _ _
        _ = w.val i * (algebraMap D Q ((sec i).2 : D) *
              algebraMap D Q (∏ k ∈ Finset.univ.erase i, ((sec k).2 : D))) := by
              rw [hsec, mul_assoc]
        _ = algebraMap D Q d.val * w.val i := by rw [← map_mul, ← hd_prod, mul_comm]
    have hu_mem : u ∈ M.rowSyzygySubmodule := by
      rw [mem_rowSyzygySubmodule_iff]
      have hw0 : (M.map (algebraMap D Q)).vecMul w.val = 0 :=
          mem_rowSyzygySubmodule_iff.mp w.property
      ext j; apply hinj; rw [Pi.zero_apply, map_zero]
      have hmap := (algebraMap D Q).map_vecMul M u j
      have hfun : (algebraMap D Q ∘ u) = algebraMap D Q d.val • w.val := by
        ext i; simp [hu_eq i, smul_eq_mul]
      rw [hmap, hfun, Matrix.smul_vecMul, hw0, smul_zero, Pi.zero_apply]
    refine ⟨(⟨u, hu_mem⟩, d), Subtype.ext <| funext fun i ↦ ?_⟩
    simp only [rowSyzygyMap_apply_coe, Submonoid.smul_def, Submodule.coe_smul_of_tower,
      Pi.smul_apply, Algebra.smul_def]
    exact (hu_eq i).symm
  · refine ⟨1, ?_⟩
    rw [one_smul, one_smul]
    exact Subtype.ext <| funext fun i ↦ hinj (congr_fun (Subtype.ext_iff.mp h) i)

/-- Over an integral domain `D` with fraction field `Q` (`[IsFractionRing D Q]`) and finite index
sets `m, σ`, `Module.finrank D M.rowSyzygySubmodule + (M.map (algebraMap D Q)).rank =
Fintype.card m`. -/
theorem finrank_rowSyzygySubmodule_add_rank [IsDomain D] [Finite σ] (Q : Type*) [Field Q]
    [Algebra D Q] [IsFractionRing D Q] (M : Matrix m σ D) :
    Module.finrank D M.rowSyzygySubmodule + (M.map (algebraMap D Q)).rank = Fintype.card m := by
  have : IsLocalizedModule D⁰ (M.rowSyzygyMap Q) := M.isLocalizedModule_rowSyzygyMap Q
  rw [← IsLocalizedModule.finrank_eq D⁰ (M.rowSyzygyMap Q) le_rfl,
    ← IsFractionRing.finrank_right_eq D Q, rowSyzygySubmodule_eq_ker_transpose_mulVecLin]
  have h := LinearMap.finrank_range_add_finrank_ker (M.map (algebraMap D Q)).transpose.mulVecLin
  rwa [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, Module.finrank_pi, add_comm] at h

/-- Specialization of `Matrix.finrank_rowSyzygySubmodule_add_rank` to `FractionRing D`:
`Module.finrank D M.rowSyzygySubmodule + (M.map (algebraMap D (FractionRing D))).rank =
Fintype.card m`. -/
theorem finrank_rowSyzygySubmodule_add_rank_fractionRing [IsDomain D] [Finite σ]
    (M : Matrix m σ D) :
    Module.finrank D M.rowSyzygySubmodule +
        (M.map (algebraMap D (FractionRing D))).rank = Fintype.card m :=
  M.finrank_rowSyzygySubmodule_add_rank (FractionRing D)

/-- Over an integral domain `D` with fraction field `Q`, `Module.finrank D M.rowSyzygySubmodule`
equals `Fintype.card m - (M.map (algebraMap D Q)).rank`. -/
theorem finrank_rowSyzygySubmodule_eq_sub_rank [IsDomain D] [Finite σ] (Q : Type*) [Field Q]
    [Algebra D Q] [IsFractionRing D Q] (M : Matrix m σ D) :
    Module.finrank D M.rowSyzygySubmodule = Fintype.card m - (M.map (algebraMap D Q)).rank :=
  eq_tsub_of_add_eq (M.finrank_rowSyzygySubmodule_add_rank Q)

/-- If `(M.map (algebraMap D Q)).rank ≤ c` over a fraction field `Q` of `D`, then
`Fintype.card m - c ≤ Module.finrank D M.rowSyzygySubmodule`. -/
theorem sub_le_finrank_rowSyzygySubmodule_of_rank_le [IsDomain D] [Finite σ] (Q : Type*) [Field Q]
    [Algebra D Q] [IsFractionRing D Q] (M : Matrix m σ D) {c : ℕ}
    (hc : (M.map (algebraMap D Q)).rank ≤ c) :
    Fintype.card m - c ≤ Module.finrank D M.rowSyzygySubmodule := by
  have := M.finrank_rowSyzygySubmodule_add_rank Q; omega
end Matrix
namespace MvPolynomial
variable {R : Type*} [CommRing R]
/-- The Jacobian linear map `(Fin 3 → MvPolynomial (Fin 3) R) →ₗ[MvPolynomial (Fin 3) R]
MvPolynomial (Fin 3) R` sending `(g₀, g₁, g₂)` to `∑ i : Fin 3, g i * pderiv i f`. -/
@[expose] noncomputable def jacobianLinearMap (f : MvPolynomial (Fin 3) R) :
    (Fin 3 → MvPolynomial (Fin 3) R) →ₗ[MvPolynomial (Fin 3) R] MvPolynomial (Fin 3) R where
  toFun g := ∑ i : Fin 3, g i * pderiv i f
  map_add' g h := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

/-- Formula for applying `MvPolynomial.jacobianLinearMap f` to a triple `g`. -/
@[simp, grind =] theorem jacobianLinearMap_apply (f : MvPolynomial (Fin 3) R)
    (g : Fin 3 → MvPolynomial (Fin 3) R) :
    jacobianLinearMap f g = ∑ i : Fin 3, g i * pderiv i f := rfl

/-- The ternary plane-curve Jacobian syzygy module `AR(f) = LinearMap.ker (jacobianLinearMap f)` of
`f : MvPolynomial (Fin 3) R`. -/
@[expose] noncomputable def jacobianSyzygySubmodule (f : MvPolynomial (Fin 3) R) :
    Submodule (MvPolynomial (Fin 3) R) (Fin 3 → MvPolynomial (Fin 3) R) :=
  LinearMap.ker (jacobianLinearMap f)

/-- Definitional expansion of `MvPolynomial.jacobianSyzygySubmodule`. -/
theorem jacobianSyzygySubmodule_def (f : MvPolynomial (Fin 3) R) :
    jacobianSyzygySubmodule f = LinearMap.ker (jacobianLinearMap f) := rfl

/-- Membership characterization for `MvPolynomial.jacobianSyzygySubmodule`: `g` is a Jacobian
syzygy of `f` iff `∑ i : Fin 3, g i * pderiv i f = 0`. -/
@[simp, grind =] theorem mem_jacobianSyzygySubmodule_iff {f : MvPolynomial (Fin 3) R}
    {g : Fin 3 → MvPolynomial (Fin 3) R} :
    g ∈ jacobianSyzygySubmodule f ↔ ∑ i : Fin 3, g i * pderiv i f = 0 := Iff.rfl

/-- The three canonical *Koszul Jacobian syzygies* `K_0(f), K_1(f), K_2(f)` of a ternary polynomial
`f : MvPolynomial (Fin 3) R`:
`K_0(f) = ![0, ∂₂ f, -∂₁ f]`, `K_1(f) = ![-∂₂ f, 0, ∂₀ f]`, `K_2(f) = ![∂₁ f, -∂₀ f, 0]`. -/
@[expose] noncomputable def koszulJacobianSyzygy (f : MvPolynomial (Fin 3) R) :
    Fin 3 → Fin 3 → MvPolynomial (Fin 3) R
  | 0 => ![0, pderiv 2 f, -pderiv 1 f]
  | 1 => ![-pderiv 2 f, 0, pderiv 0 f]
  | 2 => ![pderiv 1 f, -pderiv 0 f, 0]

/-- Explicit tuple formula for the `0`-th Koszul syzygy `MvPolynomial.koszulJacobianSyzygy f 0`. -/
@[simp, grind =] theorem koszulJacobianSyzygy_zero (f : MvPolynomial (Fin 3) R) :
    koszulJacobianSyzygy f 0 = ![0, pderiv 2 f, -pderiv 1 f] := rfl

/-- Explicit tuple formula for the `1`-st Koszul syzygy `MvPolynomial.koszulJacobianSyzygy f 1`. -/
@[simp, grind =] theorem koszulJacobianSyzygy_one (f : MvPolynomial (Fin 3) R) :
    koszulJacobianSyzygy f 1 = ![-pderiv 2 f, 0, pderiv 0 f] := rfl

/-- Explicit tuple formula for the `2`-nd Koszul syzygy `MvPolynomial.koszulJacobianSyzygy f 2`. -/
@[simp, grind =] theorem koszulJacobianSyzygy_two (f : MvPolynomial (Fin 3) R) :
    koszulJacobianSyzygy f 2 = ![pderiv 1 f, -pderiv 0 f, 0] := rfl

/-- Each Koszul triple `koszulJacobianSyzygy f j` satisfies
`∑ i : Fin 3, koszulJacobianSyzygy f j i * pderiv i f = 0`. -/
@[simp] theorem sum_koszulJacobianSyzygy_mul_pderiv (f : MvPolynomial (Fin 3) R) (j : Fin 3) :
    ∑ i : Fin 3, koszulJacobianSyzygy f j i * pderiv i f = 0 := by
  fin_cases j <;> simp [Fin.sum_univ_three, mul_comm]

/-- Every Koszul triple `koszulJacobianSyzygy f j` belongs to `jacobianSyzygySubmodule f`. -/
theorem koszulJacobianSyzygy_mem (f : MvPolynomial (Fin 3) R) (j : Fin 3) :
    koszulJacobianSyzygy f j ∈ jacobianSyzygySubmodule f := sum_koszulJacobianSyzygy_mul_pderiv f j

/-- Canonical linear Koszul relation `∑ j : Fin 3, pderiv j f • koszulJacobianSyzygy f j = 0`. -/
theorem sum_pderiv_smul_koszulJacobianSyzygy (f : MvPolynomial (Fin 3) R) :
    ∑ j : Fin 3, pderiv j f • koszulJacobianSyzygy f j = 0 := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_three, mul_comm]

/-- Saito's `2 × 2` Koszul minor identity: if `K₁(f) = u₁ • ρ₁ + v₁ • ρ₂` and
`K₂(f) = u₂ • ρ₁ + v₂ • ρ₂` in `Fin 3 → MvPolynomial (Fin 3) R`, then
`(u₁ * v₂ - v₁ * u₂) * (ρ₁ 1 * ρ₂ 2 - ρ₁ 2 * ρ₂ 1) = (pderiv 0 f) ^ 2`. -/
theorem koszul_minor_mul_eq_pderiv_sq (f : MvPolynomial (Fin 3) R)
    {ρ₁ ρ₂ : Fin 3 → MvPolynomial (Fin 3) R} {u₁ v₁ u₂ v₂ : MvPolynomial (Fin 3) R}
    (hK₁ : koszulJacobianSyzygy f 1 = u₁ • ρ₁ + v₁ • ρ₂)
    (hK₂ : koszulJacobianSyzygy f 2 = u₂ • ρ₁ + v₂ • ρ₂) :
    (u₁ * v₂ - v₁ * u₂) * (ρ₁ 1 * ρ₂ 2 - ρ₁ 2 * ρ₂ 1) = (pderiv 0 f) ^ 2 := by
  have h11 : u₁ * ρ₁ 1 + v₁ * ρ₂ 1 = 0 := by simpa using (congr_fun hK₁ 1).symm
  have h12 : u₁ * ρ₁ 2 + v₁ * ρ₂ 2 = pderiv 0 f := by simpa using (congr_fun hK₁ 2).symm
  have h21 : u₂ * ρ₁ 1 + v₂ * ρ₂ 1 = -pderiv 0 f := by simpa using (congr_fun hK₂ 1).symm
  have h22 : u₂ * ρ₁ 2 + v₂ * ρ₂ 2 = 0 := by simpa using (congr_fun hK₂ 2).symm
  calc (u₁ * v₂ - v₁ * u₂) * (ρ₁ 1 * ρ₂ 2 - ρ₁ 2 * ρ₂ 1)
      = (u₁ * ρ₁ 1 + v₁ * ρ₂ 1) * (u₂ * ρ₁ 2 + v₂ * ρ₂ 2) -
          (u₁ * ρ₁ 2 + v₁ * ρ₂ 2) * (u₂ * ρ₁ 1 + v₂ * ρ₂ 1) := by ring
    _ = 0 * 0 - pderiv 0 f * (-pderiv 0 f) := by rw [h11, h12, h21, h22]
    _ = (pderiv 0 f) ^ 2 := by ring

/-- Non-vacuity witness over `ℤ`: `koszulJacobianSyzygy (X 0 * X 2) 1` is a nonzero element of
`jacobianSyzygySubmodule (X 0 * X 2)`, whereas `![1, 0, 0]` does not lie in
`jacobianSyzygySubmodule (X 0)`. -/
theorem koszulJacobianSyzygy_X_zero_mul_X_two_ne_zero :
    koszulJacobianSyzygy (X 0 * X 2 : MvPolynomial (Fin 3) ℤ) 1 ≠ 0 ∧
      koszulJacobianSyzygy (X 0 * X 2 : MvPolynomial (Fin 3) ℤ) 1 ∈
        jacobianSyzygySubmodule (X 0 * X 2 : MvPolynomial (Fin 3) ℤ) ∧
      (![1, 0, 0] : Fin 3 → MvPolynomial (Fin 3) ℤ) ∉
        jacobianSyzygySubmodule (X 0 : MvPolynomial (Fin 3) ℤ) := by
  refine ⟨fun h ↦ ?_, koszulJacobianSyzygy_mem _ 1, fun hmem ↦ ?_⟩
  · have hev := congrArg (eval ![0, 0, 1]) (congr_fun h 2); simp at hev
  · rw [mem_jacobianSyzygySubmodule_iff] at hmem
    have hev := congrArg (eval 0) hmem; simp [Fin.sum_univ_three] at hev
end MvPolynomial
end RowSyzygiesAndKoszulMinor
