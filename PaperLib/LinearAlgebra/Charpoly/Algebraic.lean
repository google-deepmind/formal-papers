module

public import PaperLib.LinearAlgebra.Trace.Intertwining
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.LinearAlgebra.Charpoly.Inverse
public import TauCeti.LinearAlgebra.Charpoly.Pi
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.LinearAlgebra.Charpoly.Quotient
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul

import PaperLib.LinearAlgebra.End.Cyclic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Algebraic Rescaling, Resultant Spectral Mapping, Exact Sequences, and Minimal-Polynomial Radicals

This module develops coordinate-free algebraic transformation laws for the characteristic
polynomial of a linear endomorphism over commutative rings and fields, building on upstream
`TauCeti` results (`TauCeti.LinearAlgebra.Matrix.Charpoly.Smul`,
`TauCeti.LinearAlgebra.Charpoly.Projective`, `TauCeti.LinearAlgebra.Charpoly.Inverse`,
`TauCeti.LinearAlgebra.Charpoly.Pi`, `TauCeti.LinearAlgebra.Charpoly.Quotient`):

1. **Affine shifts and automorphism inversion**: affine shifts
   `(f + μ • 1).charpoly = f.charpoly.comp (X - C μ)` and
   `(c • f + μ • 1).charpoly = (f.charpoly.scaleRoots c).comp (X - C μ)`, inverse characteristic
   polynomials `LinearEquiv.charpoly_symm`, and one-sided determinant invertibility
   `LinearMap.isUnit_det_of_mul_eq_one`.
2. **Resultant spectral mapping and split eigenvalue formulas**: basis-free resultant expression
   `LinearMap.det_aeval_eq_resultant` over arbitrary commutative rings (including the zero ring),
   invariance of `det (aeval f p)` under `f.charpoly = g.charpoly`, and split product and sum
   spectral mapping formulas for `(aeval f p).charpoly`, `det (aeval f p)`, and
   `trace K V (aeval f p)` over integral domains and algebraically closed fields.
3. **Direct sums, freeness transfer, and intertwiners**: multiplicativity across finite direct sums
   `DirectSum.charpoly_lmap`, freeness and finiteness transfer `Module.Free.of_ker_range` and
   `Module.Finite.of_ker_range`, and the intertwining kernel--cokernel identity
   `A.charpoly * hf.cokerEndo.charpoly = B.charpoly * hf.kerEndo.charpoly`.
4. **Minimal-polynomial power divisibility and shared irreducible factors**: over any field `K`,
   strong Krylov-subspace induction establishes `f.charpoly ∣ minpoly K f ^ finrank K V`, yielding
   equality of irreducible divisors `p ∣ f.charpoly ↔ p ∣ minpoly K f` and polynomial coprimality
   `IsCoprime q f.charpoly ↔ IsCoprime q (minpoly K f)`, complemented by a concrete separation
   witness on `Fin 3 → K` where `charpoly ≠ minpoly` while `charpoly ∣ minpoly ^ finrank`.

## Main declarations

* `LinearMap.charpoly_add_smul`, `LinearMap.charpoly_smul_add_smul`: affine shift formulas for
  characteristic polynomials.
* `LinearEquiv.charpoly_symm`, `LinearMap.isUnit_det_of_mul_eq_one`: characteristic polynomial of
  the inverse of a linear equivalence and one-sided determinant invertibility.
* `LinearMap.det_aeval_eq_resultant`, `LinearMap.det_aeval_eq_of_charpoly_eq_of_finrank_eq`,
  `LinearMap.det_aeval_eq_of_charpoly_eq`: basis-free resultant determinant formulas over arbitrary
  commutative rings.
* `LinearMap.charpoly_aeval_eq_prod_roots_charpoly_of_splits`,
  `LinearMap.splits_charpoly_aeval_of_splits`,
  `LinearMap.det_aeval_eq_prod_roots_charpoly_of_splits`,
  `LinearMap.trace_aeval_eq_sum_roots_charpoly_of_splits`,
  `LinearMap.charpoly_pow_eq_prod_roots_charpoly_of_splits`,
  `LinearMap.charpoly_aeval_eq_prod_roots_charpoly`,
  `LinearMap.det_aeval_eq_prod_roots_charpoly`,
  `LinearMap.trace_aeval_eq_sum_roots_charpoly`: split spectral mapping over integral domains and
  algebraically closed fields.
* `DirectSum.charpoly_lmap`, `Module.Free.of_ker_range`, `Module.Finite.of_ker_range`:
  multiplicativity across direct sums and freeness/finiteness transfer from kernel and range.
* `LinearMap.IsIntertwining.charpoly_kerEndo_mul_rangeEndo`,
  `LinearMap.IsIntertwining.charpoly_rangeEndo_mul_cokerEndo`,
  `LinearMap.IsIntertwining.charpoly_mul_cokerEndo_eq`: subquotient factorizations and
  kernel--cokernel balance for intertwining linear maps.
* `LinearMap.charpoly_dvd_minpoly_pow`, `LinearMap.dvd_charpoly_iff_dvd_minpoly`,
  `LinearMap.isCoprime_charpoly_iff`, `LinearMap.isCoprime_charpoly_left_iff`,
  `LinearMap.isCoprime_charpoly_iff_of_one_le_finrank`, `LinearMap.finThreeNilpotent`,
  `LinearMap.charpoly_finThreeNilpotent`, `LinearMap.minpoly_finThreeNilpotent`,
  `LinearMap.exists_fin_three_charpoly_ne_minpoly`: minimal-polynomial power bound, shared
  irreducible factors, coprimality equivalence, and rank-3 separation witness.
-/

@[expose] public section

open Polynomial Matrix Module
open scoped DirectSum

/-! ### Affine shifts and automorphism inversion -/

namespace LinearMap

section SmulAndShift

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Adding a scalar multiple `μ • 1` to an endomorphism `f` of a finite free `R`-module shifts its
characteristic polynomial by `X ↦ X - C μ`. -/
theorem charpoly_add_smul [Module.Free R M] [Module.Finite R M] (f : Module.End R M) (μ : R) :
    (f + μ • 1).charpoly = f.charpoly.comp (X - C μ) := by
  have hsub : f + μ • (1 : Module.End R M) = f - (-μ) • 1 := by
    rw [neg_smul, sub_neg_eq_add]
  rw [hsub, charpoly_sub_smul, map_neg, sub_eq_add_neg]

/-- For an affine combination `c • f + μ • 1` on a finite free `R`-module, the characteristic
polynomial is `(f.charpoly.scaleRoots c).comp (X - C μ)`. -/
theorem charpoly_smul_add_smul [Module.Free R M] [Module.Finite R M] (c μ : R)
    (f : Module.End R M) :
    (c • f + μ • 1).charpoly = (f.charpoly.scaleRoots c).comp (X - C μ) := by
  rw [charpoly_add_smul, charpoly_smul_eq_scaleRoots]

end SmulAndShift

end LinearMap

namespace LinearEquiv

section Symm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- For an `R`-linear automorphism `e : M ≃ₗ[R] M` of a finite free `R`-module `M`, the
characteristic polynomial of `e.symm` equals
`(-1) ^ finrank R M * C (↑e.det⁻¹ : R) * (e : Module.End R M).charpoly.reverse`. -/
theorem charpoly_symm (e : M ≃ₗ[R] M) :
    (e.symm : Module.End R M).charpoly =
      (-1) ^ Module.finrank R M * C (↑e.det⁻¹ : R) * (e : Module.End R M).charpoly.reverse := by
  have h : (e.symm : Module.End R M) * (e : Module.End R M) = 1 := by
    ext x
    exact e.symm_apply_apply x
  rw [LinearMap.charpoly_of_mul_eq_one h, ← LinearEquiv.coe_det e.symm, LinearEquiv.det_symm,
    map_inv]

end Symm

end LinearEquiv

namespace LinearMap

section UnitInverse

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If `f, g : Module.End R M` satisfy `f * g = 1`, then `LinearMap.det f` is a unit in `R`. -/
theorem isUnit_det_of_mul_eq_one {f g : Module.End R M} (hfg : f * g = 1) :
    IsUnit (LinearMap.det f) :=
  IsUnit.of_mul_eq_one (LinearMap.det g) <| by
    rw [← map_mul, hfg, map_one]

end UnitInverse

/-! ### Resultant spectral mapping and split eigenvalue formulas -/

private lemma toMatrix_aeval {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (f : Module.End R M) (p : R[X]) :
    toMatrix b b (aeval f p) = aeval (toMatrix b b f) p := by
  change toMatrixAlgEquiv b (aeval f p) = aeval (toMatrixAlgEquiv b f) p
  exact (Polynomial.aeval_algHom_apply (toMatrixAlgEquiv b).toAlgHom f p).symm

section Resultant

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- **Resultant formula for determinants of endomorphism polynomials.** Over any commutative ring
`R` (without nontriviality assumptions), for an endomorphism `f` of a finite free `R`-module `M`
and a polynomial `p : R[X]` of degree at most `m`, `det (aeval f p)` equals the resultant
`Res_{finrank R M, m}(f.charpoly, p)`. -/
theorem det_aeval_eq_resultant (f : Module.End R M) (p : R[X]) {m : ℕ} (hm : p.natDegree ≤ m) :
    LinearMap.det (aeval f p) = f.charpoly.resultant p (Module.finrank R M) m := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let b := Module.Free.chooseBasis R M
  rw [← det_toMatrix b, toMatrix_aeval b f p, Matrix.det_aeval_eq_resultant _ _ hm,
    charpoly_toMatrix f b, Module.finrank_eq_card_chooseBasisIndex]

/-- Over any commutative ring `R`, if `f : Module.End R M` and `g : Module.End R N` on finite free
`R`-modules have the same characteristic polynomial and equal `finrank`, then
`det (aeval f p) = det (aeval g p)` for every `p : R[X]`. -/
theorem det_aeval_eq_of_charpoly_eq_of_finrank_eq {f : Module.End R M} {g : Module.End R N}
    (hchar : f.charpoly = g.charpoly) (hrank : Module.finrank R M = Module.finrank R N)
    (p : R[X]) :
    LinearMap.det (aeval f p) = LinearMap.det (aeval g p) := by
  rw [det_aeval_eq_resultant f p le_rfl, det_aeval_eq_resultant g p le_rfl, hchar, hrank]

/-- Over a nontrivial commutative ring `R`, `f.charpoly = g.charpoly` alone implies
`Module.finrank R M = Module.finrank R N` and hence `det (aeval f p) = det (aeval g p)` for all
`p : R[X]`. -/
theorem det_aeval_eq_of_charpoly_eq [Nontrivial R] {f : Module.End R M} {g : Module.End R N}
    (hchar : f.charpoly = g.charpoly) (p : R[X]) :
    LinearMap.det (aeval f p) = LinearMap.det (aeval g p) := by
  refine det_aeval_eq_of_charpoly_eq_of_finrank_eq hchar ?_ p
  rw [← f.charpoly_natDegree, ← g.charpoly_natDegree, hchar]

end Resultant

section SplitsDomain

variable {K V : Type*} [CommRing K] [IsDomain K]
  [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]

/-- **Split spectral mapping for characteristic polynomials.** Over an integral domain `K`, if
`f.charpoly` splits on a finite free `K`-module `V`, then `(aeval f p).charpoly` factors as
`∏ (X - C (p.eval μ))` over the root multiset `f.charpoly.roots`. -/
theorem charpoly_aeval_eq_prod_roots_charpoly_of_splits {f : Module.End K V}
    (hf : f.charpoly.Splits) (p : K[X]) :
    (aeval f p).charpoly = (f.charpoly.roots.map fun μ ↦ X - C (p.eval μ)).prod := by
  let b := Module.Free.chooseBasis K V
  have hfb : (toMatrix b b f).charpoly.Splits := by rwa [charpoly_toMatrix]
  rw [← charpoly_toMatrix (aeval f p) b, toMatrix_aeval b f p,
    Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits hfb p, charpoly_toMatrix]

/-- Over an integral domain `K`, if `f.charpoly` splits, then `(aeval f p).charpoly` also splits
over `K` for every `p : K[X]`. -/
theorem splits_charpoly_aeval_of_splits {f : Module.End K V} (hf : f.charpoly.Splits) (p : K[X]) :
    (aeval f p).charpoly.Splits := by
  rw [charpoly_aeval_eq_prod_roots_charpoly_of_splits hf p]
  refine Splits.multisetProd fun q hq ↦ ?_
  obtain ⟨μ, -, rfl⟩ := Multiset.mem_map.mp hq
  exact Splits.X_sub_C _

/-- **Split spectral mapping for determinants.** Over an integral domain `K`, if `f.charpoly`
splits on a finite free `K`-module `V`, then `det (aeval f p)` equals the product of `p.eval μ`
over `μ ∈ f.charpoly.roots` counted with algebraic multiplicity. -/
theorem det_aeval_eq_prod_roots_charpoly_of_splits {f : Module.End K V}
    (hf : f.charpoly.Splits) (p : K[X]) :
    LinearMap.det (aeval f p) = (f.charpoly.roots.map p.eval).prod := by
  let b := Module.Free.chooseBasis K V
  have hfb : (toMatrix b b f).charpoly.Splits := by rwa [charpoly_toMatrix]
  rw [← det_toMatrix b, toMatrix_aeval b f p,
    Matrix.det_aeval_eq_prod_roots_charpoly_of_splits hfb p, charpoly_toMatrix]

/-- **Split spectral mapping for traces.** Over an integral domain `K`, if `f.charpoly` splits on a
finite free `K`-module `V`, then `trace K V (aeval f p)` equals the sum of `p.eval μ` over
`μ ∈ f.charpoly.roots` counted with algebraic multiplicity. -/
theorem trace_aeval_eq_sum_roots_charpoly_of_splits {f : Module.End K V}
    (hf : f.charpoly.Splits) (p : K[X]) :
    LinearMap.trace K V (aeval f p) = (f.charpoly.roots.map p.eval).sum := by
  let b := Module.Free.chooseBasis K V
  have hfb : (toMatrix b b f).charpoly.Splits := by rwa [charpoly_toMatrix]
  rw [trace_eq_matrix_trace K b, toMatrix_aeval b f p,
    Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hfb p, charpoly_toMatrix]

/-- Over an integral domain `K`, if `f.charpoly` splits on a finite free `K`-module `V`, then for
every `k : ℕ` the characteristic polynomial of `f ^ k` is
`∏ (X - C (μ ^ k))` over `μ ∈ f.charpoly.roots`. -/
theorem charpoly_pow_eq_prod_roots_charpoly_of_splits {f : Module.End K V}
    (hf : f.charpoly.Splits) (k : ℕ) :
    (f ^ k).charpoly = (f.charpoly.roots.map fun μ ↦ X - C (μ ^ k)).prod := by
  have h := charpoly_aeval_eq_prod_roots_charpoly_of_splits hf (X ^ k)
  simpa only [map_pow, aeval_X, eval_pow, eval_X] using h

end SplitsDomain

section IsAlgClosed

variable {K V : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over an algebraically closed field `K`, `(aeval f p).charpoly` factors as
`∏ (X - C (p.eval μ))` over the characteristic roots `μ ∈ f.charpoly.roots`. -/
theorem charpoly_aeval_eq_prod_roots_charpoly (f : Module.End K V) (p : K[X]) :
    (aeval f p).charpoly = (f.charpoly.roots.map fun μ ↦ X - C (p.eval μ)).prod :=
  charpoly_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _) p

/-- Over an algebraically closed field `K`, `det (aeval f p)` equals the product of `p.eval μ`
over `μ ∈ f.charpoly.roots` counted with algebraic multiplicity. -/
theorem det_aeval_eq_prod_roots_charpoly (f : Module.End K V) (p : K[X]) :
    LinearMap.det (aeval f p) = (f.charpoly.roots.map p.eval).prod :=
  det_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _) p

/-- Over an algebraically closed field `K`, `trace K V (aeval f p)` equals the sum of `p.eval μ`
over `μ ∈ f.charpoly.roots` counted with algebraic multiplicity. -/
theorem trace_aeval_eq_sum_roots_charpoly (f : Module.End K V) (p : K[X]) :
    LinearMap.trace K V (aeval f p) = (f.charpoly.roots.map p.eval).sum :=
  trace_aeval_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _) p

end IsAlgClosed

end LinearMap

/-! ### Direct sums, short exact sequences, and intertwiners -/

namespace DirectSum

/-- For a finite family `(M i)_{i : ι}` of finite free `R`-modules and componentwise endomorphisms
`f : ∀ i, Module.End R (M i)`, the characteristic polynomial of `DirectSum.lmap f` on `⨁ i, M i`
is `∏ i, (f i).charpoly`. -/
@[simp]
theorem charpoly_lmap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    (f : ∀ i, Module.End R (M i)) :
    (DirectSum.lmap f).charpoly = ∏ i, (f i).charpoly := by
  classical
  let e : (⨁ i, M i) ≃ₗ[R] ∀ i, M i := DirectSum.linearEquivFunOnFintype R ι M
  have hconj : e.conj (DirectSum.lmap f) = LinearMap.piMap f := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    change DirectSum.lmap f (e.symm x) i = f i (x i)
    rw [DirectSum.lmap_apply]
    exact congrArg (f i) (congr_fun (e.apply_symm_apply x) i)
  rw [← e.charpoly_conj (DirectSum.lmap f), hconj, LinearMap.charpoly_piMap]

end DirectSum

section ExactFreeness

variable {R N M Q : Type*} [Ring R]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]

/-- Exactness of `0 → ker T → M → range T → 0` for any `R`-linear map `T : M →ₗ[R] Q`. -/
private lemma exact_subtype_ker_rangeRestrict (T : M →ₗ[R] Q) :
    Function.Exact (LinearMap.ker T).subtype T.rangeRestrict := by
  intro x
  simp [Subtype.ext_iff]

/-- For any `R`-linear map `T : M →ₗ[R] Q` with free kernel and free range, the domain `M` is free
over `R`. -/
theorem Module.Free.of_ker_range (T : M →ₗ[R] Q) [Module.Free R (LinearMap.ker T)]
    [Module.Free R (LinearMap.range T)] : Module.Free R M :=
  Module.Free.of_exact (LinearMap.ker T).injective_subtype T.surjective_rangeRestrict
    (exact_subtype_ker_rangeRestrict T)

/-- For any `R`-linear map `T : M →ₗ[R] Q` with finitely generated kernel and finitely generated
range, the domain `M` is finitely generated over `R`. -/
theorem Module.Finite.of_ker_range (T : M →ₗ[R] Q) [Module.Finite R (LinearMap.ker T)]
    [Module.Finite R (LinearMap.range T)] : Module.Finite R M :=
  Module.Finite.of_exact (exact_subtype_ker_rangeRestrict T) T.surjective_rangeRestrict

end ExactFreeness

namespace LinearMap

section ExactAndIntertwining

variable {R : Type*} [CommRing R]

/-- If `T : V →ₗ[R] W` intertwines `A : Module.End R V` with `B : Module.End R W` and `ker T` and
`range T` are finite free `R`-modules, then `V` is finite free over `R` and
`A.charpoly = hf.kerEndo.charpoly * hf.rangeEndo.charpoly`. -/
theorem IsIntertwining.charpoly_kerEndo_mul_rangeEndo {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    [Module.Free R (ker T)] [Module.Finite R (ker T)]
    [Module.Free R (range T)] [Module.Finite R (range T)] :
    have : Module.Free R V := Module.Free.of_ker_range T
    have : Module.Finite R V := Module.Finite.of_ker_range T
    A.charpoly = hf.kerEndo.charpoly * hf.rangeEndo.charpoly := by
  have : Module.Free R V := Module.Free.of_ker_range T
  have : Module.Finite R V := Module.Finite.of_ker_range T
  have hker : A ∘ₗ (ker T).subtype = (ker T).subtype ∘ₗ hf.kerEndo := by
    ext x
    rfl
  have hrange : T.rangeRestrict ∘ₗ A = hf.rangeEndo ∘ₗ T.rangeRestrict := by
    ext x
    exact (hf.apply x).symm
  exact charpoly_eq_mul_of_exact (ker T).injective_subtype T.surjective_rangeRestrict
    (exact_subtype_ker_rangeRestrict T) hker hrange

/-- If `T : V →ₗ[R] W` intertwines `A : Module.End R V` with `B : Module.End R W` and `range T`
and `W ⧸ range T` are finite free `R`-modules, then `W` is finite free over `R` and
`B.charpoly = hf.rangeEndo.charpoly * hf.cokerEndo.charpoly`. -/
theorem IsIntertwining.charpoly_rangeEndo_mul_cokerEndo {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    [Module.Free R (range T)] [Module.Finite R (range T)]
    [Module.Free R (W ⧸ range T)] [Module.Finite R (W ⧸ range T)] :
    have : Module.Free R W := Module.Free.of_submodule_quotient (range T)
    have : Module.Finite R W := Module.Finite.of_submodule_quotient (range T)
    B.charpoly = hf.rangeEndo.charpoly * hf.cokerEndo.charpoly := by
  have : Module.Free R W := Module.Free.of_submodule_quotient (range T)
  have : Module.Finite R W := Module.Finite.of_submodule_quotient (range T)
  have hrange : B ∘ₗ (range T).subtype = (range T).subtype ∘ₗ hf.rangeEndo := by
    ext y
    rfl
  have hcoker : (range T).mkQ ∘ₗ B = hf.cokerEndo ∘ₗ (range T).mkQ := by
    ext y
    rfl
  exact charpoly_eq_mul_of_exact (range T).injective_subtype
    (Submodule.Quotient.mk_surjective (range T)) (exact_subtype_mkQ (range T)) hrange hcoker

/-- **Intertwining kernel--cokernel characteristic polynomial identity.** If `T : V →ₗ[R] W`
intertwines `A : Module.End R V` and `B : Module.End R W` and `ker T`, `range T`, and
`W ⧸ range T` are finite free `R`-modules, then `V` and `W` are finite free `R`-modules and
`A.charpoly * hf.cokerEndo.charpoly = B.charpoly * hf.kerEndo.charpoly`. -/
theorem IsIntertwining.charpoly_mul_cokerEndo_eq {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {A : Module.End R V} {B : Module.End R W} {T : V →ₗ[R] W} (hf : IsIntertwining A B T)
    [Module.Free R (ker T)] [Module.Finite R (ker T)]
    [Module.Free R (range T)] [Module.Finite R (range T)]
    [Module.Free R (W ⧸ range T)] [Module.Finite R (W ⧸ range T)] :
    have : Module.Free R V := Module.Free.of_ker_range T
    have : Module.Finite R V := Module.Finite.of_ker_range T
    have : Module.Free R W := Module.Free.of_submodule_quotient (range T)
    have : Module.Finite R W := Module.Finite.of_submodule_quotient (range T)
    A.charpoly * hf.cokerEndo.charpoly = B.charpoly * hf.kerEndo.charpoly := by
  have hA := hf.charpoly_kerEndo_mul_rangeEndo
  have hB := hf.charpoly_rangeEndo_mul_cokerEndo
  have : Module.Free R V := Module.Free.of_ker_range T
  have : Module.Finite R V := Module.Finite.of_ker_range T
  have : Module.Free R W := Module.Free.of_submodule_quotient (range T)
  have : Module.Finite R W := Module.Finite.of_submodule_quotient (range T)
  change A.charpoly * hf.cokerEndo.charpoly = B.charpoly * hf.kerEndo.charpoly
  rw [hA, hB]
  ring

end ExactAndIntertwining

/-! ### Minimal-polynomial power divisibility and shared irreducible factors over fields -/

section MinpolyRadical

universe u w

variable {K : Type u} {V : Type w} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Minimal-polynomial power bound for the characteristic polynomial.** Over any field `K`, for
every endomorphism `f` of a finite-dimensional `K`-vector space `V`, `f.charpoly` divides
`minpoly K f ^ finrank K V`. -/
theorem charpoly_dvd_minpoly_pow (f : Module.End K V) :
    f.charpoly ∣ minpoly K f ^ Module.finrank K V := by
  suffices ∀ n (W : Type w) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = n → ∀ g : Module.End K W, g.charpoly ∣ minpoly K g ^ n from
    this (Module.finrank K V) V rfl f
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ hn g
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : Subsingleton W := Module.finrank_zero_iff.mp hn
      rw [pow_zero]
      have h1 : g.charpoly = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero g.charpoly_monic
          (g.charpoly_natDegree.trans hn)
      rw [h1]
    · have : Nontrivial W := Module.nontrivial_of_finrank_pos (hn ▸ hn_pos)
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      let U : Submodule K W := g.krylovSubmodule v
      have hvU : v ∈ U := g.mem_krylovSubmodule_self v
      have : Nontrivial U := ⟨⟨0, U.zero_mem⟩, ⟨v, hvU⟩,
        fun h ↦ hv (congrArg Subtype.val h).symm⟩
      have hU_pos : 0 < Module.finrank K U := Module.finrank_pos
      have hinv : U ≤ U.comap g := g.krylovSubmodule_mem_invtSubmodule v
      have hchar := charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U g hinv
      let gU : Module.End K U := g.restrict hinv
      have hcyc : gU.IsCyclicVector ⟨v, hvU⟩ := by
        rw [Module.End.isCyclicVector_iff_span_eq_top, eq_top_iff]
        rintro ⟨x, hx⟩ -
        have hmap : Submodule.map U.subtype
            (Submodule.span K (Set.range fun k : ℕ ↦ (gU ^ k) ⟨v, hvU⟩)) = U := by
          rw [Submodule.map_span, ← Set.range_comp]
          change Submodule.span K (Set.range fun k : ℕ ↦ U.subtype ((gU ^ k) ⟨v, hvU⟩)) = U
          have hpow : ∀ k : ℕ, U.subtype ((gU ^ k) ⟨v, hvU⟩) = (g ^ k) v := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk =>
              rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
              exact congrArg g ihk
          simp_rw [hpow]
          exact (g.krylovSubmodule_def v).symm
        have hmem : x ∈ Submodule.map U.subtype
            (Submodule.span K (Set.range fun k : ℕ ↦ (gU ^ k) ⟨v, hvU⟩)) :=
          hmap.symm ▸ hx
        obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hmem
        have hyx' : y = ⟨x, hx⟩ := Subtype.ext hyx
        exact hyx' ▸ hy
      have h_restrict_dvd : gU.charpoly ∣ minpoly K g := by
        rw [← hcyc.minpoly_eq_charpoly]
        refine minpoly.dvd K gU ?_
        ext ⟨x, hx⟩
        have hint : IsIntertwining gU g U.subtype := by
          ext y; rfl
        have hcomm := (hint.aeval (minpoly K g)).apply ⟨x, hx⟩
        simpa [minpoly.aeval K g] using hcomm.symm
      have hfinQ : Module.finrank K (W ⧸ U) < n := by
        have hadd := Submodule.finrank_quotient_add_finrank U
        omega
      let gQ : Module.End K (W ⧸ U) := U.mapQ U g hinv
      have hQ_char : gQ.charpoly ∣ minpoly K gQ ^ Module.finrank K (W ⧸ U) :=
        ih (Module.finrank K (W ⧸ U)) hfinQ (W ⧸ U) rfl gQ
      have hQ_min : minpoly K gQ ∣ minpoly K g := by
        refine minpoly.dvd K gQ ?_
        refine LinearMap.ext fun q ↦ ?_
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U q
        have hint : IsIntertwining g gQ U.mkQ := by
          ext y; rfl
        have hcomm := (hint.aeval (minpoly K g)).apply x
        simpa [minpoly.aeval K g] using hcomm
      have hQ_dvd : gQ.charpoly ∣ minpoly K g ^ (n - 1) :=
        hQ_char.trans ((pow_dvd_pow_of_dvd hQ_min _).trans
          (pow_dvd_pow (minpoly K g) (by omega)))
      rw [hchar, show n = 1 + (n - 1) by omega, pow_add, pow_one]
      exact mul_dvd_mul h_restrict_dvd hQ_dvd

/-- Over a field `K`, an irreducible polynomial `p : K[X]` divides `f.charpoly` if and only if `p`
divides `minpoly K f`. -/
theorem dvd_charpoly_iff_dvd_minpoly (f : Module.End K V) {p : K[X]} (hp : Irreducible p) :
    p ∣ f.charpoly ↔ p ∣ minpoly K f :=
  ⟨fun h ↦ hp.prime.dvd_of_dvd_pow (h.trans (charpoly_dvd_minpoly_pow f)),
    fun h ↦ h.trans (minpoly_dvd_charpoly f)⟩

/-- Over a field `K` on any finite-dimensional `K`-vector space `V` (including `finrank K V = 0`,
where `f.charpoly = minpoly K f = 1`), a polynomial `q : K[X]` is coprime to `f.charpoly` if and
only if `q` is coprime to `minpoly K f`. -/
theorem isCoprime_charpoly_iff (f : Module.End K V) {q : K[X]} :
    IsCoprime q f.charpoly ↔ IsCoprime q (minpoly K f) :=
  ⟨fun hcop ↦ hcop.of_isCoprime_of_dvd_right (minpoly_dvd_charpoly f),
    fun hcop ↦ (hcop.pow_right (n := Module.finrank K V)).of_isCoprime_of_dvd_right
      (charpoly_dvd_minpoly_pow f)⟩

/-- Symmetric form of `LinearMap.isCoprime_charpoly_iff` with `f.charpoly` on the left:
`IsCoprime f.charpoly q ↔ IsCoprime (minpoly K f) q`. -/
theorem isCoprime_charpoly_left_iff (f : Module.End K V) {q : K[X]} :
    IsCoprime f.charpoly q ↔ IsCoprime (minpoly K f) q := by
  rw [isCoprime_comm, isCoprime_charpoly_iff, isCoprime_comm]

/-- On a positive-dimensional space `1 ≤ finrank K V`, `minpoly K f` has positive degree and
non-vacuously shares the same coprime polynomials as `f.charpoly` (whereas in dimension `0` both
polynomials equal `1`). -/
theorem isCoprime_charpoly_iff_of_one_le_finrank (f : Module.End K V) {q : K[X]}
    (hV : 1 ≤ Module.finrank K V) :
    0 < (minpoly K f).natDegree ∧ (IsCoprime q f.charpoly ↔ IsCoprime q (minpoly K f)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  exact ⟨minpoly.natDegree_pos (isIntegral f), isCoprime_charpoly_iff f⟩

end MinpolyRadical

/-! ### Concrete rank-3 separation witness (`charpoly ≠ minpoly`) -/

section SeparationWitness

/-- Nilpotent endomorphism of `Fin 3 → K` sending `(v₀, v₁, v₂)` to `(v₁, 0, 0)`, representing a
single `2 × 2` Jordan block plus a `1 × 1` zero block. -/
def finThreeNilpotent (K : Type*) [Semiring K] : Module.End K (Fin 3 → K) where
  toFun v := ![v 1, 0, 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Explicit vector formula for `LinearMap.finThreeNilpotent`. -/
theorem finThreeNilpotent_def (K : Type*) [Semiring K] (v : Fin 3 → K) :
    finThreeNilpotent K v = ![v 1, 0, 0] :=
  rfl

/-- The `0`-th coordinate of `finThreeNilpotent K v` equals `v 1`. -/
@[simp, grind =]
theorem finThreeNilpotent_apply_zero {K : Type*} [Semiring K] (v : Fin 3 → K) :
    finThreeNilpotent K v 0 = v 1 :=
  rfl

/-- The `1`-st coordinate of `finThreeNilpotent K v` vanishes. -/
@[simp, grind =]
theorem finThreeNilpotent_apply_one {K : Type*} [Semiring K] (v : Fin 3 → K) :
    finThreeNilpotent K v 1 = 0 :=
  rfl

/-- The `2`-nd coordinate of `finThreeNilpotent K v` vanishes. -/
@[simp, grind =]
theorem finThreeNilpotent_apply_two {K : Type*} [Semiring K] (v : Fin 3 → K) :
    finThreeNilpotent K v 2 = 0 :=
  rfl

/-- Over any commutative ring `R`, `finThreeNilpotent R` has characteristic polynomial `X ^ 3`. -/
theorem charpoly_finThreeNilpotent (R : Type*) [CommRing R] :
    (finThreeNilpotent R).charpoly = X ^ 3 := by
  let b := Pi.basisFun R (Fin 3)
  rw [← charpoly_toMatrix (finThreeNilpotent R) b]
  have htri : (toMatrix b b (finThreeNilpotent R)).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b]
  have hdiag : ∀ i : Fin 3, toMatrix b b (finThreeNilpotent R) i i = 0 := by
    intro i
    fin_cases i <;> simp [b]
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  simp_rw [hdiag, map_zero, sub_zero]
  rw [Fin.prod_univ_three]
  ring

/-- Over any field `K`, `finThreeNilpotent K` has minimal polynomial `X ^ 2`. -/
theorem minpoly_finThreeNilpotent (K : Type*) [Field K] :
    minpoly K (finThreeNilpotent K) = X ^ 2 := by
  have hsq : (finThreeNilpotent K) ^ 2 = 0 := by
    ext v i
    fin_cases i <;> simp [sq]
  have hne : finThreeNilpotent K ≠ 0 := by
    intro h0
    have h1 := congr_fun (DFunLike.congr_fun h0 ![0, 1, 0]) 0
    exact one_ne_zero h1
  have hdvd : minpoly K (finThreeNilpotent K) ∣ X ^ 2 := by
    refine minpoly.dvd K _ ?_
    simpa only [map_pow, aeval_X] using hsq
  obtain ⟨k, hk, hassoc⟩ := (dvd_prime_pow prime_X 2).mp hdvd
  have hmon : (minpoly K (finThreeNilpotent K)).Monic :=
    minpoly.monic (isIntegral _)
  have heq : minpoly K (finThreeNilpotent K) = X ^ k :=
    eq_of_monic_of_associated hmon (monic_X_pow k) hassoc
  interval_cases k
  · exfalso
    have h1 := minpoly.aeval K (finThreeNilpotent K)
    rw [heq, pow_zero, map_one] at h1
    have h10 := congr_fun (DFunLike.congr_fun h1 ![1, 0, 0]) 0
    exact one_ne_zero h10
  · exfalso
    have h1 := minpoly.aeval K (finThreeNilpotent K)
    rw [heq, pow_one, aeval_X] at h1
    exact hne h1
  · exact heq

/-- Over any field `K`, `finThreeNilpotent K` on `Fin 3 → K` witnesses a strict intermediate
characteristic polynomial: `minpoly K f = X ^ 2` strictly divides `f.charpoly = X ^ 3`, which in
turn strictly divides `minpoly K f ^ finrank K (Fin 3 → K) = X ^ 6`. -/
theorem exists_fin_three_charpoly_ne_minpoly (K : Type*) [Field K] :
    ∃ f : Module.End K (Fin 3 → K),
      f.charpoly ≠ minpoly K f ∧
      minpoly K f ∣ f.charpoly ∧
      f.charpoly ∣ minpoly K f ^ Module.finrank K (Fin 3 → K) ∧
      f.charpoly ≠ minpoly K f ^ Module.finrank K (Fin 3 → K) := by
  refine ⟨finThreeNilpotent K, ?_, minpoly_dvd_charpoly _, charpoly_dvd_minpoly_pow _, ?_⟩
  · rw [charpoly_finThreeNilpotent, minpoly_finThreeNilpotent]
    intro h
    have hd := congrArg Polynomial.natDegree h
    simp at hd
  · rw [charpoly_finThreeNilpotent, minpoly_finThreeNilpotent, Module.finrank_fin_fun, ← pow_mul]
    intro h
    have hd := congrArg Polynomial.natDegree h
    simp at hd

end SeparationWitness

end LinearMap
