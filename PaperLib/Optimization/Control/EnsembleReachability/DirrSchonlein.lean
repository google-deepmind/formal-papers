/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Controllability.KroneckerIndices
public import PaperLib.Optimization.Control.EnsembleReachability.UniformEquivalence
public import PaperLib.Topology.Path.PlanarArc

import PaperLib.Analysis.Complex.SimpleRootPaths
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Topology.Algebra.Polynomial.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Dirr–Schönlein Spectral Mergelyan Sufficiency for Uniform Ensemble Reachability

Dirr–Schönlein sufficient conditions for uniform ensemble reachability of parameter-dependent
linear control systems `(A θ, B θ)` over compact real intervals `Set.Icc a b`, homeomorphs of
`unitInterval`, and planar Jordan arcs `Complex.IsJordanArc K`, together with real descent and
sharpness witnesses. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **Field-extension invariance of Hermite indices**: entrywise application of any field
   homomorphism `f : K →+* L` preserves Hermite pivots and Hermite indices.
2. **Hermite companion block algebra and spectral containment**: on the block upper-triangular
   subalgebra `blockTriangularSubalgebra R R b` associated with `blockFinEquiv h hsum`, extracting
   the `(j, j)` diagonal block defines an algebra homomorphism `Matrix.blockDiagAlgHom` whose
   characteristic polynomial product equals `M.charpoly`.
3. **Single-block spectral Mergelyan approximation**: uniform approximation of continuous vector
   targets on a cyclic companion family with simple spectra and disjoint spectral fibers.
4. **Dirr–Schönlein sufficiency and real descent**: polynomial, discrete, continuous, and
   fixed-horizon uniform ensemble reachability under `(N1)` controllability, `(N2)` spectral
   disjointness, `(S)` characteristic-polynomial separability, and `(H)` constant Hermite indices,
   plus real descent on `Set.Icc a b`.
5. **Non-vacuity and sharpness witnesses**: concrete `2 × 2` non-diagonal upper-shear witnesses and
   a nilpotent-shear counterexample demonstrating sharpness of separability `(S)`.

## Main definitions

- `Matrix.blockDiagAlgHom`: projection algebra homomorphism extracting the `(j, j)` diagonal block
  from `blockTriangularSubalgebra R R (fun c ↦ ((blockFinEquiv h hsum).symm c).1)`.

## Main results

- `Matrix.isHermitePivot_map_iff`, `Matrix.hermiteIndices_map`: field-extension invariance of
  Hermite pivots and Hermite indices.
- `Matrix.blockDiagAlgHom_def`, `Matrix.blockDiagAlgHom_apply`, `Matrix.blockTriangular_aeval`,
  `Matrix.aeval_blockDiagAlgHom`, `Matrix.aeval_mulVec_single_block_eq_zero_of_lt`,
  `Matrix.aeval_mulVec_single_block_eq`, `Matrix.charpoly_eq_prod_blockDiagAlgHom`,
  `Matrix.separable_charpoly_blockDiagAlgHom`, `Matrix.spectrum_blockDiagAlgHom_subset`:
  functional calculus, characteristic-polynomial factorization, and spectral containment for
  diagonal blocks of block upper-triangular matrices.
- `Matrix.exists_poly_norm_aeval_mulVec_single_sub_lt`: single-block spectral Mergelyan
  approximation for continuous cyclic companion families.
- `Matrix.isPolynomialEnsembleReachable_of_isHermiteConstant_of_separable`,
  `Matrix.dirrSchonlein_of_homeomorph_unitInterval`,
  `Matrix.isDiscreteUniformEnsembleReachable_of_isHermiteConstant_of_separable`,
  `Matrix.isContinuousUniformEnsembleReachable_of_isHermiteConstant_of_separable`,
  `Matrix.isContinuousUniformEnsembleReachableAt_of_isHermiteConstant_of_separable`,
  `Matrix.isPolynomialEnsembleReachable_of_isJordanArc`, `Matrix.dirrSchonlein_of_isJordanArc`,
  `Matrix.dirrSchonlein_of_Icc`, `Matrix.isPolynomialEnsembleReachable_of_complex_map`,
  `Matrix.dirrSchonlein_real`: Dirr–Schönlein uniform ensemble reachability sufficiency and real
  descent.
- `Matrix.dirrSchonlein_real_fin_two_witness`, `Matrix.dirrSchonlein_complex_Icc_witness`,
  `Matrix.dirrSchonlein_separable_sharpness_witness`: positive non-diagonal witnesses and
  separability sharpness counterexample.

## References

- G. Dirr and M. Schönlein, *Uniform and $L$-ensemble reachability of parameter-dependent linear
  systems*, J. Differential Equations **283** (2021), 216–262,
  DOI `10.1016/j.jde.2021.02.032`.
- U. Helmke and M. Schönlein, *Uniform ensemble controllability for one-parameter families of
  time-invariant linear systems*, Systems Control Lett. **71** (2014), 69–77,
  DOI `10.1016/j.sysconle.2014.05.015`.
- J.-M. Coron, *Control and Nonlinearity*, Mathematical Surveys and Monographs **136**, American
  Mathematical Society, Providence, RI, 2009, DOI `10.1090/surv/136`.
- J. Zabczyk, *Mathematical Control Theory*, Birkhäuser Boston, 2020,
  DOI `10.1007/978-0-8176-4733-9`.
* Michael Schönlein, *Feedback equivalence and uniform ensemble reachability*, arXiv:2106.00658
  (2022) (source licensed under CC BY 4.0).

## Tags

ensemble reachability, Dirr-Schonlein, Hermite indices, Mergelyan approximation, control theory
-/

public section

open Complex MeasureTheory Polynomial Topology
open scoped unitInterval

namespace Matrix

/-! ### 1. Field-extension invariance of Hermite indices -/

section FieldExtensionHermite

private lemma mem_span_map_iff_mem_span {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {n : ℕ} (S : Set (Fin n → K)) (w : Fin n → K) :
    (fun i ↦ f (w i)) ∈ Submodule.span L ((fun u i ↦ f (u i)) '' S) ↔ w ∈ Submodule.span K S := by
  constructor
  · intro hwL
    by_contra hwK
    let U : Submodule K (Fin n → K) := Submodule.span K S
    obtain ⟨U', hUU'⟩ := Submodule.exists_isCompl U
    let p : (Fin n → K) →ₗ[K] (Fin n → K) := LinearMap.id - U.projection U' hUU'
    have hpw_ne : p w ≠ 0 := fun h0 ↦ hwK <|
      (sub_eq_zero.mp h0 : w = U.projection U' hUU' w) ▸ Submodule.projection_apply_mem hUU' w
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hpw_ne
    let φ : (Fin n → K) →ₗ[K] K := (LinearMap.proj i₀).comp p
    let y : Fin n → K := fun i ↦ φ (Pi.single i 1)
    have hdot : ∀ z : Fin n → K, y ⬝ᵥ z = φ z := fun z ↦ by
      have hdecomp : z = ∑ i : Fin n, z i • Pi.single (M := fun _ : Fin n ↦ K) i 1 := by
        ext r
        simp [Pi.single_apply]
      conv_rhs => rw [hdecomp, map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, y]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hdot_S : ∀ u ∈ S, y ⬝ᵥ u = 0 := fun u hu ↦ by
      simp [hdot, φ, p, Submodule.projection_apply_of_mem_left hUU' (Submodule.subset_span hu)]
    let yL : Fin n → L := fun i ↦ f (y i)
    have hdot_apply : ∀ z : Fin n → K, yL ⬝ᵥ (fun i ↦ f (z i)) = f (y ⬝ᵥ z) := fun z ↦ by
      simp [dotProduct, yL, map_sum, map_mul]
    have hdot_span : ∀ z ∈ Submodule.span L ((fun u i ↦ f (u i)) '' S), yL ⬝ᵥ z = 0 := fun z hz ↦
      Submodule.span_induction
        (fun _ ⟨u, hu, hu'⟩ ↦ hu' ▸ by rw [hdot_apply u, hdot_S u hu, map_zero])
        (by simp) (fun _ _ _ _ ha hb ↦ by rw [dotProduct_add, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [dotProduct_smul, ha, smul_zero]) hz
    have hf0 : f (y ⬝ᵥ w) = 0 := hdot_apply w ▸ hdot_span _ hwL
    rw [map_eq_zero f, hdot w] at hf0
    exact hi₀ hf0
  · intro hw
    refine Submodule.span_induction (fun u hu ↦ Submodule.subset_span ⟨u, hu, rfl⟩)
      (by have h0 : (fun _ : Fin n ↦ f 0) = 0 := funext fun _ ↦ map_zero f
          change (fun _ ↦ f 0) ∈ _
          rw [h0]
          exact Submodule.zero_mem _)
      (fun a b _ _ ha hb ↦ by
        have hadd : (fun i ↦ f ((a + b) i)) = (fun i ↦ f (a i)) + fun i ↦ f (b i) :=
          funext fun i ↦ map_add f (a i) (b i)
        change (fun i ↦ f ((a + b) i)) ∈ _
        rw [hadd]
        exact add_mem ha hb)
      (fun c a _ ha ↦ by
        have hsmul : (fun i ↦ f ((c • a) i)) = f c • fun i ↦ f (a i) :=
          funext fun i ↦ map_mul f c (a i)
        change (fun i ↦ f ((c • a) i)) ∈ _
        rw [hsmul]
        exact Submodule.smul_mem _ _ ha) hw

/-- Entrywise application of a field homomorphism `f : K →+* L` preserves Hermite pivot
predicates `(A, B)`. -/
theorem isHermitePivot_map_iff {K L : Type*} [Field K] [Field L] {n m : ℕ} (f : K →+* L)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (j : Fin m) (k : Fin n) :
    IsHermitePivot (A.map f) (B.map f) j k ↔ IsHermitePivot A B j k := by
  let vK : Lex (Fin m × Fin n) → (Fin n → K) := fun p ↦ A ^ ((ofLex p).2 : ℕ) *ᵥ B.col (ofLex p).1
  let vL : Lex (Fin m × Fin n) → (Fin n → L) :=
    fun p ↦ (A.map f) ^ ((ofLex p).2 : ℕ) *ᵥ (B.map f).col (ofLex p).1
  have hvL : ∀ p, vL p = fun i ↦ f (vK p i) := fun p ↦ by
    have hpow : (A.map f) ^ ((ofLex p).2 : ℕ) = (A ^ ((ofLex p).2 : ℕ)).map f :=
      (Matrix.map_pow A f ((ofLex p).2 : ℕ)).symm
    ext i
    simp [vL, vK, hpow, Matrix.mulVec, dotProduct, map_sum, map_mul]
  have himg : vL '' {q : Lex (Fin m × Fin n) | q < toLex (j, k)} =
      (fun u i ↦ f (u i)) '' (vK '' {q : Lex (Fin m × Fin n) | q < toLex (j, k)}) := by
    ext x
    simp only [Set.mem_image]
    exact ⟨fun ⟨q, hq, hx⟩ ↦ ⟨vK q, ⟨q, hq, rfl⟩, hx ▸ (hvL q).symm⟩,
      fun ⟨_, ⟨q, hq, rfl⟩, hx⟩ ↦ ⟨q, hq, hx ▸ hvL q⟩⟩
  rw [isHermitePivot_def, isHermitePivot_def, Submodule.isGreedyPivot_def,
    Submodule.isGreedyPivot_def]
  change ¬ (vL (toLex (j, k)) ∈ Submodule.span L (vL '' {q | q < toLex (j, k)})) ↔
    ¬ (vK (toLex (j, k)) ∈ Submodule.span K (vK '' {q | q < toLex (j, k)}))
  rw [himg, hvL (toLex (j, k)), mem_span_map_iff_mem_span]

/-- **Field-extension invariance of Hermite indices**: for any field homomorphism `f : K →+* L`,
`hermiteIndices (A.map f) (B.map f) = hermiteIndices A B`. -/
theorem hermiteIndices_map {K L : Type*} [Field K] [Field L] {n m : ℕ} (f : K →+* L)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    hermiteIndices (A.map f) (B.map f) = hermiteIndices A B := by
  ext j
  simp only [hermiteIndices_def]
  congr 1
  ext k
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, isHermitePivot_map_iff]

end FieldExtensionHermite

/-! ### 2. Hermite companion block algebra homomorphism and charpoly factorization -/

section BlockDiagAlgHom
variable {R : Type*} [CommSemiring R] {m n : ℕ} (h : Fin m → ℕ) (hsum : ∑ j, h j = n)

/-- Projection algebra homomorphism extracting the `(j, j)` diagonal block of size `h j × h j`
from `blockTriangularSubalgebra R R rowBlock` associated with `e := blockFinEquiv h hsum`. -/
@[expose]
def blockDiagAlgHom (j : Fin m) :
    blockTriangularSubalgebra R R (fun c ↦ ((blockFinEquiv h hsum).symm c).1) →ₐ[R]
      Matrix (Fin (h j)) (Fin (h j)) R where
  toFun X := Matrix.of fun l' l ↦
    (X : Matrix (Fin n) (Fin n) R) (blockFinEquiv h hsum ⟨j, l'⟩) (blockFinEquiv h hsum ⟨j, l⟩)
  map_one' := by ext l' l; simp [Matrix.one_apply]
  map_mul' X Y := by
    ext l' l
    simp only [Subalgebra.coe_mul, Matrix.mul_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp (blockFinEquiv h hsum), Fintype.sum_sigma, Finset.sum_eq_single j]
    · intro j' _ hjj'
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases lt_or_gt_of_ne hjj' with hjlt | hjgt
      · rw [X.property
            (by dsimp only; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hjlt),
          zero_mul]
      · rw [Y.property
            (by dsimp only; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hjgt),
          mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_univ j)).elim
  map_zero' := by ext; simp
  map_add' X Y := by ext; simp
  commutes' r := by ext l' l; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

/-- Definitional unfolding of `Matrix.blockDiagAlgHom`. -/
theorem blockDiagAlgHom_def (j : Fin m)
    (X : blockTriangularSubalgebra R R (fun c ↦ ((blockFinEquiv h hsum).symm c).1)) :
    blockDiagAlgHom h hsum j X = Matrix.of fun l' l ↦
      (X : Matrix (Fin n) (Fin n) R) (blockFinEquiv h hsum ⟨j, l'⟩)
        (blockFinEquiv h hsum ⟨j, l⟩) := rfl

/-- Entrywise evaluation of `Matrix.blockDiagAlgHom`. -/
@[simp, grind =]
theorem blockDiagAlgHom_apply (j : Fin m)
    (X : blockTriangularSubalgebra R R (fun c ↦ ((blockFinEquiv h hsum).symm c).1))
    (l' l : Fin (h j)) :
    blockDiagAlgHom h hsum j X l' l =
      (X : Matrix (Fin n) (Fin n) R) (blockFinEquiv h hsum ⟨j, l'⟩)
        (blockFinEquiv h hsum ⟨j, l⟩) := rfl

/-- Polynomial functional calculus on a block upper-triangular matrix `M` preserves block upper
triangularity. -/
theorem blockTriangular_aeval {M : Matrix (Fin n) (Fin n) R}
    (hM : M.BlockTriangular (fun c ↦ ((blockFinEquiv h hsum).symm c).1)) (q : R[X]) :
    (Polynomial.aeval M q).BlockTriangular (fun c ↦ ((blockFinEquiv h hsum).symm c).1) :=
  let b : Fin n → Fin m := fun c ↦ ((blockFinEquiv h hsum).symm c).1
  let Msub : blockTriangularSubalgebra R R b := ⟨M, hM⟩
  (Polynomial.aeval_algHom_apply (blockTriangularSubalgebra R R b).val Msub q) ▸
    (Polynomial.aeval Msub q).property

/-- The `(j, j)`-th block of `Polynomial.aeval M q` equals `Polynomial.aeval (C_j) q`. -/
theorem aeval_blockDiagAlgHom {M : Matrix (Fin n) (Fin n) R}
    (hM : M.BlockTriangular (fun c ↦ ((blockFinEquiv h hsum).symm c).1)) (q : R[X])
    (j : Fin m) (l' l : Fin (h j)) :
    (Polynomial.aeval M q) (blockFinEquiv h hsum ⟨j, l'⟩) (blockFinEquiv h hsum ⟨j, l⟩) =
      Polynomial.aeval (blockDiagAlgHom h hsum j ⟨M, hM⟩) q l' l := by
  let b : Fin n → Fin m := fun c ↦ ((blockFinEquiv h hsum).symm c).1
  let Msub : blockTriangularSubalgebra R R b := ⟨M, hM⟩
  have h1 : (Polynomial.aeval Msub q : Matrix (Fin n) (Fin n) R) = Polynomial.aeval M q :=
    (Polynomial.aeval_algHom_apply (blockTriangularSubalgebra R R b).val Msub q).symm
  rw [Polynomial.aeval_algHom_apply (blockDiagAlgHom h hsum j) Msub q, blockDiagAlgHom_apply, h1]

/-- For a block upper-triangular matrix `M`, applying `Polynomial.aeval M q` to the first standard
basis vector of block `j₀` vanishes in all strictly lower blocks `j' > j₀`. -/
theorem aeval_mulVec_single_block_eq_zero_of_lt {M : Matrix (Fin n) (Fin n) R}
    (hM : M.BlockTriangular (fun c ↦ ((blockFinEquiv h hsum).symm c).1)) (q : R[X])
    {j₀ j' : Fin m} (hjj' : j₀ < j') (hhj₀ : 0 < h j₀) (l' : Fin (h j')) :
    (Polynomial.aeval M q *ᵥ Pi.single (blockFinEquiv h hsum ⟨j₀, ⟨0, hhj₀⟩⟩) 1)
        (blockFinEquiv h hsum ⟨j', l'⟩) = 0 := by
  rw [mulVec_single_one, col_apply]
  exact blockTriangular_aeval h hsum hM q
    (by dsimp only; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hjj')

/-- Inside block `j₀`, applying `Polynomial.aeval M q` to the first standard basis vector of block
`j₀` agrees with applying `Polynomial.aeval (C_{j₀}) q` to `Pi.single ⟨0, hhj₀⟩ 1`. -/
theorem aeval_mulVec_single_block_eq {M : Matrix (Fin n) (Fin n) R}
    (hM : M.BlockTriangular (fun c ↦ ((blockFinEquiv h hsum).symm c).1)) (q : R[X])
    {j₀ : Fin m} (hhj₀ : 0 < h j₀) (l' : Fin (h j₀)) :
    (Polynomial.aeval M q *ᵥ Pi.single (blockFinEquiv h hsum ⟨j₀, ⟨0, hhj₀⟩⟩) 1)
        (blockFinEquiv h hsum ⟨j₀, l'⟩) =
      (Polynomial.aeval (blockDiagAlgHom h hsum j₀ ⟨M, hM⟩) q *ᵥ Pi.single ⟨0, hhj₀⟩ 1) l' := by
  rw [mulVec_single_one, col_apply, mulVec_single_one, col_apply]
  exact aeval_blockDiagAlgHom h hsum hM q j₀ l' ⟨0, hhj₀⟩

end BlockDiagAlgHom

section BlockCharpoly
variable {m n : ℕ} (h : Fin m → ℕ) (hsum : ∑ j, h j = n)

private def squareBlockEquiv (j : Fin m) :
    {c : Fin n // ((blockFinEquiv h hsum).symm c).1 = j} ≃ Fin (h j) where
  toFun c := ((blockFinEquiv h hsum).symm c.val).2.cast (congrArg h c.property)
  invFun l := ⟨blockFinEquiv h hsum ⟨j, l⟩, by simp only [Equiv.symm_apply_apply]⟩
  left_inv c := Subtype.ext <| (blockFinEquiv h hsum).symm.injective <| by
    rw [Equiv.symm_apply_apply]
    exact Sigma.ext c.property.symm (Fin.heq_ext_iff (congrArg h c.property.symm) |>.mpr rfl)
  right_inv l := by
    apply Fin.ext; dsimp only; rw [Fin.val_cast]
    exact congrArg (fun p : Σ i, Fin (h i) ↦ (p.2 : ℕ))
      (Equiv.symm_apply_apply (blockFinEquiv h hsum) ⟨j, l⟩)

/-- **Characteristic polynomial factorization for Hermite block upper-triangular matrices**:
`M.charpoly = ∏ j : Fin m, (blockDiagAlgHom h hsum j ⟨M, hM⟩).charpoly`. -/
theorem charpoly_eq_prod_blockDiagAlgHom {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (hM : M.BlockTriangular (fun c ↦ ((blockFinEquiv h hsum).symm c).1)) :
    M.charpoly = ∏ j : Fin m, (blockDiagAlgHom h hsum j ⟨M, hM⟩).charpoly := by
  classical
  let b : Fin n → Fin m := fun c ↦ ((blockFinEquiv h hsum).symm c).1
  rw [hM.charpoly_eq]
  have hblk : ∀ j : Fin m, (M.toSquareBlock b j).charpoly =
      (blockDiagAlgHom h hsum j ⟨M, hM⟩).charpoly := fun j ↦ by
    have hre : (M.toSquareBlock b j).reindex (squareBlockEquiv h hsum j)
        (squareBlockEquiv h hsum j) = blockDiagAlgHom h hsum j ⟨M, hM⟩ := by ext l' l; rfl
    rw [← hre, charpoly_reindex]
  refine (Finset.prod_congr rfl fun j _ ↦ hblk j).trans
    (Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_)
  have : IsEmpty (Fin (h j)) := ⟨fun l ↦ hj (Finset.mem_image.mpr
    ⟨blockFinEquiv h hsum ⟨j, l⟩, Finset.mem_univ _, by simp only [Equiv.symm_apply_apply]⟩)⟩
  exact Matrix.charpoly_isEmpty

/-- Each diagonal block `blockDiagAlgHom h hsum j ⟨M, hM⟩` inherits separability of its
characteristic polynomial from `M`. -/
theorem separable_charpoly_blockDiagAlgHom {K : Type*} [Field K] {M : Matrix (Fin n) (Fin n) K}
    (hM : M.BlockTriangular (fun c ↦ ((blockFinEquiv h hsum).symm c).1))
    (hsep : M.charpoly.Separable) (j : Fin m) :
    (blockDiagAlgHom h hsum j ⟨M, hM⟩).charpoly.Separable :=
  hsep.of_dvd <| by
    rw [charpoly_eq_prod_blockDiagAlgHom h hsum hM]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

/-- The spectrum of each diagonal block `blockDiagAlgHom h hsum j ⟨M, hM⟩` is contained in
`spectrum K M`. -/
theorem spectrum_blockDiagAlgHom_subset {K : Type*} [Field K] {M : Matrix (Fin n) (Fin n) K}
    (hM : M.BlockTriangular (fun c ↦ ((blockFinEquiv h hsum).symm c).1)) (j : Fin m) :
    spectrum K (blockDiagAlgHom h hsum j ⟨M, hM⟩) ⊆ spectrum K M := fun z hz ↦ by
  rw [mem_spectrum_iff_isRoot_charpoly] at hz ⊢
  rw [charpoly_eq_prod_blockDiagAlgHom h hsum hM, Polynomial.IsRoot.def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hz.eq_zero

end BlockCharpoly

/-! ### 3. Single-block spectral Mergelyan approximation -/

section SingleBlockSpectralMergelyan

private lemma aeval_eq_sum_eval_smul_lagrange_basis {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (μ : Fin d → ℂ) (hμ : Function.Injective μ)
    (hchar : A.charpoly = ∏ r : Fin d, (Polynomial.X - Polynomial.C (μ r))) (p : ℂ[X]) :
    Polynomial.aeval A p =
      ∑ r : Fin d, p.eval (μ r) • Polynomial.aeval A (Lagrange.basis Finset.univ μ r) := by
  let L : ℂ[X] := Lagrange.interpolate Finset.univ μ fun r ↦ p.eval (μ r)
  have hdvd : A.charpoly ∣ p - L := by
    rw [hchar]
    refine Finset.prod_dvd_of_coprime ((Polynomial.pairwise_coprime_X_sub_C hμ).set_pairwise _)
      fun r _ ↦ Polynomial.dvd_iff_isRoot.mpr ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub,
      Lagrange.eval_interpolate_at_node _ hμ.injOn (Finset.mem_univ r), sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have haeval_eq : Polynomial.aeval A p = Polynomial.aeval A L := sub_eq_zero.mp <| by
    rw [← map_sub, hq, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  rw [haeval_eq]
  simp only [L, Lagrange.interpolate_apply, map_sum, map_mul, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma continuous_aeval_lagrange_basis {P : Type*} [TopologicalSpace P] {d : ℕ}
    {C : P → Matrix (Fin d) (Fin d) ℂ} (hC : Continuous C) (μ : Fin d → C(P, ℂ))
    (hμ_pinj : ∀ θ : P, Function.Injective (fun r ↦ μ r θ)) (r : Fin d) :
    Continuous fun θ : P ↦
      Polynomial.aeval (C θ) (Lagrange.basis Finset.univ (fun s ↦ μ s θ) r) := by
  let B : P → ℂ[X] := fun θ ↦ Lagrange.basis Finset.univ (fun s ↦ μ s θ) r
  have hB_eq : ∀ θ : P, B θ =
      Polynomial.C (∏ j ∈ Finset.univ.erase r, (μ r θ - μ j θ)⁻¹) *
        ∏ j ∈ Finset.univ.erase r, (Polynomial.X - Polynomial.C (μ j θ)) := fun θ ↦ by
    simp only [B, Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod]
  have heq : (fun θ : P ↦ Polynomial.aeval (C θ) (B θ)) =
      fun θ ↦ ∑ k ∈ Finset.range (d + 1), (B θ).coeff k • C θ ^ k := funext fun θ ↦ by
    refine Polynomial.aeval_eq_sum_range' ?_ (C θ)
    rw [Lagrange.natDegree_basis (hμ_pinj θ).injOn (Finset.mem_univ r), Finset.card_univ,
      Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.sub_le d 1)
  change Continuous fun θ : P ↦ Polynomial.aeval (C θ) (B θ)
  rw [heq]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  have hcoeff : Continuous fun θ : P ↦ (B θ).coeff k := by
    rw [show (fun θ : P ↦ (B θ).coeff k) = fun θ : P ↦
        (∏ j ∈ Finset.univ.erase r, (μ r θ - μ j θ)⁻¹) *
          (∏ j ∈ Finset.univ.erase r, (Polynomial.X - Polynomial.C (μ j θ))).coeff k from
      funext fun θ ↦ by rw [hB_eq θ, Polynomial.coeff_C_mul]]
    refine Continuous.mul (continuous_finsetProd _ fun j hj ↦ ?_)
      ((TauCeti.Polynomial.continuous_coeff_prod_X_sub_C (Finset.univ.erase r) k).comp
        (continuous_pi fun j ↦ (μ j).continuous))
    exact ((μ r).continuous.sub (μ j).continuous).inv₀ fun θ ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1.symm (hμ_pinj θ h)
  exact hcoeff.smul (hC.pow k)

private lemma exists_continuousOn_disjoint_range_extension {P : Type*} [TopologicalSpace P]
    [CompactSpace P] {d : ℕ} (μ : Fin d → C(P, ℂ)) (φ : Fin d → C(P, ℂ))
    (hμ_inj : ∀ r, Function.Injective (μ r))
    (hμ_pair : Pairwise fun r s ↦ Disjoint (Set.range (μ r)) (Set.range (μ s))) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ (⋃ r : Fin d, Set.range (μ r)) ∧
      ∀ (r : Fin d) (θ : P), Φ (μ r θ) = φ r θ := by
  classical
  let K : Fin d → Set ℂ := fun r ↦ Set.range (μ r)
  let eK : ∀ r : Fin d, P ≃ₜ K r := fun r ↦
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective (μ r) (hμ_inj r))
      ((μ r).continuous.subtype_mk _)
  let Φ : ℂ → ℂ := fun z ↦
    if h : ∃ p : Fin d × P, μ p.1 p.2 = z then φ (Classical.choose h).1 (Classical.choose h).2
    else 0
  have hΦ_eval : ∀ (r : Fin d) (θ : P), Φ (μ r θ) = φ r θ := fun r θ ↦ by
    have hex : ∃ p : Fin d × P, μ p.1 p.2 = μ r θ := ⟨(r, θ), rfl⟩
    let p := Classical.choose hex
    have hp : μ p.1 p.2 = μ r θ := Classical.choose_spec hex
    have hp1 : p.1 = r := by
      by_contra hne
      exact (Set.disjoint_left.mp (hμ_pair hne) ⟨p.2, rfl⟩ ⟨θ, hp.symm⟩).elim
    simp only [Φ, hex, dite_eq_left]
    have hp2 : p.2 = θ := hμ_inj r (hp1 ▸ hp)
    rw [show Classical.choose hex = (r, θ) from Prod.ext hp1 hp2]
  refine ⟨Φ, fun z₀ hz₀ ↦ ?_, hΦ_eval⟩
  obtain ⟨r₀, hr₀⟩ := Set.mem_iUnion.mp hz₀
  let U : Set ℂ := (⋃ s ∈ Finset.univ.erase r₀, K s)ᶜ
  have hU_open : IsOpen U :=
    (Finset.isCompact_biUnion _ fun s _ ↦ isCompact_range (μ s).continuous).isClosed.isOpen_compl
  have hz₀U : z₀ ∈ U := by
    simp only [U, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase, not_exists]
    rintro s ⟨hs, _⟩ hzs
    exact Set.disjoint_left.mp (hμ_pair hs.symm) hr₀ hzs
  have hU_inter : (⋃ r : Fin d, K r) ∩ U = K r₀ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iUnion, U, Set.mem_compl_iff, Finset.mem_erase,
      not_exists]
    refine ⟨fun ⟨⟨s, hzs⟩, hnot⟩ ↦ ?_, fun hzr₀ ↦ ⟨⟨r₀, hzr₀⟩, fun s ⟨hs, _⟩ hzs ↦
      Set.disjoint_left.mp (hμ_pair hs.symm) hzr₀ hzs⟩⟩
    by_cases h : s = r₀
    · exact h ▸ hzs
    · exact (hnot s ⟨h, Finset.mem_univ s⟩ hzs).elim
  rw [← continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hz₀U)), hU_inter]
  refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousWithinAt hr₀
  have hsub : (K r₀).domRestrict Φ = (φ r₀) ∘ (eK r₀).symm := funext fun x ↦ by
    have hxval : (x : ℂ) = μ r₀ ((eK r₀).symm x) := by
      have h1 : (eK r₀ ((eK r₀).symm x) : ℂ) = μ r₀ ((eK r₀).symm x) := rfl
      rw [← h1, (eK r₀).apply_symm_apply x]
    change Φ x.val = φ r₀ ((eK r₀).symm x)
    rw [hxval, hΦ_eval r₀ ((eK r₀).symm x)]
  rw [hsub]
  exact (φ r₀).continuous.comp (eK r₀).symm.continuous

/-- **Single-block spectral Mergelyan approximation**: for a continuous cyclic-companion family
`C : P → Matrix (Fin d) (Fin d) ℂ` (`0 < d`) over `eP : unitInterval ≃ₜ P` with everywhere
separable characteristic polynomial and disjoint spectra across distinct parameters, every
continuous target `g : C(P, Fin d → ℂ)` can be uniformly approximated within `δ > 0` by
`θ ↦ Polynomial.aeval (C θ) p *ᵥ Pi.single ⟨0, hd⟩ 1` for a single polynomial `p : ℂ[X]`. -/
theorem exists_poly_norm_aeval_mulVec_single_sub_lt {P : Type*} [TopologicalSpace P]
    (eP : unitInterval ≃ₜ P) {d : ℕ} (hd : 0 < d) {C : P → Matrix (Fin d) (Fin d) ℂ}
    (hC : Continuous C) (hsep : ∀ θ : P, (C θ).charpoly.Separable)
    (hdisj : ∀ θ₁ θ₂ : P, θ₁ ≠ θ₂ → Disjoint (spectrum ℂ (C θ₁)) (spectrum ℂ (C θ₂)))
    (hcyc : ∀ (θ : P) (k : ℕ) (hk : k < d),
      (C θ) ^ k *ᵥ Pi.single ⟨0, hd⟩ 1 = Pi.single ⟨k, hk⟩ 1)
    (g : C(P, Fin d → ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℂ[X], ∀ θ : P, ‖Polynomial.aeval (C θ) p *ᵥ Pi.single ⟨0, hd⟩ 1 - g θ‖ < δ := by
  classical
  -- Step 1: Select continuous, injective, pairwise-disjoint eigenvalue Jordan arcs `K r`.
  have : CompactSpace P := eP.compactSpace
  obtain ⟨μ, hμ_pinj, _, hμ_prod, hμ_inj, hμ_pair, _⟩ :=
    exists_continuous_eigenvalues_disjoint_homeomorph_unitInterval eP hC hsep hdisj
  let K : Fin d → Set ℂ := fun r ↦ Set.range (μ r)
  let eK : ∀ r : Fin d, P ≃ₜ K r := fun r ↦
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective (μ r) (hμ_inj r))
      ((μ r).continuous.subtype_mk _)
  have hK_arc : ∀ r : Fin d, IsJordanArc (K r) := fun r ↦
    isJordanArc_iff_nonempty_homeomorph_unitInterval.mpr ⟨eP.trans (eK r)⟩
  -- Step 2: Glue the target interpolating polynomial values into `Φ` on `⋃ r, K r`.
  let q : P → ℂ[X] := fun θ ↦ ∑ k : Fin d, Polynomial.C (g θ k) * Polynomial.X ^ (k : ℕ)
  let φ : Fin d → C(P, ℂ) := fun r ↦
    ⟨fun θ ↦ (q θ).eval (μ r θ), by
      have hφ_eq : (fun θ : P ↦ (q θ).eval (μ r θ)) =
          fun θ ↦ ∑ k : Fin d, g θ k * (μ r θ) ^ (k : ℕ) :=
        funext fun θ ↦ by simp [q, Polynomial.eval_finsetSum]
      rw [hφ_eq]
      exact continuous_finsetSum _ fun k _ ↦
        ((continuous_apply k).comp g.continuous).mul ((μ r).continuous.pow (k : ℕ))⟩
  obtain ⟨Φ, hΦ_cont, hΦ_eval⟩ :=
    exists_continuousOn_disjoint_range_extension μ φ hμ_inj hμ_pair
  -- Step 3: Bound the Lagrange basis frame on `P` and apply disjoint-arc Mergelyan approximation.
  let e₀ : Fin d → ℂ := Pi.single ⟨0, hd⟩ 1
  let E : Fin d → P → Fin d → ℂ := fun r θ ↦
    Polynomial.aeval (C θ) (Lagrange.basis Finset.univ (fun s ↦ μ s θ) r) *ᵥ e₀
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_finsetSum _ fun r _ ↦
      ((continuous_aeval_lagrange_basis hC μ hμ_pinj r).matrix_mulVec
        continuous_const).norm).continuousOn
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  obtain ⟨p, hp⟩ := mergelyan_polynomial_approx_of_pairwise_disjoint_isJordanArc_iUnion
    hK_arc hμ_pair hΦ_cont (div_pos hδ hM'_pos)
  refine ⟨p, fun θ ↦ ?_⟩
  -- Step 4: Expand `(p - q θ)(C θ) e₀` in the pointwise Lagrange basis and bound by `δ`.
  have hq_deg : (q θ).degree < (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_sum_le Finset.univ _).trans_lt <|
      (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k _ ↦
        (Polynomial.degree_C_mul_X_pow_le (k : ℕ) (g θ k)).trans_lt (Nat.cast_lt.mpr k.isLt)
  have hq_interp : q θ = Lagrange.interpolate Finset.univ (fun r ↦ μ r θ) (fun r ↦ Φ (μ r θ)) := by
    rw [Lagrange.eq_interpolate (hμ_pinj θ).injOn hq_deg]
    exact Lagrange.interpolate_eq_of_values_eq_on _ _ fun r _ ↦ (hΦ_eval r θ).symm
  have hq_resp : Polynomial.aeval (C θ) (q θ) *ᵥ e₀ = g θ := by
    rw [map_sum, Matrix.sum_mulVec]
    have hterm : ∀ k : Fin d,
        Polynomial.aeval (C θ) (Polynomial.C (g θ k) * Polynomial.X ^ (k : ℕ)) *ᵥ e₀ =
          g θ k • Pi.single ⟨k.val, k.isLt⟩ 1 := fun k ↦ by
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rw [smul_mulVec, hcyc θ k.val k.isLt]
    simp_rw [hterm]
    ext i
    simp [Pi.single_apply]
  have hp_aeval := aeval_eq_sum_eval_smul_lagrange_basis (C θ) (fun r ↦ μ r θ) (hμ_pinj θ)
    (hμ_prod θ) p
  have hq_aeval : Polynomial.aeval (C θ) (q θ) = ∑ r : Fin d,
      Φ (μ r θ) • Polynomial.aeval (C θ) (Lagrange.basis Finset.univ (fun s ↦ μ s θ) r) := by
    conv_lhs => rw [hq_interp, Lagrange.interpolate_apply]
    simp only [map_sum, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  rw [show Polynomial.aeval (C θ) p *ᵥ e₀ - g θ =
      ∑ r : Fin d, (p.eval (μ r θ) - Φ (μ r θ)) • E r θ by
    rw [← hq_resp, ← sub_mulVec, hp_aeval, hq_aeval, ← Finset.sum_sub_distrib, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← sub_smul, smul_mulVec]]
  have hM_bound : ∑ r : Fin d, ‖E r θ‖ < M' := by
    have h1 := hM θ (Set.mem_univ θ)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at h1
    exact h1.trans_lt (lt_of_le_of_lt (le_max_left M 0) (lt_add_one _))
  calc
    ‖∑ r : Fin d, (p.eval (μ r θ) - Φ (μ r θ)) • E r θ‖
        ≤ ∑ r : Fin d, ‖Φ (μ r θ) - p.eval (μ r θ)‖ * ‖E r θ‖ :=
          (norm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun r _ ↦ by rw [norm_smul, norm_sub_rev])
    _ ≤ (δ / M') * ∑ r : Fin d, ‖E r θ‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
            (hp (μ r θ) (Set.mem_iUnion.mpr ⟨r, θ, rfl⟩)).le (norm_nonneg _)
    _ < (δ / M') * M' := mul_lt_mul_of_pos_left hM_bound (div_pos hδ hM'_pos)
    _ = δ := div_mul_cancel₀ δ hM'_pos.ne'

end SingleBlockSpectralMergelyan

/-! ### 4. Dirr–Schönlein sufficient condition and real descent -/

section DirrSchonleinComplex

private lemma hermite_fixedFrame_properties {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (h : Fin m → ℕ)
    (heq : hermiteIndices A B = h) (hsum : ∑ j, h j = n) :
    let e := blockFinEquiv h hsum
    let V : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun r c ↦ (A ^ ((e.symm c).2 : ℕ) *ᵥ B.col (e.symm c).1) r
    IsUnit V.det ∧ (V⁻¹ * A * V).BlockTriangular (fun c ↦ ((blockFinEquiv h hsum).symm c).1) ∧
      (∀ (j : Fin m) (hhj : 0 < h j), (V⁻¹ * B).col j = Pi.single (e ⟨j, ⟨0, hhj⟩⟩) 1) ∧
      (∀ (j : Fin m) (hhj : 0 < h j) (hM : V⁻¹ * A * V ∈ blockTriangularSubalgebra K K
          (fun c ↦ ((blockFinEquiv h hsum).symm c).1)) (k : ℕ) (hk : k < h j),
        (blockDiagAlgHom h hsum j ⟨V⁻¹ * A * V, hM⟩) ^ k *ᵥ Pi.single ⟨0, hhj⟩ 1 =
          Pi.single ⟨k, hk⟩ 1) := by
  subst heq
  intro e V
  refine ⟨isUnit_det_hermiteBasisMatrix A B hsum, ?_, fun j hhj ↦ ?_, fun j hhj hM k hk ↦ ?_⟩
  · intro r c hcr
    obtain ⟨pr, rfl⟩ := (blockFinEquiv (hermiteIndices A B) hsum).surjective r
    obtain ⟨pc, rfl⟩ := (blockFinEquiv (hermiteIndices A B) hsum).surjective c
    dsimp only at hcr
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hcr
    exact inv_mul_hermiteBasisMatrix_apply_eq_zero_of_lt A B hsum hcr pc.2 pr.2
  · exact inv_hermiteBasisMatrix_mul_col_of_pos A B hsum hhj
  · induction k with
    | zero => rw [pow_zero, one_mulVec]
    | succ k ih =>
      have hk' : k < hermiteIndices A B j := Nat.lt_of_succ_lt hk
      rw [pow_succ', ← mulVec_mulVec, ih hk']
      ext l'
      have h1 : (blockDiagAlgHom (hermiteIndices A B) hsum j ⟨V⁻¹ * A * V, hM⟩ *ᵥ
          Pi.single ⟨k, hk'⟩ 1) l' =
          ((hermiteBasisMatrix A B hsum)⁻¹ * A * hermiteBasisMatrix A B hsum)
            (blockFinEquiv (hermiteIndices A B) hsum ⟨j, l'⟩)
            (blockFinEquiv (hermiteIndices A B) hsum ⟨j, ⟨k, hk'⟩⟩) := by
        rw [mulVec_single_one, col_apply, blockDiagAlgHom_apply]
        rfl
      rw [h1, inv_mul_hermiteBasisMatrix_apply_of_add_one_lt A B hsum ⟨j, l'⟩ (l := ⟨k, hk'⟩) hk,
        Pi.single_apply]
      split_ifs with ha hb hb
      · rfl
      · exfalso
        exact hb (Fin.ext (congrArg (fun p : Σ i, Fin (hermiteIndices A B i) ↦ (p.2 : ℕ)) ha))
      · subst hb
        exact (ha rfl).elim
      · rfl

private lemma uer_four_of_poly {P 𝕜 : Type*} [TopologicalSpace P] [CompactSpace P] [RCLike 𝕜]
    {n m : ℕ} {A : P → Matrix (Fin n) (Fin n) 𝕜} {B : P → Matrix (Fin n) (Fin m) 𝕜}
    (hA : Continuous A) (hB : Continuous B) (hpoly : IsPolynomialEnsembleReachable A B) :
    IsPolynomialEnsembleReachable A B ∧ IsDiscreteUniformEnsembleReachable A B ∧
      IsContinuousUniformEnsembleReachable A B ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T A B :=
  ⟨hpoly, isDiscreteUniformEnsembleReachable_of_poly hpoly,
    isContinuousUniformEnsembleReachable_of_poly hA hB hpoly,
    fun T hT ↦ isContinuousUniformEnsembleReachableAt_of_poly hA hB hpoly T hT⟩

section HomeomorphUnitInterval
variable {P : Type*} [TopologicalSpace P] (eP : unitInterval ≃ₜ P) {n m : ℕ}
  {A : P → Matrix (Fin n) (Fin n) ℂ} {B : P → Matrix (Fin n) (Fin m) ℂ}
  (hA : Continuous A) (hB : Continuous B) (hctrl : ∀ θ : P, IsControllable (A θ) (B θ))
  (hdisj : ∀ θ₁ θ₂ : P, θ₁ ≠ θ₂ → Disjoint (spectrum ℂ (A θ₁)) (spectrum ℂ (A θ₂)))
  (hsep : ∀ θ : P, (A θ).charpoly.Separable)
  (hherm : ∀ θ₁ θ₂ : P, hermiteIndices (A θ₁) (B θ₁) = hermiteIndices (A θ₂) (B θ₂))
include eP hA hB hctrl hdisj hsep hherm

/-- **Dirr–Schönlein polynomial ensemble reachability theorem**: if `eP : unitInterval ≃ₜ P`,
`A : P → Matrix (Fin n) (Fin n) ℂ` and `B : P → Matrix (Fin n) (Fin m) ℂ` are continuous and
satisfy `(N1)`, `(N2)`, `(S)`, and `(H)`, then `(A, B)` is polynomially ensemble reachable. -/
theorem isPolynomialEnsembleReachable_of_isHermiteConstant_of_separable :
    IsPolynomialEnsembleReachable A B := by
  classical
  -- Step 1: Change to the continuous fixed-size Hermite basis frame `(M θ, G θ)`.
  have : CompactSpace P := eP.compactSpace
  let θ₀ : P := eP 0
  let h : Fin m → ℕ := hermiteIndices (A θ₀) (B θ₀)
  have hsum : ∑ j : Fin m, h j = n :=
    (sum_hermiteIndices_eq_iff_isControllable (A θ₀) (B θ₀)).mpr (hctrl θ₀)
  let e := blockFinEquiv h hsum
  let V : P → Matrix (Fin n) (Fin n) ℂ := fun θ ↦
    Matrix.of fun r c ↦ ((A θ) ^ ((e.symm c).2 : ℕ) *ᵥ (B θ).col (e.symm c).1) r
  have hV_cont : Continuous V := continuous_matrix fun r c ↦
    (continuous_apply r).comp ((hA.pow ((e.symm c).2 : ℕ)).matrix_mulVec
      (continuous_pi fun i ↦ (continuous_apply (e.symm c).1).comp ((continuous_apply i).comp hB)))
  have hV_det : ∀ θ : P, (V θ).det ≠ 0 := fun θ ↦
    (hermite_fixedFrame_properties (A θ) (B θ) h (hherm θ θ₀) hsum).1.ne_zero
  have hVinv_cont : Continuous fun θ : P ↦ (V θ)⁻¹ := Continuous.matrix_inv hV_cont hV_det
  have hVinv_det : ∀ θ : P, ((V θ)⁻¹).det ≠ 0 := fun θ ↦ by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (hV_det θ)
  let M : P → Matrix (Fin n) (Fin n) ℂ := fun θ ↦ (V θ)⁻¹ * A θ * V θ
  let G : P → Matrix (Fin n) (Fin m) ℂ := fun θ ↦ (V θ)⁻¹ * B θ
  have hM_cont : Continuous M := (hVinv_cont.matrix_mul hA).matrix_mul hV_cont
  have hG_cont : Continuous G := hVinv_cont.matrix_mul hB
  have hconj_iff : IsPolynomialEnsembleReachable M G ↔ IsPolynomialEnsembleReachable A B := by
    have hM_eq : (fun θ ↦ (V θ)⁻¹ * A θ * (V θ)⁻¹⁻¹) = M := funext fun θ ↦ by
      rw [Matrix.nonsing_inv_nonsing_inv (V θ) (hV_det θ).isUnit]
    exact hM_eq ▸ isPolynomialEnsembleReachable_conj_iff hVinv_cont hVinv_det
  rw [← hconj_iff, isPolynomialEnsembleReachable_iff_forall_lt hM_cont hG_cont]
  have hM_tri : ∀ θ : P, M θ ∈ blockTriangularSubalgebra ℂ ℂ (fun c ↦ (e.symm c).1) := fun θ ↦
    (hermite_fixedFrame_properties (A θ) (B θ) h (hherm θ θ₀) hsum).2.1
  have hM_char : ∀ θ : P, (M θ).charpoly = (A θ).charpoly := fun θ ↦ by
    calc ((V θ)⁻¹ * A θ * V θ).charpoly
        = (V θ * ((V θ)⁻¹ * A θ)).charpoly := Matrix.charpoly_mul_comm ((V θ)⁻¹ * A θ) (V θ)
      _ = ((V θ * (V θ)⁻¹) * A θ).charpoly := by rw [Matrix.mul_assoc]
      _ = (A θ).charpoly := by rw [Matrix.mul_nonsing_inv (V θ) (hV_det θ).isUnit, Matrix.one_mul]
  have hM_disj : ∀ θ₁ θ₂ : P, θ₁ ≠ θ₂ → Disjoint (spectrum ℂ (M θ₁)) (spectrum ℂ (M θ₂)) :=
    fun θ₁ θ₂ hne ↦ by
      have hspec : ∀ θ : P, spectrum ℂ (M θ) = spectrum ℂ (A θ) := fun θ ↦ by
        ext z
        rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly, hM_char θ]
      rw [hspec θ₁, hspec θ₂]
      exact hdisj θ₁ θ₂ hne
  -- Step 2: Eliminate upper blocks `t` down to `0` by backward induction on block count `t ≤ m`.
  have hind : ∀ t : ℕ, t ≤ m → ∀ (f : C(P, Fin n → ℂ)),
      (∀ (θ : P) (j : Fin m) (l : Fin (h j)), t ≤ (j : ℕ) → f θ (e ⟨j, l⟩) = 0) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ p : Fin m → ℂ[X], ∀ θ : P, ‖polyForcedResponse (M θ) (G θ) p - f θ‖ < ε := by
    intro t
    induction t with
    | zero =>
      intro _ f hf ε hε
      refine ⟨0, fun θ ↦ ?_⟩
      have hf0 : f θ = 0 := funext fun i ↦ by
        obtain ⟨⟨j, l⟩, rfl⟩ := e.surjective i
        exact hf θ j l (Nat.zero_le _)
      rw [polyForcedResponse_zero, hf0, sub_zero, norm_zero]
      exact hε
    | succ t ih =>
      intro ht f hf ε hε
      let j₀ : Fin m := ⟨t, ht⟩
      by_cases hhj₀ : 0 < h j₀
      · let Cj₀ : P → Matrix (Fin (h j₀)) (Fin (h j₀)) ℂ := fun θ ↦
          blockDiagAlgHom h hsum j₀ ⟨M θ, hM_tri θ⟩
        have hCj₀_cont : Continuous Cj₀ := continuous_matrix fun l' l ↦
          (continuous_apply (e ⟨j₀, l⟩)).comp ((continuous_apply (e ⟨j₀, l'⟩)).comp hM_cont)
        let g : C(P, Fin (h j₀) → ℂ) := ⟨fun θ l ↦ f θ (e ⟨j₀, l⟩), continuous_pi fun l ↦
          (continuous_apply (e ⟨j₀, l⟩)).comp f.continuous⟩
        obtain ⟨p₀, hp₀⟩ := exists_poly_norm_aeval_mulVec_single_sub_lt eP hhj₀ hCj₀_cont
          (fun θ ↦ separable_charpoly_blockDiagAlgHom h hsum (hM_tri θ)
            ((hM_char θ).symm ▸ hsep θ) j₀)
          (fun θ₁ θ₂ hne ↦ (hM_disj θ₁ θ₂ hne).mono
            (spectrum_blockDiagAlgHom_subset h hsum (hM_tri θ₁) j₀)
            (spectrum_blockDiagAlgHom_subset h hsum (hM_tri θ₂) j₀))
          (fun θ k hk ↦ (hermite_fixedFrame_properties (A θ) (B θ) h (hherm θ θ₀) hsum).2.2.2
            j₀ hhj₀ (hM_tri θ) k hk) g (half_pos hε)
        let pSingle : Fin m → ℂ[X] := Pi.single j₀ p₀
        let r₀ : P → Fin n → ℂ := fun θ ↦ polyForcedResponse (M θ) (G θ) pSingle
        have hr₀_cont : Continuous r₀ := continuous_polyForcedResponse hM_cont hG_cont pSingle
        have hr₀_eq : ∀ θ : P, r₀ θ =
            Polynomial.aeval (M θ) p₀ *ᵥ Pi.single (e ⟨j₀, ⟨0, hhj₀⟩⟩) 1 := fun θ ↦ by
          dsimp only [r₀]
          rw [polyForcedResponse_def, Finset.sum_eq_single j₀]
          · simp only [pSingle, Pi.single_eq_same]
            rw [(hermite_fixedFrame_properties (A θ) (B θ) h (hherm θ θ₀) hsum).2.2.1 j₀ hhj₀]
          · intro j _ hj
            simp [pSingle, hj]
          · intro hmem
            exact (hmem (Finset.mem_univ j₀)).elim
        let f' : C(P, Fin n → ℂ) :=
          ⟨fun θ i ↦ if ((e.symm i).1 : ℕ) < t then (f θ - r₀ θ) i else 0,
            continuous_pi fun i ↦ by
              by_cases hi : ((e.symm i).1 : ℕ) < t
              · simp only [hi, ↓reduceIte]
                exact (continuous_apply i).comp (f.continuous.sub hr₀_cont)
              · simp only [hi, ↓reduceIte]
                exact continuous_const⟩
        have hf'_zero : ∀ (θ : P) (j : Fin m) (l : Fin (h j)),
            t ≤ (j : ℕ) → f' θ (e ⟨j, l⟩) = 0 := fun θ j l hj ↦ by
          dsimp only [f', ContinuousMap.coe_mk]
          simp only [Equiv.symm_apply_apply, not_lt.mpr hj, ↓reduceIte]
        obtain ⟨pRest, hpRest⟩ := ih (Nat.le_of_succ_le ht) f' hf'_zero (half_pos hε)
        refine ⟨pRest + pSingle, fun θ ↦ ?_⟩
        rw [polyForcedResponse_add]
        change ‖polyForcedResponse (M θ) (G θ) pRest + r₀ θ - f θ‖ < ε
        rw [show polyForcedResponse (M θ) (G θ) pRest + r₀ θ - f θ =
            (polyForcedResponse (M θ) (G θ) pRest - f' θ) + (f' θ + r₀ θ - f θ) by abel]
        refine (norm_add_le _ _).trans_lt ?_
        have hrem : ‖f' θ + r₀ θ - f θ‖ < ε / 2 := by
          rw [pi_norm_lt_iff (half_pos hε)]
          intro i
          obtain ⟨⟨j, l⟩, rfl⟩ := e.surjective i
          rcases lt_trichotomy (j : ℕ) t with hlt | heq_val | hgt
          · have hfi : f' θ (e ⟨j, l⟩) = f θ (e ⟨j, l⟩) - r₀ θ (e ⟨j, l⟩) := by
              dsimp only [f', ContinuousMap.coe_mk]
              simp only [Equiv.symm_apply_apply, hlt, ↓reduceIte, Pi.sub_apply]
            simp only [Pi.sub_apply, Pi.add_apply, hfi]
            rw [show f θ (e ⟨j, l⟩) - r₀ θ (e ⟨j, l⟩) + r₀ θ (e ⟨j, l⟩) - f θ (e ⟨j, l⟩) = 0 by
              ring, norm_zero]
            exact half_pos hε
          · have hj_eq : j = j₀ := Fin.ext heq_val
            subst hj_eq
            simp only [Pi.sub_apply, Pi.add_apply, hf'_zero θ j₀ l le_rfl, zero_add]
            rw [hr₀_eq θ, aeval_mulVec_single_block_eq h hsum (hM_tri θ) p₀ hhj₀ l]
            exact (norm_le_pi_norm
              (Polynomial.aeval (Cj₀ θ) p₀ *ᵥ Pi.single ⟨0, hhj₀⟩ 1 - g θ) l).trans_lt (hp₀ θ)
          · have hrj : r₀ θ (e ⟨j, l⟩) = 0 := hr₀_eq θ ▸
              aeval_mulVec_single_block_eq_zero_of_lt h hsum (hM_tri θ) p₀
                (Fin.lt_def.mpr hgt) hhj₀ l
            simp only [Pi.sub_apply, Pi.add_apply, hf'_zero θ j l hgt.le, hrj, hf θ j l hgt,
              add_zero, sub_zero, norm_zero]
            exact half_pos hε
        exact (add_lt_add (hpRest θ) hrem).trans_eq (add_halves ε)
      · refine ih (Nat.le_of_succ_le ht) f (fun θ j l hj ↦ ?_) hε
        rcases eq_or_lt_of_le hj with hjeq | hjgt
        · subst hjeq
          exact Fin.elim0 (l.cast (Nat.eq_zero_of_not_pos hhj₀))
        · exact hf θ j l hjgt
  -- Step 3: Conclude at `t = m`, where the upper vanishing condition holds vacuously.
  exact fun f _ hε ↦ hind m le_rfl f (fun _ j _ hj ↦ absurd hj (not_le_of_gt j.isLt)) hε

/-- **Bundled Dirr–Schönlein theorem on a homeomorph of `unitInterval`**: under `(N1)`, `(N2)`,
`(S)`, and `(H)`, all four uniform ensemble reachability properties hold. -/
theorem dirrSchonlein_of_homeomorph_unitInterval :
    IsPolynomialEnsembleReachable A B ∧ IsDiscreteUniformEnsembleReachable A B ∧
      IsContinuousUniformEnsembleReachable A B ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T A B := by
  have : CompactSpace P := eP.compactSpace
  exact uer_four_of_poly hA hB
    (isPolynomialEnsembleReachable_of_isHermiteConstant_of_separable eP hA hB hctrl hdisj hsep
      hherm)

/-- Under the Dirr–Schönlein hypotheses over `eP : unitInterval ≃ₜ P`, `(A, B)` is discretely
uniformly ensemble reachable. -/
theorem isDiscreteUniformEnsembleReachable_of_isHermiteConstant_of_separable :
    IsDiscreteUniformEnsembleReachable A B :=
  (dirrSchonlein_of_homeomorph_unitInterval eP hA hB hctrl hdisj hsep hherm).2.1

/-- Under the Dirr–Schönlein hypotheses over `eP : unitInterval ≃ₜ P`, `(A, B)` is continuously
uniformly ensemble reachable. -/
theorem isContinuousUniformEnsembleReachable_of_isHermiteConstant_of_separable :
    IsContinuousUniformEnsembleReachable A B :=
  (dirrSchonlein_of_homeomorph_unitInterval eP hA hB hctrl hdisj hsep hherm).2.2.1

/-- Under the Dirr–Schönlein hypotheses over `eP : unitInterval ≃ₜ P`, `(A, B)` is continuously
uniformly ensemble reachable at every fixed positive horizon `T > 0`. -/
theorem isContinuousUniformEnsembleReachableAt_of_isHermiteConstant_of_separable
    {T : ℝ} (hT : 0 < T) : IsContinuousUniformEnsembleReachableAt T A B :=
  (dirrSchonlein_of_homeomorph_unitInterval eP hA hB hctrl hdisj hsep hherm).2.2.2 T hT

end HomeomorphUnitInterval

section JordanArc
variable {K : Set ℂ} (hK : IsJordanArc K) {n m : ℕ}
  {A : K → Matrix (Fin n) (Fin n) ℂ} {B : K → Matrix (Fin n) (Fin m) ℂ}
  (hA : Continuous A) (hB : Continuous B) (hctrl : ∀ θ : K, IsControllable (A θ) (B θ))
  (hdisj : ∀ θ₁ θ₂ : K, θ₁ ≠ θ₂ → Disjoint (spectrum ℂ (A θ₁)) (spectrum ℂ (A θ₂)))
  (hsep : ∀ θ : K, (A θ).charpoly.Separable)
  (hherm : ∀ θ₁ θ₂ : K, hermiteIndices (A θ₁) (B θ₁) = hermiteIndices (A θ₂) (B θ₂))
include hK hA hB hctrl hdisj hsep hherm

/-- **Dirr–Schönlein polynomial ensemble reachability on a planar Jordan arc**: if `K ⊆ ℂ` is a
Jordan arc, continuous `(A, B)` over `K` satisfying `(N1)`, `(N2)`, `(S)`, `(H)` is polynomially
ensemble reachable. -/
theorem isPolynomialEnsembleReachable_of_isJordanArc : IsPolynomialEnsembleReachable A B := by
  obtain ⟨eK⟩ := hK.exists_homeomorph_unitInterval
  exact isPolynomialEnsembleReachable_of_isHermiteConstant_of_separable eK hA hB hctrl hdisj hsep
    hherm

/-- **Dirr–Schönlein theorem on a planar Jordan arc**: under `(N1)`, `(N2)`, `(S)`, and `(H)` over
a planar Jordan arc `K ⊆ ℂ`, all four uniform ensemble reachability properties hold. -/
theorem dirrSchonlein_of_isJordanArc :
    IsPolynomialEnsembleReachable A B ∧ IsDiscreteUniformEnsembleReachable A B ∧
      IsContinuousUniformEnsembleReachable A B ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T A B := by
  obtain ⟨eK⟩ := hK.exists_homeomorph_unitInterval
  exact dirrSchonlein_of_homeomorph_unitInterval eK hA hB hctrl hdisj hsep hherm

end JordanArc

private lemma isPolynomialEnsembleReachable_of_subsingleton {P 𝕜 : Type*} [TopologicalSpace P]
    [Subsingleton P] [RCLike 𝕜] {n m : ℕ} {A : P → Matrix (Fin n) (Fin n) 𝕜}
    {B : P → Matrix (Fin n) (Fin m) 𝕜} (hctrl : ∀ θ : P, IsControllable (A θ) (B θ)) :
    IsPolynomialEnsembleReachable A B := fun f _ hε ↦ by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨0, 0, hε, fun θ ↦ (hP.false θ).elim⟩
  · obtain ⟨θ₀⟩ := hP
    obtain ⟨T, u, hu⟩ := isControllable_iff_forall_exists_control_zero.mp (hctrl θ₀) (f θ₀)
    refine ⟨fun j ↦ ∑ k ∈ Finset.range T, Polynomial.C (u (T - 1 - k) j) * Polynomial.X ^ k,
      0, hε, fun θ ↦ ?_⟩
    rw [Subsingleton.elim θ θ₀, polyForcedResponse_eq_controlTrajectory, hu, sub_self, norm_zero]

/-- **Dirr–Schönlein theorem on a compact real interval `Set.Icc a b`** (`a ≤ b`, including the
degenerate singleton `a = b`): under `(N1)`, `(N2)`, `(S)`, and `(H)`, all four uniform ensemble
reachability properties hold. -/
theorem dirrSchonlein_of_Icc {a b : ℝ} (hab : a ≤ b) {n m : ℕ}
    {A : Set.Icc a b → Matrix (Fin n) (Fin n) ℂ} {B : Set.Icc a b → Matrix (Fin n) (Fin m) ℂ}
    (hA : Continuous A) (hB : Continuous B) (hctrl : ∀ θ : Set.Icc a b, IsControllable (A θ) (B θ))
    (hdisj : ∀ θ₁ θ₂ : Set.Icc a b, θ₁ ≠ θ₂ → Disjoint (spectrum ℂ (A θ₁)) (spectrum ℂ (A θ₂)))
    (hsep : ∀ θ : Set.Icc a b, (A θ).charpoly.Separable)
    (hherm : ∀ θ₁ θ₂ : Set.Icc a b,
      hermiteIndices (A θ₁) (B θ₁) = hermiteIndices (A θ₂) (B θ₂)) :
    IsPolynomialEnsembleReachable A B ∧ IsDiscreteUniformEnsembleReachable A B ∧
      IsContinuousUniformEnsembleReachable A B ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T A B := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact dirrSchonlein_of_homeomorph_unitInterval (iccHomeoI a b hlt).symm
      hA hB hctrl hdisj hsep hherm
  · have : Subsingleton (Set.Icc a a) :=
      ⟨fun x y ↦ Subtype.ext (by linarith [x.property.1, x.property.2, y.property.1, y.property.2])⟩
    have : CompactSpace (Set.Icc a a) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact uer_four_of_poly hA hB (isPolynomialEnsembleReachable_of_subsingleton hctrl)

end DirrSchonleinComplex

section DirrSchonleinReal

private lemma re_polyForcedResponse_map_ofReal {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℂ[X]) (i : Fin n) :
    let pRe : Fin m → ℝ[X] := fun j ↦
      ∑ k ∈ Finset.range ((p j).natDegree + 1), Polynomial.C ((p j).coeff k).re * Polynomial.X ^ k
    (polyForcedResponse (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) p i).re =
      polyForcedResponse A B pRe i := by
  intro pRe
  have hpow : ∀ k : ℕ, (A.map (algebraMap ℝ ℂ)) ^ k = (A ^ k).map (algebraMap ℝ ℂ) := fun k ↦
    (Matrix.map_pow A (algebraMap ℝ ℂ) k).symm
  rw [polyForcedResponse_def, polyForcedResponse_def, Finset.sum_apply, Finset.sum_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self (p j).natDegree), map_sum,
    Matrix.sum_mulVec, Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec, Pi.smul_apply, hpow k,
    smul_eq_mul]
  have hvec : ((A ^ k).map (algebraMap ℝ ℂ) *ᵥ (B.map (algebraMap ℝ ℂ)).col j) i =
      (((A ^ k *ᵥ B.col j) i : ℝ) : ℂ) := by
    simp [Matrix.mulVec, dotProduct, Complex.coe_algebraMap]
  rw [hvec, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- **Real descent for polynomial ensemble reachability**: if the complexification
`(A.map (algebraMap ℝ ℂ), B.map (algebraMap ℝ ℂ))` of a real family `(A, B)` is polynomially
ensemble reachable, then `(A, B)` is polynomially ensemble reachable over `ℝ`. -/
theorem isPolynomialEnsembleReachable_of_complex_map {P : Type*} [TopologicalSpace P] {n m : ℕ}
    {A : P → Matrix (Fin n) (Fin n) ℝ} {B : P → Matrix (Fin n) (Fin m) ℝ}
    (hreach : IsPolynomialEnsembleReachable
      (fun θ ↦ (A θ).map (algebraMap ℝ ℂ)) (fun θ ↦ (B θ).map (algebraMap ℝ ℂ))) :
    IsPolynomialEnsembleReachable A B := by
  intro f ε hε
  let fℂ : C(P, Fin n → ℂ) := ⟨fun θ i ↦ (f θ i : ℂ), continuous_pi fun i ↦
    Complex.continuous_ofReal.comp ((continuous_apply i).comp f.continuous)⟩
  obtain ⟨p, r, hr, hbound⟩ := hreach fℂ hε
  let pRe : Fin m → ℝ[X] := fun j ↦
    ∑ k ∈ Finset.range ((p j).natDegree + 1), Polynomial.C ((p j).coeff k).re * Polynomial.X ^ k
  refine ⟨pRe, max r 0, max_lt hr hε, fun θ ↦
    (pi_norm_le_iff_of_nonneg (le_max_right r 0)).mpr fun i ↦ ?_⟩
  have hre : (polyForcedResponse (A θ) (B θ) pRe - f θ) i =
      ((polyForcedResponse ((A θ).map (algebraMap ℝ ℂ)) ((B θ).map (algebraMap ℝ ℂ)) p -
        fℂ θ) i).re := by
    rw [Pi.sub_apply, Pi.sub_apply, Complex.sub_re,
      re_polyForcedResponse_map_ofReal (A θ) (B θ) p i]
    rfl
  rw [Real.norm_eq_abs, hre]
  exact (Complex.abs_re_le_norm _).trans
    ((norm_le_pi_norm _ i).trans ((hbound θ).trans (le_max_left r 0)))

/-- **Real Dirr–Schönlein theorem on a compact real interval `Set.Icc a b`** (`a ≤ b`): if a
continuous real pair `(A, B)` satisfies `(N1)`, `(S)`, and `(H)`, and its complexification
`(A.map (algebraMap ℝ ℂ), B.map (algebraMap ℝ ℂ))` satisfies `(N2)`, then `(A, B)` satisfies all
four real uniform ensemble reachability properties. -/
theorem dirrSchonlein_real {a b : ℝ} (hab : a ≤ b) {n m : ℕ}
    {A : Set.Icc a b → Matrix (Fin n) (Fin n) ℝ} {B : Set.Icc a b → Matrix (Fin n) (Fin m) ℝ}
    (hA : Continuous A) (hB : Continuous B) (hctrl : ∀ θ : Set.Icc a b, IsControllable (A θ) (B θ))
    (hdisj : ∀ θ₁ θ₂ : Set.Icc a b, θ₁ ≠ θ₂ →
      Disjoint (spectrum ℂ ((A θ₁).map (algebraMap ℝ ℂ)))
        (spectrum ℂ ((A θ₂).map (algebraMap ℝ ℂ))))
    (hsep : ∀ θ : Set.Icc a b, (A θ).charpoly.Separable)
    (hherm : ∀ θ₁ θ₂ : Set.Icc a b,
      hermiteIndices (A θ₁) (B θ₁) = hermiteIndices (A θ₂) (B θ₂)) :
    IsPolynomialEnsembleReachable A B ∧ IsDiscreteUniformEnsembleReachable A B ∧
      IsContinuousUniformEnsembleReachable A B ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T A B := by
  have hAℂ : Continuous fun θ ↦ (A θ).map (algebraMap ℝ ℂ) := continuous_matrix fun i j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp hA))
  have hBℂ : Continuous fun θ ↦ (B θ).map (algebraMap ℝ ℂ) := continuous_matrix fun i j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp hB))
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact uer_four_of_poly hA hB <| isPolynomialEnsembleReachable_of_complex_map
    (dirrSchonlein_of_Icc hab hAℂ hBℂ
      (fun θ ↦ (isControllable_map_iff (algebraMap ℝ ℂ) (A θ) (B θ)).mpr (hctrl θ)) hdisj
      (fun θ ↦ Matrix.charpoly_map (A θ) (algebraMap ℝ ℂ) ▸ (hsep θ).map)
      (fun θ₁ θ₂ ↦ by rw [hermiteIndices_map, hermiteIndices_map, hherm θ₁ θ₂])).1

end DirrSchonleinReal

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private def upperShear2 {K : Type*} [CommRing K] (z : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then z else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then z + 2 else 0

private lemma isControllable_fin_two_of_apply_zero_one {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (h01 : M 0 1 = 1) :
    IsControllable M (replicateCol (Fin 1) (Pi.single 1 1)) := by
  let B : Matrix (Fin 2) (Fin 1) K := replicateCol (Fin 1) (Pi.single 1 1)
  rw [isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hB0 : M ^ 0 *ᵥ (B *ᵥ ![1]) ∈ reachableSubmodule M B := by
    rw [mulVec_mulVec]; exact pow_mul_mulVec_mem_reachableSubmodule M B 0 ![1]
  have hB1 : M ^ 1 *ᵥ (B *ᵥ ![1]) ∈ reachableSubmodule M B := by
    rw [mulVec_mulVec]; exact pow_mul_mulVec_mem_reachableSubmodule M B 1 ![1]
  have hv0 : M ^ 0 *ᵥ (B *ᵥ ![1]) = ![0, 1] := by
    ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct]
  have hv1 : M ^ 1 *ᵥ (B *ᵥ ![1]) = ![1, M 1 1] := by
    ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
  rw [hv0] at hB0
  rw [hv1] at hB1
  have hx : x = x 0 • ![1, M 1 1] + (x 1 - x 0 * M 1 1) • ![0, 1] := by
    ext i; fin_cases i <;> simp
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hB1) (Submodule.smul_mem _ _ hB0)

private lemma upperShear2_props {K : Type*} [Field K] [CharZero K] (z : K) :
    (¬ ∃ d : Fin 2 → K, upperShear2 z = Matrix.diagonal d) ∧
      IsControllable (upperShear2 z) (replicateCol (Fin 1) (Pi.single 1 1)) ∧
      (upperShear2 z).charpoly =
        (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (z + 2)) ∧
      (upperShear2 z).charpoly.Separable := by
  have hchar : (upperShear2 z).charpoly =
      (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (z + 2)) := by
    rw [Matrix.charpoly_of_isUpperTriangular (upperShear2 z) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [upperShear2]]
    simp [Fin.prod_univ_two, upperShear2]
  refine ⟨?_, ?_, hchar, ?_⟩
  · rintro ⟨d, hd⟩
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hd
    simp only [upperShear2, Matrix.of_apply,
      Matrix.diagonal_apply_ne d (by decide : (0 : Fin 2) ≠ 1)] at h01
    norm_num at h01
  · exact isControllable_fin_two_of_apply_zero_one (upperShear2 z) (by simp [upperShear2])
  · rw [hchar]
    refine Polynomial.separable_X_sub_C.mul Polynomial.separable_X_sub_C
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr fun h ↦ ?_).isUnit)
    have h0 : (0 : K) = 2 := by linear_combination h
    norm_num at h0

private lemma continuous_upperShear2 {P K : Type*} [TopologicalSpace P] [CommRing K]
    [TopologicalSpace K] [ContinuousAdd K] {f : P → K} (hf : Continuous f) :
    Continuous fun t ↦ upperShear2 (f t) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [upperShear2]
  · exact hf
  · exact continuous_const
  · exact continuous_const
  · exact hf.add continuous_const

private lemma upperShear2_disjoint_spectrum {z₁ z₂ : ℂ} (h1 : z₁.re ∈ Set.Icc (0 : ℝ) 1)
    (h2 : z₂.re ∈ Set.Icc (0 : ℝ) 1) (hne : z₁ ≠ z₂) :
    Disjoint ({z₁, z₁ + 2} : Set ℂ) {z₂, z₂ + 2} := by
  rw [Set.disjoint_left]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro w (rfl | rfl) (ha | hb)
  · exact hne ha
  · have hre := congrArg Complex.re hb
    simp only [Complex.add_re, Complex.re_ofNat] at hre
    linarith [h1.2, h2.1]
  · have hre := congrArg Complex.re ha
    simp only [Complex.add_re, Complex.re_ofNat] at hre
    linarith [h1.1, h2.2]
  · exact hne (by linear_combination hb)

private lemma hermiteIndices_const_of_isControllable_fin_one {P K : Type*} [Field K] {n : ℕ}
    {A : P → Matrix (Fin n) (Fin n) K} {B : P → Matrix (Fin n) (Fin 1) K}
    (hctrl : ∀ θ : P, IsControllable (A θ) (B θ)) (θ₁ θ₂ : P) :
    hermiteIndices (A θ₁) (B θ₁) = hermiteIndices (A θ₂) (B θ₂) := by
  rw [hermiteIndices_fin_one, hermiteIndices_fin_one,
    (controllabilityRank_eq_card_iff_isControllable (A θ₁) (B θ₁)).mpr (hctrl θ₁),
    (controllabilityRank_eq_card_iff_isControllable (A θ₂) (B θ₂)).mpr (hctrl θ₂)]

/-- **Positive nontrivial real Dirr–Schönlein witness**: the continuous non-diagonal upper-shear
pair on `Set.Icc (0 : ℝ) 1` with `A t = [[t, 1], [0, t + 2]]` and `B t = ![0, 1]` satisfies
`(N1)`, `(N2)`, `(S)`, `(H)`, and all four uniform ensemble reachability predicates over `ℝ`. -/
theorem dirrSchonlein_real_fin_two_witness :
    let P := Set.Icc (0 : ℝ) 1
    let A : P → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (t : ℝ) else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then (t : ℝ) + 2 else 0
    let B : P → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ singleInputFinTwo
    Continuous A ∧ Continuous B ∧ (∀ t : P, ¬ ∃ d : Fin 2 → ℝ, A t = Matrix.diagonal d) ∧
      (∀ t : P, IsControllable (A t) (B t)) ∧
      (∀ t₁ t₂ : P, t₁ ≠ t₂ → Disjoint (spectrum ℂ ((A t₁).map (algebraMap ℝ ℂ)))
        (spectrum ℂ ((A t₂).map (algebraMap ℝ ℂ)))) ∧ (∀ t : P, (A t).charpoly.Separable) ∧
      (∀ t₁ t₂ : P, hermiteIndices (A t₁) (B t₁) = hermiteIndices (A t₂) (B t₂)) ∧
      IsPolynomialEnsembleReachable A B ∧ IsDiscreteUniformEnsembleReachable A B ∧
      IsContinuousUniformEnsembleReachable A B ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T A B := by
  intro P A B
  have hAeq : A = fun t : P ↦ upperShear2 (t : ℝ) := rfl
  have hBeq : ∀ t : P, B t = replicateCol (Fin 1) (Pi.single 1 1) := fun _ ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, singleInputFinTwo_apply]
  have hA : Continuous A := hAeq ▸ continuous_upperShear2 continuous_subtypeVal
  have hctrl : ∀ t : P, IsControllable (A t) (B t) := fun t ↦
    hAeq ▸ hBeq t ▸ (upperShear2_props (t : ℝ)).2.1
  have hsep : ∀ t : P, (A t).charpoly.Separable := fun t ↦ (upperShear2_props (t : ℝ)).2.2.2
  have hdisj : ∀ t₁ t₂ : P, t₁ ≠ t₂ → Disjoint (spectrum ℂ ((A t₁).map (algebraMap ℝ ℂ)))
      (spectrum ℂ ((A t₂).map (algebraMap ℝ ℂ))) := fun t₁ t₂ hne ↦ by
    have hsp : ∀ t : P, spectrum ℂ ((A t).map (algebraMap ℝ ℂ)) = {(t.val : ℂ), (t.val : ℂ) + 2} :=
      fun t ↦ by
        ext z
        rw [mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hAeq,
          (upperShear2_props (t : ℝ)).2.2.1]
        simp [Polynomial.IsRoot, sub_eq_zero, Complex.coe_algebraMap]
    rw [hsp t₁, hsp t₂]
    exact upperShear2_disjoint_spectrum (Complex.ofReal_re (t₁ : ℝ) ▸ t₁.property)
      (Complex.ofReal_re (t₂ : ℝ) ▸ t₂.property)
      fun h ↦ hne (Subtype.ext (Complex.ofReal_injective h))
  have hherm := hermiteIndices_const_of_isControllable_fin_one hctrl
  obtain ⟨hpoly, hdisc, hcont, hcontAt⟩ :=
    dirrSchonlein_real zero_le_one hA continuous_const hctrl hdisj hsep hherm
  exact ⟨hA, continuous_const, fun t ↦ (upperShear2_props (t : ℝ)).1, hctrl, hdisj, hsep, hherm,
    hpoly, hdisc, hcont, hcontAt⟩

/-- **Positive nontrivial complex Jordan-arc Dirr–Schönlein witness**: the continuous non-diagonal
upper-shear pair on `[0, 1] ⊂ ℂ` (`Complex.ofReal '' Set.Icc (0 : ℝ) 1`) satisfies `(N1)`, `(N2)`,
`(S)`, `(H)`, and all four uniform ensemble reachability predicates over `ℂ`. -/
theorem dirrSchonlein_complex_Icc_witness :
    let K : Set ℂ := (Complex.ofReal : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1
    let A : K → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (z : ℂ) else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then (z : ℂ) + 2 else 0
    let B : K → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ replicateCol (Fin 1) (Pi.single 1 1)
    IsJordanArc K ∧ Continuous A ∧ Continuous B ∧
      (∀ z : K, ¬ ∃ d : Fin 2 → ℂ, A z = Matrix.diagonal d) ∧
      (∀ z : K, IsControllable (A z) (B z)) ∧
      (∀ z₁ z₂ : K, z₁ ≠ z₂ → Disjoint (spectrum ℂ (A z₁)) (spectrum ℂ (A z₂))) ∧
      (∀ z : K, (A z).charpoly.Separable) ∧
      (∀ z₁ z₂ : K, hermiteIndices (A z₁) (B z₁) = hermiteIndices (A z₂) (B z₂)) ∧
      IsPolynomialEnsembleReachable A B ∧ IsDiscreteUniformEnsembleReachable A B ∧
      IsContinuousUniformEnsembleReachable A B ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T A B := by
  intro K A B
  have hAeq : A = fun z : K ↦ upperShear2 (z : ℂ) := rfl
  have hA : Continuous A := hAeq ▸ continuous_upperShear2 continuous_subtypeVal
  have hctrl : ∀ z : K, IsControllable (A z) (B z) := fun z ↦ (upperShear2_props (z : ℂ)).2.1
  have hsep : ∀ z : K, (A z).charpoly.Separable := fun z ↦ (upperShear2_props (z : ℂ)).2.2.2
  have hdisj : ∀ z₁ z₂ : K, z₁ ≠ z₂ → Disjoint (spectrum ℂ (A z₁)) (spectrum ℂ (A z₂)) :=
    fun z₁ z₂ hne ↦ by
      have hsp : ∀ z : K, spectrum ℂ (A z) = {(z : ℂ), (z : ℂ) + 2} := fun z ↦ by
        ext w
        rw [mem_spectrum_iff_isRoot_charpoly, hAeq, (upperShear2_props (z : ℂ)).2.2.1]
        simp [Polynomial.IsRoot, sub_eq_zero]
      rw [hsp z₁, hsp z₂]
      obtain ⟨t₁, ht₁, hz₁⟩ := z₁.property
      obtain ⟨t₂, ht₂, hz₂⟩ := z₂.property
      exact upperShear2_disjoint_spectrum (hz₁ ▸ Complex.ofReal_re t₁ ▸ ht₁)
        (hz₂ ▸ Complex.ofReal_re t₂ ▸ ht₂) fun h ↦ hne (Subtype.ext h)
  have hherm := hermiteIndices_const_of_isControllable_fin_one hctrl
  obtain ⟨hpoly, hdisc, hcont, hcontAt⟩ :=
    dirrSchonlein_of_isJordanArc isJordanArc_ofReal_Icc hA continuous_const hctrl hdisj hsep hherm
  exact ⟨isJordanArc_ofReal_Icc, hA, continuous_const, fun z ↦ (upperShear2_props (z : ℂ)).1, hctrl,
    hdisj, hsep, hherm, hpoly, hdisc, hcont, hcontAt⟩

/-- **Sharpness counterexample for separability `(S)`**: on `Set.Icc (0 : ℝ) 1`, the continuous
pair `A t = [[t, 1], [0, t]]` and `B t = ![0, 1]` satisfies `(N1)` controllability, `(N2)`
spectral disjointness, and `(H)` constant Hermite indices `![2]`, yet violates `(S)` everywhere
and fails polynomial, discrete, continuous, and fixed-horizon uniform ensemble reachability. -/
theorem dirrSchonlein_separable_sharpness_witness :
    let P := Set.Icc (0 : ℝ) 1
    let A : P → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      Matrix.of fun i j ↦ if i = j then (t : ℝ) else if i = 0 ∧ j = 1 then 1 else 0
    let B : P → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ singleInputFinTwo
    Continuous A ∧ Continuous B ∧ (∀ t : P, IsControllable (A t) (B t)) ∧
      (∀ t₁ t₂ : P, t₁ ≠ t₂ → Disjoint (spectrum ℂ ((A t₁).map (algebraMap ℝ ℂ)))
        (spectrum ℂ ((A t₂).map (algebraMap ℝ ℂ)))) ∧
      (∀ t : P, hermiteIndices (A t) (B t) = ![2]) ∧ (∀ t : P, ¬ (A t).charpoly.Separable) ∧
      ¬ IsPolynomialEnsembleReachable A B ∧ ¬ IsDiscreteUniformEnsembleReachable A B ∧
      ¬ IsContinuousUniformEnsembleReachable A B ∧
      ¬ ∃ T : ℝ, IsContinuousUniformEnsembleReachableAt T A B := by
  intro P A B
  have hA : Continuous A := continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [A]
    · exact continuous_subtypeVal
    · exact continuous_const
    · exact continuous_const
    · exact continuous_subtypeVal
  have hctrl : ∀ t : P, IsControllable (A t) (B t) := fun t ↦ by
    have hBeq : B t = replicateCol (Fin 1) (Pi.single 1 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, singleInputFinTwo_apply]
    rw [hBeq]
    exact isControllable_fin_two_of_apply_zero_one (A t) (by simp [A])
  have hchar : ∀ t : P, (A t).charpoly = (Polynomial.X - Polynomial.C (t : ℝ)) ^ 2 := fun t ↦ by
    rw [Matrix.charpoly_of_isUpperTriangular (A t) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [A]]
    simp [A, sq]
  have hdisj : ∀ t₁ t₂ : P, t₁ ≠ t₂ → Disjoint (spectrum ℂ ((A t₁).map (algebraMap ℝ ℂ)))
      (spectrum ℂ ((A t₂).map (algebraMap ℝ ℂ))) := fun t₁ t₂ hne ↦ by
    have hsp : ∀ t : P, spectrum ℂ ((A t).map (algebraMap ℝ ℂ)) = {(t.val : ℂ)} := fun t ↦ by
      ext z
      rw [mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hchar t]
      simp [Polynomial.IsRoot, sub_eq_zero, Complex.coe_algebraMap]
    rw [hsp t₁, hsp t₂, Set.disjoint_singleton]
    exact fun h ↦ hne (Subtype.ext (Complex.ofReal_injective h))
  have hherm : ∀ t : P, hermiteIndices (A t) (B t) = ![2] := fun t ↦ by
    ext j
    fin_cases j
    rw [hermiteIndices_fin_one,
      (controllabilityRank_eq_card_iff_isControllable (A t) (B t)).mpr (hctrl t)]
    simp
  have hnsep : ∀ t : P, ¬ (A t).charpoly.Separable := fun t hsep ↦ by
    rw [hchar t] at hsep
    exact Polynomial.not_isUnit_X_sub_C (t : ℝ) (hsep.squarefree _ (by rw [sq]))
  have hpoly_apply : ∀ (p : Fin 1 → ℝ[X]) (t : P), polyForcedResponse (A t) (B t) p =
      ![(Polynomial.derivative (p 0)).eval t.val, (p 0).eval t.val] := fun p t ↦ by
    have hA_mul : ∀ x y : ℝ, A t *ᵥ ![x, y] = ![t.val * x + y, t.val * y] := fun x y ↦ by
      ext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [polyForcedResponse_fin_one]
    induction p 0 using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, add_mulVec, hp₁, hp₂, Polynomial.eval_add]
      ext i
      fin_cases i <;> simp
    | monomial k c =>
      have hpow : (A t) ^ k *ᵥ (B t).col 0 = ![(k : ℝ) * t.val ^ (k - 1), t.val ^ k] := by
        induction k with
        | zero =>
          ext i
          fin_cases i <;> simp [B, singleInputFinTwo_apply]
        | succ k ih =>
          rw [pow_succ', ← mulVec_mulVec, ih, hA_mul]
          ext i
          fin_cases i
          · cases k with
            | zero => simp
            | succ k =>
              simp only [Nat.add_one_sub_one, pow_succ']
              push_cast
              ring
          · simp [pow_succ']
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec,
        hpow, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ext i
      fin_cases i <;> simp [mul_assoc]
  have hnot_poly : ¬ IsPolynomialEnsembleReachable A B := fun hreach ↦ by
    let f : C(P, Fin 2 → ℝ) := ContinuousMap.const P ![1, 0]
    obtain ⟨p, r, hr, hbound⟩ := hreach f (by norm_num : (0 : ℝ) < 1 / 4)
    have hderiv_lb : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        (3 / 4 : ℝ) ≤ (Polynomial.derivative (p 0)).eval x := fun x hx ↦ by
      have h0 := (norm_le_pi_norm (polyForcedResponse (A ⟨x, hx⟩) (B ⟨x, hx⟩) p - f ⟨x, hx⟩)
        0).trans ((hbound ⟨x, hx⟩).trans_lt hr).le
      rw [hpoly_apply] at h0
      simp only [Pi.sub_apply, Matrix.cons_val_zero, f, ContinuousMap.const_apply,
        Real.norm_eq_abs] at h0
      linarith [(abs_sub_le_iff.mp h0).2]
    have hval_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(p 0).eval x| < 1 / 4 := fun x hx ↦ by
      have h1 := (norm_le_pi_norm (polyForcedResponse (A ⟨x, hx⟩) (B ⟨x, hx⟩) p - f ⟨x, hx⟩)
        1).trans_lt ((hbound ⟨x, hx⟩).trans_lt hr)
      rw [hpoly_apply] at h1
      simpa [f, Real.norm_eq_abs] using h1
    have hftc : (∫ x in (0 : ℝ)..1, (Polynomial.derivative (p 0)).eval x) =
        (p 0).eval 1 - (p 0).eval 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (p 0).hasDerivAt x)
        ((Polynomial.derivative (p 0)).continuous.intervalIntegrable 0 1)
    have hint_ge : (3 / 4 : ℝ) ≤ ∫ x in (0 : ℝ)..1, (Polynomial.derivative (p 0)).eval x := by
      rw [show (3 / 4 : ℝ) = ∫ _ in (0 : ℝ)..1, (3 / 4 : ℝ) by simp]
      exact intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable 0 1)
        ((Polynomial.derivative (p 0)).continuous.intervalIntegrable 0 1) hderiv_lb
    have h0 := abs_lt.mp (hval_bound 0 (Set.left_mem_Icc.mpr zero_le_one))
    have h1 := abs_lt.mp (hval_bound 1 (Set.right_mem_Icc.mpr zero_le_one))
    linarith
  exact ⟨hA, continuous_const, hctrl, hdisj, hherm, hnsep, hnot_poly,
    fun h ↦ hnot_poly (isPolynomialEnsembleReachable_of_discrete h),
    fun h ↦ hnot_poly (isPolynomialEnsembleReachable_of_continuous hA continuous_const h),
    fun ⟨_, h⟩ ↦ hnot_poly (isPolynomialEnsembleReachable_of_continuous_at hA continuous_const h)⟩

end Witnesses

end Matrix
