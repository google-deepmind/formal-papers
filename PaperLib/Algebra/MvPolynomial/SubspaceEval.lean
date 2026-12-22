/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Defs

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Multivariate Polynomial Subspace Evaluation and Vandermonde Coefficient Extraction

This module develops vector-valued multivariate polynomial evaluation into arbitrary `K`-modules
(without finite-dimensionality assumptions on `V` or finiteness assumptions on the variable index
type `σ`) and proves Vandermonde-based coefficient extraction into arbitrary `K`-submodules `M`,
established unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Univariate Vandermonde subspace extraction**: over a field `K` and an arbitrary `K`-module `V`,
   inverting `Matrix.vandermonde x` at `d` distinct evaluation points `x : Fin d → K` writes each
   coefficient `c j` explicitly as a `K`-linear combination of the evaluated sums
   `∑ k, x i ^ k • c k`, showing `c j ∈ M`. Consequently, any finitely supported `c : ℕ →₀ V` whose
   evaluations lie in `M` on an infinite subset `S ⊆ K` (or on `ℤ` when `[CharZero K]`) has every
   coefficient `c k ∈ M`.
2. **Vector-valued multivariate evaluation**: for a commutative semiring `K`, a `K`-module `V`, and
   a finitely supported family `c : (σ →₀ ℕ) →₀ V`, `MvPolynomial.vecEval c x` evaluates
   `c.sum fun a v ↦ (∏ i ∈ a.support, x i ^ a i) • v`, with linearity, functoriality, and finite
   index-set API lemmas.
3. **Multivariate subspace extraction, integer-lattice, endomorphism, and `MvPolynomial`
   specializations**: by induction on the finite set of active variables in `c.support`, if
   `vecEval c x ∈ M` for all `x` in a Cartesian product of infinite subsets `S i ⊆ K`, then
   `c a ∈ M` for every multi-index `a : σ →₀ ℕ`. Specializing to `ℤ`-lattices in characteristic
   zero yields coefficient extraction for finitely supported families of endomorphisms
   `c : (σ → ℕ) → Module.End K V` acting on `v : V`, for finite linear combinations
   `∑ i ∈ s, p i • w i` with `p i : MvPolynomial σ K`, and for vanishing (`M = ⊥`).
4. **Sharpness witness**: over `ZMod 2`, the polynomial `X ^ 2 + X` vanishes at every point of
   `ZMod 2` despite having nonzero coefficients, showing that the infinite-set /
   characteristic-zero hypothesis cannot be dropped.

## Main definitions

* `MvPolynomial.vecEval`: vector-valued evaluation of `c : (σ →₀ ℕ) →₀ V` at `x : σ → K`.

## Main results

* `MvPolynomial.coeff_mem_of_forall_vandermonde_mem`,
  `MvPolynomial.finsupp_apply_mem_of_forall_eval_mem_infinite`,
  `MvPolynomial.finsupp_apply_mem_of_forall_eval_int_mem`: univariate Vandermonde subspace
  extraction at distinct points, over infinite sets, and over `ℤ` in characteristic zero.
* `MvPolynomial.vecEval_def`, `MvPolynomial.vecEval_zero`, `MvPolynomial.vecEval_single`,
  `MvPolynomial.vecEval_add`, `MvPolynomial.vecEval_smul`, `MvPolynomial.vecEval_map`,
  `MvPolynomial.vecEval_apply`, `MvPolynomial.vecEval_eq_sum_fintype`: algebraic and functorial
  evaluation API for `MvPolynomial.vecEval`.
* `MvPolynomial.coeff_mem_of_forall_vecEval_mem_of_infinite`,
  `MvPolynomial.coeff_mem_of_forall_vecEval_int_mem`,
  `MvPolynomial.eq_zero_of_forall_vecEval_int_eq_zero`: multivariate subspace extraction over
  products of infinite sets, over `ℤ`-lattices, and integer-lattice vanishing.
* `MvPolynomial.finsupp_end_apply_mem_of_forall_eval_int_mem`,
  `MvPolynomial.end_apply_mem_of_forall_eval_int_mem`,
  `MvPolynomial.sum_coeff_smul_mem_of_forall_eval_int_mem`,
  `MvPolynomial.sum_coeff_smul_apply_mem_of_forall_eval_int_mem`: endomorphism-valued and
  `MvPolynomial`-weighted integer-lattice coefficient extraction.
* `MvPolynomial.exists_nonzero_zmod_two_forall_eval_eq_zero`: characteristic-`2` sharpness witness.

## References

* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. **8** (1999), 7–29,
  `doi:10.1017/S0963548398003411`.
* N. Bourbaki, *Algebra. II. Chapters 4–7*, Springer-Verlag, 1990, `ISBN 3-540-19375-8`.
* P. M. Cohn, *Basic Algebra*, Springer London, 2003, `doi:10.1007/978-0-85729-428-9`,
  `ISBN 9781447110606`.
* N. Jacobson, *Basic Algebra. I*, W. H. Freeman and Co., 1974.
* S. Lang, *Algebra*, Springer, 2002, `doi:10.1007/978-1-4613-0041-0`, `ISBN 978-0-387-95385-4`.
* Liu and Zhao, *J. Algebra* (2015), Lemma 2.3.
* Vyacheslav Futorny, Santanu Tantubay, *Representations of Hamiltonian Lie algebras*,
  arXiv:2503.00749 (2025) (source licensed under CC BY 4.0).

## Tags

MvPolynomial, Vandermonde, subspace extraction, vector-valued evaluation, integer lattice
-/

public section

namespace MvPolynomial

/-! ### 1. Univariate Vandermonde subspace extraction -/

section Univariate

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Univariate Vandermonde subspace extraction**: if `d` distinct points `x : Fin d → K` satisfy
`∑ j : Fin d, (x i) ^ (j : ℕ) • c j ∈ M` for a `K`-submodule `M` of an arbitrary `K`-module `V`,
then every coefficient `c j` belongs to `M`. -/
theorem coeff_mem_of_forall_vandermonde_mem {d : ℕ} {c : Fin d → V} {x : Fin d → K}
    (hx : Function.Injective x) {M : Submodule K V}
    (h : ∀ i : Fin d, (∑ j : Fin d, x i ^ (j : ℕ) • c j) ∈ M) :
    ∀ j : Fin d, c j ∈ M := by
  let A : Matrix (Fin d) (Fin d) K := Matrix.vandermonde x
  have hunit : IsUnit A.det := (Matrix.det_vandermonde_ne_zero_iff.mpr hx).isUnit
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  intro j
  have hmem : (∑ i : Fin d, A⁻¹ j i • ∑ k : Fin d, A i k • c k) ∈ M := by
    refine Submodule.sum_mem M fun i _ ↦ M.smul_mem _ ?_
    simpa only [A, Matrix.vandermonde_apply] using h i
  have hrec : (∑ i : Fin d, A⁻¹ j i • ∑ k : Fin d, A i k • c k) = c j := by
    calc
      (∑ i : Fin d, A⁻¹ j i • ∑ k : Fin d, A i k • c k)
          = ∑ i : Fin d, ∑ k : Fin d, (A⁻¹ j i * A i k) • c k := by
            simp_rw [Finset.smul_sum, smul_smul]
      _ = ∑ k : Fin d, (∑ i : Fin d, A⁻¹ j i * A i k) • c k := by
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_smul]
      _ = ∑ k : Fin d, (A⁻¹ * A) j k • c k := by
            simp_rw [Matrix.mul_apply]
      _ = c j := by
            rw [hinv]
            simp [Matrix.one_apply]
  rwa [hrec] at hmem

/-- **Univariate infinite-set subspace extraction**: if a finitely supported family `c : ℕ →₀ V`
has all evaluations `c.sum (fun k v ↦ x ^ k • v)` inside a `K`-submodule `M` for every `x` in an
infinite set `S ⊆ K`, then `c k ∈ M` for all `k : ℕ`. -/
theorem finsupp_apply_mem_of_forall_eval_mem_infinite {c : ℕ →₀ V} {S : Set K} (hS : S.Infinite)
    {M : Submodule K V} (h : ∀ x ∈ S, (c.sum fun k v ↦ x ^ k • v) ∈ M) :
    ∀ k : ℕ, c k ∈ M := by
  intro k
  let d : ℕ := (insert k c.support).sup id + 1
  let e : ℕ ↪ S := hS.natEmbedding S
  let x : Fin d → K := fun i ↦ (e i).val
  have hx : Function.Injective x := fun i j hij ↦
    Fin.ext (e.injective (Subtype.ext hij))
  have hsub : c.support ⊆ Finset.range d := fun m hm ↦ by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_insert_of_mem hm))
  have hkd : k < d :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_insert_self k c.support))
  have hval : ∀ i : Fin d, (∑ j : Fin d, x i ^ (j : ℕ) • c j) ∈ M := by
    intro i
    have hsum : (∑ j : Fin d, x i ^ (j : ℕ) • c j) = c.sum fun m v ↦ x i ^ m • v := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ x i ^ m • c m) d, Finsupp.sum]
      exact (Finset.sum_subset hsub fun m _ hm ↦ by
        simp [Finsupp.notMem_support_iff.mp hm]).symm
    rw [hsum]
    exact h (x i) (e i).property
  exact coeff_mem_of_forall_vandermonde_mem hx hval ⟨k, hkd⟩

/-- **Univariate integer-lattice subspace extraction**: over a field `K` of characteristic zero, if
the evaluations of `c : ℕ →₀ V` at all integer scalars `(m : K)` belong to a `K`-submodule `M`,
then every coefficient `c k` belongs to `M`. -/
theorem finsupp_apply_mem_of_forall_eval_int_mem [CharZero K] {c : ℕ →₀ V} {M : Submodule K V}
    (h : ∀ m : ℤ, (c.sum fun k v ↦ (m : K) ^ k • v) ∈ M) :
    ∀ k : ℕ, c k ∈ M := by
  refine finsupp_apply_mem_of_forall_eval_mem_infinite
    (S := Set.range (Int.cast : ℤ → K)) (Set.infinite_range_of_injective Int.cast_injective) ?_
  rintro _ ⟨m, rfl⟩
  exact h m

end Univariate

/-! ### 2. Vector-valued multivariate polynomial evaluation -/

section VecEval

variable {σ K V W : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
  [AddCommMonoid W] [Module K W]

/-- Evaluation of a finitely supported family of vector-valued coefficients `c : (σ →₀ ℕ) →₀ V`
at a point `x : σ → K`, given by `∑ a, (∏ i ∈ a.support, x i ^ a i) • c a`. -/
def vecEval (c : (σ →₀ ℕ) →₀ V) (x : σ → K) : V :=
  c.sum fun a v ↦ (∏ i ∈ a.support, x i ^ a i) • v

theorem vecEval_def (c : (σ →₀ ℕ) →₀ V) (x : σ → K) :
    vecEval c x = c.sum fun a v ↦ (∏ i ∈ a.support, x i ^ a i) • v := by
  rfl

@[simp]
theorem vecEval_zero (x : σ → K) : vecEval (0 : (σ →₀ ℕ) →₀ V) x = 0 := by
  simp [vecEval]

@[simp]
theorem vecEval_single (a : σ →₀ ℕ) (v : V) (x : σ → K) :
    vecEval (Finsupp.single a v) x = (∏ i ∈ a.support, x i ^ a i) • v := by
  simp [vecEval]

@[simp]
theorem vecEval_add (c₁ c₂ : (σ →₀ ℕ) →₀ V) (x : σ → K) :
    vecEval (c₁ + c₂) x = vecEval c₁ x + vecEval c₂ x := by
  simp only [vecEval]
  exact Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)

@[simp]
theorem vecEval_smul (r : K) (c : (σ →₀ ℕ) →₀ V) (x : σ → K) :
    vecEval (r • c) x = r • vecEval c x := by
  classical
  simp only [vecEval, Finsupp.sum, Finset.smul_sum, FunLike.coe_smul, Pi.smul_apply]
  refine (Finset.sum_subset Finsupp.support_smul fun a _ ha ↦ ?_).trans ?_
  · have h0 : r • c a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [h0, smul_zero]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_comm]

theorem vecEval_map (f : V →ₗ[K] W) (c : (σ →₀ ℕ) →₀ V) (x : σ → K) :
    vecEval (c.mapRange f f.map_zero) x = f (vecEval c x) := by
  classical
  simp only [vecEval, Finsupp.sum, map_sum, map_smul, Finsupp.mapRange_apply]
  exact Finset.sum_subset Finsupp.support_mapRange fun a _ ha ↦ by
    have h0 : f (c a) = 0 := Finsupp.notMem_support_iff.mp ha
    rw [h0, smul_zero]

/-- Evaluating an endomorphism-valued polynomial at `x` and applying to `v` equals `vecEval` of
the vector-valued coefficient family `a ↦ c a v`. -/
theorem vecEval_apply (c : (σ →₀ ℕ) →₀ Module.End K V) (x : σ → K) (v : V) :
    (vecEval c x) v = vecEval (c.mapRange (fun T : Module.End K V ↦ T v) rfl) x :=
  (vecEval_map (LinearMap.applyₗ (R := K) (M := V) (M₂ := V) v) c x).symm

/-- For a finite variable type `σ`, the monomial factor in `vecEval` extends to the full product
over `i : σ`. -/
theorem vecEval_eq_sum_fintype [Fintype σ] (c : (σ →₀ ℕ) →₀ V) (x : σ → K) :
    vecEval c x = c.sum fun a v ↦ (∏ i : σ, x i ^ a i) • v := by
  simp only [vecEval, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  exact Finset.prod_subset (Finset.subset_univ a.support) fun i _ hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi]

end VecEval

/-! ### 3. Multivariate subspace extraction -/

section Multivariate

variable {σ K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma injOn_erase_fiber (i₀ : σ) (k : ℕ) :
    Set.InjOn (Finsupp.erase i₀ : (σ →₀ ℕ) → σ →₀ ℕ) {b : σ →₀ ℕ | b i₀ = k} := by
  classical
  intro b₁ hb₁ b₂ hb₂ hEq
  ext j
  by_cases hj : j = i₀
  · subst hj
    exact hb₁.trans hb₂.symm
  · have h := congrArg (fun g : σ →₀ ℕ ↦ g j) hEq
    simpa [Finsupp.erase_ne hj] using h

private noncomputable def coordSlice
    (c : (σ →₀ ℕ) →₀ V) (i₀ : σ) (k : ℕ) : (σ →₀ ℕ) →₀ V :=
  (c.filter fun b ↦ b i₀ = k).mapDomain (Finsupp.erase i₀)

private lemma coordSlice_filter_support_subset
    (c : (σ →₀ ℕ) →₀ V) (i₀ : σ) (k : ℕ) :
    (((c.filter fun b ↦ b i₀ = k).support : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ)) ⊆
      {b : σ →₀ ℕ | b i₀ = k} := fun b hb ↦ by
  rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hb
  exact hb.2

private lemma coordSlice_apply_of_apply_eq_zero
    (c : (σ →₀ ℕ) →₀ V) (i₀ : σ) (k : ℕ) {b : σ →₀ ℕ} (hb0 : b i₀ = 0) :
    coordSlice c i₀ k b = c (b + Finsupp.single i₀ k) := by
  classical
  have herase : (b + Finsupp.single i₀ k).erase i₀ = b := by
    ext j
    by_cases hj : j = i₀
    · subst hj; simp [hb0]
    · simp [Finsupp.erase_ne hj]
  have hmem : b + Finsupp.single i₀ k ∈ {d : σ →₀ ℕ | d i₀ = k} := by simp [hb0]
  have hres := Finsupp.mapDomain_apply' {d : σ →₀ ℕ | d i₀ = k}
    (c.filter fun d ↦ d i₀ = k) (coordSlice_filter_support_subset c i₀ k)
    (injOn_erase_fiber i₀ k) hmem
  rw [herase] at hres
  simpa [coordSlice, Finsupp.filter_apply, hb0] using hres

private lemma coordSlice_support_subset [DecidableEq σ]
    {c : (σ →₀ ℕ) →₀ V} {T : Finset σ} {i₀ : σ}
    (hT : ∀ a ∈ c.support, a.support ⊆ insert i₀ T) (k : ℕ) :
    ∀ b ∈ (coordSlice c i₀ k).support, b.support ⊆ T := by
  classical
  intro b hb
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hb) with ⟨b₀, hb₀, rfl⟩
  rw [Finsupp.support_filter, Finset.mem_filter] at hb₀
  intro j hj
  have hjne : j ≠ i₀ := fun hEq ↦
    Finsupp.notMem_support_iff.mpr Finsupp.erase_same (hEq ▸ hj)
  have hjb₀ : j ∈ b₀.support := by
    rw [Finsupp.mem_support_iff] at hj ⊢
    rwa [Finsupp.erase_ne hjne] at hj
  exact (Finset.mem_insert.mp (hT b₀ hb₀.1 hjb₀)).resolve_left hjne

private lemma vecEval_coordSlice_sum [DecidableEq σ]
    (c : (σ →₀ ℕ) →₀ V) (i₀ : σ) (x : σ → K) (y : K) :
    ∑ m ∈ c.support.image (fun b ↦ b i₀), y ^ m • vecEval (coordSlice c i₀ m) x =
      vecEval c (Function.update x i₀ y) := by
  classical
  let x' : σ → K := Function.update x i₀ y
  -- Step 1: evaluate each slice sum over the fiber `{b ∈ c.support | b i₀ = m}`.
  have hterm : ∀ m : ℕ,
      y ^ m • vecEval (coordSlice c i₀ m) x =
        ∑ b ∈ c.support with b i₀ = m, (∏ i ∈ b.support, x' i ^ b i) • c b := by
    intro m
    have hinj : Set.InjOn (Finsupp.erase i₀)
        (((c.filter fun b ↦ b i₀ = m).support : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ)) :=
      (injOn_erase_fiber i₀ m).mono (coordSlice_filter_support_subset c i₀ m)
    rw [coordSlice, vecEval_def, Finsupp.sum, Finset.smul_sum,
      Finsupp.mapDomain_support_of_injOn (c.filter fun b ↦ b i₀ = m) hinj,
      Finset.sum_image hinj, Finsupp.support_filter]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbi₀ : b i₀ = m := (Finset.mem_filter.mp hb).2
    have hslice_val : coordSlice c i₀ m (b.erase i₀) = c b := by
      have hres := Finsupp.mapDomain_apply' {d : σ →₀ ℕ | d i₀ = m}
        (c.filter fun d ↦ d i₀ = m) (coordSlice_filter_support_subset c i₀ m)
        (injOn_erase_fiber i₀ m) hbi₀
      simpa [coordSlice, Finsupp.filter_apply, hbi₀] using hres
    rw [← coordSlice, hslice_val, smul_smul]
    congr 1
    have herase_prod :
        (∏ i ∈ (b.erase i₀).support, x i ^ (b.erase i₀) i) =
          ∏ i ∈ b.support.erase i₀, x' i ^ b i := by
      rw [Finsupp.support_erase]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      rw [Finsupp.erase_ne hne]
      simp [x', Function.update_of_ne hne]
    rw [herase_prod]
    by_cases hi₀b : i₀ ∈ b.support
    · simpa [x', hbi₀] using Finset.mul_prod_erase b.support (fun i ↦ x' i ^ b i) hi₀b
    · have hm0 : m = 0 := hbi₀.symm.trans (Finsupp.notMem_support_iff.mp hi₀b)
      rw [hm0, pow_zero, one_mul, Finset.erase_eq_of_notMem hi₀b]
  -- Step 2: reassemble the fiberwise sum over `b ∈ c.support`.
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (s := c.support)
    (t := c.support.image fun b ↦ b i₀) (g := fun b ↦ b i₀)
    (fun b hb ↦ Finset.mem_image_of_mem _ hb)]
  rfl

private lemma coordSlice_vecEval_mem {S : σ → Set K} (hS : ∀ i, (S i).Infinite)
    {M : Submodule K V} {c : (σ →₀ ℕ) →₀ V}
    (heval : ∀ x : σ → K, (∀ i, x i ∈ S i) → vecEval c x ∈ M)
    (i₀ : σ) (k : ℕ) :
    ∀ x : σ → K, (∀ i, x i ∈ S i) → vecEval (coordSlice c i₀ k) x ∈ M := by
  classical
  intro x hx
  have hfin_set :
      Function.support (fun m ↦ vecEval (coordSlice c i₀ m) x) ⊆
        ((c.support.image fun b ↦ b i₀) : Set ℕ) := by
    intro m hm
    rw [Function.mem_support] at hm
    have hne : (coordSlice c i₀ m).support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hm (by simp [Finsupp.support_eq_empty.mp hemp])
    rcases hne with ⟨b, hb⟩
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hb) with ⟨b₀, hb₀, _⟩
    rw [Finsupp.support_filter, Finset.mem_filter] at hb₀
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b₀, hb₀.1, hb₀.2⟩)
  let f : ℕ →₀ V := Finsupp.ofSupportFinite (fun m ↦ vecEval (coordSlice c i₀ m) x)
    ((c.support.image fun b ↦ b i₀).finite_toSet.subset hfin_set)
  have huni : ∀ y ∈ S i₀, (f.sum fun m v ↦ y ^ m • v) ∈ M := by
    intro y hy
    have hfin_supp : f.support ⊆ c.support.image (fun b ↦ b i₀) := fun m hm ↦
      Finset.mem_coe.mp (hfin_set (by simpa [f, Finsupp.mem_support_iff] using hm))
    have hsum : (f.sum fun m v ↦ y ^ m • v) = vecEval c (Function.update x i₀ y) := by
      rw [Finsupp.sum, Finset.sum_subset hfin_supp fun m _ hm ↦ by
        simp [Finsupp.notMem_support_iff.mp hm]]
      exact vecEval_coordSlice_sum c i₀ x y
    rw [hsum]
    refine heval (Function.update x i₀ y) fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simpa using hy
    · simpa [Function.update_of_ne hi] using hx i
  exact finsupp_apply_mem_of_forall_eval_mem_infinite (hS i₀) huni k

private lemma vecEval_induct {S : σ → Set K} (hS : ∀ i, (S i).Infinite) {M : Submodule K V} :
    ∀ (T : Finset σ) (c : (σ →₀ ℕ) →₀ V),
      (∀ a ∈ c.support, a.support ⊆ T) →
      (∀ x : σ → K, (∀ i, x i ∈ S i) → vecEval c x ∈ M) →
      ∀ a : σ →₀ ℕ, c a ∈ M := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    -- Step 1 (base case `T = ∅`): only the constant coefficient `c 0` can be nonzero.
    intro c hT heval a
    by_cases ha : a ∈ c.support
    · have ha0 : a = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp (hT a ha))
      subst ha0
      choose x hx using fun i : σ ↦ (hS i).nonempty
      have hsub : c.support ⊆ {0} := fun b hb ↦
        Finset.mem_singleton.mpr (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp (hT b hb)))
      have hval : vecEval c x = c 0 := by
        rw [vecEval_def, Finsupp.sum, Finset.sum_subset hsub]
        · simp
        · intro b _ hb
          simp [Finsupp.notMem_support_iff.mp hb]
      rw [← hval]
      exact heval x hx
    · rw [Finsupp.notMem_support_iff.mp ha]
      exact M.zero_mem
  | @insert i₀ T _ ih =>
    -- Step 2 (inductive step): slice along `i₀`, apply univariate extraction, and induct on `T`.
    intro c hT heval a
    have ha_eq : a = a.erase i₀ + Finsupp.single i₀ (a i₀) := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [Finsupp.erase_ne hj, Finsupp.single_eq_of_ne hj]
    have hmem_slice : coordSlice c i₀ (a i₀) (a.erase i₀) ∈ M :=
      ih (coordSlice c i₀ (a i₀)) (coordSlice_support_subset hT (a i₀))
        (coordSlice_vecEval_mem hS heval i₀ (a i₀)) (a.erase i₀)
    rw [coordSlice_apply_of_apply_eq_zero c i₀ (a i₀) Finsupp.erase_same, ← ha_eq] at hmem_slice
    exact hmem_slice

/-- **Multivariate Vandermonde subspace extraction**: over a field `K` and an arbitrary `K`-module
`V` (not necessarily finite-dimensional), if `S i ⊆ K` is an infinite subset for every `i : σ` and
`vecEval c x ∈ M` for all `x` with `∀ i, x i ∈ S i`, then every coefficient `c a` lies in `M`. -/
theorem coeff_mem_of_forall_vecEval_mem_of_infinite {S : σ → Set K} (hS : ∀ i, (S i).Infinite)
    {M : Submodule K V} {c : (σ →₀ ℕ) →₀ V}
    (h : ∀ x : σ → K, (∀ i, x i ∈ S i) → vecEval c x ∈ M) :
    ∀ a : σ →₀ ℕ, c a ∈ M := by
  classical
  let T : Finset σ := c.support.biUnion Finsupp.support
  exact vecEval_induct hS T c (fun a ha ↦ Finset.subset_biUnion_of_mem Finsupp.support ha) h

/-- **Multivariate integer-lattice subspace extraction**: over a field `K` of characteristic zero,
if `vecEval c (fun i ↦ (m i : K)) ∈ M` for every integer point `m : σ → ℤ`, then `c a ∈ M` for
every multi-index `a : σ →₀ ℕ`. -/
theorem coeff_mem_of_forall_vecEval_int_mem [CharZero K] {M : Submodule K V} {c : (σ →₀ ℕ) →₀ V}
    (h : ∀ m : σ → ℤ, vecEval c (fun i ↦ (m i : K)) ∈ M) :
    ∀ a : σ →₀ ℕ, c a ∈ M := by
  refine coeff_mem_of_forall_vecEval_mem_of_infinite
    (S := fun _ ↦ Set.range (Int.cast : ℤ → K))
    (fun _ ↦ Set.infinite_range_of_injective Int.cast_injective) ?_
  intro x hx
  choose m hm using hx
  have hx_eq : x = fun i ↦ (m i : K) := funext fun i ↦ (hm i).symm
  rw [hx_eq]
  exact h m

/-- **Vanishing corollary**: over a field `K` of characteristic zero, a vector-valued multivariate
polynomial `c : (σ →₀ ℕ) →₀ V` that vanishes at all integer points `m : σ → ℤ` is identically zero.
-/
theorem eq_zero_of_forall_vecEval_int_eq_zero [CharZero K] {c : (σ →₀ ℕ) →₀ V}
    (h : ∀ m : σ → ℤ, vecEval c (fun i ↦ (m i : K)) = 0) :
    c = 0 := by
  ext a
  have hmem := coeff_mem_of_forall_vecEval_int_mem (M := (⊥ : Submodule K V)) (c := c)
    (fun m ↦ (Submodule.mem_bot (R := K)).mpr (h m)) a
  exact (Submodule.mem_bot (R := K)).mp hmem

end Multivariate

/-! ### 4. Endomorphism and `MvPolynomial` specializations -/

section Specializations

variable {σ K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **Finitely supported endomorphism extraction on integer lattices**: for a finite index type `σ`
and `c : (σ → ℕ) →₀ Module.End K V`, if `(c.sum fun a T ↦ (∏ i, (m i : K) ^ a i) • T) v ∈ M` for
every `m : σ → ℤ`, then `c a v ∈ M` for every multi-index `a : σ → ℕ`. -/
theorem finsupp_end_apply_mem_of_forall_eval_int_mem [Fintype σ]
    {c : (σ → ℕ) →₀ Module.End K V} {M : Submodule K V} {v : V}
    (h : ∀ m : σ → ℤ, (c.sum fun a T ↦ (∏ i : σ, (m i : K) ^ a i) • T) v ∈ M) :
    ∀ a : σ → ℕ, c a v ∈ M := by
  classical
  let e : (σ → ℕ) ≃ (σ →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let c' : (σ →₀ ℕ) →₀ V :=
    (c.mapDomain e).mapRange (fun T : Module.End K V ↦ T v) rfl
  have heval : ∀ m : σ → ℤ, vecEval c' (fun i ↦ (m i : K)) ∈ M := by
    intro m
    have hEq : vecEval c' (fun i ↦ (m i : K)) =
        (c.sum fun a T ↦ (∏ i : σ, (m i : K) ^ a i) • T) v := by
      rw [← vecEval_apply (c.mapDomain e) (fun i ↦ (m i : K)) v, vecEval_eq_sum_fintype,
        Finsupp.sum_mapDomain_index (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)]
      rfl
    rw [hEq]
    exact h m
  intro a
  have hmem := coeff_mem_of_forall_vecEval_int_mem heval (e a)
  have hc' : c' (e a) = c a v := by
    simp [c', Finsupp.mapDomain_apply_of_injective e.injective]
  rwa [hc'] at hmem

/-- **Endomorphism extraction with `finsum` on integer lattices**: for a finite index type `σ` and
a finitely supported function `c : (σ → ℕ) → Module.End K V`, if
`(∑ᶠ a : σ → ℕ, (∏ i : σ, (m i : K) ^ a i) • c a) v ∈ M` for all `m : σ → ℤ`, then `c a v ∈ M`
for all `a : σ → ℕ`. -/
theorem end_apply_mem_of_forall_eval_int_mem [Fintype σ]
    {c : (σ → ℕ) → Module.End K V} (hc : (Function.support c).Finite)
    {M : Submodule K V} {v : V}
    (h : ∀ m : σ → ℤ, (∑ᶠ a : σ → ℕ, (∏ i : σ, (m i : K) ^ a i) • c a) v ∈ M) :
    ∀ a : σ → ℕ, c a v ∈ M := by
  let cf : (σ → ℕ) →₀ Module.End K V := Finsupp.ofSupportFinite c hc
  have hcf : ∀ m : σ → ℤ, (cf.sum fun a T ↦ (∏ i : σ, (m i : K) ^ a i) • T) v ∈ M := by
    intro m
    have hEq : (cf.sum fun a T ↦ (∏ i : σ, (m i : K) ^ a i) • T) =
        ∑ᶠ a : σ → ℕ, (∏ i : σ, (m i : K) ^ a i) • c a := by
      rw [finsum_eq_sum_of_support_subset _ (s := cf.support)]
      · rfl
      · intro a ha
        rw [Function.mem_support] at ha
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        intro hca
        have hca' : c a = 0 := by simpa [cf] using hca
        exact ha (by rw [hca', smul_zero])
    rw [hEq]
    exact h m
  intro a
  exact finsupp_end_apply_mem_of_forall_eval_int_mem hcf a

private noncomputable def polyWeightedVec {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial σ K) (w : ι → V) : (σ →₀ ℕ) →₀ V :=
  ∑ i ∈ s, (p i).coeff.mapRange (fun r : K ↦ r • w i) (zero_smul K (w i))

omit [CharZero K] in
private lemma polyWeightedVec_apply {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial σ K) (w : ι → V) (a : σ →₀ ℕ) :
    polyWeightedVec s p w a = ∑ i ∈ s, (p i).coeff a • w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyWeightedVec]
  | @insert i t hit iht =>
    rw [polyWeightedVec, Finset.sum_insert hit, add_apply, Finsupp.mapRange_apply,
      ← polyWeightedVec, iht, Finset.sum_insert hit]

omit [CharZero K] in
private lemma vecEval_polyWeightedVec {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial σ K) (w : ι → V) (x : σ → K) :
    vecEval (polyWeightedVec s p w) x = ∑ i ∈ s, eval x (p i) • w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyWeightedVec]
  | @insert i t hit iht =>
    rw [polyWeightedVec, Finset.sum_insert hit, vecEval_add, ← polyWeightedVec, iht,
      Finset.sum_insert hit]
    congr 1
    rw [vecEval_def, Finsupp.sum, Finset.sum_subset Finsupp.support_mapRange fun a _ ha ↦ by
      rw [Finsupp.notMem_support_iff.mp ha, smul_zero], eval_eq, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.mapRange_apply, smul_smul, mul_comm]

/-- **Polynomial-weighted linear combination extraction**: given a finite family of multivariate
polynomials `p : ι → MvPolynomial σ K` and vectors `w : ι → V`, if
`∑ i ∈ s, eval (fun j ↦ (m j : K)) (p i) • w i ∈ M` for all `m : σ → ℤ`, then for every
multi-index `a : σ →₀ ℕ`, the combined coefficient vector `∑ i ∈ s, (p i).coeff a • w i` lies in
`M`. -/
theorem sum_coeff_smul_mem_of_forall_eval_int_mem {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial σ K) (w : ι → V) {M : Submodule K V}
    (h : ∀ m : σ → ℤ, (∑ i ∈ s, eval (fun j ↦ (m j : K)) (p i) • w i) ∈ M) :
    ∀ a : σ →₀ ℕ, (∑ i ∈ s, (p i).coeff a • w i) ∈ M := by
  have hvec : ∀ m : σ → ℤ, vecEval (polyWeightedVec s p w) (fun j ↦ (m j : K)) ∈ M := fun m ↦ by
    rw [vecEval_polyWeightedVec]
    exact h m
  intro a
  rw [← polyWeightedVec_apply]
  exact coeff_mem_of_forall_vecEval_int_mem hvec a

/-- **Endomorphism polynomial-weighted linear combination extraction**: given
`p : ι → MvPolynomial σ K`, endomorphisms `T : ι → Module.End K V`, and `v : V`, if
`(∑ i ∈ s, eval (fun j ↦ (m j : K)) (p i) • T i) v ∈ M` for all `m : σ → ℤ`, then for every
multi-index `a : σ →₀ ℕ`, `(∑ i ∈ s, (p i).coeff a • T i) v ∈ M`. -/
theorem sum_coeff_smul_apply_mem_of_forall_eval_int_mem {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial σ K) (T : ι → Module.End K V) {M : Submodule K V} {v : V}
    (h : ∀ m : σ → ℤ, (∑ i ∈ s, eval (fun j ↦ (m j : K)) (p i) • T i) v ∈ M) :
    ∀ a : σ →₀ ℕ, (∑ i ∈ s, (p i).coeff a • T i) v ∈ M := by
  have h' : ∀ m : σ → ℤ, (∑ i ∈ s, eval (fun j ↦ (m j : K)) (p i) • (T i v)) ∈ M := by
    intro m
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using h m
  intro a
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using
    sum_coeff_smul_mem_of_forall_eval_int_mem s p (fun i ↦ T i v) h' a

end Specializations

/-! ### 5. Characteristic-`2` sharpness witness -/

section Sharpness

/-- **Sharpness of the infinite-set / characteristic-zero hypothesis**: over `ZMod 2`, the
polynomial `X ^ 2 + X` (represented as `Finsupp.single 2 1 + Finsupp.single 1 1 : ℕ →₀ ZMod 2`)
is nonzero yet evaluates to `0` at every `x : ZMod 2`. -/
theorem exists_nonzero_zmod_two_forall_eval_eq_zero :
    ∃ c : ℕ →₀ ZMod 2, c ≠ 0 ∧ ∀ x : ZMod 2, (c.sum fun k v ↦ x ^ k • v) = 0 := by
  refine ⟨Finsupp.single 2 (1 : ZMod 2) + Finsupp.single 1 (1 : ZMod 2), ?_, ?_⟩
  · intro hc
    have h1 := congrArg (fun f : ℕ →₀ ZMod 2 ↦ f 1) hc
    rw [add_apply, Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same, zero_add,
      zero_apply] at h1
    exact one_ne_zero h1
  · intro x
    rw [Finsupp.sum_add_index' (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _),
      Finsupp.sum_single_index (h := fun k (v : ZMod 2) ↦ x ^ k • v) (smul_zero _),
      Finsupp.sum_single_index (h := fun k (v : ZMod 2) ↦ x ^ k • v) (smul_zero _)]
    simp only [smul_eq_mul, mul_one]
    fin_cases x <;> decide

end Sharpness

end MvPolynomial
