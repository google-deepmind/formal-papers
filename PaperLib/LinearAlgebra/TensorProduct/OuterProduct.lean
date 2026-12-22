module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multi-Mode Outer Products, Column-Major Vectorization, and Frobenius Geometry

This module develops the multilinear and Euclidean coordinate calculus of finite multiway arrays
`(d : ι) → Θ d → R` inside `namespace Matrix`: rank-one outer products, mode permutations,
sesquilinear pairings and Petrov–Galerkin mode contractions, reverse-colexicographic (column-major)
vectorization and iterated Kronecker vector products, and real Frobenius inner products and norms
with their `EuclideanSpace` isometry bridge.

## Main declarations

* `Matrix.outerProd`, `Matrix.outerProdLinearMap`, `Matrix.sum_outerProd`, `Matrix.permuteModes`,
  `Matrix.dotProduct_star_outerProd`, `Matrix.forall_dotProduct_star_eq_iff`: rank-one outer
  products, mode-permutation linear equivalences, discrete Fubini factorization, and sesquilinear
  coordinate pairing extensionality.
* `Matrix.modeContract`, `Matrix.modeContractLinearMap`,
  `Matrix.dotProduct_star_outerProd_update_eq_modeContract`,
  `Matrix.forall_dotProduct_star_outerProd_update_eq_iff`,
  `Matrix.integral_sum_mul_eq_dotProduct_mulVec`: Petrov–Galerkin mode-$k$ contraction, rank-one
  adjointness, variational residual equivalence, and Bochner integral representation of matrix
  bilinear forms.
* `Matrix.castDimTensor`, `Matrix.colMajorEquiv`, `Matrix.colMajorVecEquiv`,
  `Matrix.vecKronecker`, `Matrix.iteratedKroneckerVec`,
  `Matrix.colMajorVecEquiv_two_eq_vecLinearEquiv`,
  `Matrix.colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec`: column-major vectorization, bridge to
  `Matrix.vecLinearEquiv` in two modes, and recursive Kronecker factorization of outer products.
* `Matrix.tensorEuclideanEquiv`, `Matrix.frobeniusInner`, `Matrix.frobeniusNorm`,
  `Matrix.frobeniusInner_eq_inner`, `Matrix.frobeniusNorm_eq_norm`,
  `Matrix.sq_frobeniusNorm_sum_of_pairwise_orthogonal`: real Frobenius Hilbert geometry, Euclidean
  space isometry bridge, Cauchy–Schwarz and triangle inequalities, and Pythagorean orthogonality.
* `Matrix.exists_frobeniusNorm_outerProd_eq_one_fin_two`,
  `Matrix.exists_orthogonal_outerProd_fin_two`: concrete nontrivial rank-one norm and orthogonal
  outer-product witnesses on `(Fin 2 → Fin 2) → ℝ`.
-/

public section

namespace Matrix

open scoped InnerProductSpace

/-! ### 1. Multi-mode outer products, permutations, and Petrov–Galerkin contractions -/

section OuterProd
variable {ι : Type*} [Fintype ι] {Θ : ι → Type*} {R : Type*} [CommSemiring R]

/-- The rank-one outer product `fun θ ↦ ∏ d, u d (θ d)` of a mode-indexed family of functions
`u : (d : ι) → Θ d → R` over a commutative semiring `R`. -/
@[expose] def outerProd (u : (d : ι) → Θ d → R) : ((d : ι) → Θ d) → R := fun θ ↦ ∏ d, u d (θ d)

/-- Definitional expansion of `Matrix.outerProd`. -/
theorem outerProd_def (u : (d : ι) → Θ d → R) : outerProd u = fun θ ↦ ∏ d, u d (θ d) := by rfl

/-- Coordinate evaluation of `Matrix.outerProd` at a multi-index `θ`. -/
@[simp, grind =] theorem outerProd_apply (u : (d : ι) → Θ d → R) (θ : (d : ι) → Θ d) :
    outerProd u θ = ∏ d, u d (θ d) := by rfl

/-- The outer product of the constant-`1` mode family is `1`. -/
@[simp, grind =] theorem outerProd_one : outerProd (1 : (d : ι) → Θ d → R) = 1 := by ext θ; simp

/-- Updating a single mode factor of `Matrix.outerProd` to `0` annihilates the outer product. -/
@[simp, grind =] theorem outerProd_update_zero [DecidableEq ι] (u : (d : ι) → Θ d → R) (k : ι) :
    outerProd (Function.update u k 0) = 0 := by
  ext θ; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- Updating a single mode factor of `Matrix.outerProd` is additive in that mode. -/
theorem outerProd_update_add [DecidableEq ι] (u : (d : ι) → Θ d → R) (k : ι) (f g : Θ k → R) :
    outerProd (Function.update u k (f + g)) =
      outerProd (Function.update u k f) + outerProd (Function.update u k g) := by
  ext θ
  simp only [outerProd_apply, Pi.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Pi.add_apply, add_mul]
  have hfg : ∀ h : Θ k → R,
      (∏ d ∈ Finset.univ.erase k, Function.update u k h d (θ d)) =
        ∏ d ∈ Finset.univ.erase k, u d (θ d) := fun h ↦
    Finset.prod_congr rfl fun d hd ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
  rw [hfg, hfg, hfg]

/-- Updating a single mode factor of `Matrix.outerProd` commutes with scalar multiplication. -/
theorem outerProd_update_smul [DecidableEq ι] (u : (d : ι) → Θ d → R) (k : ι) (c : R)
    (f : Θ k → R) :
    outerProd (Function.update u k (c • f)) = c • outerProd (Function.update u k f) := by
  ext θ
  simp only [outerProd_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun d hd ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hd),
      Function.update_of_ne (Finset.ne_of_mem_erase hd)]

/-- Bundled `R`-linear map sending a mode-`k` factor `f : Θ k → R` to
`outerProd (Function.update u k f)` with all inactive factors `u d` (`d ≠ k`) held fixed. -/
def outerProdLinearMap [DecidableEq ι] (k : ι) (u : (d : ι) → Θ d → R) :
    (Θ k → R) →ₗ[R] (((d : ι) → Θ d) → R) where
  toFun f := outerProd (Function.update u k f)
  map_add' := outerProd_update_add u k
  map_smul' := outerProd_update_smul u k

/-- Definitional expansion of `Matrix.outerProdLinearMap`. -/
theorem outerProdLinearMap_def [DecidableEq ι] (k : ι) (u : (d : ι) → Θ d → R) :
    outerProdLinearMap k u =
      { toFun := fun f ↦ outerProd (Function.update u k f)
        map_add' := outerProd_update_add u k, map_smul' := outerProd_update_smul u k } := by rfl

/-- Evaluation of `Matrix.outerProdLinearMap` on a mode-`k` factor `f`. -/
@[simp, grind =] theorem outerProdLinearMap_apply [DecidableEq ι] (k : ι) (u : (d : ι) → Θ d → R)
    (f : Θ k → R) : outerProdLinearMap k u f = outerProd (Function.update u k f) := by rfl

/-- Discrete Fubini factorization: summing `Matrix.outerProd u` over a finite product grid equals
the product of the one-dimensional mode sums. -/
theorem sum_outerProd [DecidableEq ι] [∀ d, Fintype (Θ d)] (u : (d : ι) → Θ d → R) :
    (∑ θ : (d : ι) → Θ d, outerProd u θ) = ∏ d : ι, ∑ θ_d : Θ d, u d θ_d :=
  (Fintype.prod_sum u).symm

/-- The outer product of coordinate standard basis vectors `Pi.single (θ₀ d) 1` is the multi-index
standard basis tensor `Pi.single θ₀ 1`. -/
@[simp] theorem outerProd_single_one [∀ d, DecidableEq (Θ d)]
    (θ₀ : (d : ι) → Θ d) :
    outerProd (fun d ↦ (Pi.single (θ₀ d) 1 : Θ d → R)) =
      (Pi.single θ₀ 1 : ((d : ι) → Θ d) → R) := by
  ext θ
  by_cases h : θ = θ₀
  · subst h; simp
  · obtain ⟨d, hd⟩ := Function.ne_iff.mp h
    rw [Pi.single_eq_of_ne h, outerProd_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ d) (Pi.single_eq_of_ne hd 1)

end OuterProd

section PermuteModes
variable {ι ι' : Type*} {Θ : ι → Type*}

/-- Mode-permutation `R`-linear equivalence reindexing multiway coordinate arrays along a bijection
`σ : ι' ≃ ι` via `Equiv.piCongrLeft Θ σ`. -/
def permuteModes (R : Type*) [Semiring R] (σ : ι' ≃ ι) :
    (((k : ι) → Θ k) → R) ≃ₗ[R] (((k' : ι') → Θ (σ k')) → R) :=
  LinearEquiv.funCongrLeft R R (Equiv.piCongrLeft Θ σ)

/-- Definitional expansion of `Matrix.permuteModes`. -/
theorem permuteModes_def (R : Type*) [Semiring R] (σ : ι' ≃ ι) :
    permuteModes (Θ := Θ) R σ = LinearEquiv.funCongrLeft R R (Equiv.piCongrLeft Θ σ) := by rfl

/-- Coordinate evaluation of `Matrix.permuteModes` at a reindexed multi-index `θ'`. -/
@[simp, grind =] theorem permuteModes_apply {R : Type*} [Semiring R] (σ : ι' ≃ ι)
    (A : ((k : ι) → Θ k) → R) (θ' : (k' : ι') → Θ (σ k')) :
    permuteModes R σ A θ' = A (Equiv.piCongrLeft Θ σ θ') := by rfl

/-- Coordinate evaluation of `(Matrix.permuteModes R σ).symm` at a multi-index `θ`. -/
@[simp, grind =] theorem permuteModes_symm_apply {R : Type*} [Semiring R] (σ : ι' ≃ ι)
    (B : ((k' : ι') → Θ (σ k')) → R) (θ : (k : ι) → Θ k) :
    (permuteModes R σ).symm B θ = B (fun k' ↦ θ (σ k')) := by rfl

/-- Mode permutation carries `Matrix.outerProd u` to `Matrix.outerProd (fun k' ↦ u (σ k'))`. -/
@[simp, grind =] theorem permuteModes_outerProd {R : Type*} [CommSemiring R] [Fintype ι]
    [Fintype ι'] (σ : ι' ≃ ι) (u : (k : ι) → Θ k → R) :
    permuteModes R σ (outerProd u) = outerProd (fun k' ↦ u (σ k')) := by
  ext θ'
  simp only [permuteModes_apply, outerProd_apply]
  rw [← σ.prod_comp]
  exact Finset.prod_congr rfl fun k' _ ↦ by rw [Equiv.piCongrLeft_apply_apply]

/-- Inverse mode permutation carries `Matrix.outerProd u'` to the transported mode family. -/
@[simp, grind =] theorem permuteModes_symm_outerProd {R : Type*} [CommSemiring R] [Fintype ι]
    [Fintype ι'] (σ : ι' ≃ ι) (u' : (k' : ι') → Θ (σ k') → R) :
    (permuteModes R σ).symm (outerProd u') =
      outerProd (fun k θ_k ↦
        u' (σ.symm k) (cast (congr_arg Θ (σ.apply_symm_apply k)).symm θ_k)) := by
  apply (permuteModes R σ).injective
  rw [LinearEquiv.apply_symm_apply, permuteModes_outerProd]
  congr 1; funext k'
  have hk : σ.symm (σ k') = k' := σ.symm_apply_apply k'
  have hcast : ∀ (j : ι') (h : j = k') (x : Θ (σ k')),
      u' j (cast (congr_arg (fun t ↦ Θ (σ t)) h.symm) x) = u' k' x := by
    rintro j rfl x; rfl
  funext θ_k'
  exact (hcast (σ.symm (σ k')) hk θ_k').symm

end PermuteModes

section SesquilinearAndModeContract

/-- Entrywise star conjugation distributes across `Matrix.outerProd` over a commutative star
semiring. -/
@[simp, grind =] theorem star_outerProd {ι : Type*} [Fintype ι] {Θ : ι → Type*} {R : Type*}
    [CommSemiring R] [StarRing R] (u : (d : ι) → Θ d → R) :
    star (outerProd u) = outerProd (fun d ↦ star (u d)) := by
  ext θ; simp [outerProd_apply, star_prod]

/-- Sesquilinear pairing against `Pi.single i 1` on the left extracts the `i`-th coordinate. -/
theorem dotProduct_star_single_one {α : Type*} [Fintype α] [DecidableEq α] {R : Type*}
    [Semiring R] [StarRing R] (i : α) (u : α → R) :
    star (Pi.single i (1 : R)) ⬝ᵥ u = u i := by simp

/-- Nondegenerate extensionality of the sesquilinear coordinate pairing `star v ⬝ᵥ u`. -/
theorem forall_dotProduct_star_eq_iff {α : Type*} [Fintype α] {R : Type*}
    [Semiring R] [StarRing R] {u₁ u₂ : α → R} :
    (∀ v : α → R, star v ⬝ᵥ u₁ = star v ⬝ᵥ u₂) ↔ u₁ = u₂ := by
  classical
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  simpa only [dotProduct_star_single_one] using h (Pi.single i 1)

section Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ d, Fintype (Θ d)]
  {R : Type*} [CommSemiring R] [StarRing R]

/-- Rank-one factorization of the sesquilinear pairing on `Matrix.outerProd`:
`star (outerProd v) ⬝ᵥ outerProd u = ∏ d, (star (v d) ⬝ᵥ u d)`. -/
theorem dotProduct_star_outerProd (v u : (d : ι) → Θ d → R) :
    star (outerProd v) ⬝ᵥ outerProd u = ∏ d : ι, (star (v d) ⬝ᵥ u d) := by
  have h : star (outerProd v) ⬝ᵥ outerProd u =
      ∑ θ : (d : ι) → Θ d, outerProd (fun d θ_d ↦ star (v d θ_d) * u d θ_d) θ := by
    simp only [dotProduct, Pi.star_apply, outerProd_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [h, sum_outerProd]; rfl

/-- Sesquilinear pairing against a rank-one basis tensor `outerProd (fun d ↦ Pi.single (θ d) 1)`
extracts `U θ`. -/
theorem dotProduct_star_outerProd_single_one [∀ d, DecidableEq (Θ d)]
    (θ : (d : ι) → Θ d) (U : ((d : ι) → Θ d) → R) :
    star (outerProd (fun d ↦ (Pi.single (θ d) 1 : Θ d → R))) ⬝ᵥ U = U θ := by
  rw [outerProd_single_one, dotProduct_star_single_one]

/-- Mode-`k` Petrov–Galerkin contraction of a multiway tensor `W` against conjugated inactive test
factors `v d` (`d ≠ k`), summing over the complementary grid `(d : {d : ι // d ≠ k}) → Θ d` via
`Equiv.piSplitAt k Θ`. -/
def modeContract (k : ι) (v : (d : ι) → Θ d → R) (W : ((d : ι) → Θ d) → R) : Θ k → R :=
  fun θ_k ↦ ∑ θ' : (d : {d : ι // d ≠ k}) → Θ d,
    (∏ d : {d : ι // d ≠ k}, star (v d (θ' d))) * W ((Equiv.piSplitAt k Θ).symm (θ_k, θ'))

/-- Definitional expansion of `Matrix.modeContract`. -/
theorem modeContract_def (k : ι) (v : (d : ι) → Θ d → R) (W : ((d : ι) → Θ d) → R) :
    modeContract k v W = fun θ_k ↦ ∑ θ' : (d : {d : ι // d ≠ k}) → Θ d,
      (∏ d : {d : ι // d ≠ k}, star (v d (θ' d))) *
        W ((Equiv.piSplitAt k Θ).symm (θ_k, θ')) := by rfl

/-- Pointwise evaluation of `Matrix.modeContract k v W` at `θ_k : Θ k`. -/
@[simp, grind =] theorem modeContract_apply (k : ι) (v : (d : ι) → Θ d → R)
    (W : ((d : ι) → Θ d) → R) (θ_k : Θ k) :
    modeContract k v W θ_k = ∑ θ' : (d : {d : ι // d ≠ k}) → Θ d,
      (∏ d : {d : ι // d ≠ k}, star (v d (θ' d))) *
        W ((Equiv.piSplitAt k Θ).symm (θ_k, θ')) := by rfl

/-- Indicator-sum representation of `Matrix.modeContract` over all multi-indices `θ` when `Θ k` has
decidable equality. -/
theorem modeContract_apply_ite (k : ι) [DecidableEq (Θ k)] (v : (d : ι) → Θ d → R)
    (W : ((d : ι) → Θ d) → R) (θ_k : Θ k) :
    modeContract k v W θ_k =
      ∑ θ : (d : ι) → Θ d,
        if θ k = θ_k then (∏ d ∈ Finset.univ.erase k, star (v d (θ d))) * W θ else 0 := by
  rw [← (Equiv.piSplitAt k Θ).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single θ_k]
  · simp only [modeContract_apply]
    refine Finset.sum_congr rfl fun θ' _ ↦ ?_
    have hk : (Equiv.piSplitAt k Θ).symm (θ_k, θ') k = θ_k := by simp
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hk)]
    congr 1
    exact ((Finset.prod_subtype (Finset.univ.erase k)
      (fun d ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ d)))
      (fun d ↦ star (v d ((Equiv.piSplitAt k Θ).symm (θ_k, θ') d)))).trans
      (Finset.prod_congr rfl fun ⟨d, hd⟩ _ ↦ by simp [Equiv.piSplitAt, hd])).symm
  · intro x _ hx
    refine Finset.sum_eq_zero fun θ' _ ↦ ?_
    have hk : (Equiv.piSplitAt k Θ).symm (x, θ') k = x := by simp
    simp [hk, hx]
  · exact fun h ↦ False.elim (h (Finset.mem_univ θ_k))

/-- `Matrix.modeContract` maps the zero tensor `0` to `0`. -/
@[simp, grind =] theorem modeContract_zero (k : ι) (v : (d : ι) → Θ d → R) :
    modeContract k v (0 : ((d : ι) → Θ d) → R) = 0 := by ext θ_k; simp

/-- `Matrix.modeContract` is additive in the tensor argument `W`. -/
theorem modeContract_add (k : ι) (v : (d : ι) → Θ d → R) (W₁ W₂ : ((d : ι) → Θ d) → R) :
    modeContract k v (W₁ + W₂) = modeContract k v W₁ + modeContract k v W₂ := by
  ext θ_k; simp [mul_add, Finset.sum_add_distrib]

/-- `Matrix.modeContract` commutes with scalar multiplication in the tensor argument `W`. -/
@[simp, grind =] theorem modeContract_smul (k : ι) (v : (d : ι) → Θ d → R) (c : R)
    (W : ((d : ι) → Θ d) → R) : modeContract k v (c • W) = c • modeContract k v W := by
  ext θ_k
  simp only [modeContract_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bundled `R`-linear map `W ↦ modeContract k v W` holding inactive test factors `v` fixed. -/
def modeContractLinearMap (k : ι) (v : (d : ι) → Θ d → R) :
    (((d : ι) → Θ d) → R) →ₗ[R] (Θ k → R) where
  toFun := modeContract k v
  map_add' := modeContract_add k v
  map_smul' := modeContract_smul k v

/-- Definitional expansion of `Matrix.modeContractLinearMap`. -/
theorem modeContractLinearMap_def (k : ι) (v : (d : ι) → Θ d → R) :
    modeContractLinearMap k v =
      { toFun := modeContract k v, map_add' := modeContract_add k v
        map_smul' := modeContract_smul k v } := by rfl

/-- Evaluation of `Matrix.modeContractLinearMap` on a multiway tensor `W`. -/
@[simp, grind =] theorem modeContractLinearMap_apply (k : ι) (v : (d : ι) → Θ d → R)
    (W : ((d : ι) → Θ d) → R) : modeContractLinearMap k v W = modeContract k v W := by rfl

/-- `Matrix.modeContract` commutes with finite sums in the tensor argument. -/
theorem modeContract_sum {α : Type*} (s : Finset α) (k : ι) (v : (d : ι) → Θ d → R)
    (W : α → ((d : ι) → Θ d) → R) :
    modeContract k v (∑ a ∈ s, W a) = ∑ a ∈ s, modeContract k v (W a) :=
  map_sum (modeContractLinearMap k v) W s

/-- Adjointness of `Matrix.modeContract`: pairing `outerProd (Function.update v k v_k)` against `W`
equals pairing `v_k` against `modeContract k v W`. -/
theorem dotProduct_star_outerProd_update_eq_modeContract (k : ι) (v : (d : ι) → Θ d → R)
    (v_k : Θ k → R) (W : ((d : ι) → Θ d) → R) :
    star (outerProd (Function.update v k v_k)) ⬝ᵥ W = star v_k ⬝ᵥ modeContract k v W := by
  simp only [dotProduct, Pi.star_apply, outerProd_apply, modeContract_apply, Finset.mul_sum]
  rw [← (Equiv.piSplitAt k Θ).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun θ_k _ ↦ Finset.sum_congr rfl fun θ' _ ↦ ?_
  rw [star_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_assoc]
  have hk : Function.update v k v_k k ((Equiv.piSplitAt k Θ).symm (θ_k, θ') k) = v_k θ_k := by simp
  rw [hk]
  congr 1; congr 1
  exact (Finset.prod_subtype (Finset.univ.erase k)
    (fun d ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ d)))
    (fun d ↦ star (Function.update v k v_k d ((Equiv.piSplitAt k Θ).symm (θ_k, θ') d)))).trans
    (Finset.prod_congr rfl fun ⟨d, hd⟩ _ ↦ by
      rw [Function.update_of_ne hd]; simp [Equiv.piSplitAt, hd])

/-- Evaluating `Matrix.modeContract k v` on `outerProd u` scales `u k` by the product of inactive
coordinate pairings `∏ d ∈ Finset.univ.erase k, (star (v d) ⬝ᵥ u d)`. -/
theorem modeContract_outerProd (k : ι) (v u : (d : ι) → Θ d → R) :
    modeContract k v (outerProd u) =
      (∏ d ∈ Finset.univ.erase k, (star (v d) ⬝ᵥ u d)) • u k := by
  rw [← forall_dotProduct_star_eq_iff]
  intro v_k
  rw [← dotProduct_star_outerProd_update_eq_modeContract, dotProduct_star_outerProd,
    dotProduct_smul, smul_eq_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun d hd ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]

/-- Variational mode-`k` residual equivalence: tested pairings against
`outerProd (Function.update v k v_k)` agree for all `v_k` if and only if `modeContract k v W₁` and
`modeContract k v W₂` are equal. -/
theorem forall_dotProduct_star_outerProd_update_eq_iff (k : ι) (v : (d : ι) → Θ d → R)
    (W₁ W₂ : ((d : ι) → Θ d) → R) :
    (∀ v_k : Θ k → R,
        star (outerProd (Function.update v k v_k)) ⬝ᵥ W₁ =
          star (outerProd (Function.update v k v_k)) ⬝ᵥ W₂) ↔
      modeContract k v W₁ = modeContract k v W₂ := by
  simp_rw [dotProduct_star_outerProd_update_eq_modeContract]; exact forall_dotProduct_star_eq_iff

end Grid

section ModeContractRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ d, Fintype (Θ d)]
  {R : Type*} [CommRing R] [StarRing R]

/-- `Matrix.modeContract` commutes with negation in the tensor argument `W`. -/
@[simp, grind =] theorem modeContract_neg (k : ι) (v : (d : ι) → Θ d → R)
    (W : ((d : ι) → Θ d) → R) : modeContract k v (-W) = -modeContract k v W :=
  map_neg (modeContractLinearMap k v) W

/-- `Matrix.modeContract` commutes with subtraction in the tensor argument `W`. -/
theorem modeContract_sub (k : ι) (v : (d : ι) → Θ d → R) (W₁ W₂ : ((d : ι) → Θ d) → R) :
    modeContract k v (W₁ - W₂) = modeContract k v W₁ - modeContract k v W₂ :=
  map_sub (modeContractLinearMap k v) W₁ W₂

end ModeContractRing

/-- Bochner integral representation of a finite matrix bilinear form: when every kernel `K i j` is
`μ`-integrable, integrating `∑ i, ∑ j, v i * u j * K i j θ` yields
`v ⬝ᵥ (Matrix.of (fun i j ↦ ∫ θ, K i j θ ∂μ) *ᵥ u)`. -/
theorem integral_sum_mul_eq_dotProduct_mulVec {m n Θ : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace Θ] (μ : MeasureTheory.Measure Θ) (K : m → n → Θ → ℝ)
    (v : m → ℝ) (u : n → ℝ) (hint : ∀ i j, MeasureTheory.Integrable (K i j) μ) :
    (∫ θ, (∑ i, ∑ j, v i * u j * K i j θ) ∂μ) =
      v ⬝ᵥ (Matrix.of (fun i j ↦ ∫ θ, K i j θ ∂μ) *ᵥ u) := by
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul (v i * u j)]
  simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint i j).const_mul (v i * u j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]; ring

end SesquilinearAndModeContract

/-! ### 2. Column-major vectorization and Frobenius Hilbert geometry -/

section ColMajorVectorization

/-- Reindexing a multiway coordinate array along a pointwise equality `h : n₁ = n₂` of mode
dimension profiles. -/
@[expose] def castDimTensor {ι R : Type*} {n₁ n₂ : ι → ℕ} (h : n₁ = n₂)
    (G : ((d : ι) → Fin (n₁ d)) → R) : ((d : ι) → Fin (n₂ d)) → R :=
  fun i ↦ G (fun d ↦ Fin.cast (congr_fun h.symm d) (i d))

/-- Definitional expansion of `Matrix.castDimTensor`. -/
theorem castDimTensor_def {ι R : Type*} {n₁ n₂ : ι → ℕ} (h : n₁ = n₂)
    (G : ((d : ι) → Fin (n₁ d)) → R) :
    castDimTensor h G = fun i ↦ G (fun d ↦ Fin.cast (congr_fun h.symm d) (i d)) := by rfl

/-- Coordinate evaluation of `Matrix.castDimTensor` at a multi-index `i`. -/
@[simp, grind =] theorem castDimTensor_apply {ι R : Type*} {n₁ n₂ : ι → ℕ} (h : n₁ = n₂)
    (G : ((d : ι) → Fin (n₁ d)) → R) (i : (d : ι) → Fin (n₂ d)) :
    castDimTensor h G i = G (fun d ↦ Fin.cast (congr_fun h.symm d) (i d)) := by rfl

/-- Casting a multiway coordinate array along `rfl` is the identity. -/
@[simp, grind =] theorem castDimTensor_rfl {ι R : Type*} {n : ι → ℕ}
    (G : ((d : ι) → Fin (n d)) → R) : castDimTensor rfl G = G := by rfl

/-- Composing two `Matrix.castDimTensor` reindexings composes their dimension equalities. -/
@[simp, grind =] theorem castDimTensor_castDimTensor {ι R : Type*} {n₁ n₂ n₃ : ι → ℕ}
    (h₁₂ : n₁ = n₂) (h₂₃ : n₂ = n₃) (G : ((d : ι) → Fin (n₁ d)) → R) :
    castDimTensor h₂₃ (castDimTensor h₁₂ G) = castDimTensor (h₁₂.trans h₂₃) G := by rfl

/-- Reverse-colexicographic (column-major, mode `0` varying fastest) bijection between multi-indices
`((k : Fin d) → Fin (n k))` and `Fin (∏ k, n k)`. -/
@[expose] def colMajorEquiv {d : ℕ} (n : Fin d → ℕ) :
    ((k : Fin d) → Fin (n k)) ≃ Fin (∏ k, n k) :=
  finPiFinEquiv

/-- Definitional expansion of `Matrix.colMajorEquiv`. -/
theorem colMajorEquiv_def {d : ℕ} (n : Fin d → ℕ) : colMajorEquiv n = finPiFinEquiv := by rfl

/-- Reverse-colexicographic `ℕ`-value expansion of `Matrix.colMajorEquiv n i`. -/
@[simp, grind =] theorem val_colMajorEquiv {d : ℕ} (n : Fin d → ℕ) (i : (k : Fin d) → Fin (n k)) :
    (colMajorEquiv n i : ℕ) = ∑ k : Fin d, (i k : ℕ) * ∏ j : Fin k, n (Fin.castLE k.is_lt.le j) :=
  by rfl

/-- Base case (`d = 0`) of `Matrix.colMajorEquiv`. -/
theorem colMajorEquiv_zero (n : Fin 0 → ℕ) :
    colMajorEquiv n =
      (Equiv.ofUnique ((i : Fin 0) → Fin (n i)) (Fin 1)).trans
        (finCongr (Fin.prod_univ_zero n)).symm :=
  Equiv.ext fun _ ↦ Fin.ext (by simp [val_colMajorEquiv, Fin.eq_zero])

/-- In degree `0`, `Matrix.colMajorEquiv n i` has natural-number value `0`. -/
@[grind =] theorem colMajorEquiv_zero_val (n : Fin 0 → ℕ)
    (i : (k : Fin 0) → Fin (n k)) : (colMajorEquiv n i : ℕ) = 0 := by simp

/-- Step recurrence (`d + 1`) of `Matrix.colMajorEquiv`, peeling off the slowest mode `Fin.last d`
via `finProdFinEquiv`. -/
theorem colMajorEquiv_succ {d : ℕ} (n : Fin (d + 1) → ℕ)
    (i : (k : Fin (d + 1)) → Fin (n k)) :
    colMajorEquiv n i =
      Fin.cast ((mul_comm _ _).trans (Fin.prod_univ_castSucc n).symm)
        (finProdFinEquiv (i (Fin.last d),
          colMajorEquiv (fun k : Fin d ↦ n k.castSucc) (fun k : Fin d ↦ i k.castSucc))) := by
  ext
  simp only [Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, val_colMajorEquiv,
    Fin.sum_univ_castSucc]
  have hcast : ∀ k : Fin d,
      (∏ j : Fin k.castSucc, n (Fin.castLE k.castSucc.is_lt.le j)) =
        ∏ j : Fin k, n (Fin.castSucc (Fin.castLE k.is_lt.le j)) := fun _ ↦ rfl
  have hlast :
      (∏ j : Fin (Fin.last d), n (Fin.castLE (Fin.last d).is_lt.le j)) =
        ∏ j : Fin d, n j.castSucc :=
    Fintype.prod_equiv (finCongr (Fin.val_last d)) _ _ fun _ ↦ rfl
  simp_rw [hcast, hlast]; ring

/-- Natural-number value recurrence (`d + 1`) of `Matrix.colMajorEquiv`. -/
theorem colMajorEquiv_succ_val {d : ℕ} (n : Fin (d + 1) → ℕ)
    (i : (k : Fin (d + 1)) → Fin (n k)) :
    (colMajorEquiv n i : ℕ) =
      (colMajorEquiv (fun k : Fin d ↦ n k.castSucc) (fun k : Fin d ↦ i k.castSucc) : ℕ) +
        (∏ k : Fin d, n k.castSucc) * (i (Fin.last d) : ℕ) := by
  rw [colMajorEquiv_succ, Fin.val_cast]; rfl

/-- Two-mode coordinate formula for `Matrix.colMajorEquiv`:
`(colMajorEquiv n i : ℕ) = (i 0 : ℕ) + n 0 * (i 1 : ℕ)`. -/
theorem colMajorEquiv_two_val (n : Fin 2 → ℕ) (i : (k : Fin 2) → Fin (n k)) :
    (colMajorEquiv n i : ℕ) = (i 0 : ℕ) + n 0 * (i 1 : ℕ) := by
  rw [colMajorEquiv_succ_val, colMajorEquiv_succ_val]; simp

/-- Two-mode `Matrix.colMajorEquiv` identification with `finProdFinEquiv`:
`colMajorEquiv n (Fin.cons r (Fin.cons c finZeroElim)) = Fin.cast _ (finProdFinEquiv (c, r))`. -/
theorem colMajorEquiv_two_cons (n : Fin 2 → ℕ) (r : Fin (n 0)) (c : Fin (n 1)) :
    colMajorEquiv n (Fin.cons r (Fin.cons c finZeroElim)) =
      Fin.cast ((mul_comm (n 1) (n 0)).trans (Fin.prod_univ_two n).symm)
        (finProdFinEquiv (c, r)) := by
  ext
  rw [colMajorEquiv_two_val, Fin.val_cast]
  simp [finProdFinEquiv, mul_comm]

/-- Column-major `R`-linear equivalence flattening `d`-way coordinate arrays on `n : Fin d → ℕ` into
vectors of length `∏ k, n k` via `Matrix.colMajorEquiv`. -/
@[expose] def colMajorVecEquiv (R : Type*) [Semiring R] {d : ℕ} (n : Fin d → ℕ) :
    (((k : Fin d) → Fin (n k)) → R) ≃ₗ[R] (Fin (∏ k, n k) → R) :=
  LinearEquiv.funCongrLeft R R (colMajorEquiv n).symm

/-- Definitional expansion of `Matrix.colMajorVecEquiv`. -/
theorem colMajorVecEquiv_def (R : Type*) [Semiring R] {d : ℕ} (n : Fin d → ℕ) :
    colMajorVecEquiv R n = LinearEquiv.funCongrLeft R R (colMajorEquiv n).symm := by rfl

/-- Coordinate evaluation of `Matrix.colMajorVecEquiv` at a linear index `p`. -/
@[simp, grind =] theorem colMajorVecEquiv_apply {R : Type*} [Semiring R] {d : ℕ} (n : Fin d → ℕ)
    (A : ((k : Fin d) → Fin (n k)) → R) (p : Fin (∏ k, n k)) :
    colMajorVecEquiv R n A p = A ((colMajorEquiv n).symm p) := by rfl

/-- Coordinate evaluation of `(Matrix.colMajorVecEquiv R n).symm` at a multi-index `i`. -/
@[simp, grind =] theorem colMajorVecEquiv_symm_apply {R : Type*} [Semiring R] {d : ℕ}
    (n : Fin d → ℕ) (v : Fin (∏ k, n k) → R) (i : (k : Fin d) → Fin (n k)) :
    (colMajorVecEquiv R n).symm v i = v (colMajorEquiv n i) := by rfl

/-- Evaluating `Matrix.colMajorVecEquiv R n A` at `Matrix.colMajorEquiv n i` recovers `A i`. -/
@[grind =] theorem colMajorVecEquiv_colMajorEquiv {R : Type*} [Semiring R] {d : ℕ}
    (n : Fin d → ℕ) (A : ((k : Fin d) → Fin (n k)) → R) (i : (k : Fin d) → Fin (n k)) :
    colMajorVecEquiv R n A (colMajorEquiv n i) = A i := by simp

/-- Binary Kronecker vector product of `x : Fin m → R` and `y : Fin ℓ → R` indexed via
`finProdFinEquiv` (with the second factor varying fastest). -/
def vecKronecker {R : Type*} [Mul R] {m ℓ : ℕ} (x : Fin m → R) (y : Fin ℓ → R) :
    Fin (m * ℓ) → R :=
  fun p ↦ x (finProdFinEquiv.symm p).1 * y (finProdFinEquiv.symm p).2

/-- Definitional expansion of `Matrix.vecKronecker`. -/
theorem vecKronecker_def {R : Type*} [Mul R] {m ℓ : ℕ} (x : Fin m → R) (y : Fin ℓ → R) :
    vecKronecker x y = fun p ↦ x (finProdFinEquiv.symm p).1 * y (finProdFinEquiv.symm p).2 := by
  rfl

/-- Coordinate evaluation of `Matrix.vecKronecker` at `p : Fin (m * ℓ)`. -/
@[simp, grind =] theorem vecKronecker_apply {R : Type*} [Mul R] {m ℓ : ℕ} (x : Fin m → R)
    (y : Fin ℓ → R) (p : Fin (m * ℓ)) :
    vecKronecker x y p = x (finProdFinEquiv.symm p).1 * y (finProdFinEquiv.symm p).2 := by rfl

/-- Evaluating `Matrix.vecKronecker x y` at `finProdFinEquiv (a, b)` gives `x a * y b`. -/
@[grind =] theorem vecKronecker_finProdFinEquiv {R : Type*} [Mul R] {m ℓ : ℕ} (x : Fin m → R)
    (y : Fin ℓ → R) (a : Fin m) (b : Fin ℓ) :
    vecKronecker x y (finProdFinEquiv (a, b)) = x a * y b := by simp

/-- Recursive reverse-order Kronecker vector product `u (d - 1) ⊗ᵥ ⋯ ⊗ᵥ u 0` of a `d`-mode factor
family `u : (k : Fin d) → Fin (n k) → R`, ordered so mode `0` varies fastest. -/
def iteratedKroneckerVec {R : Type*} [Semiring R] :
    {d : ℕ} → {n : Fin d → ℕ} → ((k : Fin d) → Fin (n k) → R) → Fin (∏ k, n k) → R
  | 0, _, _ => fun _ ↦ 1
  | d + 1, n, u => fun p ↦
      vecKronecker (u (Fin.last d)) (iteratedKroneckerVec (fun k : Fin d ↦ u k.castSucc))
        (Fin.cast ((Fin.prod_univ_castSucc n).trans (mul_comm _ _)) p)

/-- Base case `d = 0` of `Matrix.iteratedKroneckerVec`, constantly equal to `1`. -/
@[simp, grind =] theorem iteratedKroneckerVec_zero {R : Type*} [Semiring R] {n : Fin 0 → ℕ}
    (u : (k : Fin 0) → Fin (n k) → R) (p : Fin (∏ k, n k)) : iteratedKroneckerVec u p = 1 := by
  rfl

/-- Step equation of `Matrix.iteratedKroneckerVec` on `d + 1` modes via `Matrix.vecKronecker`. -/
@[simp, grind =] theorem iteratedKroneckerVec_succ {R : Type*} [Semiring R] {d : ℕ}
    {n : Fin (d + 1) → ℕ} (u : (k : Fin (d + 1)) → Fin (n k) → R) (p : Fin (∏ k, n k)) :
    iteratedKroneckerVec u p =
      vecKronecker (u (Fin.last d)) (iteratedKroneckerVec (fun k : Fin d ↦ u k.castSucc))
        (Fin.cast ((Fin.prod_univ_castSucc n).trans (mul_comm _ _)) p) := by rfl

/-- Over any semiring, `Matrix.colMajorVecEquiv` preserves the coordinate `dotProduct`. -/
theorem dotProduct_colMajorVecEquiv {R : Type*} [Semiring R] {d : ℕ} (n : Fin d → ℕ)
    (A B : ((k : Fin d) → Fin (n k)) → R) :
    colMajorVecEquiv R n A ⬝ᵥ colMajorVecEquiv R n B = A ⬝ᵥ B :=
  (colMajorEquiv n).symm.sum_comp (fun i ↦ A i * B i)

/-- Two-mode bridge from `Matrix.colMajorVecEquiv` to column-stacking `Matrix.vecLinearEquiv` along
`finProdFinEquiv`. -/
theorem colMajorVecEquiv_two_eq_vecLinearEquiv {R : Type*} [Semiring R] (n : Fin 2 → ℕ)
    (X : Matrix (Fin (n 0)) (Fin (n 1)) R) (c : Fin (n 1)) (r : Fin (n 0)) :
    colMajorVecEquiv R n (fun i ↦ X (i 0) (i 1))
      (Fin.cast ((mul_comm (n 1) (n 0)).trans (Fin.prod_univ_two n).symm)
        (finProdFinEquiv (c, r))) =
      vecLinearEquiv R X (c, r) := by
  rw [← colMajorEquiv_two_cons n r c, colMajorVecEquiv_colMajorEquiv]; simp

/-- Over a commutative semiring, the dot product of binary `Matrix.vecKronecker` vectors factors as
the product of the component dot products. -/
theorem dotProduct_vecKronecker {R : Type*} [CommSemiring R] {m ℓ : ℕ}
    (x₁ x₂ : Fin m → R) (y₁ y₂ : Fin ℓ → R) :
    vecKronecker x₁ y₁ ⬝ᵥ vecKronecker x₂ y₂ = (x₁ ⬝ᵥ x₂) * (y₁ ⬝ᵥ y₂) := by
  simp only [dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [vecKronecker_finProdFinEquiv, vecKronecker_finProdFinEquiv]; ring

/-- Column-major vectorization carries any `d`-mode `Matrix.outerProd` to the recursive Kronecker
vector product `Matrix.iteratedKroneckerVec`. -/
theorem colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec {R : Type*} [CommSemiring R] {d : ℕ}
    (n : Fin d → ℕ) (u : (k : Fin d) → Fin (n k) → R) :
    colMajorVecEquiv R n (outerProd u) = iteratedKroneckerVec u := by
  induction d with
  | zero => ext p; simp
  | succ d ih =>
    ext p
    obtain ⟨i, rfl⟩ := (colMajorEquiv n).surjective p
    have hsucc :
        Fin.cast ((Fin.prod_univ_castSucc n).trans (mul_comm _ _)) (colMajorEquiv n i) =
          finProdFinEquiv (i (Fin.last d), colMajorEquiv _ (fun k : Fin d ↦ i k.castSucc)) := by
      rw [colMajorEquiv_succ, Fin.cast_cast, Fin.cast_eq_self]
    rw [colMajorVecEquiv_colMajorEquiv, outerProd_apply, Fin.prod_univ_castSucc,
      iteratedKroneckerVec_succ, hsucc, vecKronecker_finProdFinEquiv, ← ih,
      colMajorVecEquiv_colMajorEquiv, outerProd_apply, mul_comm]

/-- Evaluating `Matrix.iteratedKroneckerVec u` at `colMajorEquiv n i` gives `∏ k, u k (i k)`. -/
@[simp, grind =] theorem iteratedKroneckerVec_colMajorEquiv {R : Type*} [CommSemiring R] {d : ℕ}
    {n : Fin d → ℕ} (u : (k : Fin d) → Fin (n k) → R) (i : (k : Fin d) → Fin (n k)) :
    iteratedKroneckerVec u (colMajorEquiv n i) = ∏ k : Fin d, u k (i k) := by
  rw [← colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec, colMajorVecEquiv_colMajorEquiv,
    outerProd_apply]

/-- Over a commutative semiring, the dot product of two `Matrix.iteratedKroneckerVec` vectors
factors across modes as `∏ k, (u k ⬝ᵥ v k)`. -/
theorem dotProduct_iteratedKroneckerVec {R : Type*} [CommSemiring R] {d : ℕ} {n : Fin d → ℕ}
    (u v : (k : Fin d) → Fin (n k) → R) :
    iteratedKroneckerVec u ⬝ᵥ iteratedKroneckerVec v = ∏ k : Fin d, (u k ⬝ᵥ v k) := by
  rw [← colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec,
    ← colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec, dotProduct_colMajorVecEquiv]
  have h : outerProd u ⬝ᵥ outerProd v =
      ∑ i : (k : Fin d) → Fin (n k), outerProd (fun k j ↦ u k j * v k j) i := by
    simp only [dotProduct, outerProd_apply, ← Finset.prod_mul_distrib]
  rw [h, sum_outerProd]; rfl

end ColMajorVectorization

section FrobeniusGeometry

/-- Canonical `ℝ`-linear equivalence `(WithLp.linearEquiv 2 ℝ _).symm` between multiway real
coordinate tensors and the `ℓ²` `EuclideanSpace ℝ ((k : ι) → Θ k)`. -/
@[expose] def tensorEuclideanEquiv {ι : Type*} {Θ : ι → Type*} :
    (((k : ι) → Θ k) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ((k : ι) → Θ k) :=
  (WithLp.linearEquiv 2 ℝ (((k : ι) → Θ k) → ℝ)).symm

/-- Definitional expansion of `Matrix.tensorEuclideanEquiv`. -/
theorem tensorEuclideanEquiv_def {ι : Type*} {Θ : ι → Type*} :
    tensorEuclideanEquiv (ι := ι) (Θ := Θ) =
      (WithLp.linearEquiv 2 ℝ (((k : ι) → Θ k) → ℝ)).symm := by rfl

/-- Underlying coordinate evaluation of `Matrix.tensorEuclideanEquiv A`. -/
@[simp, grind =] theorem ofLp_tensorEuclideanEquiv {ι : Type*} {Θ : ι → Type*}
    (A : ((k : ι) → Θ k) → ℝ) (i : (k : ι) → Θ k) : (tensorEuclideanEquiv A).ofLp i = A i := by rfl

/-- Coordinate evaluation of `Matrix.tensorEuclideanEquiv.symm` on `EuclideanSpace`. -/
@[simp, grind =] theorem tensorEuclideanEquiv_symm_apply {ι : Type*} {Θ : ι → Type*}
    (x : EuclideanSpace ℝ ((k : ι) → Θ k)) (i : (k : ι) → Θ k) :
    tensorEuclideanEquiv.symm x i = x.ofLp i := by rfl

section FiniteGrid
variable {ι : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ k, Fintype (Θ k)]

/-- The real Frobenius inner product `∑ i, A i * B i` of multiway coordinate arrays on a finite
product grid. -/
def frobeniusInner (A B : ((k : ι) → Θ k) → ℝ) : ℝ := ∑ i : (k : ι) → Θ k, A i * B i

/-- Definitional expansion of `Matrix.frobeniusInner`. -/
theorem frobeniusInner_def (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A B = ∑ i : (k : ι) → Θ k, A i * B i := by rfl

/-- `Matrix.frobeniusInner` coincides with `dotProduct` on `((k : ι) → Θ k) → ℝ`. -/
theorem frobeniusInner_eq_dotProduct (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A B = A ⬝ᵥ B := by rfl

/-- Symmetry of `Matrix.frobeniusInner`. -/
theorem frobeniusInner_comm (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A B = frobeniusInner B A := dotProduct_comm A B

/-- Left additivity of `Matrix.frobeniusInner`. -/
theorem frobeniusInner_add_left (A₁ A₂ B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B :=
  add_dotProduct A₁ A₂ B

/-- Right additivity of `Matrix.frobeniusInner`. -/
theorem frobeniusInner_add_right (A B₁ B₂ : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ :=
  dotProduct_add A B₁ B₂

/-- Left scalar linearity of `Matrix.frobeniusInner`. -/
theorem frobeniusInner_smul_left (c : ℝ) (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := smul_dotProduct c A B

/-- Right scalar linearity of `Matrix.frobeniusInner`. -/
theorem frobeniusInner_smul_right (c : ℝ) (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := dotProduct_smul c A B

/-- Left annihilation of `Matrix.frobeniusInner` at `0`. -/
@[simp, grind =] theorem frobeniusInner_zero_left (B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner 0 B = 0 := zero_dotProduct B

/-- Right annihilation of `Matrix.frobeniusInner` at `0`. -/
@[simp, grind =] theorem frobeniusInner_zero_right (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A 0 = 0 := dotProduct_zero A

/-- Left negation linearity of `Matrix.frobeniusInner`. -/
@[simp, grind =] theorem frobeniusInner_neg_left (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner (-A) B = -frobeniusInner A B := neg_dotProduct A B

/-- Right negation linearity of `Matrix.frobeniusInner`. -/
@[simp, grind =] theorem frobeniusInner_neg_right (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A (-B) = -frobeniusInner A B := dotProduct_neg A B

/-- Left subtraction linearity of `Matrix.frobeniusInner`. -/
theorem frobeniusInner_sub_left (A₁ A₂ B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner (A₁ - A₂) B = frobeniusInner A₁ B - frobeniusInner A₂ B :=
  sub_dotProduct A₁ A₂ B

/-- Right subtraction linearity of `Matrix.frobeniusInner`. -/
theorem frobeniusInner_sub_right (A B₁ B₂ : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A (B₁ - B₂) = frobeniusInner A B₁ - frobeniusInner A B₂ :=
  dotProduct_sub A B₁ B₂

/-- Left finite-sum linearity of `Matrix.frobeniusInner`. -/
theorem frobeniusInner_sum_left {α : Type*} (s : Finset α)
    (A : α → ((k : ι) → Θ k) → ℝ) (B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner (∑ a ∈ s, A a) B = ∑ a ∈ s, frobeniusInner (A a) B := sum_dotProduct s A B

/-- Right finite-sum linearity of `Matrix.frobeniusInner`. -/
theorem frobeniusInner_sum_right {α : Type*} (s : Finset α)
    (A : ((k : ι) → Θ k) → ℝ) (B : α → ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A (∑ a ∈ s, B a) = ∑ a ∈ s, frobeniusInner A (B a) := dotProduct_sum A s B

/-- Nonnegativity of `Matrix.frobeniusInner A A`. -/
theorem frobeniusInner_self_nonneg (A : ((k : ι) → Θ k) → ℝ) : 0 ≤ frobeniusInner A A :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (A i)

/-- Definiteness of `Matrix.frobeniusInner`: `frobeniusInner A A = 0` if and only if `A = 0`. -/
@[simp, grind =] theorem frobeniusInner_self_eq_zero (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A A = 0 ↔ A = 0 := dotProduct_self_eq_zero

/-- The real Frobenius norm `√⟨A, A⟩_F` of a multiway coordinate tensor `A`. -/
noncomputable def frobeniusNorm (A : ((k : ι) → Θ k) → ℝ) : ℝ := Real.sqrt (frobeniusInner A A)

/-- Definitional expansion of `Matrix.frobeniusNorm`. -/
theorem frobeniusNorm_def (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm A = Real.sqrt (frobeniusInner A A) := by rfl

/-- Nonnegativity of `Matrix.frobeniusNorm`. -/
theorem frobeniusNorm_nonneg (A : ((k : ι) → Θ k) → ℝ) : 0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

/-- The Frobenius norm of the zero tensor `0` is `0`. -/
@[simp, grind =] theorem frobeniusNorm_zero : frobeniusNorm (0 : ((k : ι) → Θ k) → ℝ) = 0 := by
  simp [frobeniusNorm_def]

/-- Definiteness of `Matrix.frobeniusNorm`: `frobeniusNorm A = 0` if and only if `A = 0`. -/
@[simp, grind =] theorem frobeniusNorm_eq_zero (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm A = 0 ↔ A = 0 := by
  rw [frobeniusNorm_def, Real.sqrt_eq_zero (frobeniusInner_self_nonneg A),
    frobeniusInner_self_eq_zero]

/-- Squared Frobenius norm equals the self Frobenius inner product `Matrix.frobeniusInner A A`. -/
@[simp, grind =] theorem sq_frobeniusNorm (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm A ^ 2 = frobeniusInner A A := Real.sq_sqrt (frobeniusInner_self_nonneg A)

/-- Absolute homogeneity of `Matrix.frobeniusNorm` under real scalar multiplication. -/
theorem frobeniusNorm_smul (c : ℝ) (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (c • A) = |c| * frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusInner_smul_left, frobeniusInner_smul_right, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← frobeniusNorm_def]

/-- Invariance of `Matrix.frobeniusNorm` under negation. -/
@[simp, grind =] theorem frobeniusNorm_neg (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (-A) = frobeniusNorm A := by simpa using frobeniusNorm_smul (-1 : ℝ) A

/-- Inner-product isometry bridge identifying `Matrix.frobeniusInner` with the `EuclideanSpace`
inner product under `Matrix.tensorEuclideanEquiv`. -/
theorem frobeniusInner_eq_inner (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner A B = ⟪tensorEuclideanEquiv A, tensorEuclideanEquiv B⟫_ℝ := by
  rw [PiLp.inner_apply, frobeniusInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Simplification form of the `EuclideanSpace` inner product of `Matrix.tensorEuclideanEquiv`. -/
@[simp, grind =] theorem inner_tensorEuclideanEquiv (A B : ((k : ι) → Θ k) → ℝ) :
    ⟪tensorEuclideanEquiv A, tensorEuclideanEquiv B⟫_ℝ = frobeniusInner A B :=
  (frobeniusInner_eq_inner A B).symm

/-- Norm isometry bridge identifying `Matrix.frobeniusNorm` with the `EuclideanSpace` norm under
`Matrix.tensorEuclideanEquiv`. -/
theorem frobeniusNorm_eq_norm (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm A = ‖tensorEuclideanEquiv A‖ := by
  have hsq : frobeniusNorm A ^ 2 = ‖tensorEuclideanEquiv A‖ ^ 2 := by
    rw [sq_frobeniusNorm, PiLp.norm_sq_eq_of_L2, frobeniusInner_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
  exact (sq_eq_sq₀ (frobeniusNorm_nonneg A) (norm_nonneg _)).mp hsq

/-- Simplification form of the `EuclideanSpace` norm of `Matrix.tensorEuclideanEquiv`. -/
@[simp, grind =] theorem norm_tensorEuclideanEquiv (A : ((k : ι) → Θ k) → ℝ) :
    ‖tensorEuclideanEquiv A‖ = frobeniusNorm A := (frobeniusNorm_eq_norm A).symm

/-- Cauchy–Schwarz inequality `|⟨A, B⟩_F| ≤ ‖A‖_F ‖B‖_F` for `Matrix.frobeniusInner`. -/
theorem abs_frobeniusInner_le_mul_frobeniusNorm (A B : ((k : ι) → Θ k) → ℝ) :
    |frobeniusInner A B| ≤ frobeniusNorm A * frobeniusNorm B := by
  rw [frobeniusInner_eq_inner, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm]
  exact abs_real_inner_le_norm (tensorEuclideanEquiv A) (tensorEuclideanEquiv B)

/-- Triangle inequality `‖A + B‖_F ≤ ‖A‖_F + ‖B‖_F` for `Matrix.frobeniusNorm`. -/
theorem frobeniusNorm_add_le (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, frobeniusNorm_eq_norm, map_add]
  exact norm_add_le (tensorEuclideanEquiv A) (tensorEuclideanEquiv B)

/-- Pythagorean identity for finite sums of pairwise Frobenius-orthogonal coordinate tensors. -/
theorem sq_frobeniusNorm_sum_of_pairwise_orthogonal {α : Type*} (s : Finset α)
    (T : α → ((k : ι) → Θ k) → ℝ)
    (horth : (s : Set α).Pairwise fun r r' ↦ frobeniusInner (T r) (T r') = 0) :
    frobeniusNorm (∑ r ∈ s, T r) ^ 2 = ∑ r ∈ s, frobeniusNorm (T r) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have horth_s : (s : Set α).Pairwise fun r r' ↦ frobeniusInner (T r) (T r') = 0 :=
      horth.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hcross : frobeniusInner (T a) (∑ r ∈ s, T r) = 0 := by
      rw [frobeniusInner_sum_right]
      refine Finset.sum_eq_zero fun r hr ↦ horth (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hr) ?_
      rintro rfl; exact ha hr
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih horth_s, sq_frobeniusNorm,
      sq_frobeniusNorm, sq_frobeniusNorm, frobeniusInner_add_left, frobeniusInner_add_right,
      frobeniusInner_add_right, hcross, frobeniusInner_comm (∑ r ∈ s, T r) (T a), hcross]
    ring

/-- Rank-one factorization of `Matrix.frobeniusInner` on `Matrix.outerProd` tensors. -/
theorem frobeniusInner_outerProd (u v : (k : ι) → Θ k → ℝ) :
    frobeniusInner (outerProd u) (outerProd v) = ∏ k : ι, (u k ⬝ᵥ v k) := by
  simpa [frobeniusInner_eq_dotProduct] using dotProduct_star_outerProd u v

/-- Rank-one factorization of `Matrix.frobeniusNorm` on `Matrix.outerProd` tensors. -/
theorem frobeniusNorm_outerProd (u : (k : ι) → Θ k → ℝ) :
    frobeniusNorm (outerProd u) = ∏ k : ι, Real.sqrt (u k ⬝ᵥ u k) := by
  rw [frobeniusNorm_def, frobeniusInner_outerProd]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hnn : 0 ≤ u k ⬝ᵥ u k := Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (u k x)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Real.sqrt_mul hnn, ih]

/-- Unit-norm criterion for a rank-one `Matrix.outerProd` tensor. -/
theorem frobeniusNorm_outerProd_eq_one_iff (u : (k : ι) → Θ k → ℝ) :
    frobeniusNorm (outerProd u) = 1 ↔ (∏ k : ι, Real.sqrt (u k ⬝ᵥ u k)) = 1 := by
  rw [frobeniusNorm_outerProd]

/-- Two rank-one `Matrix.outerProd` tensors are Frobenius-orthogonal if and only if at least one
mode pair satisfies `u k ⬝ᵥ v k = 0`. -/
theorem frobeniusInner_outerProd_eq_zero_iff (u v : (k : ι) → Θ k → ℝ) :
    frobeniusInner (outerProd u) (outerProd v) = 0 ↔ ∃ k : ι, u k ⬝ᵥ v k = 0 := by
  rw [frobeniusInner_outerProd, Finset.prod_eq_zero_iff]; simp

/-- Mode permutation preserves `Matrix.frobeniusInner`. -/
@[simp, grind =] theorem frobeniusInner_permuteModes {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (σ : ι' ≃ ι) (A B : ((k : ι) → Θ k) → ℝ) :
    frobeniusInner (permuteModes ℝ σ A) (permuteModes ℝ σ B) = frobeniusInner A B :=
  (Equiv.piCongrLeft Θ σ).sum_comp (fun θ ↦ A θ * B θ)

/-- Mode permutation preserves `Matrix.frobeniusNorm`. -/
@[simp, grind =] theorem frobeniusNorm_permuteModes {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (σ : ι' ≃ ι) (A : ((k : ι) → Θ k) → ℝ) :
    frobeniusNorm (permuteModes ℝ σ A) = frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusInner_permuteModes]

end FiniteGrid

/-- Column-major vectorization preserves `Matrix.frobeniusInner` via coordinate `dotProduct`. -/
theorem dotProduct_colMajorVecEquiv_eq_frobeniusInner {d : ℕ} (n : Fin d → ℕ)
    (A B : ((k : Fin d) → Fin (n k)) → ℝ) :
    colMajorVecEquiv ℝ n A ⬝ᵥ colMajorVecEquiv ℝ n B = frobeniusInner A B :=
  dotProduct_colMajorVecEquiv n A B

end FrobeniusGeometry

section Witnesses

/-- Nontrivial full-support rank-one unit Frobenius-norm witness on `(Fin 2 → Fin 2) → ℝ`. -/
theorem exists_frobeniusNorm_outerProd_eq_one_fin_two :
    ∃ u : Fin 2 → Fin 2 → ℝ,
      frobeniusNorm (outerProd u) = 1 ∧ ∀ θ : Fin 2 → Fin 2, outerProd u θ ≠ 0 := by
  refine ⟨fun _ j ↦ if j = 0 then (3 : ℝ) / 5 else 4 / 5, ?_, fun θ ↦ ?_⟩
  · rw [frobeniusNorm_outerProd_eq_one_iff]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  · rw [outerProd_apply]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by by_cases h : θ k = 0 <;> simp [h]

/-- Nontrivial orthogonal pair of nonzero rank-one outer products on `(Fin 2 → Fin 2) → ℝ`. -/
theorem exists_orthogonal_outerProd_fin_two :
    ∃ u v : Fin 2 → Fin 2 → ℝ,
      frobeniusNorm (outerProd u) = 2 ∧ outerProd v ≠ 0 ∧
        frobeniusInner (outerProd u) (outerProd v) = 0 := by
  refine ⟨1, fun k j ↦ if k = 0 ∧ j = 1 then -1 else 1, ?_, ?_, ?_⟩
  · rw [frobeniusNorm_outerProd]
    simp [dotProduct]
  · intro h
    have h0 := congr_fun h 0
    simp [outerProd_apply] at h0
  · rw [frobeniusInner_outerProd_eq_zero_iff]
    exact ⟨0, by simp [dotProduct, Fin.sum_univ_two]⟩

end Witnesses

end Matrix
