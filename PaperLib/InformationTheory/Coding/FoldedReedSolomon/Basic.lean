module

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.GroupTheory.OrderOfElement

/-!
# Folded Reed–Solomon Evaluation Codes, Parameters, Distance, and Affine Images

This module specializes the general folded Reed–Solomon evaluation codes of
`PaperLib.InformationTheory.Coding.FoldedReedSolomon` to the geometric block-start evaluation
points `i ↦ γ ^ ((i : ℕ) * m)` on `Fin N`, providing `m`-folded Reed–Solomon (`FRS`) codes over
arbitrary fields together with order-based parameter corollaries, real-valued distance bounds,
and affine-subspace image preservation:

* `InformationTheory.frsEncode`, `InformationTheory.frsEncode_def`,
  `InformationTheory.frsEncode_apply`: the `F`-linear folded evaluation map
  `F[X] →ₗ[F] (Fin N → Fin m → F)` sending `f` to the `N` blocks
  `(f(γ^{i m + j}))_{i < N, j < m}`.
* `InformationTheory.frsEncodeDegreeLT`, `InformationTheory.frsEncodeDegreeLT_eq_frsEvalLinearMap`,
  `InformationTheory.frsEncodeDegreeLT_def`, `InformationTheory.frsEncodeDegreeLT_apply`,
  `InformationTheory.frsCode`, `InformationTheory.frsCode_eq_foldedReedSolomonCode`,
  `InformationTheory.frsCode_def`, `InformationTheory.mem_frsCode`: degree-bounded folded
  evaluation and the folded Reed–Solomon linear code `frsCode γ m N K ≤ (Fin N → Fin m → F)`
  defined as specializations of `frsEvalLinearMap` and `foldedReedSolomonCode`, together with
  monotonicity (`InformationTheory.frsCode_mono`) and boundary cases
  (`InformationTheory.frsCode_zero`, `InformationTheory.frsCode_eq_top_of_le`).
* `InformationTheory.injective_pow_fin_of_le_orderOf`,
  `InformationTheory.injective_frsEncodeDegreeLT`, `InformationTheory.frsEncodingEquiv`,
  `InformationTheory.finrank_frsCode`, `InformationTheory.natCard_frsCode`,
  `InformationTheory.frsCode_ne_bot`: injectivity, linear encoding equivalence, exact dimension
  `K`, cardinality `Nat.card F ^ K`, and order-based corollaries when `K ≤ m * N` and
  `t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`.
* `InformationTheory.card_block_eq_zero_lt_of_frsEncode`,
  `InformationTheory.sub_mul_lt_hammingDist_frsCode`,
  `InformationTheory.mul_sub_lt_mul_hammingDist_frsCode`,
  `InformationTheory.lt_hammingDist_frsCode_real`, `InformationTheory.hammingMinDist_frsCode`,
  `InformationTheory.lt_hammingMinDist_frsCode_real`: folded block-agreement root bound,
  natural-number and real-valued minimum block Hamming distance bounds, and exact minimum block
  distance `N - (K - 1) / m`.
* `InformationTheory.nonempty_map_frsEncodeDegreeLT`,
  `InformationTheory.coe_map_frsEncodeDegreeLT_subset`,
  `InformationTheory.finrank_map_frsEncodeDegreeLT`: preservation of nonemptiness, ambient code
  containment, and direction dimension under mapping affine subspaces of `Polynomial.degreeLT F K`
  along `(frsEncodeDegreeLT γ m N K).toAffineMap`.
* `InformationTheory.injective_pow_fin_zmod_seventeen`,
  `InformationTheory.finrank_frsCode_zmod_seventeen`,
  `InformationTheory.natCard_frsCode_zmod_seventeen`,
  `InformationTheory.three_le_hammingDist_frsCode_zmod_seventeen`,
  `InformationTheory.five_div_two_lt_hammingDist_frsCode_zmod_seventeen`,
  `InformationTheory.hammingMinDist_frsCode_zmod_seventeen`: concrete examples over
  `ZMod 17` with `γ = 3`, `m = 4`, `N = 4`, `K = 6`.

## References

* Shashank Srivastava, *Improved List Size for Folded Reed-Solomon Codes*, arXiv:2410.09031
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace InformationTheory

/-! ### 1. Folded evaluation maps and folded Reed–Solomon codes -/

section Definitions

variable {F : Type*} [Field F]

/-- The `m`-folded Reed–Solomon polynomial evaluation map `F[X] →ₗ[F] (Fin N → Fin m → F)`
associated to base point `γ : F`, sending `f` to `(f(γ^{i * m + j}))_{i < N, j < m}`. -/
def frsEncode (γ : F) (m N : ℕ) : F[X] →ₗ[F] (Fin N → Fin m → F) where
  toFun f i j := f.eval (γ ^ ((i : ℕ) * m + (j : ℕ)))
  map_add' f g := by ext i j; simp
  map_smul' c f := by ext i j; simp

/-- Explicit linear-map constructor equation for `frsEncode`. -/
theorem frsEncode_def (γ : F) (m N : ℕ) :
    frsEncode γ m N =
      { toFun := fun f i j ↦ f.eval (γ ^ ((i : ℕ) * m + (j : ℕ)))
        map_add' := fun f g ↦ by ext i j; simp
        map_smul' := fun c f ↦ by ext i j; simp } := (rfl)

/-- Entrywise evaluation formula for `frsEncode γ m N f` at block `i : Fin N` and inner
coordinate `j : Fin m`. -/
@[simp, grind =]
theorem frsEncode_apply (γ : F) (m N : ℕ) (f : F[X]) (i : Fin N) (j : Fin m) :
    frsEncode γ m N f i j = f.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) := (rfl)

/-- Restriction of `frsEncode γ m N` to message polynomials of degree strictly less than `K`,
`Polynomial.degreeLT F K →ₗ[F] (Fin N → Fin m → F)`, defined as the specialization of
`frsEvalLinearMap` to the geometric block-start points `i ↦ γ ^ ((i : ℕ) * m)`. -/
def frsEncodeDegreeLT (γ : F) (m N K : ℕ) :
    Polynomial.degreeLT F K →ₗ[F] (Fin N → Fin m → F) :=
  frsEvalLinearMap m γ (fun i : Fin N ↦ γ ^ ((i : ℕ) * m)) K

/-- `frsEncodeDegreeLT γ m N K` is the specialization of `frsEvalLinearMap` to the geometric
block-start evaluation points `i ↦ γ ^ ((i : ℕ) * m)` on `Fin N`. -/
theorem frsEncodeDegreeLT_eq_frsEvalLinearMap (γ : F) (m N K : ℕ) :
    frsEncodeDegreeLT γ m N K =
      frsEvalLinearMap m γ (fun i : Fin N ↦ γ ^ ((i : ℕ) * m)) K := (rfl)

/-- Defining composition formula for `frsEncodeDegreeLT`. -/
theorem frsEncodeDegreeLT_def (γ : F) (m N K : ℕ) :
    frsEncodeDegreeLT γ m N K =
      (frsEncode γ m N).comp (Polynomial.degreeLT F K).subtype := by
  ext f i j
  simp [frsEncodeDegreeLT_eq_frsEvalLinearMap, ← pow_add, add_comm]

/-- Entrywise evaluation formula for `frsEncodeDegreeLT γ m N K f` at block `i : Fin N` and
inner coordinate `j : Fin m`. -/
@[simp, grind =]
theorem frsEncodeDegreeLT_apply (γ : F) (m N K : ℕ)
    (f : Polynomial.degreeLT F K) (i : Fin N) (j : Fin m) :
    frsEncodeDegreeLT γ m N K f i j = f.val.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) := by
  simp [frsEncodeDegreeLT_eq_frsEvalLinearMap, ← pow_add, add_comm]

/-- Coercing `f : Polynomial.degreeLT F K` to `F[X]` relates `frsEncodeDegreeLT` to
`frsEncode`. -/
@[simp]
theorem frsEncodeDegreeLT_coe_eq_frsEncode (γ : F) (m N K : ℕ)
    (f : Polynomial.degreeLT F K) :
    frsEncodeDegreeLT γ m N K f = frsEncode γ m N f.val := by
  ext i j
  simp

/-- The `m`-folded Reed–Solomon linear code `frsCode γ m N K ≤ (Fin N → Fin m → F)` of block
length `N`, folding parameter `m`, and degree bound `K` over base point `γ : F`, defined as the
specialization of `foldedReedSolomonCode` to `i ↦ γ ^ ((i : ℕ) * m)`. -/
def frsCode (γ : F) (m N K : ℕ) : Submodule F (Fin N → Fin m → F) :=
  foldedReedSolomonCode m γ (fun i : Fin N ↦ γ ^ ((i : ℕ) * m)) K

/-- `frsCode γ m N K` is the specialization of `foldedReedSolomonCode` to the geometric
block-start evaluation points `i ↦ γ ^ ((i : ℕ) * m)` on `Fin N`. -/
theorem frsCode_eq_foldedReedSolomonCode (γ : F) (m N K : ℕ) :
    frsCode γ m N K =
      foldedReedSolomonCode m γ (fun i : Fin N ↦ γ ^ ((i : ℕ) * m)) K := (rfl)

/-- `frsCode γ m N K` is the range of `frsEncodeDegreeLT γ m N K`. -/
theorem frsCode_def (γ : F) (m N K : ℕ) :
    frsCode γ m N K = LinearMap.range (frsEncodeDegreeLT γ m N K) :=
  foldedReedSolomonCode_def m γ (fun i : Fin N ↦ γ ^ ((i : ℕ) * m)) K

/-- A word `x : Fin N → Fin m → F` belongs to `frsCode γ m N K` if and only if it is the folded
evaluation of some polynomial `f ∈ Polynomial.degreeLT F K`. -/
theorem mem_frsCode {γ : F} {m N K : ℕ} {x : Fin N → Fin m → F} :
    x ∈ frsCode γ m N K ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F K ∧
        ∀ (i : Fin N) (j : Fin m), f.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) = x i j := by
  rw [frsCode_eq_foldedReedSolomonCode, mem_foldedReedSolomonCode]
  simp only [← pow_add, add_comm]

/-- Folded Reed–Solomon codes are monotone in the degree bound `K`. -/
@[gcongr]
theorem frsCode_mono (γ : F) (m N : ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    frsCode γ m N K₁ ≤ frsCode γ m N K₂ :=
  foldedReedSolomonCode_mono m γ (fun i : Fin N ↦ γ ^ ((i : ℕ) * m)) hK

/-- At degree bound `K = 0`, `frsCode γ m N 0` is the zero submodule `⊥`. -/
@[simp]
theorem frsCode_zero (γ : F) (m N : ℕ) : frsCode γ m N 0 = ⊥ :=
  foldedReedSolomonCode_zero m γ (fun i : Fin N ↦ γ ^ ((i : ℕ) * m))

/-- When the `m * N` evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise distinct and
`m * N ≤ K`, Lagrange interpolation shows that `frsCode γ m N K` fills the entire space `⊤`. -/
theorem frsCode_eq_top_of_le {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : m * N ≤ K) :
    frsCode γ m N K = ⊤ :=
  foldedReedSolomonCode_eq_top_of_mul_card_le
    (isAppropriateEvalPoints_pow_mul_iff.mpr hγ) (by simpa using hK)

end Definitions

/-! ### 2. Injectivity, linear encoding isomorphism, dimension, and cardinality -/

section Parameters

variable {F : Type*} [Field F]

/-- When `γ : F` is nonzero and `m * N ≤ orderOf γ`, the evaluation powers `t ↦ γ ^ (t : ℕ)`
on `Fin (m * N)` are pairwise distinct. -/
theorem injective_pow_fin_of_le_orderOf {γ : F} (hγ0 : γ ≠ 0) {m N : ℕ}
    (hord : m * N ≤ orderOf γ) :
    Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)) := by
  let u : Fˣ := Units.mk0 γ hγ0
  have hord_u : m * N ≤ orderOf u := by
    rw [← orderOf_units]
    exact hord
  intro t₁ t₂ ht
  have htu : u ^ (t₁ : ℕ) = u ^ (t₂ : ℕ) := Units.ext (by simpa [u] using ht)
  exact Fin.ext
    (pow_injOn_Iio_orderOf (lt_of_lt_of_le t₁.isLt hord_u) (lt_of_lt_of_le t₂.isLt hord_u) htu)

/-- When `K ≤ m * N` and the `m * N` evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise
distinct, `frsEncodeDegreeLT γ m N K` is injective. -/
theorem injective_frsEncodeDegreeLT {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N) :
    Function.Injective (frsEncodeDegreeLT γ m N K) :=
  injective_frsEvalLinearMap (isAppropriateEvalPoints_pow_mul_iff.mpr hγ) (by simpa using hK)

/-- Order-hypothesis corollary of `injective_frsEncodeDegreeLT` when `γ ≠ 0` and
`m * N ≤ orderOf γ`. -/
theorem injective_frsEncodeDegreeLT_of_le_orderOf {γ : F} (hγ0 : γ ≠ 0) {m N K : ℕ}
    (hord : m * N ≤ orderOf γ) (hK : K ≤ m * N) :
    Function.Injective (frsEncodeDegreeLT γ m N K) :=
  injective_frsEncodeDegreeLT (injective_pow_fin_of_le_orderOf hγ0 hord) hK

/-- Bundled `F`-linear encoding isomorphism `Polynomial.degreeLT F K ≃ₗ[F] frsCode γ m N K`
when `K ≤ m * N` and the evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise distinct. -/
def frsEncodingEquiv {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N) :
    Polynomial.degreeLT F K ≃ₗ[F] frsCode γ m N K :=
  foldedReedSolomonEncodingEquiv (isAppropriateEvalPoints_pow_mul_iff.mpr hγ) (by simpa using hK)

/-- Coercing `frsEncodingEquiv hγ hK f` to `Fin N → Fin m → F` yields
`frsEncodeDegreeLT γ m N K f`. -/
@[simp]
theorem coe_frsEncodingEquiv_apply {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N)
    (f : Polynomial.degreeLT F K) :
    (frsEncodingEquiv hγ hK f : Fin N → Fin m → F) = frsEncodeDegreeLT γ m N K f :=
  coe_foldedReedSolomonEncodingEquiv_apply
    (isAppropriateEvalPoints_pow_mul_iff.mpr hγ) (by simpa using hK) f

/-- Applying `frsEncodeDegreeLT γ m N K` to `(frsEncodingEquiv hγ hK).symm x` recovers the
underlying word `x.1`. -/
theorem frsEncodeDegreeLT_frsEncodingEquiv_symm {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N)
    (x : frsCode γ m N K) :
    frsEncodeDegreeLT γ m N K ((frsEncodingEquiv hγ hK).symm x) = x.val :=
  frsEvalLinearMap_foldedReedSolomonEncodingEquiv_symm
    (isAppropriateEvalPoints_pow_mul_iff.mpr hγ) (by simpa using hK) x

/-- When `K ≤ m * N` and the evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise distinct,
`frsCode γ m N K` has exact `F`-dimension `K`. -/
theorem finrank_frsCode {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N) :
    Module.finrank F (frsCode γ m N K) = K :=
  finrank_foldedReedSolomonCode (isAppropriateEvalPoints_pow_mul_iff.mpr hγ) (by simpa using hK)

/-- Order-hypothesis corollary of `finrank_frsCode` when `γ ≠ 0` and `m * N ≤ orderOf γ`. -/
theorem finrank_frsCode_of_le_orderOf {γ : F} (hγ0 : γ ≠ 0) {m N K : ℕ}
    (hord : m * N ≤ orderOf γ) (hK : K ≤ m * N) :
    Module.finrank F (frsCode γ m N K) = K :=
  finrank_frsCode (injective_pow_fin_of_le_orderOf hγ0 hord) hK

/-- When `K ≤ m * N` and the evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise distinct,
`frsCode γ m N K` has cardinality `Nat.card F ^ K`. -/
theorem natCard_frsCode {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N) :
    Nat.card (frsCode γ m N K) = Nat.card F ^ K :=
  natCard_foldedReedSolomonCode (isAppropriateEvalPoints_pow_mul_iff.mpr hγ) (by simpa using hK)

/-- Order-hypothesis corollary of `natCard_frsCode` when `γ ≠ 0` and `m * N ≤ orderOf γ`. -/
theorem natCard_frsCode_of_le_orderOf {γ : F} (hγ0 : γ ≠ 0) {m N K : ℕ}
    (hord : m * N ≤ orderOf γ) (hK : K ≤ m * N) :
    Nat.card (frsCode γ m N K) = Nat.card F ^ K :=
  natCard_frsCode (injective_pow_fin_of_le_orderOf hγ0 hord) hK

/-- For `1 ≤ K ≤ m * N` and pairwise distinct evaluation powers `γ ^ t` (`t : Fin (m * N)`),
`frsCode γ m N K` is nonzero (`≠ ⊥`). -/
theorem frsCode_ne_bot {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    (hK1 : 1 ≤ K) (hK : K ≤ m * N) :
    frsCode γ m N K ≠ ⊥ :=
  foldedReedSolomonCode_ne_bot (isAppropriateEvalPoints_pow_mul_iff.mpr hγ) hK1 (by simpa using hK)

end Parameters

/-! ### 3. Folded block-agreement root bound and minimum block Hamming distance -/

section Distance

variable {F : Type*} [Field F]

/-- Folded block-agreement root bound: for any nonzero polynomial `f ∈ Polynomial.degreeLT F K`,
if `t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`, then the number of blocks `i : Fin N` where
`frsEncode γ m N f i = 0` satisfies
`m * (Finset.univ.filter fun i : Fin N ↦ frsEncode γ m N f i = 0).card < K`. -/
theorem card_block_eq_zero_lt_of_frsEncode [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    {f : Polynomial.degreeLT F K} (hf0 : f ≠ 0) :
    m * (Finset.univ.filter fun i : Fin N ↦ frsEncode γ m N f i = 0).card < K := by
  have hlt := card_zero_filter_frsEvalLinearMap_mul_lt
    (isAppropriateEvalPoints_pow_mul_iff.mpr hγ) hf0
  rw [mul_comm]
  simpa only [← frsEncodeDegreeLT_eq_frsEvalLinearMap, frsEncodeDegreeLT_coe_eq_frsEncode] using hlt

/-- Folded Reed–Solomon block-agreement bound: for any distinct codewords
`x, y ∈ frsCode γ m N K` when `t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`, the number
`N - hammingDist x y` of agreeing blocks satisfies `(N - hammingDist x y) * m < K`. -/
theorem sub_mul_lt_hammingDist_frsCode [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    {x y : Fin N → Fin m → F} (hx : x ∈ frsCode γ m N K) (hy : y ∈ frsCode γ m N K)
    (hxy : x ≠ y) :
    (N - hammingDist x y) * m < K := by
  simpa using sub_mul_lt_hammingDist_foldedReedSolomonCode
    (isAppropriateEvalPoints_pow_mul_iff.mpr hγ) hx hy hxy

/-- Order-hypothesis corollary of `sub_mul_lt_hammingDist_frsCode` when `γ ≠ 0` and
`m * N ≤ orderOf γ`. -/
theorem sub_mul_lt_hammingDist_frsCode_of_le_orderOf [DecidableEq F] {γ : F} (hγ0 : γ ≠ 0)
    {m N K : ℕ} (hord : m * N ≤ orderOf γ)
    {x y : Fin N → Fin m → F} (hx : x ∈ frsCode γ m N K) (hy : y ∈ frsCode γ m N K)
    (hxy : x ≠ y) :
    (N - hammingDist x y) * m < K :=
  sub_mul_lt_hammingDist_frsCode (injective_pow_fin_of_le_orderOf hγ0 hord) hx hy hxy

/-- Multiplicative natural-number form of the folded Reed–Solomon distance bound: for distinct
codewords `x, y ∈ frsCode γ m N K` when `t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`,
`N * (m * N - K) < m * N * hammingDist x y`. -/
theorem mul_sub_lt_mul_hammingDist_frsCode [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    {x y : Fin N → Fin m → F} (hx : x ∈ frsCode γ m N K) (hy : y ∈ frsCode γ m N K)
    (hxy : x ≠ y) :
    N * (m * N - K) < m * N * hammingDist x y := by
  have hd_pos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
  have hd_le : hammingDist x y ≤ N := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  have hN_pos : 0 < N := lt_of_lt_of_le hd_pos hd_le
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    exact hxy (Subsingleton.elim x y)
  have hbound := sub_mul_lt_hammingDist_frsCode hγ hx hy hxy
  rcases le_or_gt (m * N) K with hK | hK
  · have hsub0 : m * N - K = 0 := Nat.sub_eq_zero_of_le hK
    rw [hsub0, mul_zero]
    exact Nat.mul_pos (Nat.mul_pos hm_pos hN_pos) hd_pos
  · have hmul_sub : m * N - hammingDist x y * m < K := by
      rw [Nat.sub_mul, mul_comm N m] at hbound
      exact hbound
    have hmul_le : hammingDist x y * m ≤ m * N := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left m hd_le
    have hlt_mul : m * N - K < m * hammingDist x y := by
      rw [mul_comm m (hammingDist x y)]
      omega
    calc N * (m * N - K)
        < N * (m * hammingDist x y) := Nat.mul_lt_mul_of_pos_left hlt_mul hN_pos
      _ = m * N * hammingDist x y := by ring

/-- Real-valued folded Reed–Solomon distance bound: when `1 ≤ m`, `1 ≤ N`, and
`t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`, any two distinct codewords
`x, y ∈ frsCode γ m N K` satisfy
`(N : ℝ) * (1 - (K : ℝ) / ((m : ℝ) * N)) < hammingDist x y`. -/
theorem lt_hammingDist_frsCode_real [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    (hm : 1 ≤ m) (hN : 1 ≤ N)
    {x y : Fin N → Fin m → F} (hx : x ∈ frsCode γ m N K) (hy : y ∈ frsCode γ m N K)
    (hxy : x ≠ y) :
    (N : ℝ) * (1 - (K : ℝ) / ((m : ℝ) * N)) < hammingDist x y := by
  have hd_le : hammingDist x y ≤ N := by simpa using hammingDist_le_card_fintype (x := x) (y := y)
  have hbound : ((N - hammingDist x y) * m : ℕ) < K :=
    sub_mul_lt_hammingDist_frsCode hγ hx hy hxy
  have hreal : ((N : ℝ) - (hammingDist x y : ℝ)) * (m : ℝ) < (K : ℝ) := by
    have hcast : (((N - hammingDist x y) * m : ℕ) : ℝ) < (K : ℝ) := Nat.cast_lt.mpr hbound
    rwa [Nat.cast_mul, Nat.cast_sub hd_le] at hcast
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hdiv : (N : ℝ) - (hammingDist x y : ℝ) < (K : ℝ) / (m : ℝ) :=
    (lt_div_iff₀ hm_pos).mpr hreal
  have heq : (N : ℝ) * (1 - (K : ℝ) / ((m : ℝ) * (N : ℝ))) = (N : ℝ) - (K : ℝ) / (m : ℝ) := by
    field_simp
  rw [heq]
  linarith

/-- Exact minimum block Hamming distance of a nontrivial folded Reed–Solomon code: when
`1 ≤ K ≤ m * N` and `t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`,
`(frsCode γ m N K : Set (Fin N → Fin m → F)).hammingMinDist = N - (K - 1) / m`. -/
theorem hammingMinDist_frsCode [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    (hK1 : 1 ≤ K) (hK : K ≤ m * N) :
    (frsCode γ m N K : Set (Fin N → Fin m → F)).hammingMinDist = N - (K - 1) / m := by
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hK1 hK)
  rw [frsCode_eq_foldedReedSolomonCode]
  simpa using hammingMinDist_foldedReedSolomonCode hm
    (isAppropriateEvalPoints_pow_mul_iff.mpr hγ) hK1 (by simpa using hK)

/-- Real-valued minimum block Hamming distance bound: when `1 ≤ K ≤ m * N` and
`t ↦ γ ^ (t : ℕ)` is injective on `Fin (m * N)`,
`(N : ℝ) * (1 - (K : ℝ) / ((m : ℝ) * N))` is strictly less than
`(frsCode γ m N K : Set (Fin N → Fin m → F)).hammingMinDist`. -/
theorem lt_hammingMinDist_frsCode_real [DecidableEq F] {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ)))
    (hK1 : 1 ≤ K) (hK : K ≤ m * N) :
    (N : ℝ) * (1 - (K : ℝ) / ((m : ℝ) * N)) <
      ((frsCode γ m N K : Set (Fin N → Fin m → F)).hammingMinDist : ℝ) := by
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_right (lt_of_lt_of_le hK1 hK)
  have hN : 1 ≤ N := Nat.pos_of_mul_pos_left (lt_of_lt_of_le hK1 hK)
  rw [hammingMinDist_frsCode hγ hK1 hK]
  have hq_le : (K - 1) / m ≤ N := by
    have h1 : (K - 1) / m * m ≤ K - 1 := Nat.div_mul_le_self (K - 1) m
    have h2 : (K - 1) / m * m < N * m := by
      rw [mul_comm N m]
      omega
    exact (Nat.lt_of_mul_lt_mul_right h2).le
  have hqm_lt : (((K - 1) / m : ℕ) : ℝ) * (m : ℝ) < (K : ℝ) := by
    have hnat : (K - 1) / m * m < K := by
      have := Nat.div_mul_le_self (K - 1) m
      omega
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (((K - 1) / m : ℕ) : ℝ) < (K : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_pos).mpr hqm_lt
  have heq : (N : ℝ) * (1 - (K : ℝ) / ((m : ℝ) * (N : ℝ))) = (N : ℝ) - (K : ℝ) / (m : ℝ) := by
    field_simp
  rw [Nat.cast_sub hq_le, heq]
  linarith

end Distance

/-! ### 4. Affine-subspace image dimension preservation -/

section AffineImage

variable {F : Type*} [Field F]

/-- Mapping an affine subspace `H : AffineSubspace F (Polynomial.degreeLT F K)` along
`(frsEncodeDegreeLT γ m N K).toAffineMap` preserves `Nonempty`. -/
theorem nonempty_map_frsEncodeDegreeLT (γ : F) (m N K : ℕ)
    (H : AffineSubspace F (Polynomial.degreeLT F K)) :
    Nonempty (H.map (frsEncodeDegreeLT γ m N K).toAffineMap) ↔ Nonempty H :=
  ⟨fun ⟨⟨_, f, hf, rfl⟩⟩ ↦ ⟨⟨f, hf⟩⟩,
    fun ⟨⟨f, hf⟩⟩ ↦
      ⟨⟨(frsEncodeDegreeLT γ m N K).toAffineMap f, AffineSubspace.mem_map_of_mem _ hf⟩⟩⟩

/-- The underlying set of the image of `H : AffineSubspace F (Polynomial.degreeLT F K)` under
`(frsEncodeDegreeLT γ m N K).toAffineMap` is contained in `frsCode γ m N K`. -/
theorem coe_map_frsEncodeDegreeLT_subset (γ : F) (m N K : ℕ)
    (H : AffineSubspace F (Polynomial.degreeLT F K)) :
    ((H.map (frsEncodeDegreeLT γ m N K).toAffineMap :
      AffineSubspace F (Fin N → Fin m → F)) : Set (Fin N → Fin m → F)) ⊆
      frsCode γ m N K := by
  rintro x ⟨f, _, rfl⟩
  rw [SetLike.mem_coe, frsCode_def]
  exact ⟨f, rfl⟩

/-- When `K ≤ m * N` and the evaluation powers `γ ^ t` (`t : Fin (m * N)`) are pairwise distinct,
mapping an affine subspace `H : AffineSubspace F (Polynomial.degreeLT F K)` along
`(frsEncodeDegreeLT γ m N K).toAffineMap` preserves the `F`-dimension of its direction. -/
theorem finrank_map_frsEncodeDegreeLT {γ : F} {m N K : ℕ}
    (hγ : Function.Injective (fun t : Fin (m * N) ↦ γ ^ (t : ℕ))) (hK : K ≤ m * N)
    (H : AffineSubspace F (Polynomial.degreeLT F K)) :
    Module.finrank F (H.map (frsEncodeDegreeLT γ m N K).toAffineMap).direction =
      Module.finrank F H.direction := by
  rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear]
  exact (Submodule.equivMapOfInjective (frsEncodeDegreeLT γ m N K)
    (injective_frsEncodeDegreeLT hγ hK) H.direction).symm.finrank_eq

/-- Order-hypothesis corollary of `finrank_map_frsEncodeDegreeLT` when `γ ≠ 0` and
`m * N ≤ orderOf γ`. -/
theorem finrank_map_frsEncodeDegreeLT_of_le_orderOf {γ : F} (hγ0 : γ ≠ 0) {m N K : ℕ}
    (hord : m * N ≤ orderOf γ) (hK : K ≤ m * N)
    (H : AffineSubspace F (Polynomial.degreeLT F K)) :
    Module.finrank F (H.map (frsEncodeDegreeLT γ m N K).toAffineMap).direction =
      Module.finrank F H.direction :=
  finrank_map_frsEncodeDegreeLT (injective_pow_fin_of_le_orderOf hγ0 hord) hK H

end AffineImage

/-! ### 5. Concrete examples over `ZMod 17` -/

section ConcreteWitness

/-- Local primality fact for `17`, used to synthesize `Field (ZMod 17)` in the concrete examples
below without leaking a global instance. -/
local instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Over `ZMod 17`, the `16` powers `(3 : ZMod 17) ^ (t : ℕ)` (`t : Fin (4 * 4)`) are pairwise
distinct. -/
theorem injective_pow_fin_zmod_seventeen :
    Function.Injective (fun t : Fin (4 * 4) ↦ (3 : ZMod 17) ^ (t : ℕ)) := by
  decide

/-- Dimension example: the `4`-folded Reed–Solomon code `frsCode (3 : ZMod 17) 4 4 6` of block
length `4` and degree bound `6` has dimension `6` over `ZMod 17`. -/
theorem finrank_frsCode_zmod_seventeen :
    Module.finrank (ZMod 17) (frsCode (3 : ZMod 17) 4 4 6) = 6 :=
  finrank_frsCode injective_pow_fin_zmod_seventeen (by omega)

/-- The `4`-folded Reed–Solomon code `frsCode (3 : ZMod 17) 4 4 6` has cardinality `17 ^ 6`. -/
theorem natCard_frsCode_zmod_seventeen :
    Nat.card (frsCode (3 : ZMod 17) 4 4 6) = 17 ^ 6 := by
  rw [natCard_frsCode injective_pow_fin_zmod_seventeen (by omega), Nat.card_zmod]

/-- Pairwise minimum block distance bound over `ZMod 17`: any two distinct codewords of
`frsCode (3 : ZMod 17) 4 4 6` have block Hamming distance at least `3`. -/
theorem three_le_hammingDist_frsCode_zmod_seventeen
    {x y : Fin 4 → Fin 4 → ZMod 17}
    (hx : x ∈ frsCode (3 : ZMod 17) 4 4 6) (hy : y ∈ frsCode (3 : ZMod 17) 4 4 6)
    (hxy : x ≠ y) :
    3 ≤ hammingDist x y := by
  have hbound := sub_mul_lt_hammingDist_frsCode injective_pow_fin_zmod_seventeen hx hy hxy
  omega

/-- Real-valued minimum block distance bound over `ZMod 17`: any two distinct codewords of
`frsCode (3 : ZMod 17) 4 4 6` have block Hamming distance strictly greater than `5 / 2`. -/
theorem five_div_two_lt_hammingDist_frsCode_zmod_seventeen
    {x y : Fin 4 → Fin 4 → ZMod 17}
    (hx : x ∈ frsCode (3 : ZMod 17) 4 4 6) (hy : y ∈ frsCode (3 : ZMod 17) 4 4 6)
    (hxy : x ≠ y) :
    (5 : ℝ) / 2 < hammingDist x y := by
  have hreal := lt_hammingDist_frsCode_real
    injective_pow_fin_zmod_seventeen (by omega) (by omega) hx hy hxy
  norm_num at hreal
  exact hreal

/-- Exact minimum block Hamming distance over `ZMod 17`:
`(frsCode (3 : ZMod 17) 4 4 6 : Set (Fin 4 → Fin 4 → ZMod 17)).hammingMinDist = 3`. -/
theorem hammingMinDist_frsCode_zmod_seventeen :
    (frsCode (3 : ZMod 17) 4 4 6 : Set (Fin 4 → Fin 4 → ZMod 17)).hammingMinDist = 3 := by
  simpa using hammingMinDist_frsCode injective_pow_fin_zmod_seventeen (by omega) (by omega)

end ConcreteWitness

end InformationTheory
