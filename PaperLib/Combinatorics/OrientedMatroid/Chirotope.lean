module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Grassmann–Plücker Chirotopes, Realizable Vector Chirotopes, and Gale Transforms

This module develops rank-`r` Grassmann–Plücker chirotopes on finite ground types, realizable
chirotopes of full-row-rank vector configurations over linearly ordered fields, Gale transforms of
full-row-rank matrices, and the Gale-dual determinant identity and ridge-flip determinant sign law.

## Main declarations

- `OrientedMatroid.prependTwo`, `OrientedMatroid.Chirotope`, `OrientedMatroid.Chirotope.ext`,
  `OrientedMatroid.Chirotope.toFun_eq_zero_of_not_injective`,
  `OrientedMatroid.Chirotope.instNeg`, `OrientedMatroid.Chirotope.hasBasisExchange`,
  `OrientedMatroid.triangleChirotope`, `OrientedMatroid.squareChirotope`,
  `OrientedMatroid.exists_not_grassmannPlucker`:
  rank-`r` Grassmann–Plücker chirotopes, alternating vanishing on repeated entries, negation,
  Steinitz basis exchange for the support, and concrete witnesses at `(r, m) = (2, 3)` and
  `(r, m) = (2, 4)`.
- `OrientedMatroid.orderedSubmatrix`, `OrientedMatroid.det_mul_det_eq_sum_cramer_updateCol`,
  `OrientedMatroid.plucker_three_term_det`, `OrientedMatroid.vectorChirotope`,
  `OrientedMatroid.vectorChirotope_apply`, `OrientedMatroid.vectorChirotope_mul_left`:
  ordered square column submatrices, the Cramer–Sylvester determinant exchange identity, the
  three-term Grassmann–Plücker determinant identity, and the realizable chirotope of a rank-`r`
  matrix over any linearly ordered field `K`.
- `OrientedMatroid.IsGaleTransform`, `OrientedMatroid.isGaleTransform_def`,
  `OrientedMatroid.isGaleTransform_iff_span_row_eq_ker`,
  `OrientedMatroid.IsGaleTransform.symm`, `OrientedMatroid.IsGaleTransform.mul_left`,
  `OrientedMatroid.IsGaleTransform.exists_mul_eq`, `OrientedMatroid.exists_isGaleTransform`,
  `OrientedMatroid.exists_isGaleTransform_and_not_isGaleTransform`:
  Gale transforms over arbitrary fields, symmetry, `GL_n(K)`-invariance and uniqueness up to left
  multiplication by `Matrix.GeneralLinearGroup (Fin n) K`, and existence of Gale transforms.
- `OrientedMatroid.IsGaleTransform.isUnit_det_mul_transpose`,
  `OrientedMatroid.IsGaleTransform.exists_det_orderedSubmatrix_compl_eq`,
  `OrientedMatroid.IsGaleTransform.det_orderedSubmatrix_ne_zero_iff_compl`,
  `OrientedMatroid.IsGaleTransform.sign_det_compl_mul_eq`:
  nonsingularity of `B * Bᵀ`, the exact Gale-dual minor determinant identity relating
  `det B|_{Iᶜ}` and `(-1)^{∑ i ∈ I, i} det A|_I` across all `r`-subsets `I` (singular or
  nonsingular), and the ridge-exchange determinant sign equivalence.
-/

@[expose] public section

namespace OrientedMatroid

/-! ### 1. Grassmann–Plücker Chirotopes -/

section Chirotope

/-- Prepends two leading entries `a` and `b` to an `(r - 2)`-tuple `γ : Fin (r - 2) → E` to form
an `r`-tuple `Fin r → E` (meaningful when `2 ≤ r`). -/
def prependTwo {E : Type*} {r : ℕ} (a b : E) (γ : Fin (r - 2) → E) (i : Fin r) : E :=
  if h0 : i.val = 0 then a
  else if h1 : i.val = 1 then b
  else γ ⟨i.val - 2, by have := i.isLt; omega⟩

theorem prependTwo_def {E : Type*} {r : ℕ} (a b : E) (γ : Fin (r - 2) → E) (i : Fin r) :
    prependTwo a b γ i =
      if h0 : i.val = 0 then a
      else if h1 : i.val = 1 then b
      else γ ⟨i.val - 2, by have := i.isLt; omega⟩ := rfl

@[simp, grind =]
theorem prependTwo_zero {E : Type*} {r : ℕ} (hr : 2 ≤ r) (a b : E) (γ : Fin (r - 2) → E) :
    prependTwo a b γ ⟨0, by omega⟩ = a := by simp [prependTwo]

@[simp, grind =]
theorem prependTwo_one {E : Type*} {r : ℕ} (hr : 2 ≤ r) (a b : E) (γ : Fin (r - 2) → E) :
    prependTwo a b γ ⟨1, by omega⟩ = b := by simp [prependTwo]

@[simp, grind =]
theorem prependTwo_add_two {E : Type*} {r : ℕ} (hr : 2 ≤ r) (a b : E) (γ : Fin (r - 2) → E)
    (k : Fin (r - 2)) :
    prependTwo a b γ ⟨k.val + 2, by omega⟩ = γ k := by simp [prependTwo]

/-- A rank-`r` **chirotope** on a ground type `E` (`[Fintype E] [DecidableEq E]`) is a map
`χ : (Fin r → E) → SignType` that is not identically zero, is alternating under permutations of
`Fin r`, and satisfies both the full Grassmann–Plücker alternating exchange sign law and the
three-term Grassmann–Plücker sign inequality (for `2 ≤ r`). -/
@[ext]
structure Chirotope (E : Type*) [Fintype E] [DecidableEq E] (r : ℕ) where
  /-- Underlying sign assignment on ordered `r`-tuples of `E`. -/
  toFun : (Fin r → E) → SignType
  /-- Non-emptiness of the support of `χ`. -/
  not_all_zero : ∃ x : Fin r → E, toFun x ≠ 0
  /-- Alternating transformation under coordinate permutations `σ : Equiv.Perm (Fin r)`. -/
  alternating : ∀ (σ : Equiv.Perm (Fin r)) (x : Fin r → E),
    toFun (x ∘ σ) = SignType.sign (Equiv.Perm.sign σ : ℤ) * toFun x
  /-- Full Grassmann–Plücker alternating sign exchange axiom: if `toFun x * toFun y ≠ 0`, then
  some column swap `k` yields a positive signed product. -/
  grassmannPlucker_exchange : ∀ (x y : Fin r → E) (i₀ : Fin r),
    toFun x * toFun y ≠ 0 →
    ∃ k : Fin r,
      0 < toFun x * toFun y *
        toFun (Function.update x i₀ (y k)) * toFun (Function.update y k (x i₀))
  /-- Three-term Grassmann–Plücker sign relation (active for `2 ≤ r`). -/
  grassmannPlucker : 2 ≤ r → ∀ (a b c d : E) (γ : Fin (r - 2) → E),
    0 ≤ toFun (prependTwo a d γ) * toFun (prependTwo b c γ) →
    0 ≤ toFun (prependTwo c d γ) * toFun (prependTwo a b γ) →
    0 ≤ toFun (prependTwo a c γ) * toFun (prependTwo b d γ)

namespace Chirotope

variable {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}

/-- Coercion of a chirotope `χ : Chirotope E r` to a function `(Fin r → E) → SignType`. -/
instance instCoeFun : CoeFun (Chirotope E r) (fun _ ↦ (Fin r → E) → SignType) where
  coe := Chirotope.toFun

@[simp]
theorem coe_mk (f : (Fin r → E) → SignType) (h0 ha hex hgp) :
    ((⟨f, h0, ha, hex, hgp⟩ : Chirotope E r) : (Fin r → E) → SignType) = f := rfl

/-- Swapping two distinct coordinates negates a chirotope value. -/
theorem apply_comp_swap (χ : Chirotope E r) {i j : Fin r} (hij : i ≠ j) (x : Fin r → E) :
    χ (x ∘ Equiv.swap i j) = -χ x := by
  have h := χ.alternating (Equiv.swap i j) x
  rw [Equiv.Perm.sign_swap hij] at h
  simpa using h

/-- Any tuple with a repeated entry (`¬ Function.Injective x`) maps to `0` under a chirotope. -/
@[simp, grind =]
theorem toFun_eq_zero_of_not_injective (χ : Chirotope E r) {x : Fin r → E}
    (hx : ¬ Function.Injective x) : χ x = 0 := by
  rw [Function.Injective] at hx; push Not at hx
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hx
  have hcomp : x ∘ Equiv.swap i j = x := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [hij_eq]
    · by_cases hkj : k = j
      · subst hkj; simp [hij_eq.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hswap := χ.apply_comp_swap hij_ne x
  rw [hcomp] at hswap
  exact SignType.self_eq_neg_iff.mp hswap

/-- Negation `-χ` of a chirotope is again a chirotope of the same rank. -/
instance instNeg : Neg (Chirotope E r) where
  neg χ :=
    { toFun := fun x ↦ -χ x
      not_all_zero := let ⟨x, hx⟩ := χ.not_all_zero; ⟨x, mt SignType.neg_eq_zero_iff.mp hx⟩
      alternating := fun σ x ↦ by simp [χ.alternating σ x, mul_neg]
      grassmannPlucker_exchange := fun x y i₀ hxy ↦ by
        rw [neg_mul_neg] at hxy
        obtain ⟨k, hk⟩ := χ.grassmannPlucker_exchange x y i₀ hxy
        exact ⟨k, by simpa [mul_assoc, neg_mul_neg] using hk⟩
      grassmannPlucker := fun hr a b c d γ h1 h2 ↦ by
        rw [neg_mul_neg] at h1 h2 ⊢
        exact χ.grassmannPlucker hr a b c d γ h1 h2 }

@[simp, grind =]
theorem neg_apply (χ : Chirotope E r) (x : Fin r → E) : (-χ) x = -χ x := rfl

instance instInvolutiveNeg : InvolutiveNeg (Chirotope E r) where
  neg_neg χ := by ext x; simp

/-- Steinitz symmetric basis exchange for the non-vanishing tuples of a chirotope: if `χ x ≠ 0`
and `χ y ≠ 0`, then for every index `i₀ : Fin r` there exists `k : Fin r` such that both
`χ (Function.update x i₀ (y k)) ≠ 0` and `χ (Function.update y k (x i₀)) ≠ 0`. -/
theorem hasBasisExchange (χ : Chirotope E r) {x y : Fin r → E} (hx : χ x ≠ 0) (hy : χ y ≠ 0)
    (i₀ : Fin r) :
    ∃ k : Fin r, χ (Function.update x i₀ (y k)) ≠ 0 ∧ χ (Function.update y k (x i₀)) ≠ 0 := by
  obtain ⟨k, hk⟩ := χ.grassmannPlucker_exchange x y i₀ (mul_ne_zero hx hy)
  exact ⟨k, fun h0 ↦ by simp [h0] at hk, fun h0 ↦ by simp [h0] at hk⟩

end Chirotope

end Chirotope

/-! ### 2. Realizable Chirotopes of Vector Configurations -/

section VectorChirotope

/-- The `r × r` square submatrix of `A : Matrix (Fin r) (Fin m) K` formed by extracting the
columns in `I : Finset (Fin m)` (`hI : I.card = r`) in increasing index order. -/
def orderedSubmatrix {K : Type*} {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) (I : Finset (Fin m))
    (hI : I.card = r) : Matrix (Fin r) (Fin r) K :=
  A.submatrix id (I.orderEmbOfFin hI)

theorem orderedSubmatrix_def {K : Type*} {r m : ℕ} (A : Matrix (Fin r) (Fin m) K)
    (I : Finset (Fin m)) (hI : I.card = r) :
    orderedSubmatrix A I hI = A.submatrix id (I.orderEmbOfFin hI) := rfl

@[simp, grind =]
theorem orderedSubmatrix_apply {K : Type*} {r m : ℕ} (A : Matrix (Fin r) (Fin m) K)
    (I : Finset (Fin m)) (hI : I.card = r) (i j : Fin r) :
    orderedSubmatrix A I hI i j = A i (I.orderEmbOfFin hI j) := rfl

/-- **Cramer–Sylvester Determinant Exchange Identity**: for any two `r × r` matrices `M, N` over a
commutative ring `R` and any column index `i₀ : Fin r`,
`M.det * N.det = ∑ k : Fin r, (M.updateCol i₀ (N.col k)).det * (N.updateCol k (M.col i₀)).det`. -/
theorem det_mul_det_eq_sum_cramer_updateCol {R : Type*} [CommRing R] {r : ℕ}
    (M N : Matrix (Fin r) (Fin r) R) (i₀ : Fin r) :
    M.det * N.det =
      ∑ k : Fin r, (M.updateCol i₀ (N.col k)).det * (N.updateCol k (M.col i₀)).det := by
  have hrow : ∀ j : Fin r, (N.adjugate * M) j i₀ = (N.updateCol j (M.col i₀)).det := fun j ↦ by
    have hmul := congr_fun (Matrix.cramer_eq_adjugate_mulVec N (M.col i₀)) j
    rw [Matrix.cramer_apply] at hmul
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using hmul.symm
  have hsum : N.det • M.col i₀ = ∑ k : Fin r, (N.adjugate * M) k i₀ • N.col k := by
    ext l
    simp only [Pi.smul_apply, Finset.sum_apply, Matrix.col_apply, smul_eq_mul]
    calc
      N.det * M l i₀ = (N.det • (1 : Matrix (Fin r) (Fin r) R) * M) l i₀ := by
        rw [Matrix.smul_mul, Matrix.one_mul]; rfl
      _ = (N * (N.adjugate * M)) l i₀ := by rw [← Matrix.mul_assoc, Matrix.mul_adjugate]
      _ = ∑ k : Fin r, (N.adjugate * M) k i₀ * N l k := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcramer := congr_fun (LinearMap.congr_arg (f := M.cramer) hsum) i₀
  rw [LinearMap.map_smul, map_sum] at hcramer
  simp only [Pi.smul_apply, Finset.sum_apply, LinearMap.map_smul, smul_eq_mul,
    Matrix.cramer_apply] at hcramer
  have hself : M.updateCol i₀ (M.col i₀) = M := by
    ext i j; by_cases hj : j = i₀
    · subst hj; simp [Matrix.col_apply]
    · simp [Matrix.updateCol_ne hj]
  rw [hself] at hcramer
  refine (mul_comm M.det N.det).trans (hcramer.trans (Finset.sum_congr rfl fun k _ ↦ ?_))
  rw [hrow k, mul_comm]

/-- **Three-Term Grassmann–Plücker Determinant Identity**: for any matrix `A : Matrix (Fin r) E R`
over a commutative ring `R` with `2 ≤ r`, any `a, b, c, d : E`, and any `γ : Fin (r - 2) → E`,
`det A|_{a, c, γ} * det A|_{b, d, γ} =
  det A|_{a, b, γ} * det A|_{c, d, γ} + det A|_{a, d, γ} * det A|_{b, c, γ}`. -/
theorem plucker_three_term_det {R : Type*} [CommRing R] {r : ℕ} {E : Type*}
    (hr : 2 ≤ r) (A : Matrix (Fin r) E R) (a b c d : E) (γ : Fin (r - 2) → E) :
    (A.submatrix id (prependTwo a c γ)).det * (A.submatrix id (prependTwo b d γ)).det =
      (A.submatrix id (prependTwo a b γ)).det * (A.submatrix id (prependTwo c d γ)).det +
        (A.submatrix id (prependTwo a d γ)).det * (A.submatrix id (prependTwo b c γ)).det := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  set M := A.submatrix id (prependTwo a c γ)
  set N := A.submatrix id (prependTwo b d γ)
  have hex := det_mul_det_eq_sum_cramer_updateCol M N i₁
  rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin r)))] at hex
  · rw [Finset.sum_pair h01] at hex
    have hM0 : M.updateCol i₁ (N.col i₀) = A.submatrix id (prependTwo a b γ) := by
      ext p q; by_cases hq : q = i₁
      · subst hq; simp [M, N, i₀, i₁, prependTwo]
      · simp [M, Matrix.updateCol_ne hq, prependTwo, show q.val ≠ 1 from fun h ↦ hq (Fin.ext h)]
    have hN0 : N.updateCol i₀ (M.col i₁) = A.submatrix id (prependTwo c d γ) := by
      ext p q; by_cases hq : q = i₀
      · subst hq; simp [M, N, i₀, i₁, prependTwo]
      · simp [N, Matrix.updateCol_ne hq, prependTwo, show q.val ≠ 0 from fun h ↦ hq (Fin.ext h)]
    have hM1 : M.updateCol i₁ (N.col i₁) = A.submatrix id (prependTwo a d γ) := by
      ext p q; by_cases hq : q = i₁
      · subst hq; simp [M, N, i₁, prependTwo]
      · simp [M, Matrix.updateCol_ne hq, prependTwo, show q.val ≠ 1 from fun h ↦ hq (Fin.ext h)]
    have hN1 : N.updateCol i₁ (M.col i₁) = A.submatrix id (prependTwo b c γ) := by
      ext p q; by_cases hq : q = i₁
      · subst hq; simp [M, N, i₁, prependTwo]
      · simp [N, Matrix.updateCol_ne hq, prependTwo, show q.val ≠ 1 from fun h ↦ hq (Fin.ext h)]
    rwa [hM0, hN0, hM1, hN1] at hex
  · intro k _ hk_not
    have hk0 : k ≠ i₀ := fun h ↦ hk_not (by simp [h])
    have hk1 : k ≠ i₁ := fun h ↦ hk_not (by simp [h])
    have hcol_eq : ∀ p : Fin r,
        M.updateCol i₁ (N.col k) p i₁ = M.updateCol i₁ (N.col k) p k := fun p ↦ by
      rw [Matrix.updateCol_self, Matrix.updateCol_ne hk1]
      simp [M, N, Matrix.col_apply, prependTwo,
        show k.val ≠ 0 from fun h ↦ hk0 (Fin.ext h),
        show k.val ≠ 1 from fun h ↦ hk1 (Fin.ext h)]
    rw [Matrix.det_zero_of_column_eq hk1.symm hcol_eq, zero_mul]

/-- Every full-row-rank matrix `A : Matrix (Fin r) (Fin m) K` (`hA : A.rank = r`) over a field `K`
possesses at least one `r × r` column submatrix `A.submatrix id f` with nonzero determinant. -/
theorem exists_submatrix_det_ne_zero_of_rank_eq {K : Type*} [Field K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (hA : A.rank = r) :
    ∃ f : Fin r → Fin m, (A.submatrix id f).det ≠ 0 := by
  have hspan_top : Submodule.span K (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [A.finrank_span_range_col, hA, Module.finrank_fin_fun]
  obtain ⟨s, hs_sub, hspan_s_eq, hli⟩ := exists_linearIndependent K (Set.range A.col)
  have hs_fin : s.Finite := (Set.finite_range A.col).subset hs_sub
  let sFin : Finset (Fin r → K) := hs_fin.toFinset
  let eSet : sFin ≃ s :=
    ⟨fun x ↦ ⟨x.val, hs_fin.mem_toFinset.mp x.property⟩, fun x ↦ ⟨x.val,
      hs_fin.mem_toFinset.mpr x.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hli' : LinearIndependent K (Subtype.val : sFin → (Fin r → K)) :=
    hli.comp eSet eSet.injective
  have hspan' : Submodule.span K (Set.range (Subtype.val : sFin → (Fin r → K))) = ⊤ := by
    simpa [sFin] using hspan_s_eq.trans hspan_top
  let b : Module.Basis sFin K (Fin r → K) := Module.Basis.mk hli' (by rw [hspan'])
  have hcard : Fintype.card sFin = r := by
    simpa [Module.finrank_fin_fun] using (Module.finrank_eq_card_basis b).symm
  let e : Fin r ≃ sFin := (Fintype.equivFinOfCardEq hcard).symm
  choose f hf using fun j : Fin r ↦ hs_sub (hs_fin.mem_toFinset.mp (e j).property)
  refine ⟨f, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit]
  have hcol_eq : (A.submatrix id f).col = (Subtype.val : sFin → (Fin r → K)) ∘ e :=
    funext fun j ↦ funext fun i ↦ congr_fun (hf j) i
  rw [hcol_eq]
  exact hli'.comp e e.injective

/-- The **realizable chirotope** `vectorChirotope A hA` of a full-row-rank vector configuration
`A : Matrix (Fin r) (Fin m) K` (`hA : A.rank = r`) over a linearly ordered field `K`, sending
each `r`-tuple `f : Fin r → Fin m` to `SignType.sign (A.submatrix id f).det`. -/
def vectorChirotope {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) (hA : A.rank = r) : Chirotope (Fin m) r where
  toFun f := SignType.sign (A.submatrix id f).det
  not_all_zero :=
    let ⟨f, hf⟩ := exists_submatrix_det_ne_zero_of_rank_eq A hA; ⟨f, sign_ne_zero.mpr hf⟩
  alternating σ x := by
    have hsub : A.submatrix id (x ∘ σ) = (A.submatrix id x).submatrix id σ := rfl
    rw [hsub, Matrix.det_permute', sign_mul, sign_intCast]
  grassmannPlucker_exchange x y i₀ hxy := by
    rw [← sign_mul, sign_ne_zero] at hxy
    have hpos_sum : 0 < ∑ k : Fin r, ((A.submatrix id x).det * (A.submatrix id y).det) *
        (((A.submatrix id x).updateCol i₀ ((A.submatrix id y).col k)).det *
          ((A.submatrix id y).updateCol k ((A.submatrix id x).col i₀)).det) := by
      rw [← Finset.mul_sum, ← det_mul_det_eq_sum_cramer_updateCol]
      exact mul_self_pos.mpr hxy
    have hexists : ∃ k : Fin r, 0 < ((A.submatrix id x).det * (A.submatrix id y).det) *
        (((A.submatrix id x).updateCol i₀ ((A.submatrix id y).col k)).det *
          ((A.submatrix id y).updateCol k ((A.submatrix id x).col i₀)).det) := by
      by_contra! hall; exact hpos_sum.not_ge (Finset.sum_nonpos fun k _ ↦ hall k)
    obtain ⟨k, hk⟩ := hexists
    have hupd1 : (A.submatrix id x).updateCol i₀ ((A.submatrix id y).col k) =
        A.submatrix id (Function.update x i₀ (y k)) := by
      ext p q; by_cases hq : q = i₀
      · subst hq; simp [Matrix.col_apply]
      · simp [Matrix.updateCol_ne hq, Function.update_of_ne hq]
    have hupd2 : (A.submatrix id y).updateCol k ((A.submatrix id x).col i₀) =
        A.submatrix id (Function.update y k (x i₀)) := by
      ext p q; by_cases hq : q = k
      · subst hq; simp [Matrix.col_apply]
      · simp [Matrix.updateCol_ne hq, Function.update_of_ne hq]
    rw [hupd1, hupd2] at hk
    refine ⟨k, ?_⟩
    rw [← sign_mul, ← sign_mul, ← sign_mul, SignType.pos_iff, sign_eq_one_iff]
    simpa [mul_assoc] using hk
  grassmannPlucker hr a b c d γ h1 h2 := by
    rw [← sign_mul, sign_nonneg_iff] at h1 h2 ⊢
    linarith [plucker_three_term_det hr A a b c d γ]

@[simp, grind =]
theorem vectorChirotope_apply {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) (hA : A.rank = r) (f : Fin r → Fin m) :
    vectorChirotope A hA f = SignType.sign (A.submatrix id f).det := rfl

/-- Left multiplication by a `GL_r(K)` matrix scales all `r × r` minors by `SignType.sign U.det`. -/
theorem vectorChirotope_mul_left {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r m : ℕ} (U : Matrix (Fin r) (Fin r) K) (hU : IsUnit U.det)
    (A : Matrix (Fin r) (Fin m) K) (hA : A.rank = r) (f : Fin r → Fin m) :
    vectorChirotope (U * A) (by rw [Matrix.rank_mul_eq_right_of_isUnit_det U A hU, hA]) f =
      SignType.sign U.det * vectorChirotope A hA f := by
  have hsub : (U * A).submatrix id f = U * A.submatrix id f := by ext i j; simp [Matrix.mul_apply]
  simp [hsub, Matrix.det_mul, sign_mul]

/-- Concrete `2 × 3` cyclic triangle matrix `[(1, 0, -1); (0, 1, -1)]` over `ℚ`. -/
def triangleConfigMatrix : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, -1], ![0, 1, -1]]

theorem rank_triangleConfigMatrix : triangleConfigMatrix.rank = 2 := by
  refine le_antisymm (Matrix.rank_le_height triangleConfigMatrix) ?_
  have hdet : (triangleConfigMatrix.submatrix id (Fin.castSucc : Fin 2 → Fin 3)).det ≠ 0 := by
    norm_num [triangleConfigMatrix, Matrix.det_fin_two]
  exact (Matrix.rank_of_det_ne_zero hdet).symm.trans_le
    (Matrix.rank_submatrix_le triangleConfigMatrix id Fin.castSucc)

/-- Concrete rank-`2` chirotope on `3` elements (`r = 2, m = 3`). -/
def triangleChirotope : Chirotope (Fin 3) 2 :=
  vectorChirotope triangleConfigMatrix rank_triangleConfigMatrix

theorem triangleChirotope_zero_one : triangleChirotope ![0, 1] = 1 := by
  simp [triangleChirotope, triangleConfigMatrix, Matrix.det_fin_two]

/-- Concrete `2 × 4` configuration matrix `[(1, 0, -1, 0); (0, 1, 0, -1)]` over `ℚ`. -/
def squareConfigMatrix : Matrix (Fin 2) (Fin 4) ℚ := Matrix.of ![![1, 0, -1, 0], ![0, 1, 0, -1]]

theorem rank_squareConfigMatrix : squareConfigMatrix.rank = 2 := by
  refine le_antisymm (Matrix.rank_le_height squareConfigMatrix) ?_
  let f : Fin 2 → Fin 4 := fun i ↦ ⟨i.val, by omega⟩
  have hdet : (squareConfigMatrix.submatrix id f).det ≠ 0 := by
    norm_num [squareConfigMatrix, f, Matrix.det_fin_two]
  exact (Matrix.rank_of_det_ne_zero hdet).symm.trans_le
    (Matrix.rank_submatrix_le squareConfigMatrix id f)

/-- Concrete rank-`2` chirotope on `4` elements (`r = 2, m = 4`). -/
def squareChirotope : Chirotope (Fin 4) 2 :=
  vectorChirotope squareConfigMatrix rank_squareConfigMatrix

theorem squareChirotope_zero_one_and_zero_two :
    squareChirotope ![0, 1] = 1 ∧ squareChirotope ![0, 2] = 0 := by
  constructor <;> simp [squareChirotope, squareConfigMatrix, Matrix.det_fin_two]

/-- Non-tautology witness for the three-term Grassmann–Plücker sign relation on `Fin 4` at
rank `r = 2`: there exists a non-zero alternating map `(Fin 2 → Fin 4) → SignType` violating
the three-term Grassmann–Plücker sign condition. -/
theorem exists_not_grassmannPlucker :
    ∃ f : (Fin 2 → Fin 4) → SignType,
      (∃ x, f x ≠ 0) ∧
      (∀ (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → Fin 4),
        f (x ∘ σ) = SignType.sign (Equiv.Perm.sign σ : ℤ) * f x) ∧
      ¬ (∀ (a b c d : Fin 4) (γ : Fin 0 → Fin 4),
          0 ≤ f (prependTwo a d γ) * f (prependTwo b c γ) →
          0 ≤ f (prependTwo c d γ) * f (prependTwo a b γ) →
          0 ≤ f (prependTwo a c γ) * f (prependTwo b d γ)) := by
  let f : (Fin 2 → Fin 4) → SignType := fun x ↦
    if x 0 < x 1 then if x 0 = 0 ∧ x 1 = 2 then -1 else 1
    else if x 1 < x 0 then if x 1 = 0 ∧ x 0 = 2 then 1 else -1 else 0
  refine ⟨f, ⟨![0, 1], by decide⟩, by decide, fun hgp ↦ ?_⟩
  have h := hgp 0 1 2 3 Fin.elim0 (by decide) (by decide)
  revert h; decide

end VectorChirotope

/-! ### 3. Gale Transforms and the Gale-Dual Determinant Sign Law -/

section GaleTransform

open scoped Matrix

/-- Let `r + n = m`. A matrix `B : Matrix (Fin n) (Fin m) K` is a **Gale transform** of
`A : Matrix (Fin r) (Fin m) K` over a field `K` if `A` has full row rank `r`, `B` has full row
rank `n`, and `A * Bᵀ = 0`. -/
def IsGaleTransform {K : Type*} [Field K] {r n m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (B : Matrix (Fin n) (Fin m) K) : Prop :=
  A.rank = r ∧ B.rank = n ∧ A * Bᵀ = 0

theorem isGaleTransform_def {K : Type*} [Field K] {r n m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (B : Matrix (Fin n) (Fin m) K) :
    IsGaleTransform A B ↔ A.rank = r ∧ B.rank = n ∧ A * Bᵀ = 0 := Iff.rfl

/-- Symmetry of `IsGaleTransform`: if `B` is a Gale transform of `A`, then `A` is a Gale transform
of `B`. -/
theorem IsGaleTransform.symm {K : Type*} [Field K] {r n m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : IsGaleTransform A B) : IsGaleTransform B A :=
  ⟨hAB.2.1, hAB.1, by simpa [Matrix.transpose_mul] using congr_arg Matrix.transpose hAB.2.2⟩

/-- Characterization of Gale transforms via exactness: when `r + n = m` and `A` has rank `r`,
`B` is a Gale transform of `A` if and only if the rows of `B` are linearly independent and span
`LinearMap.ker A.mulVecLin`. -/
theorem isGaleTransform_iff_span_row_eq_ker {K : Type*} [Field K] {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) K} (hA : A.rank = r) (B : Matrix (Fin n) (Fin m) K) :
    IsGaleTransform A B ↔
      LinearIndependent K B.row ∧
        Submodule.span K (Set.range B.row) = LinearMap.ker A.mulVecLin := by
  have hker_dim : Module.finrank K (LinearMap.ker A.mulVecLin) = n := by
    have hsum := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun, A.finrank_range_mulVecLin, hA] at hsum; omega
  constructor
  · rintro ⟨_, hBrank, hAB⟩
    have hsub : Submodule.span K (Set.range B.row) ≤ LinearMap.ker A.mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      change A *ᵥ B.row i = 0; ext j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.row_apply] using
        congr_fun (congr_fun hAB j) i
    have hspan_dim : Module.finrank K (Submodule.span K (Set.range B.row)) = n := by
      rw [B.finrank_span_range_row, hBrank]
    let v : Fin n → Submodule.span K (Set.range B.row) :=
      fun i ↦ ⟨B.row i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hv_top : ⊤ ≤ Submodule.span K (Set.range v) := by
      rintro ⟨x, hx⟩ -
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ihy ihz => exact Submodule.add_mem _ ihy ihz
      | smul c _ _ ihy => exact Submodule.smul_mem _ c ihy
    have hv_li : LinearIndependent K v :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hv_top
        (by rw [Fintype.card_fin, hspan_dim])
    exact ⟨hv_li.map' (Submodule.span K (Set.range B.row)).subtype (Submodule.ker_subtype _),
      Submodule.eq_of_le_of_finrank_eq hsub (by rw [hspan_dim, hker_dim])⟩
  · rintro ⟨hli, heq⟩
    refine ⟨hA, by rw [hli.rank_matrix, Fintype.card_fin], ?_⟩
    ext i j
    have hmem : B.row j ∈ LinearMap.ker A.mulVecLin := heq ▸ Submodule.subset_span ⟨j, rfl⟩
    change A *ᵥ B.row j = 0 at hmem
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.row_apply] using congr_fun hmem i

/-- Left multiplication by an invertible `n × n` matrix preserves `IsGaleTransform`. -/
theorem IsGaleTransform.mul_left {K : Type*} [Field K] {r n m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : IsGaleTransform A B) (U : Matrix.GeneralLinearGroup (Fin n) K) :
    IsGaleTransform A (U.val * B) := by
  have hU : IsUnit U.val.det := (Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit
  exact ⟨hAB.1, by rw [Matrix.rank_mul_eq_right_of_isUnit_det U.val B hU, hAB.2.1],
    by rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hAB.2.2, Matrix.zero_mul]⟩

/-- Uniqueness of Gale transforms up to `GL_n(K)`: any two Gale transforms `B, B'` of `A`
(`r + n = m`) differ by left multiplication by some `U : Matrix.GeneralLinearGroup (Fin n) K`. -/
theorem IsGaleTransform.exists_mul_eq {K : Type*} [Field K] {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) K} {B B' : Matrix (Fin n) (Fin m) K}
    (hAB : IsGaleTransform A B) (hAB' : IsGaleTransform A B') :
    ∃ U : Matrix.GeneralLinearGroup (Fin n) K, B' = U.val * B := by
  obtain ⟨hli, hspan⟩ := (isGaleTransform_iff_span_row_eq_ker hm hAB.1 B).mp hAB
  obtain ⟨hli', hspan'⟩ := (isGaleTransform_iff_span_row_eq_ker hm hAB'.1 B').mp hAB'
  let W := LinearMap.ker A.mulVecLin
  let bW : Module.Basis (Fin n) K W :=
    Module.Basis.span hli |>.map (LinearEquiv.ofEq _ _ hspan)
  let bW' : Module.Basis (Fin n) K W :=
    Module.Basis.span hli' |>.map (LinearEquiv.ofEq _ _ hspan')
  let U : Matrix.GeneralLinearGroup (Fin n) K :=
    ⟨(bW.toMatrix bW')ᵀ, (bW'.toMatrix bW)ᵀ,
      by rw [← Matrix.transpose_mul, bW'.toMatrix_mul_toMatrix_flip bW, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, bW.toMatrix_mul_toMatrix_flip bW', Matrix.transpose_one]⟩
  refine ⟨U, ?_⟩
  ext i j
  have hval := congr_fun (congr_arg Subtype.val (bW.sum_toMatrix_smul_self bW' i)) j
  have hbW : ∀ k : Fin n, ((bW k : W) : Fin m → K) = B.row k := fun k ↦ by
    simp [bW, Module.Basis.span_apply]
  have hbW' : ∀ k : Fin n, ((bW' k : W) : Fin m → K) = B'.row k := fun k ↦ by
    simp [bW', Module.Basis.span_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hbW, hbW', Matrix.row_apply] at hval
  simpa [U, Matrix.mul_apply] using hval.symm

/-- Existence of Gale transforms: for every full-row-rank `A : Matrix (Fin r) (Fin m) K`
(`hA : A.rank = r`) with `r + n = m`, there exists `B : Matrix (Fin n) (Fin m) K` satisfying
`IsGaleTransform A B`. -/
theorem exists_isGaleTransform {K : Type*} [Field K] {r n m : ℕ} (hm : r + n = m)
    (A : Matrix (Fin r) (Fin m) K) (hA : A.rank = r) :
    ∃ B : Matrix (Fin n) (Fin m) K, IsGaleTransform A B := by
  let W := LinearMap.ker A.mulVecLin
  have hW_dim : Module.finrank K W = n := by
    have hsum := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun, A.finrank_range_mulVecLin, hA] at hsum
    dsimp only [W]
    omega
  let bW : Module.Basis (Fin n) K W := (Module.finBasis K W).reindex (finCongr hW_dim)
  let B : Matrix (Fin n) (Fin m) K := Matrix.of fun i j ↦ (bW i : Fin m → K) j
  refine ⟨B, (isGaleTransform_iff_span_row_eq_ker hm hA B).mpr ⟨?_, ?_⟩⟩
  · exact bW.linearIndependent.map' W.subtype W.ker_subtype
  · refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨i, rfl⟩; exact (bW i).property
    · have hval := congr_arg Subtype.val (bW.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
      exact hval ▸ Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Over any linearly ordered field `K`, if `B : Matrix (Fin n) (Fin m) K` has full row rank `n`,
then `B * Bᵀ` is nonsingular (`IsUnit (B * Bᵀ).det`). -/
theorem IsGaleTransform.isUnit_det_mul_transpose {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r n m : ℕ} {A : Matrix (Fin r) (Fin m) K}
    {B : Matrix (Fin n) (Fin m) K} (hAB : IsGaleTransform A B) :
    IsUnit (B * Bᵀ).det := by
  have hsurj : (B * Bᵀ).mulVec.Surjective := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.rank_self_mul_transpose, hAB.2.1,
      Fintype.card_fin]
  have hunit : IsUnit (B * Bᵀ) := by
    rw [← Matrix.linearIndependent_col_iff_isUnit, ← Matrix.mulVec_injective_iff]
    exact (B * Bᵀ).mulVecLin.injective_iff_surjective.mpr hsurj
  exact (Matrix.isUnit_iff_isUnit_det (B * Bᵀ)).mp hunit

/-- **Fundamental Gale-Dual Minor Determinant Identity**: over any linearly ordered field `K`, if
`IsGaleTransform A B` with `r + n = m`, there exists a single nonzero constant `c : K` (`c ≠ 0`)
such that for *every* `r`-element subset `I : Finset (Fin m)` (`hI : I.card = r`,
`hIc : Iᶜ.card = n`), invertible or singular,
`(orderedSubmatrix B Iᶜ hIc).det =
  c * (-1 : K) ^ (∑ i ∈ I, (i : ℕ)) * (orderedSubmatrix A I hI).det`. -/
theorem IsGaleTransform.exists_det_orderedSubmatrix_compl_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : IsGaleTransform A B) :
    ∃ c : K, c ≠ 0 ∧ ∀ (I : Finset (Fin m)) (hI : I.card = r) (hIc : Iᶜ.card = n),
      (orderedSubmatrix B Iᶜ hIc).det =
        c * (-1 : K) ^ (∑ i ∈ I, (i : ℕ)) * (orderedSubmatrix A I hI).det := by
  let E : Fin r ⊕ Fin n ≃ Fin m := finSumFinEquiv.trans (finCongr hm)
  let M : Matrix (Fin m) (Fin m) K := (Matrix.fromRows A B).submatrix E.symm id
  have hBBt_ne : (B * Bᵀ).det ≠ 0 := isUnit_iff_ne_zero.mp hAB.isUnit_det_mul_transpose
  have hM_ne : M.det ≠ 0 := by
    have htr : LinearIndependent K Mᵀ.col := by
      rw [← Matrix.mulVec_injective_iff]
      intro v w hvw
      suffices hv0 : v - w = 0 from sub_eq_zero.mp hv0
      have hdiff : Mᵀ *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
      set z := v - w
      let zA : Fin r → K := z ∘ E ∘ Sum.inl
      let zB : Fin n → K := z ∘ E ∘ Sum.inr
      have hz_split : Aᵀ *ᵥ zA + Bᵀ *ᵥ zB = 0 := by
        ext j; have hj := congr_fun hdiff j
        simp only [M, Matrix.transpose_submatrix, Matrix.transpose_fromRows,
          Matrix.mulVec, dotProduct, Pi.add_apply, Pi.zero_apply] at hj ⊢
        rw [← E.sum_comp] at hj; simpa [Fintype.sum_sum_type, zA, zB] using hj
      have hzB0 : zB = 0 := by
        have hBmul := congr_arg B.mulVec hz_split
        rw [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          hAB.symm.2.2, Matrix.zero_mulVec, zero_add] at hBmul
        have hinj : (B * Bᵀ).mulVec.Injective :=
          Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_col_iff_isUnit.mpr
            ((Matrix.isUnit_iff_isUnit_det (B * Bᵀ)).mpr hAB.isUnit_det_mul_transpose))
        exact hinj (by simpa using hBmul)
      have hzA0 : zA = 0 := by
        rw [hzB0, Matrix.mulVec_zero, add_zero] at hz_split
        have hA_surj : A.mulVec.Surjective := by
          rw [Matrix.mulVec_surjective_iff_rank_eq_card, hAB.1, Fintype.card_fin]
        ext i; obtain ⟨u, hu⟩ := hA_surj (Pi.single i 1)
        have hdot : (A *ᵥ u) ⬝ᵥ zA = 0 := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            hz_split, zero_dotProduct]
        rw [hu] at hdot; simpa using hdot
      ext k; obtain ⟨s, rfl⟩ := E.surjective k
      rcases s with i | i
      · exact congr_fun hzA0 i
      · exact congr_fun hzB0 i
    have htr_unit : IsUnit Mᵀ.det :=
      (Matrix.isUnit_iff_isUnit_det Mᵀ).mp (Matrix.linearIndependent_col_iff_isUnit.mp htr)
    rw [Matrix.det_transpose] at htr_unit
    exact isUnit_iff_ne_zero.mp htr_unit
  refine ⟨M.det⁻¹ * (B * Bᵀ).det * (-1 : K) ^ (∑ a : Fin r, (a : ℕ)),
    mul_ne_zero (mul_ne_zero (inv_ne_zero hM_ne) hBBt_ne) (pow_ne_zero _ (by norm_num)), ?_⟩
  intro I hI hIc
  let eI : Fin r ⊕ Fin n ≃ Fin m := Equiv.ofBijective
    (Sum.elim (I.orderEmbOfFin hI) (Iᶜ.orderEmbOfFin hIc))
    (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨by
      rintro (a | a) (b | b) hab
      · exact congr_arg Sum.inl ((I.orderEmbOfFin hI).injective hab)
      · simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact False.elim (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ hIc b)
          (hab ▸ Finset.orderEmbOfFin_mem I hI a))
      · simp only [Sum.elim_inl, Sum.elim_inr] at hab
        exact False.elim (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ hIc a)
          (hab.symm ▸ Finset.orderEmbOfFin_mem I hI b))
      · exact congr_arg Sum.inr ((Iᶜ.orderEmbOfFin hIc).injective hab), by simp [hm]⟩)
  let σ : Equiv.Perm (Fin m) := E.symm.trans eI
  have hσ_sign : (Equiv.Perm.sign σ : K) =
      (-1 : K) ^ (∑ i ∈ I, (i : ℕ)) * (-1 : K) ^ (∑ a : Fin r, (a : ℕ)) := by
    have hcast := congr_arg (fun u : ℤˣ ↦ ((u : ℤ) : K))
      (TauCeti.sign_shuffle hm eI (I.orderEmbOfFin hI).strictMono
        (Iᶜ.orderEmbOfFin hIc).strictMono)
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
      Int.cast_one] at hcast
    have hsumI : ∑ a : Fin r, (eI (Sum.inl a) : ℕ) = ∑ i ∈ I, (i : ℕ) := by
      rw [← Finset.sum_coe_sort I (fun x ↦ (x : ℕ))]
      exact (I.orderIsoOfFin hI).sum_comp (fun x : I ↦ (x : ℕ))
    rw [hcast, hsumI, pow_add]
  set AI := orderedSubmatrix A I hI
  set BI := A.submatrix id (Iᶜ.orderEmbOfFin hIc)
  set CI := B.submatrix id (I.orderEmbOfFin hI)
  set DI := orderedSubmatrix B Iᶜ hIc
  let L : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) K := Matrix.fromBlocks AI BI CI DI
  let R : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) K := Matrix.fromBlocks 1 CIᵀ 0 DIᵀ
  have hLR : L * R = Matrix.fromBlocks AI 0 CI (B * Bᵀ) := by
    have hABt_sum : AI * CIᵀ + BI * DIᵀ = 0 := by
      ext i j; have hij := congr_fun (congr_fun hAB.2.2 i) j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.zero_apply] at hij ⊢
      rw [← eI.sum_comp] at hij
      simpa [Fintype.sum_sum_type, AI, BI, CI, DI, orderedSubmatrix, eI] using hij
    have hBBt_sum : CI * CIᵀ + DI * DIᵀ = B * Bᵀ := by
      ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
      symm; rw [← eI.sum_comp]; simp [Fintype.sum_sum_type, CI, DI, orderedSubmatrix, eI]
    simp [L, R, Matrix.fromBlocks_multiply, hABt_sum, hBBt_sum]
  have hdetLR := congr_arg Matrix.det hLR
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_transpose, Matrix.det_fromBlocks_zero₁₂] at hdetLR
  have hL_eq : L = M.submatrix E eI := by
    ext (i | i) (j | j) <;> simp [L, M, AI, BI, CI, DI, orderedSubmatrix, eI]
  have hdetL : L.det = (Equiv.Perm.sign σ : K) * M.det := by
    have hsub : M.submatrix E eI = (M.submatrix id σ).submatrix E E := by ext s t; simp [σ]
    rw [hL_eq, hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  rw [hdetL, hσ_sign] at hdetLR
  set sI : K := (-1 : K) ^ (∑ i ∈ I, (i : ℕ))
  set sR : K := (-1 : K) ^ (∑ a : Fin r, (a : ℕ))
  have hsI_sq : sI * sI = 1 := by dsimp only [sI]; rw [← mul_pow]; norm_num
  have hsR_sq : sR * sR = 1 := by dsimp only [sR]; rw [← mul_pow]; norm_num
  calc
    DI.det = (sI * sI) * (sR * sR) * (M.det⁻¹ * M.det) * DI.det := by
      rw [hsI_sq, hsR_sq, inv_mul_cancel₀ hM_ne, one_mul, one_mul, one_mul]
    _ = M.det⁻¹ * sI * sR * ((sI * sR * M.det) * DI.det) := by ring
    _ = M.det⁻¹ * sI * sR * (AI.det * (B * Bᵀ).det) := by rw [hdetLR]
    _ = M.det⁻¹ * (B * Bᵀ).det * sR * sI * AI.det := by ring

/-- Under `IsGaleTransform A B` (`r + n = m`), an `r`-subset `I` is a basis of `A` if and only if
its complement `Iᶜ` is a basis of `B`. -/
theorem IsGaleTransform.det_orderedSubmatrix_ne_zero_iff_compl {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : IsGaleTransform A B) (I : Finset (Fin m)) (hI : I.card = r) (hIc : Iᶜ.card = n) :
    (orderedSubmatrix A I hI).det ≠ 0 ↔ (orderedSubmatrix B Iᶜ hIc).det ≠ 0 := by
  obtain ⟨c, hc_ne, hdet⟩ := hAB.exists_det_orderedSubmatrix_compl_eq hm
  rw [hdet I hI hIc]
  have hfactor : c * (-1 : K) ^ (∑ i ∈ I, (i : ℕ)) ≠ 0 :=
    mul_ne_zero hc_ne (pow_ne_zero _ (by norm_num))
  exact ⟨mul_ne_zero hfactor, right_ne_zero_of_mul⟩

/-- Parity relation between the open-interval elements of `I` and `Iᶜ` when `I \ J = {i}` and
`J \ I = {j}` (`i ≠ j`). -/
private theorem neg_one_pow_sum_exchange_eq {m : ℕ} {I J : Finset (Fin m)} {i j : Fin m}
    (hIJ : I \ J = {i}) (hJI : J \ I = {j}) :
    ((-1 : SignType) ^ (∑ x ∈ I, (x : ℕ))) * ((-1 : SignType) ^ (∑ x ∈ J, (x : ℕ))) =
      - ((-1 : SignType) ^ (I.filter fun k ↦ min i j < k ∧ k < max i j).card *
          (-1 : SignType) ^ (Iᶜ.filter fun k ↦ min i j < k ∧ k < max i j).card) := by
  have hiI : i ∈ I := (Finset.mem_sdiff.mp (hIJ ▸ Finset.mem_singleton_self i)).1
  have hiJ : i ∉ J := (Finset.mem_sdiff.mp (hIJ ▸ Finset.mem_singleton_self i)).2
  have hjI : j ∉ I := (Finset.mem_sdiff.mp (hJI ▸ Finset.mem_singleton_self j)).2
  have hij : i ≠ j := fun h ↦ hjI (h ▸ hiI)
  have hI_eq : I = insert i (I ∩ J) := by
    have hu := Finset.sdiff_union_inter I J; rwa [hIJ, Finset.singleton_union, eq_comm] at hu
  have hJ_eq : J = insert j (I ∩ J) := by
    have hu := Finset.sdiff_union_inter J I
    rwa [hJI, Finset.singleton_union, Finset.inter_comm, eq_comm] at hu
  have hsumI : ∑ x ∈ I, (x : ℕ) = (i : ℕ) + ∑ x ∈ I ∩ J, (x : ℕ) := by
    conv_lhs => rw [hI_eq]
    exact Finset.sum_insert fun h ↦ hiJ (Finset.mem_inter.mp h).2
  have hsumJ : ∑ x ∈ J, (x : ℕ) = (j : ℕ) + ∑ x ∈ I ∩ J, (x : ℕ) := by
    conv_lhs => rw [hJ_eq]
    exact Finset.sum_insert fun h ↦ hjI (Finset.mem_inter.mp h).1
  have hU_part : (I.filter fun k ↦ min i j < k ∧ k < max i j).card +
      (Iᶜ.filter fun k ↦ min i j < k ∧ k < max i j).card =
      (Finset.univ.filter fun k : Fin m ↦ min i j < k ∧ k < max i j).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      tauto
    · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        disjoint_compl_right
  let a : ℕ := ((min i j : Fin m) : ℕ)
  let b : ℕ := ((max i j : Fin m) : ℕ)
  have hcard_interval :
      (Finset.univ.filter fun k : Fin m ↦ min i j < k ∧ k < max i j).card = b - a - 1 := by
    have hbm : b < m := (max i j).isLt
    have hmap :
        (Finset.univ.filter fun k : Fin m ↦ min i j < k ∧ k < max i j).map Fin.valEmbedding =
          Finset.Ioo a b := by
      ext t
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ioo, a, b, ← Fin.val_fin_lt]
      exact ⟨fun ⟨k, hk, hkt⟩ ↦ hkt ▸ hk, fun ⟨hta, htb⟩ ↦ ⟨⟨t, htb.trans hbm⟩, ⟨hta, htb⟩, rfl⟩⟩
    rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Ioo]
  have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  have ha_eq : a = min (i : ℕ) (j : ℕ) := rfl
  have hb_eq : b = max (i : ℕ) (j : ℕ) := rfl
  rw [hsumI, hsumJ, ← pow_add, ← pow_add, hU_part, hcard_interval]
  have hexp : ((i : ℕ) + ∑ x ∈ I ∩ J, (x : ℕ)) + ((j : ℕ) + ∑ x ∈ I ∩ J, (x : ℕ)) =
      (b - a - 1) + 1 + 2 * (a + ∑ x ∈ I ∩ J, (x : ℕ)) := by omega
  rw [hexp, pow_add, pow_add, pow_one, pow_mul]
  have hsq : (-1 : SignType) ^ 2 = 1 := by decide
  rw [hsq, one_pow, mul_one, mul_neg_one]

/-- **Gale-Dual Ridge-Exchange Determinant Sign Law**: let `IsGaleTransform A B` (`r + n = m`), and
let `I, J : Finset (Fin m)` be two `r`-subsets exchanging a single element (`I \ J = {i}` and
`J \ I = {j}`). Then the nonsingular opposite-side determinant sign condition on `A|_I, A|_J` holds
if and only if the nonsingular dual determinant sign condition on `B|_{Iᶜ}, B|_{Jᶜ}` holds. -/
theorem IsGaleTransform.sign_det_compl_mul_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : IsGaleTransform A B) {I J : Finset (Fin m)} (hI : I.card = r) (hJ : J.card = r)
    (hIc : Iᶜ.card = n) (hJc : Jᶜ.card = n) {i j : Fin m}
    (hIJ : I \ J = {i}) (hJI : J \ I = {j}) :
    ((orderedSubmatrix A I hI).det ≠ 0 ∧ (orderedSubmatrix A J hJ).det ≠ 0 ∧
      SignType.sign (orderedSubmatrix A I hI).det *
        SignType.sign (orderedSubmatrix A J hJ).det =
        - ((-1 : SignType) ^ (I.filter fun k ↦ min i j < k ∧ k < max i j).card)) ↔
    ((orderedSubmatrix B Iᶜ hIc).det ≠ 0 ∧ (orderedSubmatrix B Jᶜ hJc).det ≠ 0 ∧
      SignType.sign (orderedSubmatrix B Iᶜ hIc).det *
        SignType.sign (orderedSubmatrix B Jᶜ hJc).det =
        (-1 : SignType) ^ (Iᶜ.filter fun k ↦ min i j < k ∧ k < max i j).card) := by
  obtain ⟨c, hc_ne, hdet⟩ := hAB.exists_det_orderedSubmatrix_compl_eq hm
  have hc_sq : SignType.sign c * SignType.sign c = 1 := by
    have hc_sign : SignType.sign c ≠ 0 := sign_ne_zero.mpr hc_ne
    cases hcs : SignType.sign c <;> simp_all
  have hsign_prod :
      SignType.sign (orderedSubmatrix B Iᶜ hIc).det *
        SignType.sign (orderedSubmatrix B Jᶜ hJc).det =
      ((-1 : SignType) ^ (∑ x ∈ I, (x : ℕ)) * (-1 : SignType) ^ (∑ x ∈ J, (x : ℕ))) *
        (SignType.sign (orderedSubmatrix A I hI).det *
          SignType.sign (orderedSubmatrix A J hJ).det) := by
    rw [hdet I hI hIc, hdet J hJ hJc]
    simp only [sign_mul, sign_pow, show SignType.sign (-1 : K) = -1 from sign_neg neg_one_lt_zero]
    set pI : SignType := (-1 : SignType) ^ (∑ x ∈ I, (x : ℕ))
    set pJ : SignType := (-1 : SignType) ^ (∑ x ∈ J, (x : ℕ))
    calc
      SignType.sign c * pI * SignType.sign (orderedSubmatrix A I hI).det *
          (SignType.sign c * pJ * SignType.sign (orderedSubmatrix A J hJ).det)
        = (SignType.sign c * SignType.sign c) * (pI * pJ) *
            (SignType.sign (orderedSubmatrix A I hI).det *
              SignType.sign (orderedSubmatrix A J hJ).det) := by ac_rfl
      _ = (pI * pJ) *
            (SignType.sign (orderedSubmatrix A I hI).det *
              SignType.sign (orderedSubmatrix A J hJ).det) := by rw [hc_sq, one_mul]
  rw [neg_one_pow_sum_exchange_eq hIJ hJI] at hsign_prod
  set pA : SignType := (-1 : SignType) ^ (I.filter fun k ↦ min i j < k ∧ k < max i j).card
  set pB : SignType := (-1 : SignType) ^ (Iᶜ.filter fun k ↦ min i j < k ∧ k < max i j).card
  have hpA : pA = 1 ∨ pA = -1 := neg_one_pow_eq_or SignType _
  have hpB : pB = 1 ∨ pB = -1 := neg_one_pow_eq_or SignType _
  constructor
  · rintro ⟨hAI, hAJ, hsA⟩
    refine ⟨(hAB.det_orderedSubmatrix_ne_zero_iff_compl hm I hI hIc).mp hAI,
      (hAB.det_orderedSubmatrix_ne_zero_iff_compl hm J hJ hJc).mp hAJ, ?_⟩
    rw [hsign_prod, hsA]
    rcases hpA with h1 | h1 <;> rcases hpB with h2 | h2 <;> simp [h1, h2]
  · rintro ⟨hBI, hBJ, hsB⟩
    refine ⟨(hAB.det_orderedSubmatrix_ne_zero_iff_compl hm I hI hIc).mpr hBI,
      (hAB.det_orderedSubmatrix_ne_zero_iff_compl hm J hJ hJc).mpr hBJ, ?_⟩
    rw [hsign_prod] at hsB
    have hsolve : ∀ a b s : SignType, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
        -(a * b) * s = b → s = -a := by decide
    exact hsolve pA pB _ hpA hpB hsB

/-- Concrete non-vacuity and non-tautology witness for `IsGaleTransform` (`r = 2, n = 1, m = 3`):
`![![1, 1, 1]]` is a Gale transform of `triangleConfigMatrix`, while `![![1, 0, 0]]` has rank `1`
but is not a Gale transform of `triangleConfigMatrix`. -/
theorem exists_isGaleTransform_and_not_isGaleTransform :
    ∃ B₁ B₂ : Matrix (Fin 1) (Fin 3) ℚ,
      IsGaleTransform triangleConfigMatrix B₁ ∧
      B₂.rank = 1 ∧ ¬ IsGaleTransform triangleConfigMatrix B₂ := by
  let B₁ : Matrix (Fin 1) (Fin 3) ℚ := Matrix.of ![![1, 1, 1]]
  let B₂ : Matrix (Fin 1) (Fin 3) ℚ := Matrix.of ![![1, 0, 0]]
  have hB₁_rank : B₁.rank = 1 := by
    refine le_antisymm (Matrix.rank_le_height B₁) ?_
    have hdet : (B₁.submatrix id (fun _ : Fin 1 ↦ (0 : Fin 3))).det ≠ 0 := by norm_num [B₁]
    exact (Matrix.rank_of_det_ne_zero hdet).symm.trans_le (Matrix.rank_submatrix_le B₁ id _)
  have hB₂_rank : B₂.rank = 1 := by
    refine le_antisymm (Matrix.rank_le_height B₂) ?_
    have hdet : (B₂.submatrix id (fun _ : Fin 1 ↦ (0 : Fin 3))).det ≠ 0 := by norm_num [B₂]
    exact (Matrix.rank_of_det_ne_zero hdet).symm.trans_le (Matrix.rank_submatrix_le B₂ id _)
  refine ⟨B₁, B₂, ⟨rank_triangleConfigMatrix, hB₁_rank, ?_⟩, hB₂_rank, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [triangleConfigMatrix, B₁, Matrix.mul_apply,
      Fin.sum_univ_three]
  · intro h
    have h00 := congr_fun (congr_fun h.2.2 0) 0
    norm_num [triangleConfigMatrix, B₂, Matrix.mul_apply, Fin.sum_univ_three] at h00

end GaleTransform

end OrientedMatroid
