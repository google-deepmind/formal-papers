/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount

/-!
# Finite-Field Matrix Row-Space Fibers, Row-Extension Enumeration, and Vector Avoidance

This module extends `PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount` with closed-form
enumeration theorems for matrices over finite fields with prescribed row space, vertical
row-extension rank, prescribed row-subset rank, and nonzero-vector row-space incidence and
avoidance. All results are proved unconditionally under standard Lean axioms.

## Main results

* `Matrix.finrank_range_vecMulLinear`: over any field $F$ and finite index types $m, n$, the
  dimension of the row space `LinearMap.range A.vecMulLinear` of $A \in F^{m \times n}$ equals
  `A.rank`.
* `Matrix.natCard_range_vecMulLinear_eq`, `Matrix.card_range_vecMulLinear_eq`: over a finite field
  $F$ of cardinality $q = |F|$, the fiber of $m \times n$ matrices with prescribed $r$-dimensional
  row space $U \le F^n$ has cardinality $\prod_{i=0}^{r-1} (q^{|m|} - q^i)$ for $r \le |m|$ and
  $0$ otherwise.
* `Matrix.range_vecMulLinear_fromRows`, `Matrix.rank_le_fromRows_rank`,
  `Matrix.rank_le_fromRows_rank_right`, `Matrix.natCard_fromRows_rank_eq`: row-space additivity,
  rank monotonicity, and fixed-top-block row-extension rank fiber enumeration for
  `Matrix.fromRows`.
* `Matrix.natCard_rank_eq_and_submatrix_inl_rank_eq`,
  `Matrix.natCard_rank_eq_and_submatrix_rank_eq`: enumeration of rank-$R$ matrices whose
  restriction to `Sum.inl` or an arbitrary row `Finset` $S$ has rank $r_1$.
* `Matrix.natCard_rank_eq_and_mem_range_vecMulLinear`,
  `Matrix.natCard_rank_eq_and_notMem_range_vecMulLinear`: fixed-rank row-space incidence and
  avoidance identities for any nonzero vector $v \in F^n \setminus \{0\}$.
* `Matrix.natCard_rank_one_and_notMem_range_vecMulLinear_fin_two_zmod_two`,
  `Matrix.natCard_rank_two_and_notMem_range_vecMulLinear_fin_two_fin_three_zmod_two`,
  `Matrix.nontrivial_rank_one_and_notMem_range_vecMulLinear_fin_two_zmod_two`,
  `Matrix.nontrivial_rank_two_and_notMem_range_vecMulLinear_fin_two_fin_three_zmod_two`: concrete
  vector-avoidance counts ($6$ and $24$) and nontriviality corollaries over `ZMod 2`.

## References

* G. Landsberg, *Ueber eine Anzahlbestimmung und eine damit zusammenhängende Reihe*, J. Reine
  Angew. Math. **111** (1893), 87–88, `doi:10.1515/crll.1893.111.87`.
* A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989,
  `doi:10.1007/978-3-642-74341-2`.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics **49**, Cambridge University Press, 2012, ISBN 978-1-107-60262-5.
* Mohsen Abedi, Ahmed Badawy, Amr Mohamed, *Communication Security via Temporal Dependency*,
  arXiv:2607.24578 (2026) (source licensed under CC0 1.0).
-/

public section

namespace Matrix

section RowSpaceHelpers

/-- Over any field $F$ and finite index types $m$ and $n$, the dimension of the row space
`LinearMap.range A.vecMulLinear` of $A \in F^{m \times n}$ equals `A.rank`. -/
theorem finrank_range_vecMulLinear {F m n : Type*} [Field F] [Fintype m] [Finite n]
    (A : Matrix m n F) :
    Module.finrank F (LinearMap.range A.vecMulLinear) = A.rank := by
  rw [range_vecMulLinear, A.finrank_span_range_row]

private lemma linearIndependent_col_iff_vecMul_surjective {F m : Type*} [Field F] [Fintype m]
    {r : ℕ} (C : Matrix m (Fin r) F) :
    LinearIndependent F C.col ↔ Function.Surjective C.vecMul := by
  rw [vecMul_surjective_iff_rank_eq_card, ← C.finrank_span_range_col,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

private lemma basisRowMatrix_vecMul_injective {F n : Type*} [Field F] {U : Submodule F (n → F)}
    {r : ℕ} (b : Module.Basis (Fin r) F U) :
    Function.Injective (Matrix.of (fun k j ↦ (b k : n → F) j)).vecMul := by
  rw [vecMul_injective_iff]
  have hb : (Matrix.of (fun k j ↦ (b k : n → F) j)).row = fun k ↦ (b k : n → F) := rfl
  rw [hb]
  exact b.linearIndependent.map' U.subtype U.ker_subtype

private lemma range_basisRowMatrix_vecMulLinear {F n : Type*} [Field F] {U : Submodule F (n → F)}
    {r : ℕ} (b : Module.Basis (Fin r) F U) :
    LinearMap.range (Matrix.of (fun k j ↦ (b k : n → F) j)).vecMulLinear = U := by
  rw [range_vecMulLinear]
  have hrow : Set.range (Matrix.of (fun k j ↦ (b k : n → F) j)).row =
      U.subtype '' Set.range b := by
    rw [← Set.range_comp]
    rfl
  rw [hrow, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

private lemma range_mul_vecMulLinear {F m l n : Type*} [Field F] [Fintype m] [Fintype l]
    (C : Matrix m l F) (B : Matrix l n F) :
    LinearMap.range (C * B).vecMulLinear =
      Submodule.map B.vecMulLinear (LinearMap.range C.vecMulLinear) := by
  have hcomp : (C * B).vecMulLinear = B.vecMulLinear.comp C.vecMulLinear :=
    LinearMap.ext fun x ↦ (vecMul_vecMul x C B).symm
  rw [hcomp, LinearMap.range_comp]

private noncomputable def equivRangeVecMulLinearEq {F m n : Type*} [Field F] [Fintype m]
    [Finite n] (U : Submodule F (n → F)) {r : ℕ} (hU : Module.finrank F U = r) :
    { A : Matrix m n F // LinearMap.range A.vecMulLinear = U } ≃
      { s : Fin r → m → F // LinearIndependent F s } := by
  -- Step 1: Assemble a basis of `U` into an injective row matrix `B : Matrix (Fin r) n F`.
  let b : Module.Basis (Fin r) F U := Module.finBasisOfFinrankEq F U hU
  let B : Matrix (Fin r) n F := Matrix.of fun k j ↦ (b k : n → F) j
  have hBinj : Function.Injective B.vecMul := basisRowMatrix_vecMul_injective b
  have hBrange : LinearMap.range B.vecMulLinear = U := range_basisRowMatrix_vecMulLinear b
  have hrow_mem : ∀ {A : Matrix m n F}, LinearMap.range A.vecMulLinear = U → ∀ i : m, A i ∈ U := by
    intro A hA i
    rw [← hA, range_vecMulLinear]
    exact Submodule.subset_span ⟨i, rfl⟩
  -- Step 2: Factor each matrix `A` with row space `U` as `toCoeff A * B`.
  let toCoeff : { A : Matrix m n F // LinearMap.range A.vecMulLinear = U } → Matrix m (Fin r) F :=
    fun A ↦ Matrix.of fun i k ↦ b.repr ⟨A.val i, hrow_mem A.property i⟩ k
  have htoCoeff_mul : ∀ A, toCoeff A * B = A.val := by
    intro A
    ext i j
    have hrepr : ∑ k : Fin r, b.repr ⟨A.val i, hrow_mem A.property i⟩ k • b k =
        ⟨A.val i, hrow_mem A.property i⟩ := b.sum_repr ⟨A.val i, hrow_mem A.property i⟩
    have hval := congr_arg (fun u : U ↦ (u : n → F) j) hrepr
    simpa only [Matrix.mul_apply, toCoeff, B, of_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hval
  -- Step 3: Show that linearly independent `r`-tuples of columns yield matrices with row space `U`.
  have hinv_range : ∀ s : { s : Fin r → m → F // LinearIndependent F s },
      LinearMap.range ((Matrix.of s.val)ᵀ * B).vecMulLinear = U := by
    intro s
    have hcol : ((Matrix.of s.val)ᵀ : Matrix m (Fin r) F).col = s.val := rfl
    have hsurj : Function.Surjective ((Matrix.of s.val)ᵀ : Matrix m (Fin r) F).vecMul :=
      (linearIndependent_col_iff_vecMul_surjective _).mp (hcol ▸ s.property)
    rw [range_mul_vecMulLinear, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top, hBrange]
  -- Step 4: Package the bijection between row-space fibers and linearly independent column tuples.
  refine
    { toFun := fun A ↦ ⟨(toCoeff A).col, ?_⟩
      invFun := fun s ↦ ⟨(Matrix.of s.val)ᵀ * B, hinv_range s⟩
      left_inv := fun A ↦ ?_
      right_inv := fun s ↦ ?_ }
  · rw [linearIndependent_col_iff_vecMul_surjective]
    intro y
    have hyU : y ᵥ* B ∈ LinearMap.range A.val.vecMulLinear := by
      rw [A.property, ← hBrange]
      exact ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hyU
    refine ⟨x, hBinj ?_⟩
    change (x ᵥ* toCoeff A) ᵥ* B = y ᵥ* B
    rw [vecMul_vecMul, htoCoeff_mul A]
    exact hx
  · ext i j
    have hcol : (Matrix.of (toCoeff A).col)ᵀ = toCoeff A := rfl
    simp only [hcol, htoCoeff_mul A]
  · ext k i
    let A' : { A : Matrix m n F // LinearMap.range A.vecMulLinear = U } :=
      ⟨(Matrix.of s.val)ᵀ * B, hinv_range s⟩
    have hmul_eq : toCoeff A' * B = (Matrix.of s.val)ᵀ * B := htoCoeff_mul A'
    have hrow_eq : toCoeff A' i = ((Matrix.of s.val)ᵀ : Matrix m (Fin r) F) i := by
      apply hBinj
      ext j
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using
        congr_arg (fun M : Matrix m n F ↦ M i j) hmul_eq
    exact congr_fun hrow_eq k

end RowSpaceHelpers

section RowSpaceFiberCount

/-- Over a finite field $F$, for any finite row index type $m$, finite column index type $n$, and
subspace $U \le F^n$ of dimension $\dim_F U = r$, the number of $m \times n$ matrices with row
space `LinearMap.range A.vecMulLinear = U` is $\prod_{i=0}^{r-1} (|F|^{|m|} - |F|^i)$ when
$r \le |m|$ and $0$ otherwise. -/
theorem natCard_range_vecMulLinear_eq {F m n : Type*} [Field F] [Fintype F] [Fintype m]
    [Finite n] (U : Submodule F (n → F)) {r : ℕ} (hU : Module.finrank F U = r) :
    Nat.card { A : Matrix m n F // LinearMap.range A.vecMulLinear = U } =
      if r ≤ Fintype.card m then
        ∏ i : Fin r, (Fintype.card F ^ Fintype.card m - Fintype.card F ^ i.val)
      else 0 := by
  cases nonempty_fintype n
  split_ifs with hr
  · rw [Nat.card_congr (equivRangeVecMulLinearEq U hU)]
    have hfin : Module.finrank F (m → F) = Fintype.card m := Module.finrank_fintype_fun_eq_card F
    rw [card_linearIndependent (K := F) (V := m → F) (hfin.symm ▸ hr), hfin]
  · have : IsEmpty { A : Matrix m n F // LinearMap.range A.vecMulLinear = U } :=
      ⟨fun ⟨A, hA⟩ ↦ hr <| by
        have h1 : r = A.rank := by rw [← hU, ← hA, finrank_range_vecMulLinear]
        exact h1 ▸ A.rank_le_card_height⟩
    exact Nat.card_of_isEmpty

/-- `Finset`-filter form of `Matrix.natCard_range_vecMulLinear_eq`: over a finite field $F$, the
number of $m \times n$ matrices with row space equal to an $r$-dimensional subspace $U \le F^n$ is
$\prod_{i=0}^{r-1} (|F|^{|m|} - |F|^i)$ when $r \le |m|$ and $0$ otherwise. -/
theorem card_range_vecMulLinear_eq {F m n : Type*} [Field F] [Fintype F] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (U : Submodule F (n → F))
    [DecidablePred fun A : Matrix m n F ↦ LinearMap.range A.vecMulLinear = U] {r : ℕ}
    (hU : Module.finrank F U = r) :
    (Finset.univ.filter (fun A : Matrix m n F ↦ LinearMap.range A.vecMulLinear = U)).card =
      if r ≤ Fintype.card m then
        ∏ i : Fin r, (Fintype.card F ^ Fintype.card m - Fintype.card F ^ i.val)
      else 0 := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, natCard_range_vecMulLinear_eq U hU]

end RowSpaceFiberCount

section RowExtensionMonotonicity

/-- Over any semiring $R$ and finite row index types $m_1$ and $m_2$, the row space of the vertical
concatenation `Matrix.fromRows A₁ A₂` is the supremum of the row spaces of $A_1$ and $A_2$. -/
theorem range_vecMulLinear_fromRows {R m₁ m₂ n : Type*} [Semiring R] [Fintype m₁] [Fintype m₂]
    (A₁ : Matrix m₁ n R) (A₂ : Matrix m₂ n R) :
    LinearMap.range (Matrix.fromRows A₁ A₂).vecMulLinear =
      LinearMap.range A₁.vecMulLinear ⊔ LinearMap.range A₂.vecMulLinear := by
  ext y
  simp only [LinearMap.mem_range, vecMulLinear_apply, Submodule.mem_sup]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨y₁, ⟨v₁, hv₁⟩, y₂, ⟨v₂, hv₂⟩, hy⟩ ↦ ?_⟩
  · rw [vecMul_fromRows] at hv
    exact ⟨v ∘ Sum.inl ᵥ* A₁, ⟨v ∘ Sum.inl, rfl⟩, v ∘ Sum.inr ᵥ* A₂, ⟨v ∘ Sum.inr, rfl⟩, hv⟩
  · refine ⟨Sum.elim v₁ v₂, ?_⟩
    rw [sumElim_vecMul_fromRows, hv₁, hv₂, hy]

/-- Appending additional rows below $A_1$ never decreases matrix rank: over any commutative
semiring $R$ satisfying `StrongRankCondition R` and any finite column index type $n$,
`A₁.rank ≤ (Matrix.fromRows A₁ A₂).rank`. -/
theorem rank_le_fromRows_rank {R m₁ m₂ n : Type*} [CommSemiring R] [StrongRankCondition R]
    [Finite n] (A₁ : Matrix m₁ n R) (A₂ : Matrix m₂ n R) :
    A₁.rank ≤ (Matrix.fromRows A₁ A₂).rank := by
  have hsub : (Matrix.fromRows A₁ A₂).submatrix Sum.inl id = A₁ := rfl
  simpa only [hsub] using (Matrix.fromRows A₁ A₂).rank_submatrix_le Sum.inl id

/-- Prepending rows above $A_2$ never decreases matrix rank: over any commutative semiring $R$
satisfying `StrongRankCondition R` and any finite column index type $n$,
`A₂.rank ≤ (Matrix.fromRows A₁ A₂).rank`. -/
theorem rank_le_fromRows_rank_right {R m₁ m₂ n : Type*} [CommSemiring R] [StrongRankCondition R]
    [Finite n] (A₁ : Matrix m₁ n R) (A₂ : Matrix m₂ n R) :
    A₂.rank ≤ (Matrix.fromRows A₁ A₂).rank := by
  have hsub : (Matrix.fromRows A₁ A₂).submatrix Sum.inr id = A₂ := rfl
  simpa only [hsub] using (Matrix.fromRows A₁ A₂).rank_submatrix_le Sum.inr id

end RowExtensionMonotonicity

section RowExtensionRankCount

private lemma exists_equivFromRowsRankEq {F m₁ m₂ n : Type*} [Field F] [Finite m₁] [Finite m₂]
    [Fintype n] (A₁ : Matrix m₁ n F) {R : ℕ} (hR : A₁.rank ≤ R) :
    Nonempty
      ({ A₂ : Matrix m₂ n F // (Matrix.fromRows A₁ A₂).rank = R } ≃
        Matrix m₂ (Fin A₁.rank) F ×
          { W : Matrix m₂ (Fin (Fintype.card n - A₁.rank)) F // W.rank = R - A₁.rank }) := by
  cases nonempty_fintype m₁
  cases nonempty_fintype m₂
  -- Step 1: Split `n → F` into `U₁ = im(L_{A₁})` and a complement `U₂`, with coordinates `φ`.
  let U₁ : Submodule F (n → F) := LinearMap.range A₁.vecMulLinear
  have hU₁ : Module.finrank F U₁ = A₁.rank := finrank_range_vecMulLinear A₁
  obtain ⟨U₂, hcompl⟩ := Submodule.exists_isCompl U₁
  let eCompl : (U₁ × U₂) ≃ₗ[F] (n → F) := Submodule.prodEquivOfIsCompl U₁ U₂ hcompl
  have hU₂ : Module.finrank F U₂ = Fintype.card n - A₁.rank := by
    have hsum : Module.finrank F U₁ + Module.finrank F U₂ = Fintype.card n := by
      rw [← Module.finrank_prod, eCompl.finrank_eq, Module.finrank_fintype_fun_eq_card F]
    omega
  let e₁ : U₁ ≃ₗ[F] (Fin A₁.rank → F) :=
    (Module.finBasisOfFinrankEq F U₁ hU₁).equivFun
  let e₂ : U₂ ≃ₗ[F] (Fin (Fintype.card n - A₁.rank) → F) :=
    (Module.finBasisOfFinrankEq F U₂ hU₂).equivFun
  let φ : (n → F) ≃ₗ[F] (Fin A₁.rank → F) × (Fin (Fintype.card n - A₁.rank) → F) :=
    eCompl.symm.trans (e₁.prodCongr e₂)
  have hφ_U₁ : Submodule.map φ.toLinearMap U₁ =
      (⊤ : Submodule F (Fin A₁.rank → F)).prod ⊥ := by
    ext ⟨x, y⟩
    rw [Submodule.mem_map_equiv]
    simp only [Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and]
    rw [← Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero U₁ U₂ hcompl]
    have hsymm : eCompl.symm (φ.symm (x, y)) = (e₁.symm x, e₂.symm y) := by
      simp [φ, eCompl]
    rw [hsymm]
    exact ⟨fun h0 ↦ e₂.symm.injective (by simpa using h0), fun h0 ↦ by simp [h0]⟩
  -- Step 2: Apply `φ` row-wise to split `A₂` into `(Y, W)` and commute with `vecMul`.
  let rowSplit : Matrix m₂ n F ≃
      Matrix m₂ (Fin A₁.rank) F × Matrix m₂ (Fin (Fintype.card n - A₁.rank)) F :=
    { toFun := fun A₂ ↦
        (Matrix.of fun i k ↦ (φ (A₂ i)).1 k, Matrix.of fun i k ↦ (φ (A₂ i)).2 k)
      invFun := fun p ↦ Matrix.of fun i j ↦ φ.symm (p.1 i, p.2 i) j
      left_inv := fun A₂ ↦ by
        ext i j
        change φ.symm ((φ (A₂ i)).1, (φ (A₂ i)).2) j = A₂ i j
        simp
      right_inv := fun p ↦ by
        rcases p with ⟨Y, W⟩
        ext i k
        · change (φ (φ.symm (Y i, W i))).1 k = Y i k
          simp
        · change (φ (φ.symm (Y i, W i))).2 k = W i k
          simp }
  have hvecMul_φ : ∀ (A₂ : Matrix m₂ n F) (z : m₂ → F),
      φ (z ᵥ* A₂) = (z ᵥ* (rowSplit A₂).1, z ᵥ* (rowSplit A₂).2) := by
    intro A₂ z
    have hsum_A₂ : z ᵥ* A₂ = ∑ i : m₂, z i • A₂ i := vecMul_eq_sum z A₂
    have hsum_Y : z ᵥ* (rowSplit A₂).1 = ∑ i : m₂, z i • (rowSplit A₂).1 i :=
      vecMul_eq_sum z (rowSplit A₂).1
    have hsum_W : z ᵥ* (rowSplit A₂).2 = ∑ i : m₂, z i • (rowSplit A₂).2 i :=
      vecMul_eq_sum z (rowSplit A₂).2
    rw [hsum_A₂, hsum_Y, hsum_W, map_sum]
    ext k
    · simp [Prod.fst_sum, Finset.sum_apply, rowSplit]
    · simp [Prod.snd_sum, Finset.sum_apply, rowSplit]
  -- Step 3: Show `rk (fromRows A₁ A₂) = rk A₁ + rk W`, independent of `Y`.
  have hrank_split : ∀ A₂ : Matrix m₂ n F,
      (Matrix.fromRows A₁ A₂).rank = A₁.rank + (rowSplit A₂).2.rank := by
    intro A₂
    rw [← finrank_range_vecMulLinear (Matrix.fromRows A₁ A₂),
      ← finrank_range_vecMulLinear (rowSplit A₂).2, range_vecMulLinear_fromRows]
    have hmap_eq :
        Submodule.map φ.toLinearMap (U₁ ⊔ LinearMap.range A₂.vecMulLinear) =
          (⊤ : Submodule F (Fin A₁.rank → F)).prod
            (LinearMap.range (rowSplit A₂).2.vecMulLinear) := by
      rw [Submodule.map_sup, hφ_U₁]
      ext ⟨a, b⟩
      simp only [Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
        true_and, Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
        vecMulLinear_apply]
      constructor
      · rintro ⟨⟨a₁, b₁⟩, hb₁, ⟨a₂, b₂⟩, ⟨_, ⟨z, rfl⟩, hφz⟩, hab⟩
        dsimp only at hb₁
        rw [hvecMul_φ A₂ z] at hφz
        rcases Prod.mk.inj hφz with ⟨_, rfl⟩
        rcases Prod.mk.inj hab with ⟨_, rfl⟩
        refine ⟨z, ?_⟩
        simp [hb₁]
      · rintro ⟨z, rfl⟩
        refine ⟨(a - z ᵥ* (rowSplit A₂).1, 0), rfl,
          (z ᵥ* (rowSplit A₂).1, z ᵥ* (rowSplit A₂).2), ⟨z ᵥ* A₂, ⟨z, rfl⟩, hvecMul_φ A₂ z⟩, ?_⟩
        ext <;> simp
    have hfin_φ := (φ.ofSubmodules (U₁ ⊔ LinearMap.range A₂.vecMulLinear)
      ((⊤ : Submodule F (Fin A₁.rank → F)).prod (LinearMap.range (rowSplit A₂).2.vecMulLinear))
      hmap_eq).finrank_eq
    rw [hfin_φ, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
      finrank_top, Module.finrank_fin_fun]
  -- Step 4: Restrict `rowSplit` to the rank-`R` fiber.
  refine ⟨{
    toFun := fun A₂ ↦ ((rowSplit A₂.val).1, ⟨(rowSplit A₂.val).2, ?_⟩)
    invFun := fun p ↦ ⟨rowSplit.symm (p.1, p.2.val), ?_⟩
    left_inv := fun A₂ ↦ by
      ext i j
      exact congr_fun (congr_fun (rowSplit.symm_apply_apply A₂.val) i) j
    right_inv := fun p ↦ by
      rcases p with ⟨Y, W, hW⟩
      have h := rowSplit.apply_symm_apply (Y, W)
      ext i j
      · exact congr_fun (congr_fun (congr_arg Prod.fst h) i) j
      · exact congr_fun (congr_fun (congr_arg Prod.snd h) i) j }⟩
  · have h := A₂.property
    rw [hrank_split A₂.val] at h
    omega
  · rw [hrank_split, rowSplit.apply_symm_apply, p.2.property]
    omega

/-- **Row-Extension Rank Fiber Formula**: over a finite field $F$, for any finite row index types
$m_1$ and $m_2$, finite column index type $n$, fixed matrix $A_1 \in F^{m_1 \times n}$, and target
rank $R \in \mathbb{N}$, the number of matrices $A_2 \in F^{m_2 \times n}$ such that
`(Matrix.fromRows A₁ A₂).rank = R` is
$|F|^{|m_2| \cdot \mathrm{rk}(A_1)} \cdot
|\{W \in F^{m_2 \times \mathrm{Fin}(|n| - \mathrm{rk}(A_1))} \mid
\mathrm{rk}(W) = R - \mathrm{rk}(A_1)\}|$ when `A₁.rank ≤ R`, and $0$ otherwise. -/
theorem natCard_fromRows_rank_eq {F m₁ m₂ n : Type*} [Field F] [Fintype F] [Finite m₁]
    [Fintype m₂] [Fintype n] (A₁ : Matrix m₁ n F) (R : ℕ) :
    Nat.card { A₂ : Matrix m₂ n F // (Matrix.fromRows A₁ A₂).rank = R } =
      if A₁.rank ≤ R then
        Fintype.card F ^ (Fintype.card m₂ * A₁.rank) *
          Nat.card { W : Matrix m₂ (Fin (Fintype.card n - A₁.rank)) F // W.rank = R - A₁.rank }
      else 0 := by
  split_ifs with hR
  · obtain ⟨e⟩ := exists_equivFromRowsRankEq (m₂ := m₂) A₁ hR
    rw [Nat.card_congr e, Nat.card_prod, card_matrix (m := m₂) (n := Fin A₁.rank) (α := F),
      Nat.card_eq_fintype_card (α := F), Nat.card_eq_fintype_card (α := Fin A₁.rank),
      Nat.card_eq_fintype_card (α := m₂), Fintype.card_fin, mul_comm A₁.rank]
  · have : IsEmpty { A₂ : Matrix m₂ n F // (Matrix.fromRows A₁ A₂).rank = R } :=
      ⟨fun ⟨A₂, hA₂⟩ ↦ hR (hA₂ ▸ A₁.rank_le_fromRows_rank A₂)⟩
    exact Nat.card_of_isEmpty

/-- **Prescribed Top-Block Rank Enumeration**: over a finite field $F$, for finite row index types
$m_1, m_2$, finite column index type $n$, and $R, r_1 \in \mathbb{N}$, the number of matrices
$A \in F^{(m_1 \oplus m_2) \times n}$ of rank $R$ whose `Sum.inl` row block has rank $r_1$ equals
$|\{A_1 \in F^{m_1 \times n} \mid \mathrm{rk}(A_1) = r_1\}| \cdot |F|^{|m_2| r_1} \cdot
|\{W \in F^{m_2 \times \mathrm{Fin}(|n| - r_1)} \mid \mathrm{rk}(W) = R - r_1\}|$
when $r_1 \le R$, and $0$ otherwise. -/
theorem natCard_rank_eq_and_submatrix_inl_rank_eq {F m₁ m₂ n : Type*} [Field F] [Fintype F]
    [Finite m₁] [Fintype m₂] [Fintype n] (R r₁ : ℕ) :
    Nat.card { A : Matrix (m₁ ⊕ m₂) n F // A.rank = R ∧ (A.submatrix Sum.inl id).rank = r₁ } =
      if r₁ ≤ R then
        Nat.card { A₁ : Matrix m₁ n F // A₁.rank = r₁ } *
          Fintype.card F ^ (Fintype.card m₂ * r₁) *
          Nat.card { W : Matrix m₂ (Fin (Fintype.card n - r₁)) F // W.rank = R - r₁ }
      else 0 := by
  cases nonempty_fintype m₁
  classical
  have hbij : { A : Matrix (m₁ ⊕ m₂) n F // A.rank = R ∧ (A.submatrix Sum.inl id).rank = r₁ } ≃
      (A₁ : { A₁ : Matrix m₁ n F // A₁.rank = r₁ }) ×
        { A₂ : Matrix m₂ n F // (Matrix.fromRows A₁.val A₂).rank = R } :=
    { toFun := fun A ↦ ⟨⟨A.val.toRows₁, A.property.2⟩,
        ⟨A.val.toRows₂, by rw [fromRows_toRows]; exact A.property.1⟩⟩
      invFun := fun p ↦ ⟨Matrix.fromRows p.1.val p.2.val, ⟨p.2.property, p.1.property⟩⟩
      left_inv := fun A ↦ Subtype.ext (fromRows_toRows A.val)
      right_inv := fun p ↦ by
        rcases p with ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩⟩
        rfl }
  rw [Nat.card_congr hbij]
  split_ifs with hr₁
  · rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum :
        (∑ A₁ : { A₁ : Matrix m₁ n F // A₁.rank = r₁ },
            Fintype.card { A₂ : Matrix m₂ n F // (Matrix.fromRows A₁.val A₂).rank = R }) =
          ∑ _A₁ : { A₁ : Matrix m₁ n F // A₁.rank = r₁ },
            (Fintype.card F ^ (Fintype.card m₂ * r₁) *
              Nat.card { W : Matrix m₂ (Fin (Fintype.card n - r₁)) F // W.rank = R - r₁ }) := by
      refine Finset.sum_congr rfl fun A₁ _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, natCard_fromRows_rank_eq A₁.val R, A₁.property]
      simp only [hr₁, ↓reduceIte]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      mul_assoc]
  · have : IsEmpty
        ((A₁ : { A₁ : Matrix m₁ n F // A₁.rank = r₁ }) ×
          { A₂ : Matrix m₂ n F // (Matrix.fromRows A₁.val A₂).rank = R }) :=
      ⟨fun ⟨A₁, A₂⟩ ↦ hr₁ <| by
        rw [← A₁.property, ← A₂.property]
        exact A₁.val.rank_le_fromRows_rank A₂.val⟩
    exact Nat.card_of_isEmpty

/-- **Prescribed Row-Subset Rank Enumeration**: over a finite field $F$, for any finite row index
type $m$, finite column index type $n$, subset $S \subseteq m$, and $R, r_1 \in \mathbb{N}$, the
number of matrices $A \in F^{m \times n}$ of rank $R$ whose restriction `A.submatrix Subtype.val id`
to $S$ has rank $r_1$ is
$|\{A_1 \in F^{\mathrm{Fin}\,|S| \times n} \mid \mathrm{rk}(A_1) = r_1\}| \cdot
|F|^{(|m| - |S|) r_1} \cdot
|\{W \in F^{\mathrm{Fin}(|m| - |S|) \times \mathrm{Fin}(|n| - r_1)} \mid
\mathrm{rk}(W) = R - r_1\}|$ when $r_1 \le R$, and $0$ otherwise. -/
theorem natCard_rank_eq_and_submatrix_rank_eq {F m n : Type*} [Field F] [Fintype F] [Fintype m]
    [Fintype n] (S : Finset m) (R r₁ : ℕ) :
    Nat.card { A : Matrix m n F // A.rank = R ∧ (A.submatrix (Subtype.val : S → m) id).rank = r₁ } =
      if r₁ ≤ R then
        Nat.card { A₁ : Matrix (Fin S.card) n F // A₁.rank = r₁ } *
          Fintype.card F ^ ((Fintype.card m - S.card) * r₁) *
          Nat.card
            { W : Matrix (Fin (Fintype.card m - S.card)) (Fin (Fintype.card n - r₁)) F //
              W.rank = R - r₁ }
      else 0 := by
  classical
  let e₁ : Fin S.card ≃ S := (Finset.equivFin S).symm
  have hcompl_card : Fintype.card { x : m // x ∉ S } = Fintype.card m - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  let e₂ : Fin (Fintype.card m - S.card) ≃ { x : m // x ∉ S } :=
    (Fintype.equivFinOfCardEq hcompl_card).symm
  let em : Fin S.card ⊕ Fin (Fintype.card m - S.card) ≃ m :=
    (e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ S))
  have hsub_rank : ∀ A : Matrix m n F,
      ((A.submatrix em (Equiv.refl n)).submatrix Sum.inl id).rank =
        (A.submatrix (Subtype.val : S → m) id).rank := by
    intro A
    have hcomp : (A.submatrix em (Equiv.refl n)).submatrix Sum.inl id =
        (A.submatrix (Subtype.val : S → m) id).submatrix e₁ (Equiv.refl n) := by
      ext i j
      rfl
    rw [hcomp, rank_submatrix]
  let bij :
      { A : Matrix m n F // A.rank = R ∧ (A.submatrix (Subtype.val : S → m) id).rank = r₁ } ≃
        { B : Matrix (Fin S.card ⊕ Fin (Fintype.card m - S.card)) n F //
          B.rank = R ∧ (B.submatrix Sum.inl id).rank = r₁ } :=
    { toFun := fun A ↦ ⟨A.val.submatrix em (Equiv.refl n),
        ⟨(rank_submatrix A.val em (Equiv.refl n)).trans A.property.1,
          (hsub_rank A.val).trans A.property.2⟩⟩
      invFun := fun B ↦ ⟨B.val.submatrix em.symm (Equiv.refl n),
        ⟨(rank_submatrix B.val em.symm (Equiv.refl n)).trans B.property.1, by
          rw [← hsub_rank (B.val.submatrix em.symm (Equiv.refl n))]
          have hcancel : (B.val.submatrix em.symm (Equiv.refl n)).submatrix em (Equiv.refl n) =
              B.val := by
            ext i j
            simp
          rw [hcancel]
          exact B.property.2⟩⟩
      left_inv := fun A ↦ by
        ext i j
        simp
      right_inv := fun B ↦ by
        ext i j
        simp }
  rw [Nat.card_congr bij, natCard_rank_eq_and_submatrix_inl_rank_eq, Fintype.card_fin]

end RowExtensionRankCount

section VectorAvoidance

private lemma exists_linearEquiv_apply_eq {F n : Type*} [Field F] [Finite n] {v w : n → F}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : (n → F) ≃ₗ[F] (n → F), g v = w := by
  let Uv : Submodule F (n → F) := F ∙ v
  let Uw : Submodule F (n → F) := F ∙ w
  obtain ⟨Cv, hCv⟩ := Submodule.exists_isCompl Uv
  obtain ⟨Cw, hCw⟩ := Submodule.exists_isCompl Uw
  have hfin_v : Module.finrank F Uv = 1 := finrank_span_singleton hv
  have hfin_w : Module.finrank F Uw = 1 := finrank_span_singleton hw
  have hfin_C : Module.finrank F Cv = Module.finrank F Cw := by
    have hv_sum : Module.finrank F Uv + Module.finrank F Cv = Module.finrank F (n → F) := by
      rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl Uv Cv hCv).finrank_eq]
    have hw_sum : Module.finrank F Uw + Module.finrank F Cw = Module.finrank F (n → F) := by
      rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl Uw Cw hCw).finrank_eq]
    omega
  let eLine : Uv ≃ₗ[F] Uw :=
    (LinearEquiv.toSpanNonzeroSingleton F (n → F) v hv).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton F (n → F) w hw)
  let eCompl : Cv ≃ₗ[F] Cw := LinearEquiv.ofFinrankEq Cv Cw hfin_C
  let g : (n → F) ≃ₗ[F] (n → F) :=
    (Submodule.prodEquivOfIsCompl Uv Cv hCv).symm.trans
      ((eLine.prodCongr eCompl).trans (Submodule.prodEquivOfIsCompl Uw Cw hCw))
  refine ⟨g, ?_⟩
  have hv_mem : v ∈ Uv := Submodule.mem_span_singleton_self v
  have hw_mem : w ∈ Uw := Submodule.mem_span_singleton_self w
  have hsymm : (Submodule.prodEquivOfIsCompl Uv Cv hCv).symm v = (⟨v, hv_mem⟩, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left Uv Cv hCv (⟨v, hv_mem⟩ : Uv)
  have heLine : eLine ⟨v, hv_mem⟩ = ⟨w, hw_mem⟩ := by
    have hv1 : LinearEquiv.toSpanNonzeroSingleton F (n → F) v hv 1 = ⟨v, hv_mem⟩ := by
      ext
      simp
    have hw1 : LinearEquiv.toSpanNonzeroSingleton F (n → F) w hw 1 = ⟨w, hw_mem⟩ := by
      ext
      simp
    have hv_symm : (LinearEquiv.toSpanNonzeroSingleton F (n → F) v hv).symm ⟨v, hv_mem⟩ = 1 :=
      (LinearEquiv.toSpanNonzeroSingleton F (n → F) v hv).symm_apply_eq.mpr hv1.symm
    simp only [eLine, LinearEquiv.trans_apply, hv_symm, hw1]
  simp only [g, LinearEquiv.trans_apply, hsymm, LinearEquiv.prodCongr_apply, heLine, map_zero,
    Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]

private lemma range_vecMulLinear_mapRow {F m n : Type*} [Field F] [Fintype m]
    (g : (n → F) ≃ₗ[F] (n → F)) (A : Matrix m n F) :
    LinearMap.range (Matrix.of fun i ↦ g (A i)).vecMulLinear =
      Submodule.map g.toLinearMap (LinearMap.range A.vecMulLinear) := by
  have hcomp : (Matrix.of fun i ↦ g (A i)).vecMulLinear = g.toLinearMap.comp A.vecMulLinear := by
    ext x j
    simp only [vecMulLinear_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hmap : x ᵥ* (Matrix.of fun i ↦ g (A i)) = g (x ᵥ* A) := by
      rw [vecMul_eq_sum, vecMul_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      rfl
    exact congr_fun hmap j
  rw [hcomp, LinearMap.range_comp]

private lemma natCard_rank_eq_and_mem_congr {F m n : Type*} [Field F] [Fintype m] [Finite n]
    {v w : n → F} (hv : v ≠ 0) (hw : w ≠ 0) (r : ℕ) :
    Nat.card { A : Matrix m n F // A.rank = r ∧ v ∈ LinearMap.range A.vecMulLinear } =
      Nat.card { A : Matrix m n F // A.rank = r ∧ w ∈ LinearMap.range A.vecMulLinear } := by
  obtain ⟨g, hgv⟩ := exists_linearEquiv_apply_eq hv hw
  have hrank : ∀ A : Matrix m n F, (Matrix.of fun i ↦ g (A i)).rank = A.rank := by
    intro A
    rw [← finrank_range_vecMulLinear, ← finrank_range_vecMulLinear A,
      range_vecMulLinear_mapRow, g.finrank_map_eq]
  have hmem : ∀ A : Matrix m n F,
      w ∈ LinearMap.range (Matrix.of fun i ↦ g (A i)).vecMulLinear ↔
        v ∈ LinearMap.range A.vecMulLinear := by
    intro A
    rw [← hgv, range_vecMulLinear_mapRow]
    exact ⟨fun ⟨u, hu, hgu⟩ ↦ g.injective hgu ▸ hu, fun hvA ↦ ⟨v, hvA, rfl⟩⟩
  refine Nat.card_congr
    { toFun := fun A ↦ ⟨Matrix.of fun i ↦ g (A.val i),
        ⟨(hrank A.val).trans A.property.1, (hmem A.val).mpr A.property.2⟩⟩
      invFun := fun B ↦ ⟨Matrix.of fun i ↦ g.symm (B.val i), by
        have hcancel : (Matrix.of fun i ↦ g ((Matrix.of fun i ↦ g.symm (B.val i)) i)) = B.val := by
          ext i j
          change g (g.symm (B.val i)) j = B.val i j
          simp
        refine ⟨?_, ?_⟩
        · rw [← hrank, hcancel]
          exact B.property.1
        · rw [← hmem, hcancel]
          exact B.property.2⟩
      left_inv := fun A ↦ by
        ext i j
        change g.symm (g (A.val i)) j = A.val i j
        simp
      right_inv := fun B ↦ by
        ext i j
        change g (g.symm (B.val i)) j = B.val i j
        simp }

variable {F m n : Type*} [Field F] [Fintype F] [Fintype m] [Fintype n]

/-- **Nonzero Vector Row-Space Incidence Identity**: over a finite field $F$ of cardinality
$q = |F|$, for any nonzero vector $v \in F^n \setminus \{0\}$ and any $r \in \mathbb{N}$, the
number of rank-$r$ matrices $A \in F^{m \times n}$ whose row space
`LinearMap.range A.vecMulLinear` contains $v$ satisfies
$(q^{|n|} - 1) \cdot |\{A \in F^{m \times n} \mid \mathrm{rk}(A) = r \land v \in \mathrm{im}(L_A)\}|
= (q^r - 1) \cdot |\{A \in F^{m \times n} \mid \mathrm{rk}(A) = r\}|$. -/
theorem natCard_rank_eq_and_mem_range_vecMulLinear {v : n → F} (hv : v ≠ 0) (r : ℕ) :
    (Fintype.card F ^ Fintype.card n - 1) *
        Nat.card { A : Matrix m n F // A.rank = r ∧ v ∈ LinearMap.range A.vecMulLinear } =
      (Fintype.card F ^ r - 1) * Nat.card { A : Matrix m n F // A.rank = r } := by
  classical
  -- Step 1: Double-count the incidence pairs `(A, w)` with `rk A = r` and `w ∈ im(L_A) \ {0}`.
  let S₁ := (w : { w : n → F // w ≠ 0 }) ×
    { A : Matrix m n F // A.rank = r ∧ w.val ∈ LinearMap.range A.vecMulLinear }
  let S₂ := (A : { A : Matrix m n F // A.rank = r }) ×
    { w : n → F // w ≠ 0 ∧ w ∈ LinearMap.range A.val.vecMulLinear }
  let bij : S₁ ≃ S₂ :=
    { toFun := fun p ↦ ⟨⟨p.2.val, p.2.property.1⟩, ⟨p.1.val, p.1.property, p.2.property.2⟩⟩
      invFun := fun q ↦ ⟨⟨q.2.val, q.2.property.1⟩, ⟨q.1.val, q.1.property, q.2.property.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard_nz : Fintype.card { w : n → F // w ≠ 0 } = Fintype.card F ^ Fintype.card n - 1 := by
    rw [Fintype.card_subtype_compl (· = (0 : n → F)), Fintype.card_subtype_eq,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ]
  -- Step 2: Count `S₁` via GL-transitivity on nonzero vectors `w`.
  have h1 : Fintype.card S₁ =
      (Fintype.card F ^ Fintype.card n - 1) *
        Nat.card { A : Matrix m n F // A.rank = r ∧ v ∈ LinearMap.range A.vecMulLinear } := by
    rw [Fintype.card_sigma]
    have hconst :
        (∑ w : { w : n → F // w ≠ 0 },
            Fintype.card
              { A : Matrix m n F // A.rank = r ∧ w.val ∈ LinearMap.range A.vecMulLinear }) =
          ∑ _w : { w : n → F // w ≠ 0 },
            Nat.card { A : Matrix m n F // A.rank = r ∧ v ∈ LinearMap.range A.vecMulLinear } := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, natCard_rank_eq_and_mem_congr hv w.property r]
    rw [hconst, Finset.sum_const, Finset.card_univ, hcard_nz, smul_eq_mul]
  -- Step 3: Count `S₂` via `|im(L_A) \ {0}| = q^r - 1` for each rank-`r` matrix `A`.
  have h2 : Fintype.card S₂ =
      (Fintype.card F ^ r - 1) * Nat.card { A : Matrix m n F // A.rank = r } := by
    rw [Fintype.card_sigma]
    have hconst :
        (∑ A : { A : Matrix m n F // A.rank = r },
            Fintype.card { w : n → F // w ≠ 0 ∧ w ∈ LinearMap.range A.val.vecMulLinear }) =
          ∑ _A : { A : Matrix m n F // A.rank = r }, (Fintype.card F ^ r - 1) := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      let U := LinearMap.range A.val.vecMulLinear
      have hU_card : Fintype.card U = Fintype.card F ^ r := by
        rw [Module.card_eq_pow_finrank (K := F) (V := U), finrank_range_vecMulLinear, A.property]
      have hequiv : { w : n → F // w ≠ 0 ∧ w ∈ U } ≃ { u : U // u ≠ 0 } :=
        { toFun := fun w ↦ ⟨⟨w.val, w.property.2⟩, fun h0 ↦ w.property.1 (congr_arg Subtype.val h0)⟩
          invFun := fun u ↦ ⟨u.val.val, fun h0 ↦ u.property (Subtype.ext h0), u.val.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr hequiv, Fintype.card_subtype_compl (· = (0 : U)),
        Fintype.card_subtype_eq, hU_card]
    rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      mul_comm]
  rw [← h1, ← h2]
  exact Fintype.card_congr bij

/-- **Nonzero Vector Row-Space Avoidance Identity**: over a finite field $F$ of cardinality
$q = |F|$, for any nonzero vector $v \in F^n \setminus \{0\}$ and any $r \in \mathbb{N}$ with
$r \le |n|$, the number of rank-$r$ matrices $A \in F^{m \times n}$ whose row space
`LinearMap.range A.vecMulLinear` avoids $v$ satisfies
$(q^{|n|} - 1) \cdot
|\{A \in F^{m \times n} \mid \mathrm{rk}(A) = r \land v \notin \mathrm{im}(L_A)\}| =
(q^{|n|} - q^r) \cdot |\{A \in F^{m \times n} \mid \mathrm{rk}(A) = r\}|$. -/
theorem natCard_rank_eq_and_notMem_range_vecMulLinear {v : n → F} (hv : v ≠ 0) {r : ℕ}
    (hr : r ≤ Fintype.card n) :
    (Fintype.card F ^ Fintype.card n - 1) *
        Nat.card { A : Matrix m n F // A.rank = r ∧ v ∉ LinearMap.range A.vecMulLinear } =
      (Fintype.card F ^ Fintype.card n - Fintype.card F ^ r) *
        Nat.card { A : Matrix m n F // A.rank = r } := by
  classical
  let bij :
      ({ A : Matrix m n F // A.rank = r ∧ v ∈ LinearMap.range A.vecMulLinear } ⊕
        { A : Matrix m n F // A.rank = r ∧ v ∉ LinearMap.range A.vecMulLinear }) ≃
        { A : Matrix m n F // A.rank = r } :=
    { toFun := Sum.elim (fun A ↦ ⟨A.val, A.property.1⟩) (fun A ↦ ⟨A.val, A.property.1⟩)
      invFun := fun A ↦
        if hvA : v ∈ LinearMap.range A.val.vecMulLinear then
          Sum.inl ⟨A.val, A.property, hvA⟩
        else
          Sum.inr ⟨A.val, A.property, hvA⟩
      left_inv := fun x ↦ by
        rcases x with ⟨A, hAr, hvA⟩ | ⟨A, hAr, hvA⟩ <;> simp [hvA]
      right_inv := fun A ↦ by
        by_cases hvA : v ∈ LinearMap.range A.val.vecMulLinear <;> simp [hvA] }
  have hpart :
      Nat.card { A : Matrix m n F // A.rank = r ∧ v ∈ LinearMap.range A.vecMulLinear } +
          Nat.card { A : Matrix m n F // A.rank = r ∧ v ∉ LinearMap.range A.vecMulLinear } =
        Nat.card { A : Matrix m n F // A.rank = r } := by
    rw [← Nat.card_sum, Nat.card_congr bij]
  have hmul := congr_arg ((Fintype.card F ^ Fintype.card n - 1) * ·) hpart
  rw [mul_add, natCard_rank_eq_and_mem_range_vecMulLinear hv r] at hmul
  have h1 : 1 ≤ Fintype.card F ^ r := Nat.one_le_pow r _ Fintype.card_pos
  have h2 : Fintype.card F ^ r ≤ Fintype.card F ^ Fintype.card n :=
    Nat.pow_le_pow_right Fintype.card_pos hr
  have hrhs :
      (Fintype.card F ^ Fintype.card n - 1) * Nat.card { A : Matrix m n F // A.rank = r } =
        (Fintype.card F ^ r - 1) * Nat.card { A : Matrix m n F // A.rank = r } +
          (Fintype.card F ^ Fintype.card n - Fintype.card F ^ r) *
            Nat.card { A : Matrix m n F // A.rank = r } := by
    rw [← add_mul]
    congr 1
    omega
  rw [hrhs] at hmul
  exact Nat.add_left_cancel hmul

end VectorAvoidance

section SmallDimensionExamples

/-- Over $\mathbb{F}_2$, for every nonzero vector $v \in \mathbb{F}_2^2 \setminus \{0\}$, the
number of rank-$1$ matrices in `Matrix (Fin 2) (Fin 2) (ZMod 2)` whose row space avoids $v$ is
$6$. -/
theorem natCard_rank_one_and_notMem_range_vecMulLinear_fin_two_zmod_two
    {v : Fin 2 → ZMod 2} (hv : v ≠ 0) :
    Nat.card { A : Matrix (Fin 2) (Fin 2) (ZMod 2) //
      A.rank = 1 ∧ v ∉ LinearMap.range A.vecMulLinear } = 6 := by
  have havoid := natCard_rank_eq_and_notMem_range_vecMulLinear
    (F := ZMod 2) (m := Fin 2) (n := Fin 2) hv (r := 1) (by decide)
  rw [ZMod.card, Fintype.card_fin, natCard_fin_two_two_rank_one_zmod_two] at havoid
  omega

/-- Over $\mathbb{F}_2$, for every nonzero vector $v \in \mathbb{F}_2^3 \setminus \{0\}$, the
number of rank-$2$ matrices in `Matrix (Fin 2) (Fin 3) (ZMod 2)` whose row space avoids $v$ is
$24$. -/
theorem natCard_rank_two_and_notMem_range_vecMulLinear_fin_two_fin_three_zmod_two
    {v : Fin 3 → ZMod 2} (hv : v ≠ 0) :
    Nat.card { A : Matrix (Fin 2) (Fin 3) (ZMod 2) //
      A.rank = 2 ∧ v ∉ LinearMap.range A.vecMulLinear } = 24 := by
  have havoid := natCard_rank_eq_and_notMem_range_vecMulLinear
    (F := ZMod 2) (m := Fin 2) (n := Fin 3) hv (r := 2) (by decide)
  rw [ZMod.card, Fintype.card_fin, natCard_fin_two_three_rank_two_zmod_two] at havoid
  omega

/-- For every nonzero $v \in \mathbb{F}_2^2$, the rank-$1$ row-space avoidance stratum of
$2 \times 2$ matrices over $\mathbb{F}_2$ is nontrivial. -/
theorem nontrivial_rank_one_and_notMem_range_vecMulLinear_fin_two_zmod_two
    {v : Fin 2 → ZMod 2} (hv : v ≠ 0) :
    Nontrivial { A : Matrix (Fin 2) (Fin 2) (ZMod 2) //
      A.rank = 1 ∧ v ∉ LinearMap.range A.vecMulLinear } := by
  refine Finite.one_lt_card_iff_nontrivial.mp ?_
  rw [natCard_rank_one_and_notMem_range_vecMulLinear_fin_two_zmod_two hv]
  decide

/-- For every nonzero $v \in \mathbb{F}_2^3$, the rank-$2$ row-space avoidance stratum of
$2 \times 3$ matrices over $\mathbb{F}_2$ is nontrivial. -/
theorem nontrivial_rank_two_and_notMem_range_vecMulLinear_fin_two_fin_three_zmod_two
    {v : Fin 3 → ZMod 2} (hv : v ≠ 0) :
    Nontrivial { A : Matrix (Fin 2) (Fin 3) (ZMod 2) //
      A.rank = 2 ∧ v ∉ LinearMap.range A.vecMulLinear } := by
  refine Finite.one_lt_card_iff_nontrivial.mp ?_
  rw [natCard_rank_two_and_notMem_range_vecMulLinear_fin_two_fin_three_zmod_two hv]
  decide

end SmallDimensionExamples

end Matrix
