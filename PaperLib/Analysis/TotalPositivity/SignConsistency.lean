module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.TotalPositivity.CompoundMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Analysis.Matrix.MoorePenrose

import PaperLib.LinearAlgebra.Determinant.Condensation
import PaperLib.Probability.PointProcess.DeterminantalPointProcess.LEnsemble
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sign Consistency Closure, Karlin's Consecutive-Minor Criteria, and Vandermonde TP

Multiplicative closure of `Matrix.rectCompoundMatrix`, bridges between total positivity /
nonnegativity and (strict) sign consistency, full-rank and column-independence compound-matrix
criteria, product closure for sign-consistent matrices, Moore–Penrose pseudoinverse minor and
sign-consistency duality, Karlin's consecutive-minor criteria, rectangular Vandermonde total
positivity and total nonnegativity, and concrete `Fin 3 × Fin 2` / `Fin 2 × Fin 3`
sign-consistency witnesses.

## Main declarations

* `Matrix.IsTotallyNonnegOfOrder.isSignConsistent`,
  `Matrix.IsTotallyPositiveOfOrder.isStrictlySignConsistent`,
  `Matrix.IsTotallyNonnegRect.isSignConsistent`,
  `Matrix.IsTotallyPositive.isStrictlySignConsistent`,
  `Matrix.IsTotallyNonnegOfOrder.isSignConsistent_fin`,
  `Matrix.IsTotallyPositiveOfOrder.isStrictlySignConsistent_fin`,
  `Matrix.IsTotallyNonnegRect.isSignConsistent_fin`,
  `Matrix.IsTotallyPositive.isStrictlySignConsistent_fin`:
  bridges from total nonnegativity / positivity to (strict) sign consistency.
* `Matrix.rectCompoundMatrix_mul`, `Matrix.rank_eq_min_iff_rectCompoundMatrix_ne_zero`,
  `Matrix.rank_eq_card_right_iff_rectCompoundMatrix_ne_zero`,
  `Matrix.rank_eq_card_left_iff_rectCompoundMatrix_ne_zero`,
  `Matrix.linearIndependent_cols_iff_forall_exists_rectCompoundMatrix_ne_zero`,
  `Matrix.IsSignConsistent.mul`, `Matrix.IsStrictlySignConsistent.mul`,
  `Matrix.IsTotallyPositive.isStrictlySignConsistent_mul_of_ne_zero`:
  multiplicative closure of `rectCompoundMatrix`, full-rank and column-independence criteria, and
  product closure for (strict) sign consistency.
* `Matrix.det_moorePenroseInverse_submatrix_eq`,
  `Matrix.rectCompoundMatrix_moorePenroseInverse_apply`,
  `Matrix.isSignConsistent_moorePenroseInverse_iff`,
  `Matrix.isStrictlySignConsistent_moorePenroseInverse_iff`,
  `Matrix.forall_nonneg_rectCompoundMatrix_moorePenroseInverse_iff`,
  `Matrix.forall_nonpos_rectCompoundMatrix_moorePenroseInverse_iff`,
  `Matrix.forall_pos_rectCompoundMatrix_moorePenroseInverse_iff`,
  `Matrix.forall_neg_rectCompoundMatrix_moorePenroseInverse_iff`:
  Moore–Penrose pseudoinverse minor identities and sign-consistency duality.
* `Matrix.isTotallyNonnegOfOrder_iff_contiguous_of_isTotallyPositiveOfOrder_pred`,
  `Matrix.mul_det_submatrix_pos_of_leading_contiguous`,
  `Matrix.mul_det_submatrix_nonneg_of_leading_contiguous`,
  `Matrix.isStrictlySignConsistent_iff_contiguous_of_leading`,
  `Matrix.isSignConsistent_iff_contiguous_of_leading`:
  Karlin's consecutive-minor criteria for total nonnegativity at order `k` and for `(S)SC_m`.
* `Matrix.isTotallyPositive_rectVandermonde_one`,
  `Matrix.isTotallyPositiveOfOrder_rectVandermonde_one_iff`,
  `Matrix.isTotallyPositive_rectVandermonde_one_iff`,
  `Matrix.isTotallyNonnegRect_rectVandermonde_one`,
  `Matrix.isTotallyNonnegOfOrder_two_rectVandermonde_one_iff`,
  `Matrix.isTotallyNonnegOfOrder_rectVandermonde_one_iff`,
  `Matrix.isTotallyNonnegRect_rectVandermonde_one_iff`:
  characterizations of total positivity and total nonnegativity of `Matrix.rectVandermonde x 1 N`.
* `Matrix.isStrictlySignConsistent_witness_finThree_finTwo`,
  `Matrix.exists_isStrictlySignConsistent_finThree_finTwo`,
  `Matrix.pos_contiguous_not_isSignConsistent_witness_finTwo_finThree`,
  `Matrix.exists_pos_contiguous_not_isSignConsistent_finTwo_finThree`:
  concrete `Fin 3 × Fin 2` and `Fin 2 × Fin 3` sign-consistency and tallness witnesses.

## References

* Maya V. Marmary, Christian Grussler, *Tractable Downfall of Basis Pursuit in Structured Sparse
  Optimization*, arXiv:2503.19126 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Bridges from total positivity / nonnegativity to sign consistency -/

section Bridges

variable {ι κ R : Type*} [LinearOrder ι] [LinearOrder κ] [CommRing R] [PartialOrder R]

/-- Order-`r` total nonnegativity implies `k`-sign consistency for every `k ≤ r` whenever `ι` and
`κ` admit `k`-element chains. -/
theorem IsTotallyNonnegOfOrder.isSignConsistent {r k : ℕ} {X : Matrix ι κ R}
    (hX : X.IsTotallyNonnegOfOrder r) (hkr : k ≤ r)
    (hι : Nonempty (Fin k ↪o ι)) (hκ : Nonempty (Fin k ↪o κ)) : X.IsSignConsistent k := by
  rw [isSignConsistent_def]
  refine ⟨hι, hκ, Or.inl fun I J ↦ ?_⟩
  rw [rectCompoundMatrix_apply]
  exact hX hkr I.strictMono J.strictMono

/-- Order-`r` total positivity implies strict `k`-sign consistency for every `k ≤ r` whenever `ι`
and `κ` admit `k`-element chains. -/
theorem IsTotallyPositiveOfOrder.isStrictlySignConsistent {r k : ℕ} {X : Matrix ι κ R}
    (hX : X.IsTotallyPositiveOfOrder r) (hkr : k ≤ r)
    (hι : Nonempty (Fin k ↪o ι)) (hκ : Nonempty (Fin k ↪o κ)) :
    X.IsStrictlySignConsistent k := by
  rw [isStrictlySignConsistent_def]
  refine ⟨hι, hκ, Or.inl fun I J ↦ ?_⟩
  rw [rectCompoundMatrix_apply]
  exact hX hkr I.strictMono J.strictMono

/-- Rectangular total nonnegativity implies `k`-sign consistency whenever `ι` and `κ` admit
`k`-element chains. -/
theorem IsTotallyNonnegRect.isSignConsistent {k : ℕ} {X : Matrix ι κ R}
    (hX : X.IsTotallyNonnegRect) (hι : Nonempty (Fin k ↪o ι)) (hκ : Nonempty (Fin k ↪o κ)) :
    X.IsSignConsistent k :=
  (hX.ofOrder k).isSignConsistent le_rfl hι hκ

/-- Total positivity implies strict `k`-sign consistency whenever `ι` and `κ` admit `k`-element
chains. -/
theorem IsTotallyPositive.isStrictlySignConsistent {k : ℕ} {X : Matrix ι κ R}
    (hX : X.IsTotallyPositive) (hι : Nonempty (Fin k ↪o ι)) (hκ : Nonempty (Fin k ↪o κ)) :
    X.IsStrictlySignConsistent k :=
  (hX.ofOrder k).isStrictlySignConsistent le_rfl hι hκ

/-- On `Fin m × Fin n`, order-`r` total nonnegativity implies `k`-sign consistency for `k ≤ r` and
`k ≤ min m n`. -/
theorem IsTotallyNonnegOfOrder.isSignConsistent_fin {m n r k : ℕ} {X : Matrix (Fin m) (Fin n) R}
    (hX : X.IsTotallyNonnegOfOrder r) (hkr : k ≤ r) (hk : k ≤ min m n) :
    X.IsSignConsistent k :=
  hX.isSignConsistent hkr (nonempty_orderEmbedding_fin_iff.mpr (le_min_iff.mp hk).1)
    (nonempty_orderEmbedding_fin_iff.mpr (le_min_iff.mp hk).2)

/-- On `Fin m × Fin n`, order-`r` total positivity implies strict `k`-sign consistency for `k ≤ r`
and `k ≤ min m n`. -/
theorem IsTotallyPositiveOfOrder.isStrictlySignConsistent_fin {m n r k : ℕ}
    {X : Matrix (Fin m) (Fin n) R} (hX : X.IsTotallyPositiveOfOrder r) (hkr : k ≤ r)
    (hk : k ≤ min m n) : X.IsStrictlySignConsistent k :=
  hX.isStrictlySignConsistent hkr (nonempty_orderEmbedding_fin_iff.mpr (le_min_iff.mp hk).1)
    (nonempty_orderEmbedding_fin_iff.mpr (le_min_iff.mp hk).2)

/-- On `Fin m × Fin n`, rectangular total nonnegativity implies `k`-sign consistency for
`k ≤ min m n`. -/
theorem IsTotallyNonnegRect.isSignConsistent_fin {m n k : ℕ} {X : Matrix (Fin m) (Fin n) R}
    (hX : X.IsTotallyNonnegRect) (hk : k ≤ min m n) : X.IsSignConsistent k :=
  (hX.ofOrder k).isSignConsistent_fin le_rfl hk

/-- On `Fin m × Fin n`, total positivity implies strict `k`-sign consistency for `k ≤ min m n`. -/
theorem IsTotallyPositive.isStrictlySignConsistent_fin {m n k : ℕ} {X : Matrix (Fin m) (Fin n) R}
    (hX : X.IsTotallyPositive) (hk : k ≤ min m n) : X.IsStrictlySignConsistent k :=
  (hX.ofOrder k).isStrictlySignConsistent_fin le_rfl hk

end Bridges

/-! ### 2. Multiplicative closure, rank criteria, and product sign consistency -/

section CompoundClosureAndRank

/-- **Cauchy–Binet multiplicative closure for rectangular compounds**:
`(A * B)_{[r]} = A_{[r]} * B_{[r]}`. -/
theorem rectCompoundMatrix_mul {ι κ R : Type*} [LinearOrder ι] [LinearOrder κ] [CommRing R]
    (r : ℕ) {p : ℕ} (A : Matrix ι (Fin p) R) (B : Matrix (Fin p) κ R) :
    rectCompoundMatrix r (A * B) = rectCompoundMatrix r A * rectCompoundMatrix r B := by
  ext I J
  rw [rectCompoundMatrix_apply, det_submatrix_mul_eq_sum_powersetCard A B I J, Matrix.mul_apply]
  let e : {s : Finset (Fin p) // s.card = r} ≃ (Fin r ↪o Fin p) :=
    { toFun := fun s ↦ s.val.orderEmbOfFin s.property
      invFun := fun γ ↦ ⟨Finset.univ.map γ.toEmbedding, by simp⟩
      left_inv := fun s ↦ Subtype.ext (Finset.map_orderEmbOfFin_univ s.val s.property)
      right_inv := fun γ ↦ (Finset.orderEmbOfFin_unique' (by simp) fun x ↦
        Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩).symm }
  exact Fintype.sum_equiv e _ _ fun s ↦ by simp [e, rectCompoundMatrix_apply]

private lemma exists_orderEmbedding_perm_comp {ι : Type*} [LinearOrder ι] {k : ℕ}
    (f : Fin k ↪ ι) :
    ∃ (e : Fin k ↪o ι) (σ : Equiv.Perm (Fin k)), ∀ i, f i = e (σ i) := by
  let s : Finset ι := Finset.univ.map f
  have hs : s.card = k := by simp [s]
  let g : Fin k → s := fun i ↦ ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hg : Function.Bijective g :=
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy; exact ⟨i, rfl⟩⟩
  let σ : Equiv.Perm (Fin k) := (Equiv.ofBijective g hg).trans (s.orderIsoOfFin hs).toEquiv.symm
  refine ⟨s.orderEmbOfFin hs, σ, fun i ↦ ?_⟩
  rw [← Finset.coe_orderIsoOfFin_apply]
  change f i = ((s.orderIsoOfFin hs) ((s.orderIsoOfFin hs).symm (g i))).val
  simp [g]

private lemma det_submatrix_comp_perm_left {ι κ R : Type*} [CommRing R] {k : ℕ}
    (X : Matrix ι κ R) {f e : Fin k → ι} (c : Fin k → κ) (σ : Equiv.Perm (Fin k))
    (hfe : ∀ i, f i = e (σ i)) :
    (X.submatrix f c).det = Equiv.Perm.sign σ * (X.submatrix e c).det := by
  have hsub : X.submatrix f c = (X.submatrix e c).submatrix σ id := by ext i j; simp [hfe i]
  rw [hsub, det_permute]

private lemma det_submatrix_comp_perm_right {ι κ R : Type*} [CommRing R] {k : ℕ}
    (X : Matrix ι κ R) (r : Fin k → ι) {c e : Fin k → κ} (τ : Equiv.Perm (Fin k))
    (hce : ∀ j, c j = e (τ j)) :
    (X.submatrix r c).det = Equiv.Perm.sign τ * (X.submatrix r e).det := by
  have hsub : X.submatrix r c = (X.submatrix r e).submatrix id τ := by ext i j; simp [hce j]
  rw [hsub, det_permute']

private lemma int_unit_mul_ne_zero_iff {R : Type*} [Ring R] (u : ℤˣ) (a : R) :
    ((u : ℤ) : R) * a ≠ 0 ↔ a ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Over any field, a rectangular `m × n` matrix has full rank `min m n` if and only if its
`min m n`-th compound matrix is nonzero. -/
theorem rank_eq_min_iff_rectCompoundMatrix_ne_zero {𝔽 : Type*} [Field 𝔽] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) 𝔽) :
    X.rank = min m n ↔ rectCompoundMatrix (min m n) X ≠ 0 := by
  have hle : X.rank ≤ min m n := le_min X.rank_le_height X.rank_le_width
  rw [le_antisymm_iff, and_iff_right hle, Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  constructor
  · rintro ⟨r, c, hdet⟩
    obtain ⟨I, σ, hrI⟩ := exists_orderEmbedding_perm_comp r
    obtain ⟨J, τ, hcJ⟩ := exists_orderEmbedding_perm_comp c
    rw [det_submatrix_comp_perm_left X c σ hrI, det_submatrix_comp_perm_right X I τ hcJ] at hdet
    have hIJ : (X.submatrix I J).det ≠ 0 := fun hz ↦ by simp [hz] at hdet
    intro hzero
    have hz : rectCompoundMatrix (min m n) X I J = 0 := by rw [hzero, Matrix.zero_apply]
    rw [rectCompoundMatrix_apply] at hz
    exact hIJ hz
  · intro hne
    have hex : ∃ (I : Fin (min m n) ↪o Fin m) (J : Fin (min m n) ↪o Fin n),
        rectCompoundMatrix (min m n) X I J ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by ext I J; exact hall I J)
    obtain ⟨I, J, hIJ⟩ := hex
    rw [rectCompoundMatrix_apply] at hIJ
    exact ⟨I.toEmbedding, J.toEmbedding, hIJ⟩

/-- Full row rank characterization (`m ≤ n`): `X.rank = m` if and only if `X_{[m]} ≠ 0`. -/
theorem rank_eq_card_right_iff_rectCompoundMatrix_ne_zero {𝔽 : Type*} [Field 𝔽] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) 𝔽) (hmn : m ≤ n) :
    X.rank = m ↔ rectCompoundMatrix m X ≠ 0 := by
  have h := rank_eq_min_iff_rectCompoundMatrix_ne_zero X
  rwa [Nat.min_eq_left hmn] at h

/-- Full column rank characterization (`n ≤ m`): `X.rank = n` if and only if `X_{[n]} ≠ 0`. -/
theorem rank_eq_card_left_iff_rectCompoundMatrix_ne_zero {𝔽 : Type*} [Field 𝔽] {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) 𝔽) (hnm : n ≤ m) :
    X.rank = n ↔ rectCompoundMatrix n X ≠ 0 := by
  have h := rank_eq_min_iff_rectCompoundMatrix_ne_zero X
  rwa [Nat.min_eq_right hnm] at h

/-- Every `k`-element selection of columns of `X` is linearly independent if and only if every
column block `J : Fin k ↪o Fin n` admits a nonvanishing `k × k` minor. -/
theorem linearIndependent_cols_iff_forall_exists_rectCompoundMatrix_ne_zero {𝔽 : Type*} [Field 𝔽]
    {m n k : ℕ} (X : Matrix (Fin m) (Fin n) 𝔽) :
    (∀ f : Fin k ↪ Fin n, LinearIndependent 𝔽 fun i a ↦ X a (f i)) ↔
      ∀ J : Fin k ↪o Fin n, ∃ I : Fin k ↪o Fin m, rectCompoundMatrix k X I J ≠ 0 := by
  constructor
  · intro h J
    have hli : LinearIndependent 𝔽 ((X.submatrix id J)ᵀ).row := h J.toEmbedding
    obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli
    have he' : (X.submatrix e J).det ≠ 0 := by rwa [← det_transpose, transpose_submatrix]
    obtain ⟨I, σ, heI⟩ := exists_orderEmbedding_perm_comp e
    rw [det_submatrix_comp_perm_left X J σ heI, int_unit_mul_ne_zero_iff] at he'
    exact ⟨I, by rwa [rectCompoundMatrix_apply]⟩
  · intro h f
    obtain ⟨J, τ, hfJ⟩ := exists_orderEmbedding_perm_comp f
    obtain ⟨I, hIJ⟩ := h J
    rw [rectCompoundMatrix_apply] at hIJ
    have hdet : (((X.submatrix id f)ᵀ).submatrix id I.toEmbedding).det ≠ 0 := by
      rw [← det_transpose, transpose_submatrix, transpose_transpose]
      change (X.submatrix I f).det ≠ 0
      rw [det_submatrix_comp_perm_right X I τ hfJ, int_unit_mul_ne_zero_iff]; exact hIJ
    exact Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr ⟨I.toEmbedding, hdet⟩

section ProductSignConsistency

variable {ι κ R : Type*} [LinearOrder ι] [LinearOrder κ]
  [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma sum_nonpos_of_nonpos {α : Type*} (s : Finset α) {f : α → R}
    (hf : ∀ a ∈ s, f a ≤ 0) : ∑ a ∈ s, f a ≤ 0 := by
  rw [← neg_nonneg, ← Finset.sum_neg_distrib]
  exact Finset.sum_nonneg fun a ha ↦ neg_nonneg.mpr (hf a ha)

private lemma sum_neg_of_neg {α : Type*} {s : Finset α} (hs : s.Nonempty) {f : α → R}
    (hf : ∀ a ∈ s, f a < 0) : ∑ a ∈ s, f a < 0 := by
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  exact Finset.sum_pos (fun a ha ↦ neg_pos.mpr (hf a ha)) hs

private lemma sum_neg_of_nonpos_of_neg {α : Type*} {s : Finset α} {f : α → R}
    (hf : ∀ a ∈ s, f a ≤ 0) {a₀ : α} (ha₀ : a₀ ∈ s) (hneg : f a₀ < 0) :
    ∑ a ∈ s, f a < 0 := by
  classical
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  exact Finset.sum_pos' (fun a ha ↦ neg_nonneg.mpr (hf a ha)) ⟨a₀, ha₀, neg_pos.mpr hneg⟩

/-- Product closure for non-strict `k`-sign consistency: if `A ∈ SC_k` and `B ∈ SC_k` with
matching inner dimension `p`, then `A * B ∈ SC_k`. -/
theorem IsSignConsistent.mul {p k : ℕ} {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsSignConsistent k) (hB : B.IsSignConsistent k) : (A * B).IsSignConsistent k := by
  rw [isSignConsistent_def] at hA hB ⊢
  refine ⟨hA.1, hB.2.1, ?_⟩
  rcases hA.2.2 with hApos | hAneg <;> rcases hB.2.2 with hBpos | hBneg
  · exact Or.inl fun I J ↦ by
      rw [rectCompoundMatrix_mul, Matrix.mul_apply]
      exact Finset.sum_nonneg fun γ _ ↦ mul_nonneg (hApos I γ) (hBpos γ J)
  · exact Or.inr fun I J ↦ by
      rw [rectCompoundMatrix_mul, Matrix.mul_apply]
      exact sum_nonpos_of_nonpos Finset.univ fun γ _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hApos I γ) (hBneg γ J)
  · exact Or.inr fun I J ↦ by
      rw [rectCompoundMatrix_mul, Matrix.mul_apply]
      exact sum_nonpos_of_nonpos Finset.univ fun γ _ ↦
        mul_nonpos_of_nonpos_of_nonneg (hAneg I γ) (hBpos γ J)
  · exact Or.inl fun I J ↦ by
      rw [rectCompoundMatrix_mul, Matrix.mul_apply]
      exact Finset.sum_nonneg fun γ _ ↦ mul_nonneg_of_nonpos_of_nonpos (hAneg I γ) (hBneg γ J)

/-- Product closure for strict `k`-sign consistency: if `A ∈ SSC_k` and `B ∈ SSC_k` with
matching inner dimension `p`, then `A * B ∈ SSC_k`. -/
theorem IsStrictlySignConsistent.mul {p k : ℕ} {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsStrictlySignConsistent k) (hB : B.IsStrictlySignConsistent k) :
    (A * B).IsStrictlySignConsistent k := by
  rw [isStrictlySignConsistent_def] at hA hB ⊢
  obtain ⟨γ₀⟩ := hA.2.1
  have hne : (Finset.univ : Finset (Fin k ↪o Fin p)).Nonempty := ⟨γ₀, Finset.mem_univ γ₀⟩
  refine ⟨hA.1, hB.2.1, ?_⟩
  rcases hA.2.2 with hApos | hAneg <;> rcases hB.2.2 with hBpos | hBneg
  · exact Or.inl fun I J ↦ by
      rw [rectCompoundMatrix_mul, Matrix.mul_apply]
      exact Finset.sum_pos (fun γ _ ↦ mul_pos (hApos I γ) (hBpos γ J)) hne
  · exact Or.inr fun I J ↦ by
      rw [rectCompoundMatrix_mul, Matrix.mul_apply]
      exact sum_neg_of_neg hne fun γ _ ↦ mul_neg_of_pos_of_neg (hApos I γ) (hBneg γ J)
  · exact Or.inr fun I J ↦ by
      rw [rectCompoundMatrix_mul, Matrix.mul_apply]
      exact sum_neg_of_neg hne fun γ _ ↦ mul_neg_of_neg_of_pos (hAneg I γ) (hBpos γ J)
  · exact Or.inl fun I J ↦ by
      rw [rectCompoundMatrix_mul, Matrix.mul_apply]
      exact Finset.sum_pos (fun γ _ ↦ mul_pos_of_neg_of_neg (hAneg I γ) (hBneg γ J)) hne

private lemma orderEmbedding_fin_self_eq {k : ℕ} (f g : Fin k ↪o Fin k) : f = g :=
  (Finset.orderEmbOfFin_unique' (Finset.card_fin k) fun _ ↦ Finset.mem_univ _).trans
    (Finset.orderEmbOfFin_unique' (Finset.card_fin k) fun _ ↦ Finset.mem_univ _).symm

/-- Left multiplication by a square totally positive matrix `G` promotes any non-degenerate
`k`-sign consistent `n × k` matrix `W` (`W_{[k]} ≠ 0`) to strict `k`-sign consistency. -/
theorem IsTotallyPositive.isStrictlySignConsistent_mul_of_ne_zero {n k : ℕ}
    {G : Matrix (Fin n) (Fin n) R} {W : Matrix (Fin n) (Fin k) R}
    (hG : G.IsTotallyPositive) (hW : W.IsSignConsistent k) (hne : rectCompoundMatrix k W ≠ 0) :
    (G * W).IsStrictlySignConsistent k := by
  classical
  rw [isSignConsistent_def] at hW
  rw [isStrictlySignConsistent_def]
  have hex : ∃ (I₀ : Fin k ↪o Fin n) (J₀ : Fin k ↪o Fin k), rectCompoundMatrix k W I₀ J₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by ext I J; exact hall I J)
  obtain ⟨I₀, J₀, hI₀J₀⟩ := hex
  refine ⟨hW.1, hW.2.1, ?_⟩
  rcases hW.2.2 with hWpos | hWneg
  · refine Or.inl fun I J ↦ ?_
    rw [rectCompoundMatrix_mul, Matrix.mul_apply]
    have hJ : J₀ = J := orderEmbedding_fin_self_eq J₀ J
    have hpos_term : 0 < rectCompoundMatrix k G I I₀ * rectCompoundMatrix k W I₀ J :=
      mul_pos (by rw [rectCompoundMatrix_apply]; exact hG I.strictMono I₀.strictMono)
        (lt_of_le_of_ne (hWpos I₀ J) (Ne.symm (hJ ▸ hI₀J₀)))
    exact Finset.sum_pos' (fun γ _ ↦ mul_nonneg
      (by rw [rectCompoundMatrix_apply]; exact (hG I.strictMono γ.strictMono).le) (hWpos γ J))
      ⟨I₀, Finset.mem_univ I₀, hpos_term⟩
  · refine Or.inr fun I J ↦ ?_
    rw [rectCompoundMatrix_mul, Matrix.mul_apply]
    have hJ : J₀ = J := orderEmbedding_fin_self_eq J₀ J
    have hneg_term : rectCompoundMatrix k G I I₀ * rectCompoundMatrix k W I₀ J < 0 :=
      mul_neg_of_pos_of_neg (by rw [rectCompoundMatrix_apply]; exact hG I.strictMono I₀.strictMono)
        (lt_of_le_of_ne (hWneg I₀ J) (hJ ▸ hI₀J₀))
    exact sum_neg_of_nonpos_of_neg (fun γ _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (by rw [rectCompoundMatrix_apply]; exact (hG I.strictMono γ.strictMono).le) (hWneg γ J))
      (Finset.mem_univ I₀) hneg_term

end ProductSignConsistency

end CompoundClosureAndRank

/-! ### 3. Moore–Penrose pseudoinverse minors and sign consistency -/

section MoorePenroseSignConsistency

/-- For a full-column-rank real matrix `X : Matrix (Fin n) (Fin m) ℝ` and any row selector
`γ : Fin m → Fin n`,
`det (X.moorePenroseInverse.submatrix id γ) = det (X.submatrix γ id) / det (Xᵀ * X)`. -/
theorem det_moorePenroseInverse_submatrix_eq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hrk : X.rank = m) (γ : Fin m → Fin n) :
    (X.moorePenroseInverse.submatrix id γ).det = (X.submatrix γ id).det / (Xᵀ * X).det := by
  have hpos :=
    PaperLib.Matrix.det_transpose_mul_self_pos_of_rank_eq (X := X) (by simpa using hrk)
  have hunit : IsUnit (Xᴴ * X) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isUnit_iff_isUnit_det]
    exact hpos.ne'.isUnit
  have hpinv : X.moorePenroseInverse = (Xᵀ * X)⁻¹ * Xᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      X.moorePenroseInverse_eq_inv_mul_conjTranspose hunit
  have hsub : X.moorePenroseInverse.submatrix id γ = (Xᵀ * X)⁻¹ * (X.submatrix γ id)ᵀ := by
    rw [hpinv]; ext i j; simp [Matrix.mul_apply]
  rw [hsub, det_mul, det_nonsing_inv, det_transpose, Ring.inverse_eq_inv', inv_mul_eq_div]

/-- Entrywise formula for `rectCompoundMatrix m X.moorePenroseInverse` in terms of
`rectCompoundMatrix m X`. -/
theorem rectCompoundMatrix_moorePenroseInverse_apply {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hrk : X.rank = m) (J : Fin m ↪o Fin n) :
    rectCompoundMatrix m X.moorePenroseInverse (OrderIso.refl (Fin m)).toOrderEmbedding J =
      rectCompoundMatrix m X J (OrderIso.refl (Fin m)).toOrderEmbedding / (Xᵀ * X).det := by
  rw [rectCompoundMatrix_apply, rectCompoundMatrix_apply]
  exact det_moorePenroseInverse_submatrix_eq X hrk J

/-- Sign-matching equivalence (`≥ 0`) between `X.moorePenroseInverse` and `X`. -/
theorem forall_nonneg_rectCompoundMatrix_moorePenroseInverse_iff {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (hrk : X.rank = m) :
    (∀ J : Fin m ↪o Fin n,
        0 ≤ rectCompoundMatrix m X.moorePenroseInverse
          (OrderIso.refl (Fin m)).toOrderEmbedding J) ↔
      ∀ I : Fin m ↪o Fin n,
        0 ≤ rectCompoundMatrix m X I (OrderIso.refl (Fin m)).toOrderEmbedding := by
  have hpos :=
    PaperLib.Matrix.det_transpose_mul_self_pos_of_rank_eq (X := X) (by simpa using hrk)
  simp only [rectCompoundMatrix_moorePenroseInverse_apply X hrk, div_nonneg_iff]
  exact ⟨fun h I ↦ (h I).elim And.left fun ⟨_, h2⟩ ↦ (not_le_of_gt hpos h2).elim,
    fun h J ↦ Or.inl ⟨h J, hpos.le⟩⟩

/-- Sign-matching equivalence (`≤ 0`) between `X.moorePenroseInverse` and `X`. -/
theorem forall_nonpos_rectCompoundMatrix_moorePenroseInverse_iff {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (hrk : X.rank = m) :
    (∀ J : Fin m ↪o Fin n,
        rectCompoundMatrix m X.moorePenroseInverse
          (OrderIso.refl (Fin m)).toOrderEmbedding J ≤ 0) ↔
      ∀ I : Fin m ↪o Fin n,
        rectCompoundMatrix m X I (OrderIso.refl (Fin m)).toOrderEmbedding ≤ 0 := by
  have hpos :=
    PaperLib.Matrix.det_transpose_mul_self_pos_of_rank_eq (X := X) (by simpa using hrk)
  simp only [rectCompoundMatrix_moorePenroseInverse_apply X hrk, div_nonpos_iff]
  exact ⟨fun h I ↦ (h I).elim (fun ⟨_, h2⟩ ↦ (not_le_of_gt hpos h2).elim) And.left,
    fun h J ↦ Or.inr ⟨h J, hpos.le⟩⟩

/-- Sign-matching equivalence (`> 0`) between `X.moorePenroseInverse` and `X`. -/
theorem forall_pos_rectCompoundMatrix_moorePenroseInverse_iff {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (hrk : X.rank = m) :
    (∀ J : Fin m ↪o Fin n,
        0 < rectCompoundMatrix m X.moorePenroseInverse
          (OrderIso.refl (Fin m)).toOrderEmbedding J) ↔
      ∀ I : Fin m ↪o Fin n,
        0 < rectCompoundMatrix m X I (OrderIso.refl (Fin m)).toOrderEmbedding := by
  have hpos :=
    PaperLib.Matrix.det_transpose_mul_self_pos_of_rank_eq (X := X) (by simpa using hrk)
  simp only [rectCompoundMatrix_moorePenroseInverse_apply X hrk, div_pos_iff]
  exact ⟨fun h I ↦ (h I).elim And.left fun ⟨_, h2⟩ ↦ (not_lt_of_gt hpos h2).elim,
    fun h J ↦ Or.inl ⟨h J, hpos⟩⟩

/-- Sign-matching equivalence (`< 0`) between `X.moorePenroseInverse` and `X`. -/
theorem forall_neg_rectCompoundMatrix_moorePenroseInverse_iff {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (hrk : X.rank = m) :
    (∀ J : Fin m ↪o Fin n,
        rectCompoundMatrix m X.moorePenroseInverse
          (OrderIso.refl (Fin m)).toOrderEmbedding J < 0) ↔
      ∀ I : Fin m ↪o Fin n,
        rectCompoundMatrix m X I (OrderIso.refl (Fin m)).toOrderEmbedding < 0 := by
  have hpos :=
    PaperLib.Matrix.det_transpose_mul_self_pos_of_rank_eq (X := X) (by simpa using hrk)
  simp only [rectCompoundMatrix_moorePenroseInverse_apply X hrk, div_neg_iff]
  exact ⟨fun h I ↦ (h I).elim (fun ⟨_, h2⟩ ↦ (not_lt_of_gt hpos h2).elim) And.left,
    fun h J ↦ Or.inr ⟨h J, hpos⟩⟩

/-- Moore–Penrose pseudoinverse duality for `m`-sign consistency:
`X.moorePenroseInverse ∈ SC_m ↔ X ∈ SC_m` when `X` has full column rank `m`. -/
theorem isSignConsistent_moorePenroseInverse_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hrk : X.rank = m) :
    X.moorePenroseInverse.IsSignConsistent m ↔ X.IsSignConsistent m := by
  have hm : m ≤ n := by simpa [hrk] using X.rank_le_height
  rw [isSignConsistent_fin_iff X.moorePenroseInverse (le_min le_rfl hm),
    isSignConsistent_fin_iff X (le_min hm le_rfl)]
  let e₀ : Fin m ↪o Fin m := (OrderIso.refl (Fin m)).toOrderEmbedding
  have hrow : ∀ {P : ℝ → Prop},
      (∀ (I : Fin m ↪o Fin m) (J : Fin m ↪o Fin n),
          P (rectCompoundMatrix m X.moorePenroseInverse I J)) ↔
      (∀ J : Fin m ↪o Fin n, P (rectCompoundMatrix m X.moorePenroseInverse e₀ J)) :=
    fun {P} ↦ ⟨fun h J ↦ h _ J, fun h I J ↦ orderEmbedding_fin_self_eq I e₀ ▸ h J⟩
  have hcol : ∀ {P : ℝ → Prop},
      (∀ (I : Fin m ↪o Fin n) (J : Fin m ↪o Fin m), P (rectCompoundMatrix m X I J)) ↔
      (∀ I : Fin m ↪o Fin n, P (rectCompoundMatrix m X I e₀)) :=
    fun {P} ↦ ⟨fun h I ↦ h I _, fun h I J ↦ orderEmbedding_fin_self_eq J e₀ ▸ h I⟩
  rw [hrow (P := (0 ≤ ·)), hrow (P := (· ≤ 0)), hcol (P := (0 ≤ ·)), hcol (P := (· ≤ 0))]
  exact or_congr (forall_nonneg_rectCompoundMatrix_moorePenroseInverse_iff X hrk)
    (forall_nonpos_rectCompoundMatrix_moorePenroseInverse_iff X hrk)

/-- Moore–Penrose pseudoinverse duality for strict `m`-sign consistency:
`X.moorePenroseInverse ∈ SSC_m ↔ X ∈ SSC_m` when `X` has full column rank `m`. -/
theorem isStrictlySignConsistent_moorePenroseInverse_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hrk : X.rank = m) :
    X.moorePenroseInverse.IsStrictlySignConsistent m ↔ X.IsStrictlySignConsistent m := by
  have hm : m ≤ n := by simpa [hrk] using X.rank_le_height
  rw [isStrictlySignConsistent_fin_iff X.moorePenroseInverse (le_min le_rfl hm),
    isStrictlySignConsistent_fin_iff X (le_min hm le_rfl)]
  let e₀ : Fin m ↪o Fin m := (OrderIso.refl (Fin m)).toOrderEmbedding
  have hrow : ∀ {P : ℝ → Prop},
      (∀ (I : Fin m ↪o Fin m) (J : Fin m ↪o Fin n),
          P (rectCompoundMatrix m X.moorePenroseInverse I J)) ↔
      (∀ J : Fin m ↪o Fin n, P (rectCompoundMatrix m X.moorePenroseInverse e₀ J)) :=
    fun {P} ↦ ⟨fun h J ↦ h _ J, fun h I J ↦ orderEmbedding_fin_self_eq I e₀ ▸ h J⟩
  have hcol : ∀ {P : ℝ → Prop},
      (∀ (I : Fin m ↪o Fin n) (J : Fin m ↪o Fin m), P (rectCompoundMatrix m X I J)) ↔
      (∀ I : Fin m ↪o Fin n, P (rectCompoundMatrix m X I e₀)) :=
    fun {P} ↦ ⟨fun h I ↦ h I _, fun h I J ↦ orderEmbedding_fin_self_eq J e₀ ▸ h I⟩
  rw [hrow (P := (0 < ·)), hrow (P := (· < 0)), hcol (P := (0 < ·)), hcol (P := (· < 0))]
  exact or_congr (forall_pos_rectCompoundMatrix_moorePenroseInverse_iff X hrk)
    (forall_neg_rectCompoundMatrix_moorePenroseInverse_iff X hrk)

end MoorePenroseSignConsistency

/-! ### 4. Karlin's consecutive-minor criteria -/

section KarlinConsecutiveMinors

private lemma det_appendSingleLastCol {R : Type*} [CommRing R] {t : ℕ}
    (C : Matrix (Fin (t + 1)) (Fin t) R) (p : Fin (t + 1)) :
    (Matrix.of fun i : Fin (t + 1) ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)).det =
      (-1 : R) ^ (p.val + t) * (C.submatrix p.succAbove id).det := by
  let M : Matrix (Fin (t + 1)) (Fin (t + 1)) R :=
    Matrix.of fun i ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)
  change M.det = _
  rw [Matrix.det_succ_column M (Fin.last t), Finset.sum_eq_single p]
  · have hsub : M.submatrix p.succAbove (Fin.last t).succAbove = C.submatrix p.succAbove id := by
      ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
    rw [hsub]; simp [M, Fin.snoc_last]
  · intro i _ hip; simp [M, Fin.snoc_last, hip]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private lemma submatrix_appendSingle_dropFirstCol {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (p : Fin (s + 3))
    (f : Fin (s + 2) → Fin (s + 3)) (q' : Fin (s + 2)) (hiff : ∀ i, f i = p ↔ i = q') :
    (Matrix.of fun i : Fin (s + 3) ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)).submatrix
        f (0 : Fin (s + 3)).succAbove =
      Matrix.of fun i : Fin (s + 2) ↦
        Fin.snoc ((B.submatrix f Fin.succ) i) (if i = q' then (1 : R) else 0) := by
  ext i j; simp only [submatrix_apply, Fin.zero_succAbove, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · have hlast : (Fin.last (s + 1)).succ = Fin.last (s + 2) := rfl
    rw [hlast, Fin.snoc_last, Fin.snoc_last]; simp [hiff]
  · have hcast : j'.castSucc.succ = j'.succ.castSucc := (Fin.succ_castSucc j').symm
    change Fin.snoc (α := fun _ ↦ R) (B (f i)) _ j'.castSucc.succ =
      Fin.snoc (α := fun _ ↦ R) (B.submatrix f Fin.succ i) _ j'.castSucc
    rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

private lemma three_term_identity_succ {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (q : Fin (s + 1)) :
    (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix q.castSucc.succ.succAbove id).det =
      (B.submatrix Fin.castSucc id).det *
          ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
        (B.submatrix Fin.succ id).det *
          ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
  let p : Fin (s + 3) := q.castSucc.succ
  let M : Matrix (Fin (s + 3)) (Fin (s + 3)) R :=
    Matrix.of fun i ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)
  have hDJ := Matrix.det_interiorCore_mul_det M
  have hcore : interiorCore M = B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ := by
    ext i j; simp only [interiorCore_apply, M, Matrix.of_apply, submatrix_apply]
    have hcast : j.castSucc.succ = j.succ.castSucc := (Fin.succ_castSucc j).symm
    change Fin.snoc (α := fun _ ↦ R) (B i.castSucc.succ) _ j.castSucc.succ = _
    rw [hcast, Fin.snoc_castSucc]
  have hdetM : M.det = (-1 : R) ^ (q.val + 1 + (s + 2)) * (B.submatrix p.succAbove id).det := by
    simpa [M, p] using det_appendSingleLastCol B p
  have hTL : M.submatrix (Fin.last (s + 2)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.castSucc id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBL : M.submatrix (0 : Fin (s + 3)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.succ id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBR : (M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.val + (s + 1)) *
        ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det := by
    rw [show M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.succ (0 : Fin (s + 3)).succAbove from rfl,
      submatrix_appendSingle_dropFirstCol B p Fin.succ q.castSucc (fun _ ↦ by simp [p])]
    simpa using det_appendSingleLastCol (B.submatrix Fin.succ Fin.succ) q.castSucc
  have hTR : (M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.val + 1 + (s + 1)) *
        ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
    rw [show M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.castSucc (0 : Fin (s + 3)).succAbove by
        ext i j; simp [Fin.succAbove_last],
      submatrix_appendSingle_dropFirstCol B p Fin.castSucc q.succ
        (fun _ ↦ by simp [p, Fin.ext_iff])]
    simpa using det_appendSingleLastCol (B.submatrix Fin.castSucc Fin.succ) q.succ
  rw [hcore, hdetM, hTL, hBL, hBR, hTR] at hDJ
  set σ : R := (-1 : R) ^ (q.val + (s + 1))
  have hσ_sq : σ * σ = 1 := by
    dsimp [σ]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h1 : (-1 : R) ^ (q.val + 1 + (s + 2)) = σ := by
    dsimp [σ]
    rw [show q.val + 1 + (s + 2) = q.val + (s + 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
  have h2 : (-1 : R) ^ (q.val + 1 + (s + 1)) = -σ := by
    dsimp [σ]
    rw [show q.val + 1 + (s + 1) = q.val + (s + 1) + 1 by omega, pow_add, pow_one, mul_neg_one]
  rw [h1, h2] at hDJ
  have hmul := congrArg (σ * ·) hDJ
  calc (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix p.succAbove id).det
      = (σ * σ) * _ := by rw [hσ_sq, one_mul]
    _ = σ * ((B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
          (σ * (B.submatrix p.succAbove id).det)) := by ring
    _ = σ * ((B.submatrix Fin.castSucc id).det *
          (σ * ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det) -
        (-σ * ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) *
          (B.submatrix Fin.succ id).det) := hmul
    _ = (σ * σ) * ((B.submatrix Fin.castSucc id).det *
            ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
          (B.submatrix Fin.succ id).det *
            ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) := by ring
    _ = _ := by rw [hσ_sq, one_mul]

private lemma fin_rev_succ {s : ℕ} (j : Fin (s + 1)) :
    Fin.rev (j.succ) = (Fin.rev j).castSucc := by
  ext; simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega

private lemma three_term_identity_castSucc {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (q : Fin (s + 1)) :
    (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.castSucc).det *
        (B.submatrix q.castSucc.succ.succAbove id).det =
      (B.submatrix Fin.castSucc id).det *
          ((B.submatrix Fin.succ Fin.castSucc).submatrix q.castSucc.succAbove id).det +
        (B.submatrix Fin.succ id).det *
          ((B.submatrix Fin.castSucc Fin.castSucc).submatrix q.succ.succAbove id).det := by
  let B' : Matrix (Fin (s + 3)) (Fin (s + 2)) R := B.submatrix id Fin.rev
  have hid := three_term_identity_succ B' q
  have hrev1 (f : Fin (s + 1) → Fin (s + 3)) :
      B'.submatrix f Fin.succ = (B.submatrix f Fin.castSucc).submatrix id Fin.revPerm := by
    ext i j; simp [B', fin_rev_succ]
  have hrev2 (g : Fin (s + 2) → Fin (s + 3)) :
      B'.submatrix g id = (B.submatrix g id).submatrix id Fin.revPerm := by ext i j; simp [B']
  have hrev3 (g : Fin (s + 1) → Fin (s + 2)) (f : Fin (s + 2) → Fin (s + 3)) :
      (B'.submatrix f Fin.succ).submatrix g id =
        ((B.submatrix f Fin.castSucc).submatrix g id).submatrix id Fin.revPerm := by
    ext i j; simp [B', fin_rev_succ]
  rw [hrev1, hrev2, hrev2, hrev2, hrev3, hrev3] at hid
  simp only [det_permute'] at hid
  let u₁ : ℤˣ := Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (s + 1)))
  let u₂ : ℤˣ := Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (s + 2)))
  let c₁ : R := (u₁ : ℤ)
  let c₂ : R := (u₂ : ℤ)
  have hc₁ : c₁ * c₁ = 1 := by dsimp [c₁]; rcases Int.units_eq_one_or u₁ with h | h <;> simp [h]
  have hc₂ : c₂ * c₂ = 1 := by dsimp [c₂]; rcases Int.units_eq_one_or u₂ with h | h <;> simp [h]
  change (c₁ * _) * (c₂ * _) = (c₂ * _) * (c₁ * _) + (c₂ * _) * (c₁ * _) at hid
  let rhs : R :=
    (B.submatrix Fin.castSucc id).det *
        ((B.submatrix Fin.succ Fin.castSucc).submatrix q.castSucc.succAbove id).det +
      (B.submatrix Fin.succ id).det *
        ((B.submatrix Fin.castSucc Fin.castSucc).submatrix q.succ.succAbove id).det
  calc (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.castSucc).det *
        (B.submatrix q.castSucc.succ.succAbove id).det
      = (c₁ * c₁) * (c₂ * c₂) * _ := by rw [hc₁, hc₂, one_mul, one_mul]
    _ = c₁ * c₂ * ((c₁ * (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.castSucc).det) *
          (c₂ * (B.submatrix q.castSucc.succ.succAbove id).det)) := by ring
    _ = c₁ * c₂ * ((c₂ * (B.submatrix Fin.castSucc id).det) *
            (c₁ * ((B.submatrix Fin.succ Fin.castSucc).submatrix q.castSucc.succAbove id).det) +
          (c₂ * (B.submatrix Fin.succ id).det) * (c₁ *
            ((B.submatrix Fin.castSucc Fin.castSucc).submatrix q.succ.succAbove id).det)) := by
        rw [hid]
    _ = (c₁ * c₁) * (c₂ * c₂) * rhs := by dsimp [rhs]; ring
    _ = rhs := by rw [hc₁, hc₂, one_mul, one_mul]

private lemma strictMono_fin_step_le {m k : ℕ} {f : Fin (k + 1) → Fin m} (hf : StrictMono f)
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k) : (f ⟨a, by omega⟩).val + (b - a) ≤
        (f ⟨b, by omega⟩).val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have hlt := hf (show (⟨a + d, by omega⟩ : Fin (k + 1)) < ⟨a + (d + 1), by omega⟩ by
      change a + d < a + (d + 1); omega)
    exact Nat.le_trans (Nat.succ_le_succ h1) hlt

private lemma exists_insert_strictMono {m s : ℕ} {rows : Fin (s + 2) → Fin m}
    (hrows : StrictMono rows) (hspan : s + 1 < (rows (Fin.last (s + 1))).val - (rows 0).val) :
    ∃ (rows' : Fin (s + 3) → Fin m) (q : Fin (s + 1)),
      StrictMono rows' ∧ rows' 0 = rows 0 ∧
      rows' (Fin.last (s + 2)) = rows (Fin.last (s + 1)) ∧
      rows' ∘ q.castSucc.succ.succAbove = rows := by
  have hgap : ∃ a : Fin (s + 1), (rows a.castSucc).val + 1 < (rows a.succ).val := by
    by_contra hall; push Not at hall
    have hle : ∀ t : ℕ, (ht : t ≤ s + 1) → (rows ⟨t, by omega⟩).val ≤ (rows 0).val + t := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have hstep := hall ⟨t, by omega⟩; have hprev := ih (by omega)
        change (rows ⟨t + 1, by omega⟩).val ≤ (rows ⟨t, by omega⟩).val + 1 at hstep; omega
    have hlast := hle (s + 1) le_rfl
    change (rows (Fin.last (s + 1))).val ≤ (rows 0).val + (s + 1) at hlast; omega
  obtain ⟨q, hq⟩ := hgap
  let rows' : Fin (s + 3) → Fin m := fun i ↦
    if hlt : i.val < q.val + 1 then rows ⟨i.val, by omega⟩
    else if heq : i.val = q.val + 1 then ⟨(rows q.castSucc).val + 1, by omega⟩
    else rows ⟨i.val - 1, by omega⟩
  have hmono : StrictMono rows' := fun i j hij ↦ by
    have hval : i.val < j.val := hij
    simp only [rows']
    split_ifs with hi1 hj1 hj2 hi2 hj3 hj4
    · exact hrows (show (⟨i.val, _⟩ : Fin (s + 2)) < ⟨j.val, _⟩ from hval)
    · have : (rows ⟨i.val, by omega⟩).val ≤ (rows q.castSucc).val :=
        hrows.monotone (Nat.le_of_lt_succ hi1)
      change (rows ⟨i.val, by omega⟩).val < (rows q.castSucc).val + 1; omega
    · exact hrows (show (⟨i.val, _⟩ : Fin (s +
        2)) < ⟨j.val - 1, _⟩ by change i.val < j.val - 1; omega)
    · omega
    · omega
    · have := hrows.monotone (show q.succ ≤ (⟨j.val - 1, by omega⟩ : Fin (s + 2)) by
        change q.val + 1 ≤ j.val - 1; omega)
      change (rows q.castSucc).val + 1 < (rows ⟨j.val - 1, by omega⟩).val; omega
    · omega
    · omega
    · exact hrows (show (⟨i.val - 1, _⟩ : Fin (s + 2)) < ⟨j.val - 1, _⟩ by
        change i.val - 1 < j.val - 1; omega)
  refine ⟨rows', q, hmono, by simp [rows'], ?_, ?_⟩
  · simp only [rows', Fin.val_last]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
  · ext i; simp only [Function.comp_apply, rows']
    by_cases hlt : i.castSucc < q.castSucc.succ
    · have hval : i.val < q.val + 1 := hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp [hval]
    · have hge : q.castSucc.succ ≤ i.castSucc := not_lt.mp hlt
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have hval : q.val + 1 ≤ i.val := hge
      rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega)]; simp

private lemma span_castSucc_lt {m s : ℕ} {rows : Fin (s + 2) → Fin m}
    {rows' : Fin (s + 3) → Fin m} (hrows' : StrictMono rows')
    (h0' : rows' 0 = rows 0) (hlast' : rows' (Fin.last (s + 2)) = rows (Fin.last (s + 1))) :
    ((rows' ∘ Fin.castSucc) (Fin.last (s + 1))).val - ((rows' ∘ Fin.castSucc) 0).val <
      (rows (Fin.last (s + 1))).val - (rows 0).val := by
  have hlt_last : (rows' (Fin.last (s + 1)).castSucc).val < (rows (Fin.last (s + 1))).val := by
    rw [← hlast']; exact hrows' (show (Fin.last (s + 1)).castSucc < Fin.last (s + 2) by
      change s + 1 < s + 2; omega)
  have hle0 : (rows 0).val ≤ (rows' (Fin.last (s + 1)).castSucc).val := by
    rw [← h0']; exact hrows'.monotone (Fin.zero_le _)
  change (rows' (Fin.last (s + 1)).castSucc).val - (rows' 0).val < _
  rw [h0']; omega

private lemma span_succ_lt {m s : ℕ} {rows : Fin (s + 2) → Fin m}
    {rows' : Fin (s + 3) → Fin m} (hrows' : StrictMono rows')
    (h0' : rows' 0 = rows 0) (hlast' : rows' (Fin.last (s + 2)) = rows (Fin.last (s + 1))) :
    ((rows' ∘ Fin.succ) (Fin.last (s + 1))).val - ((rows' ∘ Fin.succ) 0).val <
      (rows (Fin.last (s + 1))).val - (rows 0).val := by
  have hgt0 : (rows 0).val < (rows' (0 : Fin (s + 2)).succ).val := by
    rw [← h0']; exact hrows' (Fin.succ_pos 0)
  have hle_last : (rows' (0 : Fin (s + 2)).succ).val ≤ (rows (Fin.last (s + 1))).val := by
    rw [← hlast']; exact hrows'.monotone (Fin.le_last _)
  change (rows' (Fin.last (s + 2))).val - (rows' (0 : Fin (s + 2)).succ).val < _
  rw [hlast']; omega

private lemma contiguous_eq_of_span_eq {m s : ℕ} {rows : Fin (s + 2) → Fin m}
    (hrows : StrictMono rows) (hle : ¬ s + 1 < (rows (Fin.last (s + 1))).val - (rows 0).val) :
    (rows 0).val + (s + 2) ≤ m ∧ ∀ a : Fin (s + 2), (rows a).val = (rows 0).val + a.val := by
  have hge : s + 1 ≤ (rows (Fin.last (s + 1))).val - (rows 0).val := by
    have hstep := strictMono_fin_step_le hrows (Nat.zero_le (s + 1)) le_rfl
    change (rows 0).val + (s + 1 - 0) ≤ (rows (Fin.last (s + 1))).val at hstep; omega
  have hrows_eq : ∀ a : Fin (s + 2), (rows a).val = (rows 0).val + a.val := fun a ↦ by
    have h1 := strictMono_fin_step_le hrows (Nat.zero_le a.val) (by omega)
    have h2 := strictMono_fin_step_le hrows (show a.val ≤ s + 1 by omega) le_rfl
    change (rows 0).val + (a.val - 0) ≤ (rows a).val at h1
    change (rows a).val + (s + 1 - a.val) ≤ (rows (Fin.last (s + 1))).val at h2; omega
  have hi : (rows 0).val + (s + 2) ≤ m := by
    have hlast := hrows_eq (Fin.last (s + 1))
    have hlt := (rows (Fin.last (s + 1))).isLt
    simp only [Fin.val_last] at hlast; omega
  exact ⟨hi, hrows_eq⟩

private lemma fekete_rows_step_nonneg {m n s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hsmall : ∀ ⦃rows : Fin (s + 1) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 1) ≤ n),
      StrictMono rows → 0 < (A.submatrix rows (fun b : Fin (s + 1) ↦ ⟨j₀ + b.val, by omega⟩)).det)
    (hcontig : ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + (s + 2) ≤ m) (hj : j₀ + (s + 2) ≤ n),
      0 ≤ (A.contiguousSubmatrix (s + 2) hi hj).det) :
    ∀ ⦃rows : Fin (s + 2) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n),
      StrictMono rows →
        0 ≤ (A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩)).det := by
  have haux : ∀ (d : ℕ) ⦃rows : Fin (s + 2) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n),
      StrictMono rows → (rows (Fin.last (s + 1))).val - (rows 0).val = d →
      0 ≤ (A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩)).det := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro rows j₀ hj hrows hspan
      by_cases hgt : s + 1 < (rows (Fin.last (s + 1))).val - (rows 0).val
      · obtain ⟨rows', q, hrows', h0', hlast', hcomp⟩ := exists_insert_strictMono hrows hgt
        let cols : Fin (s + 2) → Fin n := fun b ↦ ⟨j₀ + b.val, by omega⟩
        let B : Matrix (Fin (s + 3)) (Fin (s + 2)) ℝ := A.submatrix rows' cols
        have hid := three_term_identity_succ B q
        have hLHS2 : B.submatrix q.castSucc.succ.succAbove id = A.submatrix rows cols := by
          ext i j; simp only [B, submatrix_apply, id_eq]
          rw [← Function.comp_apply (f := rows'), hcomp]
        have hsmall_B (f : Fin (s + 1) → Fin (s + 3)) (hf : StrictMono f) :
            0 < (B.submatrix f Fin.succ).det := by
          have hsub : B.submatrix f Fin.succ =
              A.submatrix (rows' ∘ f) (fun b : Fin (s + 1) ↦ ⟨(j₀ + 1) + b.val, by omega⟩) := by
            ext i j; simp only [B, submatrix_apply, Function.comp_apply, cols]
            congr 1; ext; simp; omega
          rw [hsub]; exact hsmall (by omega) (hrows'.comp hf)
        have hcore := hsmall_B _ (Fin.strictMono_succ.comp Fin.strictMono_castSucc)
        have hBR := hsmall_B _ (Fin.strictMono_succ.comp q.castSucc.strictMono_succAbove)
        have hTR := hsmall_B _ (Fin.strictMono_castSucc.comp q.succ.strictMono_succAbove)
        have hTL := ih _ (hspan ▸ span_castSucc_lt hrows' h0' hlast') hj
          (hrows'.comp Fin.strictMono_castSucc) rfl
        have hBL := ih _ (hspan ▸ span_succ_lt hrows' h0' hlast') hj
          (hrows'.comp Fin.strictMono_succ) rfl
        rw [hLHS2] at hid
        exact nonneg_of_mul_nonneg_right
          (hid ▸ add_nonneg (mul_nonneg hTL hBR.le) (mul_nonneg hBL hTR.le)) hcore
      · obtain ⟨hi, hrows_eq⟩ := contiguous_eq_of_span_eq hrows hgt
        have hmat : A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩) =
            A.contiguousSubmatrix (s + 2) hi hj := by
          ext a b; simp only [submatrix_apply, contiguousSubmatrix_apply]
          congr 1; ext; exact hrows_eq a
        rw [hmat]; exact hcontig hi hj
  exact fun _ _ hj hrows ↦ haux _ hj hrows rfl

/-- **Karlin's consecutive-minor criterion for order-`k` total nonnegativity**: if `1 ≤ k` and
`A` is totally positive of order `k - 1`, then `A` is totally nonnegative of order `k` if and
only if all contiguous `k × k` minors of `A` are nonnegative. -/
theorem isTotallyNonnegOfOrder_iff_contiguous_of_isTotallyPositiveOfOrder_pred {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk : 1 ≤ k) (hTP : A.IsTotallyPositiveOfOrder (k - 1)) :
    A.IsTotallyNonnegOfOrder k ↔
      ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + k ≤ m) (hj : j₀ + k ≤ n),
        0 ≤ (A.contiguousSubmatrix k hi hj).det := by
  constructor
  · intro hTN i₀ j₀ hi hj
    rw [contiguousSubmatrix_def]
    exact hTN le_rfl (fun a b hab ↦ by change i₀ + a.val < i₀ + b.val; omega)
      (fun a b hab ↦ by change j₀ + a.val < j₀ + b.val; omega)
  · intro hcontig j hj rows cols hrows hcols
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact (hTP (by omega) hrows hcols).le
    · rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · have hj1 : j = 1 := by omega
        subst hj1
        have hi : (rows 0).val + 1 ≤ m := by omega
        have hj' : (cols 0).val + 1 ≤ n := by omega
        have hmat : A.submatrix rows cols = A.contiguousSubmatrix 1 hi hj' := by
          ext a b; fin_cases a; fin_cases b; simp [contiguousSubmatrix_apply]
        rw [hmat]; exact hcontig hi hj'
      · obtain ⟨s, rfl⟩ : ∃ s, j = s + 2 := ⟨j - 2, by omega⟩
        have hTP' : A.IsTotallyPositiveOfOrder (s + 1) := by simpa using hTP
        have hstep1 := fekete_rows_step_nonneg
          (fun _ j₀ _ hr' ↦ hTP' le_rfl hr' fun a b hab ↦ by
            change j₀ + a.val < j₀ + b.val; omega)
          (fun _ _ hi hj' ↦ hcontig hi hj')
        let B : Matrix (Fin n) (Fin (s + 2)) ℝ := (A.submatrix rows id)ᵀ
        have hB_small : ∀ ⦃c' : Fin (s + 1) → Fin n⦄ ⦃i₀ : ℕ⦄ (hi : i₀ + (s + 1) ≤ s + 2),
            StrictMono c' →
            0 < (B.submatrix c' (fun b : Fin (s + 1) ↦ ⟨i₀ + b.val, by omega⟩)).det := by
          intro c' i₀ hi hc'; rw [← det_transpose]
          have hsub : (B.submatrix c' (fun b : Fin (s + 1) ↦ ⟨i₀ + b.val, by omega⟩))ᵀ =
              A.submatrix (fun b : Fin (s + 1) ↦ rows ⟨i₀ + b.val, by omega⟩) c' := by
            ext a b; simp [B]
          rw [hsub]
          exact hTP' le_rfl (hrows.comp fun a b hab ↦ by change i₀ + a.val < i₀ + b.val; omega) hc'
        have hB_contig : ∀ ⦃j₀ i₀ : ℕ⦄ (hj' : j₀ + (s + 2) ≤ n) (hi : i₀ + (s + 2) ≤ s + 2),
            0 ≤ (B.contiguousSubmatrix (s + 2) hj' hi).det := by
          intro j₀ i₀ hj' hi; have hi0 : i₀ = 0 := by omega
          subst hi0; rw [← det_transpose]
          have hsub : (B.contiguousSubmatrix (s + 2) hj' hi)ᵀ =
              A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩) := by
            ext a b; simp [B, contiguousSubmatrix_apply]
          rw [hsub]; exact hstep1 hj' hrows
        have hres := fekete_rows_step_nonneg hB_small hB_contig (rows := cols) (j₀ := 0)
          (by omega) hcols
        rw [← det_transpose] at hres
        have hsub : (B.submatrix cols (fun b : Fin (s + 2) ↦ ⟨0 + b.val, by omega⟩))ᵀ =
            A.submatrix rows cols := by ext a b; simp [B]
        rwa [hsub] at hres

private lemma karlin_leading_rows_step_aux {n m s : ℕ} (hs : s + 2 ≤ m)
    {Y : Matrix (Fin n) (Fin m) ℝ} (P : ℝ → Prop)
    (hP_add : ∀ {x y : ℝ}, P x → P y → P (x + y))
    (hP_mul : ∀ {x y : ℝ}, P x → 0 < y → P (x * y))
    (hP_cancel : ∀ {c x : ℝ}, 0 < c → P (c * x) → P x)
    (hsmall : ∀ ⦃rows : Fin (s + 1) → Fin n⦄, StrictMono rows →
      0 < (Y.submatrix rows (fun b : Fin (s + 1) ↦ ⟨b.val, by omega⟩)).det)
    (hcontig : ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + (s + 2) ≤ n),
      P (Y.contiguousSubmatrix (s + 2) hi (by omega : 0 + (s + 2) ≤ m)).det) :
    ∀ ⦃rows : Fin (s + 2) → Fin n⦄, StrictMono rows →
      P (Y.submatrix rows (fun b : Fin (s + 2) ↦ ⟨b.val, by omega⟩)).det := by
  have haux : ∀ (d : ℕ) ⦃rows : Fin (s + 2) → Fin n⦄, StrictMono rows →
      (rows (Fin.last (s + 1))).val - (rows 0).val = d →
      P (Y.submatrix rows (fun b : Fin (s + 2) ↦ ⟨b.val, by omega⟩)).det := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro rows hrows hspan
      by_cases hgt : s + 1 < (rows (Fin.last (s + 1))).val - (rows 0).val
      · obtain ⟨rows', q, hrows', h0', hlast', hcomp⟩ := exists_insert_strictMono hrows hgt
        let cols : Fin (s + 2) → Fin m := fun b ↦ ⟨b.val, by omega⟩
        let B : Matrix (Fin (s + 3)) (Fin (s + 2)) ℝ := Y.submatrix rows' cols
        have hid := three_term_identity_castSucc B q
        have hLHS2 : B.submatrix q.castSucc.succ.succAbove id = Y.submatrix rows cols := by
          ext i j; simp only [B, submatrix_apply, id_eq]
          rw [← Function.comp_apply (f := rows'), hcomp]
        have hsmall_B (f : Fin (s + 1) → Fin (s + 3)) (hf : StrictMono f) :
            0 < (B.submatrix f Fin.castSucc).det :=
          hsmall (hrows'.comp hf)
        have hcore := hsmall_B _ (Fin.strictMono_succ.comp Fin.strictMono_castSucc)
        have hBR := hsmall_B _ (Fin.strictMono_succ.comp q.castSucc.strictMono_succAbove)
        have hTR := hsmall_B _ (Fin.strictMono_castSucc.comp q.succ.strictMono_succAbove)
        have hTL := ih _ (hspan ▸ span_castSucc_lt hrows' h0' hlast')
          (hrows'.comp Fin.strictMono_castSucc) rfl
        have hBL := ih _ (hspan ▸ span_succ_lt hrows' h0' hlast')
          (hrows'.comp Fin.strictMono_succ) rfl
        rw [hLHS2] at hid
        exact hP_cancel hcore (hid ▸ hP_add (hP_mul hTL hBR) (hP_mul hBL hTR))
      · obtain ⟨hi, hrows_eq⟩ := contiguous_eq_of_span_eq hrows hgt
        have hmat : Y.submatrix rows (fun b : Fin (s + 2) ↦ ⟨b.val, by omega⟩) =
            Y.contiguousSubmatrix (s + 2) hi (by omega : 0 + (s + 2) ≤ m) := by
          ext a b; simp only [submatrix_apply, contiguousSubmatrix_apply]
          congr 1 <;> ext <;> [exact hrows_eq a; simp]
        rw [hmat]; exact hcontig hi
  exact fun _ hrows ↦ haux _ hrows rfl

private lemma karlin_normalized_step {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hlow : ∀ (s : ℕ), 1 ≤ s → (hs : s < m) →
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det) ∨
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det < 0))
    (P : ℝ → Prop)
    (hP_add : ∀ {x y : ℝ}, P x → P y → P (x + y))
    (hP_mul : ∀ {x y : ℝ}, P x → 0 < y → P (x * y))
    (hP_cancel : ∀ {c x : ℝ}, 0 < c → P (c * x) → P x)
    (htop : ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
      P (ε * (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det)) :
    ∀ γ : Fin m ↪o Fin n, P (ε * (X.submatrix γ id).det) := by
  classical
  intro γ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [det_isEmpty] using htop (i₀ := 0) (by omega)
  let eps : ℕ → ℝ := fun s ↦
    if hs0 : s = 0 then 1
    else if hsm : s < m then
      if ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
          0 < (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det then 1 else -1
    else ε
  have heps_sq : ∀ s, eps s * eps s = 1 := fun s ↦ by
    dsimp [eps]
    split_ifs <;> [norm_num; norm_num; norm_num; rcases hε with rfl | rfl <;> norm_num]
  let d : Fin m → ℝ := fun j ↦ eps j.val * eps (j.val + 1)
  let Y : Matrix (Fin n) (Fin m) ℝ := X * diagonal d
  have hprod_d : ∀ s (hs : s ≤ m), ∏ a : Fin s, d ⟨a.val, by omega⟩ = eps s := by
    intro s hs; induction s with
    | zero => simp [eps]
    | succ s ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      dsimp [d]; rw [← mul_assoc, heps_sq s, one_mul]
  have hY_minor : ∀ s (hs : s ≤ m) (rows : Fin s → Fin n),
      (Y.submatrix rows (fun a : Fin s ↦ ⟨a.val, by omega⟩)).det =
        eps s * (X.submatrix rows (fun a : Fin s ↦ ⟨a.val, by omega⟩)).det := by
    intro s hs rows
    have hmat : Y.submatrix rows (fun a : Fin s ↦ ⟨a.val, by omega⟩) =
        X.submatrix rows (fun a : Fin s ↦ ⟨a.val, by omega⟩) *
          diagonal (fun a : Fin s ↦ d ⟨a.val, by omega⟩) := by
      ext i j; simp [Y, Matrix.mul_diagonal]
    rw [hmat, det_mul, det_diagonal, hprod_d s hs, mul_comm]
  have hY_contig : ∀ s (hs1 : 1 ≤ s) (hs2 : s < m) {i₀ : ℕ} (hi : i₀ + s ≤ n),
      0 < (Y.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det := by
    intro s hs1 hs2 i₀ hi
    rw [contiguousSubmatrix_def, show (fun b : Fin s ↦ (⟨0 + b.val, by omega⟩ : Fin m)) =
        fun b ↦ ⟨b.val, by omega⟩ by ext b; simp, hY_minor s hs2.le]
    have hsubX : X.submatrix (fun a : Fin s ↦ ⟨i₀ + a.val, by omega⟩)
        (fun b : Fin s ↦ ⟨b.val, by omega⟩) =
        X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m) := by
      ext a b; simp [contiguousSubmatrix_apply]
    rw [hsubX]
    have hs0 : s ≠ 0 := by omega
    dsimp [eps]
    simp only [hs0, ↓reduceIte, hs2, ↓reduceDIte]
    split_ifs with hpos
    · simpa using hpos hi
    · rcases hlow s hs1 hs2 with hpos' | hneg'
      · exact (hpos hpos').elim
      · linarith [hneg' hi]
  have hY_low : ∀ s, 1 ≤ s → (hs : s < m) → ∀ ⦃rows : Fin s → Fin n⦄, StrictMono rows →
      0 < (Y.submatrix rows (fun a : Fin s ↦ ⟨a.val, by omega⟩)).det := by
    intro s hs1 hs2; induction s with
    | zero => omega
    | succ s ih =>
      rcases s with _ | t
      · intro rows _
        have hi : (rows 0).val + 1 ≤ n := by omega
        have hmat : Y.submatrix rows (fun a : Fin 1 ↦ ⟨a.val, by omega⟩) =
            Y.contiguousSubmatrix 1 hi (by omega : 0 + 1 ≤ m) := by
          ext a b; fin_cases a; fin_cases b; simp [contiguousSubmatrix_apply]
        rw [hmat]; exact hY_contig 1 le_rfl hs2 hi
      · exact karlin_leading_rows_step_aux hs2.le (0 < ·) add_pos mul_pos
          (fun hc h ↦ pos_of_mul_pos_right h hc.le) (ih (by omega) (by omega))
          (fun i₀ hi ↦ hY_contig (t + 2) (by omega) hs2 hi)
  have hY_top : P (Y.submatrix γ (fun a : Fin m ↦ ⟨a.val, by omega⟩)).det := by
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have hm1 : m = 1 := by omega
      subst hm1
      have hi : (γ 0).val + 1 ≤ n := by omega
      have hmat : Y.submatrix γ (fun a : Fin 1 ↦ ⟨a.val, by omega⟩) =
          Y.contiguousSubmatrix 1 hi (by omega : 0 + 1 ≤ 1) := by
        ext a b; fin_cases a; fin_cases b; simp [contiguousSubmatrix_apply]
      rw [hmat, contiguousSubmatrix_def,
        show (fun b : Fin 1 ↦ (⟨0 + b.val, by omega⟩ : Fin 1)) = fun b ↦ ⟨b.val, by omega⟩ by
          ext b; simp,
        hY_minor 1 le_rfl, show eps 1 = ε from rfl]
      have hsubX : X.submatrix (fun a : Fin 1 ↦ ⟨(γ 0).val + a.val, by omega⟩)
          (fun b : Fin 1 ↦ ⟨b.val, by omega⟩) =
          X.contiguousSubmatrix 1 hi (by omega : 0 + 1 ≤ 1) := by
        ext a b; simp [contiguousSubmatrix_apply]
      rw [hsubX]; exact htop hi
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
      refine karlin_leading_rows_step_aux le_rfl P hP_add hP_mul hP_cancel
        (hY_low (t + 1) (by omega) (by omega)) (fun i₀ hi ↦ ?_) γ.strictMono
      rw [contiguousSubmatrix_def,
        show (fun b : Fin (t + 2) ↦ (⟨0 + b.val, by omega⟩ : Fin (t + 2))) =
          fun b ↦ ⟨b.val, by omega⟩ by ext b; simp,
        hY_minor (t + 2) le_rfl]
      have hsubX : X.submatrix (fun a : Fin (t + 2) ↦ ⟨i₀ + a.val, by omega⟩)
          (fun b : Fin (t + 2) ↦ ⟨b.val, by omega⟩) =
          X.contiguousSubmatrix (t + 2) hi (by omega : 0 + (t + 2) ≤ t + 2) := by
        ext a b; simp [contiguousSubmatrix_apply]
      rw [show eps (t + 2) = ε by dsimp [eps]; simp, hsubX]; exact htop hi
  have hm0 : m ≠ 0 := by omega
  have heps_m : eps m = ε := by dsimp [eps]; simp [hm0]
  rwa [hY_minor m le_rfl, heps_m, show (fun a : Fin m ↦ (⟨a.val, by omega⟩ : Fin m)) = id from rfl]
    at hY_top

/-- Signed-minor preservation (strict positivity) under Karlin's lower leading-minor
sign-consistency hypothesis. -/
theorem mul_det_submatrix_pos_of_leading_contiguous {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hlow : ∀ (s : ℕ), 1 ≤ s → (hs : s < m) →
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det) ∨
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det < 0))
    (htop : ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
      0 < ε * (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det) :
    ∀ γ : Fin m ↪o Fin n, 0 < ε * (X.submatrix γ id).det :=
  karlin_normalized_step X ε hε hlow (0 < ·) add_pos mul_pos
    (fun hc h ↦ pos_of_mul_pos_right h hc.le) htop

/-- Signed-minor preservation (nonnegativity) under Karlin's lower leading-minor
sign-consistency hypothesis. -/
theorem mul_det_submatrix_nonneg_of_leading_contiguous {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hlow : ∀ (s : ℕ), 1 ≤ s → (hs : s < m) →
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det) ∨
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det < 0))
    (htop : ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
      0 ≤ ε * (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det) :
    ∀ γ : Fin m ↪o Fin n, 0 ≤ ε * (X.submatrix γ id).det :=
  karlin_normalized_step X ε hε hlow (0 ≤ ·) add_nonneg
    (fun hx hy ↦ mul_nonneg hx hy.le) (fun hc h ↦ nonneg_of_mul_nonneg_right h hc) htop

private lemma rectCompoundMatrix_contiguous {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    {i₀ : ℕ} (hi : i₀ + m ≤ n) :
    rectCompoundMatrix m X (OrderEmbedding.ofStrictMono (fun a ↦ ⟨i₀ + a.val, by omega⟩)
      fun a b hab ↦ by change i₀ + a.val < i₀ + b.val; omega)
      (OrderIso.refl (Fin m)).toOrderEmbedding =
      (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det := by
  rw [rectCompoundMatrix_apply, contiguousSubmatrix_def]; congr 2; ext b; simp

/-- **Karlin's consecutive-minor criterion for strict sign consistency**: for a tall matrix
`X : Matrix (Fin n) (Fin m) ℝ` (`m ≤ n`) whose leading `s`-column contiguous minors (`1 ≤ s < m`)
have fixed strict signs, `X ∈ SSC_m` if and only if all contiguous `m × m` minors of `X` share a
strict sign. -/
theorem isStrictlySignConsistent_iff_contiguous_of_leading {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hmn : m ≤ n)
    (hlow : ∀ (s : ℕ), 1 ≤ s → (hs : s < m) →
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det) ∨
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det < 0)) :
    X.IsStrictlySignConsistent m ↔
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        0 < (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det) ∨
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det < 0) := by
  rw [isStrictlySignConsistent_fin_iff X (le_min hmn le_rfl)]
  refine ⟨fun h ↦ h.imp (fun hpos i₀ hi ↦ ?_) (fun hneg i₀ hi ↦ ?_), fun h ↦ ?_⟩
  · rw [← rectCompoundMatrix_contiguous X hi]; exact hpos _ _
  · rw [← rectCompoundMatrix_contiguous X hi]; exact hneg _ _
  · rcases h with hpos | hneg
    · exact Or.inl fun I J ↦ by
        rw [orderEmbedding_fin_self_eq J (OrderIso.refl _).toOrderEmbedding,
          rectCompoundMatrix_apply]
        simpa using mul_det_submatrix_pos_of_leading_contiguous X 1 (Or.inl rfl) hlow
          (fun i₀ hi ↦ by simpa using hpos hi) I
    · exact Or.inr fun I J ↦ by
        rw [orderEmbedding_fin_self_eq J (OrderIso.refl _).toOrderEmbedding,
          rectCompoundMatrix_apply]
        simpa using mul_det_submatrix_pos_of_leading_contiguous X (-1) (Or.inr rfl) hlow
          (fun i₀ hi ↦ by simpa using neg_pos.mpr (hneg hi)) I

/-- **Karlin's consecutive-minor criterion for non-strict sign consistency**: for a tall matrix
`X : Matrix (Fin n) (Fin m) ℝ` (`m ≤ n`) whose leading `s`-column contiguous minors (`1 ≤ s < m`)
have fixed strict signs, `X ∈ SC_m` if and only if all contiguous `m × m` minors of `X` are either
all `≥ 0` or all `≤ 0`. -/
theorem isSignConsistent_iff_contiguous_of_leading {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hmn : m ≤ n)
    (hlow : ∀ (s : ℕ), 1 ≤ s → (hs : s < m) →
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det) ∨
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        (X.contiguousSubmatrix s hi (by omega : 0 + s ≤ m)).det < 0)) :
    X.IsSignConsistent m ↔
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        0 ≤ (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det) ∨
      (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        (X.contiguousSubmatrix m hi (by omega : 0 + m ≤ m)).det ≤ 0) := by
  rw [isSignConsistent_fin_iff X (le_min hmn le_rfl)]
  refine ⟨fun h ↦ h.imp (fun hpos i₀ hi ↦ ?_) (fun hneg i₀ hi ↦ ?_), fun h ↦ ?_⟩
  · rw [← rectCompoundMatrix_contiguous X hi]; exact hpos _ _
  · rw [← rectCompoundMatrix_contiguous X hi]; exact hneg _ _
  · rcases h with hpos | hneg
    · exact Or.inl fun I J ↦ by
        rw [orderEmbedding_fin_self_eq J (OrderIso.refl _).toOrderEmbedding,
          rectCompoundMatrix_apply]
        simpa using mul_det_submatrix_nonneg_of_leading_contiguous X 1 (Or.inl rfl) hlow
          (fun i₀ hi ↦ by simpa using hpos hi) I
    · exact Or.inr fun I J ↦ by
        rw [orderEmbedding_fin_self_eq J (OrderIso.refl _).toOrderEmbedding,
          rectCompoundMatrix_apply]
        simpa using mul_det_submatrix_nonneg_of_leading_contiguous X (-1) (Or.inr rfl) hlow
          (fun i₀ hi ↦ by simpa using neg_nonneg.mpr (hneg hi)) I

end KarlinConsecutiveMinors

/-! ### 5. Rectangular Vandermonde total positivity and total nonnegativity -/

section RectangularVandermonde

/-- For strictly positive, strictly increasing real nodes `0 < x₀ < ... < x_{m-1}`, the
rectangular Vandermonde matrix `rectVandermonde x 1 N` is totally positive. -/
theorem isTotallyPositive_rectVandermonde_one {m N : ℕ} {x : Fin m → ℝ}
    (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) :
    (rectVandermonde x 1 N).IsTotallyPositive := by
  let y : Fin m → ℝ := fun i ↦ Real.log (x i)
  let z : Fin N → ℝ := fun j ↦ (j.val : ℝ)
  have hy : StrictMono y := fun i j hij ↦ Real.log_lt_log (hxpos i) (hx hij)
  have hz : StrictMono z := fun i j hij ↦ Nat.cast_lt.mpr hij
  have hmat : rectVandermonde x 1 N = Matrix.of fun i j ↦ Real.exp (y i * z j) := by
    ext i j
    simp only [rectVandermonde_apply, Pi.one_apply, one_pow, mul_one, Matrix.of_apply]
    dsimp [y, z]; rw [mul_comm, Real.exp_natCast_mul, Real.exp_log (hxpos i)]
  rw [hmat]; exact isTotallyPositive_exp_mul hy hz

private lemma pos_and_strictMono_of_rectVandermonde_one_tp_order {m N : ℕ} {x : Fin m → ℝ}
    (hN : max m 2 ≤ N) (hTP : (rectVandermonde x 1 N).IsTotallyPositiveOfOrder m) :
    (∀ i, 0 < x i) ∧ StrictMono x := by
  have h2N : 2 ≤ N := (le_max_right m 2).trans hN
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hi ↦ ?_⟩
  · have hm1 : 1 ≤ m := Nat.succ_le_of_lt i.pos
    have hr : StrictMono (fun _ : Fin 1 ↦ i) := fun _ _ hab ↦ absurd hab (by omega)
    have hc : StrictMono (fun _ : Fin 1 ↦ (⟨1, by omega⟩ : Fin N)) :=
      fun _ _ hab ↦ absurd hab (by omega)
    simpa [det_fin_one, rectVandermonde_apply] using hTP hm1 hr hc
  · have hm2 : 2 ≤ m := by have : i₁.val < i₂.val := hi; have : i₂.val < m := i₂.isLt; omega
    let rows : Fin 2 → Fin m := ![i₁, i₂]
    let cols : Fin 2 → Fin N := ![⟨0, by omega⟩, ⟨1, by omega⟩]
    have hr : StrictMono rows := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [rows]
    have hc : StrictMono cols := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [cols]
    have hdet := hTP hm2 hr hc
    rw [det_fin_two] at hdet
    simp only [submatrix_apply, rectVandermonde_apply, Pi.one_apply, one_pow, mul_one,
      rows, cols, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, pow_one, one_mul] at hdet
    linarith

/-- Characterization of order-`m` total positivity of `rectVandermonde x 1 N` when
`max m 2 ≤ N`. -/
theorem isTotallyPositiveOfOrder_rectVandermonde_one_iff {m N : ℕ} {x : Fin m → ℝ}
    (hN : max m 2 ≤ N) :
    (rectVandermonde x 1 N).IsTotallyPositiveOfOrder m ↔
      (∀ i, 0 < x i) ∧ StrictMono x :=
  ⟨pos_and_strictMono_of_rectVandermonde_one_tp_order hN, fun ⟨hxpos, hx⟩ ↦
    (isTotallyPositive_rectVandermonde_one hxpos hx).ofOrder m⟩

/-- Characterization of total positivity of `rectVandermonde x 1 N` when `max m 2 ≤ N`. -/
theorem isTotallyPositive_rectVandermonde_one_iff {m N : ℕ} {x : Fin m → ℝ} (hN : max m 2 ≤ N) :
    (rectVandermonde x 1 N).IsTotallyPositive ↔
      (∀ i, 0 < x i) ∧ StrictMono x :=
  ⟨fun hTP ↦ pos_and_strictMono_of_rectVandermonde_one_tp_order hN (hTP.ofOrder m),
    fun ⟨hxpos, hx⟩ ↦ isTotallyPositive_rectVandermonde_one hxpos hx⟩

/-- For nonnegative, monotone real nodes `0 ≤ x₀ ≤ ... ≤ x_{m-1}`, the rectangular Vandermonde
matrix `rectVandermonde x 1 N` is totally nonnegative. -/
theorem isTotallyNonnegRect_rectVandermonde_one {m N : ℕ} {x : Fin m → ℝ}
    (hxpos : ∀ i, 0 ≤ x i) (hx : Monotone x) :
    (rectVandermonde x 1 N).IsTotallyNonnegRect := by
  intro k rows cols hrows hcols
  let M : ℝ → Matrix (Fin k) (Fin k) ℝ := fun ε ↦
    (rectVandermonde (fun i ↦ x i + ε * (i.val + 1 : ℝ)) 1 N).submatrix rows cols
  have hcont : Continuous (fun ε : ℝ ↦ (M ε).det) :=
    Continuous.matrix_det (continuous_matrix fun a b ↦ by
      simp only [M, submatrix_apply, rectVandermonde_apply, Pi.one_apply, one_pow, mul_one]
      exact (continuous_const.add (continuous_id.mul continuous_const)).pow _)
  have hM0 : M 0 = (rectVandermonde x 1 N).submatrix rows cols := by
    ext a b; simp [M, rectVandermonde_apply]
  have hpos : ∀ t : ℕ, 0 ≤ (M ((1 : ℝ) / (t + 1 : ℝ))).det := fun t ↦ by
    have hε : 0 < (1 : ℝ) / (t + 1 : ℝ) := by positivity
    have hTP :
        (rectVandermonde (fun i ↦ x i + ((1 : ℝ) / (t + 1 : ℝ)) * (i.val + 1 : ℝ)) 1
          N).IsTotallyPositive :=
      isTotallyPositive_rectVandermonde_one
        (fun i ↦ add_pos_of_nonneg_of_pos (hxpos i) (by positivity))
        fun i j hij ↦ add_lt_add_of_le_of_lt (hx hij.le)
          (mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le (Nat.cast_lt.mpr hij) le_rfl) hε)
    exact (hTP hrows hcols).le
  have htend : Filter.Tendsto (fun t : ℕ ↦ (1 : ℝ) / (t + 1 : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  rw [← hM0]
  exact ge_of_tendsto' ((hcont.tendsto 0).comp htend) hpos

private lemma nonneg_and_monotone_of_rectVandermonde_one_tn_two {m N : ℕ} {x : Fin m → ℝ}
    (hN : 2 ≤ N) (hTN : (rectVandermonde x 1 N).IsTotallyNonnegOfOrder 2) :
    (∀ i, 0 ≤ x i) ∧ Monotone x := by
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hi ↦ ?_⟩
  · have hr : StrictMono (fun _ : Fin 1 ↦ i) := fun _ _ hab ↦ absurd hab (by omega)
    have hc : StrictMono (fun _ : Fin 1 ↦ (⟨1, by omega⟩ : Fin N)) :=
      fun _ _ hab ↦ absurd hab (by omega)
    simpa [det_fin_one, rectVandermonde_apply] using hTN (by omega : 1 ≤ 2) hr hc
  · rcases eq_or_lt_of_le hi with rfl | hlt
    · exact le_rfl
    · let rows : Fin 2 → Fin m := ![i₁, i₂]
      let cols : Fin 2 → Fin N := ![⟨0, by omega⟩, ⟨1, by omega⟩]
      have hr : StrictMono rows := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [rows]
      have hc : StrictMono cols := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [cols]
      have hdet := hTN le_rfl hr hc
      rw [det_fin_two] at hdet
      simp only [submatrix_apply, rectVandermonde_apply, Pi.one_apply, one_pow, mul_one,
        rows, cols, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, pow_one, one_mul] at hdet
      linarith

/-- Characterization of order-`2` total nonnegativity of `rectVandermonde x 1 N` when `2 ≤ N`. -/
theorem isTotallyNonnegOfOrder_two_rectVandermonde_one_iff {m N : ℕ} {x : Fin m → ℝ}
    (hN : 2 ≤ N) :
    (rectVandermonde x 1 N).IsTotallyNonnegOfOrder 2 ↔
      (∀ i, 0 ≤ x i) ∧ Monotone x :=
  ⟨nonneg_and_monotone_of_rectVandermonde_one_tn_two hN, fun ⟨hxpos, hx⟩ ↦
    (isTotallyNonnegRect_rectVandermonde_one hxpos hx).ofOrder 2⟩

/-- Characterization of order-`m` total nonnegativity of `rectVandermonde x 1 N` when
`max m 2 ≤ N`. -/
theorem isTotallyNonnegOfOrder_rectVandermonde_one_iff {m N : ℕ} {x : Fin m → ℝ}
    (hN : max m 2 ≤ N) :
    (rectVandermonde x 1 N).IsTotallyNonnegOfOrder m ↔
      (∀ i, 0 ≤ x i) ∧ Monotone x := by
  have h2N : 2 ≤ N := (le_max_right m 2).trans hN
  refine ⟨fun hTN ↦ ⟨fun i ↦ ?_, fun i₁ i₂ hi ↦ ?_⟩, fun ⟨hxpos, hx⟩ ↦
    (isTotallyNonnegRect_rectVandermonde_one hxpos hx).ofOrder m⟩
  · have hm1 : 1 ≤ m := Nat.succ_le_of_lt i.pos
    have hr : StrictMono (fun _ : Fin 1 ↦ i) := fun _ _ hab ↦ absurd hab (by omega)
    have hc : StrictMono (fun _ : Fin 1 ↦ (⟨1, by omega⟩ : Fin N)) :=
      fun _ _ hab ↦ absurd hab (by omega)
    simpa [det_fin_one, rectVandermonde_apply] using hTN hm1 hr hc
  · rcases eq_or_lt_of_le hi with rfl | hlt
    · exact le_rfl
    · have hm2 : 2 ≤ m := by have : i₁.val < i₂.val := hlt; have : i₂.val < m := i₂.isLt; omega
      exact (nonneg_and_monotone_of_rectVandermonde_one_tn_two h2N (hTN.mono hm2)).2 hi

/-- Characterization of rectangular total nonnegativity of `rectVandermonde x 1 N` when
`2 ≤ N`. -/
theorem isTotallyNonnegRect_rectVandermonde_one_iff {m N : ℕ} {x : Fin m → ℝ} (hN : 2 ≤ N) :
    (rectVandermonde x 1 N).IsTotallyNonnegRect ↔
      (∀ i, 0 ≤ x i) ∧ Monotone x :=
  ⟨fun hTN ↦ nonneg_and_monotone_of_rectVandermonde_one_tn_two hN (hTN.ofOrder 2),
    fun ⟨hxpos, hx⟩ ↦ isTotallyNonnegRect_rectVandermonde_one hxpos hx⟩

end RectangularVandermonde

/-! ### 6. Concrete `Fin 3 × Fin 2` and `Fin 2 × Fin 3` sign-consistency witnesses -/

section Witnesses

/-- Active `Fin 3 × Fin 2` strict sign-consistency witness: the Vandermonde transpose
`((1, 1); (1, 2); (1, 3))` lies in `SSC_2`. -/
theorem isStrictlySignConsistent_witness_finThree_finTwo :
    (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      if j.val = 0 then (1 : ℝ) else (i.val + 1 : ℝ)).IsStrictlySignConsistent 2 := by
  let X : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j.val = 0 then (1 : ℝ) else (i.val + 1 : ℝ)
  change X.IsStrictlySignConsistent 2
  rw [isStrictlySignConsistent_fin_iff X (by decide)]
  refine Or.inl fun I J ↦ ?_
  rw [orderEmbedding_fin_self_eq J (OrderIso.refl (Fin 2)).toOrderEmbedding,
    rectCompoundMatrix_apply, det_fin_two]
  simp only [submatrix_apply, OrderIso.coe_toOrderEmbedding, OrderIso.refl_apply]
  have hI : I 0 < I 1 := I.strictMono (by decide)
  revert hI
  generalize I 0 = a, I 1 = b
  intro hI
  fin_cases a <;> fin_cases b <;> simp_all [X]

/-- Existence form of the `Fin 3 × Fin 2` strict `2`-sign consistency witness. -/
theorem exists_isStrictlySignConsistent_finThree_finTwo :
    ∃ X : Matrix (Fin 3) (Fin 2) ℝ, X.IsStrictlySignConsistent 2 :=
  ⟨_, isStrictlySignConsistent_witness_finThree_finTwo⟩

/-- Separation witness on `Fin 2 × Fin 3`: `((1, -1, -1); (1, 0, -2))` has strictly positive
first column and strictly positive contiguous `2 × 2` minors (`1` and `2`), yet its `(0, 2)`
minor is `-1 < 0`, so it is not `2`-sign consistent (showing why Karlin's consecutive-minor
criterion requires tall matrices `n ≥ m`). -/
theorem pos_contiguous_not_isSignConsistent_witness_finTwo_finThree :
    let Y : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => -1 | 0, _ => -1
      | _, 0 => 1 | _, 1 => 0 | _, _ => -2
    (∀ i, 0 < Y i 0) ∧
      (∀ ⦃j₀ : ℕ⦄ (hj : j₀ + 2 ≤ 3),
        0 < (Y.contiguousSubmatrix 2 (i₀ := 0) le_rfl hj).det) ∧
      (Y.submatrix id ![0, 2]).det < 0 ∧
      ¬ Y.IsSignConsistent 2 := by
  intro Y
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [Y], fun j₀ hj ↦ ?_, ?_, fun hSC ↦ ?_⟩
  · rw [contiguousSubmatrix_def, det_fin_two]
    have : j₀ < 2 := by omega
    interval_cases j₀ <;> norm_num [Y]
  · rw [det_fin_two]; norm_num [Y]
  · rw [isSignConsistent_fin_iff Y (by decide)] at hSC
    let I : Fin 2 ↪o Fin 2 := (OrderIso.refl (Fin 2)).toOrderEmbedding
    let J₁ : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 1] (by decide)
    let J₂ : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 2] (by decide)
    have h1 : rectCompoundMatrix 2 Y I J₁ = 1 := by
      rw [rectCompoundMatrix_apply, det_fin_two]; norm_num [Y, I, J₁]
    have h2 : rectCompoundMatrix 2 Y I J₂ = -1 := by
      rw [rectCompoundMatrix_apply, det_fin_two]; norm_num [Y, I, J₂]
    rcases hSC with hpos | hneg
    · have := hpos I J₂; linarith
    · have := hneg I J₁; linarith

/-- Existence form of the `Fin 2 × Fin 3` tallness-necessity separation witness. -/
theorem exists_pos_contiguous_not_isSignConsistent_finTwo_finThree :
    ∃ Y : Matrix (Fin 2) (Fin 3) ℝ,
      (∀ i, 0 < Y i 0) ∧
      (∀ ⦃j₀ : ℕ⦄ (hj : j₀ + 2 ≤ 3),
        0 < (Y.contiguousSubmatrix 2 (i₀ := 0) le_rfl hj).det) ∧
      ¬ Y.IsSignConsistent 2 :=
  ⟨_, pos_contiguous_not_isSignConsistent_witness_finTwo_finThree.1,
    pos_contiguous_not_isSignConsistent_witness_finTwo_finThree.2.1,
    pos_contiguous_not_isSignConsistent_witness_finTwo_finThree.2.2.2⟩

end Witnesses

end Matrix
