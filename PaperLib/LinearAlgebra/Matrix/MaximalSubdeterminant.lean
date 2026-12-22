module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.RingTheory.HilbertBurch.Basic

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Maximal Subdeterminants, Singular-Value Comparability, and Simultaneous Column Pivoting

This module develops the real matrix theory of order-`k` maximal subdeterminants $D_k(M)$, prefix
column maximal subdeterminants $D_k^{(\ell)}(M)$, Cauchy–Binet submultiplicativity, stability under
left and right multiplication by orthogonal matrices, comparability with products and ratios of
singular values, and simultaneous prefix minor maximization under a single column permutation.

## Main declarations

* `Matrix.maxSubdet`, `Matrix.maxSubdet_def`, `Matrix.maxSubdet_zero`, `Matrix.maxSubdet_one`,
  `Matrix.abs_det_submatrix_le_maxSubdet`, `Matrix.maxSubdet_le_iff_forall_submatrix`,
  `Matrix.maxSubdet_transpose`, `Matrix.maxSubdet_smul`, `Matrix.maxSubdet_submatrix_le`,
  `Matrix.maxSubdet_submatrix_equiv`: order-`k` maximal absolute subdeterminants and invariance.
* `Matrix.prefixMaxSubdet`, `Matrix.prefixMaxSubdet_def`, `Matrix.prefixMaxSubdet_zero_right`,
  `Matrix.prefixMaxSubdet_self_cols`, `Matrix.prefixMaxSubdet_mono_cols`,
  `Matrix.prefixMaxSubdet_le_maxSubdet`, `Matrix.mul_appendCol`,
  `Matrix.maxSubdet_le_maxSubdet_appendCol`: prefix-column maximal minors and `appendCol` bridges.
* `Matrix.matrixSingularValue`, `Matrix.matrixSingularValue_eq_singularValues`,
  `Matrix.FullSVD.IsFullSVD.matrixSingularValue_eq`, `Matrix.matrixSingularValue_antitone`,
  `Matrix.matrixSingularValue_transpose`, `Matrix.matrixSingularValue_orthogonal_mul`,
  `Matrix.matrixSingularValue_mul_orthogonal`, `Matrix.matrixSingularValue_submatrix_rows_le`,
  `Matrix.matrixSingularValue_inv_eq_inv_rev`, `Matrix.matrixSingularValue_le_sqrt_mul_col_norm`:
  `ℕ`-indexed singular values of real matrices, row-submatrix/inverse laws, and Eckart–Young bounds.
* `Matrix.maxSubdet_mul_le`, `Matrix.abs_det_submatrix_le_one_of_mem_orthogonalGroup`,
  `Matrix.exists_orderEmb_abs_det_ge_inv_choose`,
  `Matrix.maxSubdet_orthogonal_mul_le`, `Matrix.inv_choose_mul_maxSubdet_le_orthogonal_mul`,
  `Matrix.maxSubdet_mul_orthogonal_le`, `Matrix.inv_choose_mul_maxSubdet_le_mul_orthogonal`,
  `Matrix.FullSVD.maxSubdet_sigmaMatrix`,
  `Matrix.maxSubdet_le_choose_mul_prod_matrixSingularValue`,
  `Matrix.inv_choose_mul_prod_matrixSingularValue_le_maxSubdet`,
  `Matrix.inv_maxSubdet_pred_mul_maxSubdet_le`, `Matrix.le_inv_maxSubdet_pred_mul_maxSubdet`:
  Cauchy–Binet submultiplicativity, orthogonal stability, and singular-value comparability.
* `Matrix.exists_perm_leading_minor_ge`,
  `Matrix.exists_pos_forall_exists_col_perm_prefixMaxSubdet_ge`,
  `Matrix.exists_fin_two_prefixMaxSubdet_lt_maxSubdet_and_perm_eq`: iterative Laplace column
  pivoting for simultaneous near-maximal prefix subdeterminants and a `2 × 2` separation witness.

## References

* Pierre Germain, Simon L. Rydin Myerson, *Bounds for spectral projectors on generic tori*,
  arXiv:2207.02967 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Maximal Subdeterminants, Prefix Minors, and Column Augmentation -/

section BasicSubdet

/-- Largest absolute `k × k` subdeterminant $D_k(M)$ of a real `p × q` matrix `M`, defined over
order-embedding pairs `P : (Fin k ↪o Fin p) × (Fin k ↪o Fin q)`, with `1` at `k = 0` and `0` when
`min p q < k`. -/
def maxSubdet (k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  Finset.fold max 0
    (fun P : (Fin k ↪o Fin p) × (Fin k ↪o Fin q) ↦ |(M.submatrix P.1 P.2).det|) Finset.univ

/-- Definitional expansion of `Matrix.maxSubdet`. -/
theorem maxSubdet_def (k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    maxSubdet k M = Finset.fold max 0
      (fun P : (Fin k ↪o Fin p) × (Fin k ↪o Fin q) ↦ |(M.submatrix P.1 P.2).det|) Finset.univ :=
  rfl

/-- `Matrix.maxSubdet` is nonnegative for every order `k` and matrix `M`. -/
theorem maxSubdet_nonneg (k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    0 ≤ maxSubdet k M :=
  ((Finset.fold_max_le (maxSubdet k M)).mp le_rfl).1

/-- Every `k × k` order-embedded minor of `M` has modulus at most `maxSubdet k M`. -/
theorem abs_det_submatrix_orderEmb_le_maxSubdet {k p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (I : Fin k ↪o Fin p) (J : Fin k ↪o Fin q) :
    |(M.submatrix I J).det| ≤ maxSubdet k M :=
  ((Finset.fold_max_le (maxSubdet k M)).mp le_rfl).2 (I, J) (Finset.mem_univ _)

/-- For `0 ≤ r`, `maxSubdet k M ≤ r` iff every `k × k` order-embedded minor has modulus `≤ r`. -/
theorem maxSubdet_le_iff {k p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} {r : ℝ} (hr : 0 ≤ r) :
    maxSubdet k M ≤ r ↔
      ∀ (I : Fin k ↪o Fin p) (J : Fin k ↪o Fin q), |(M.submatrix I J).det| ≤ r := by
  rw [maxSubdet_def, Finset.fold_max_le]
  exact ⟨fun h I J ↦ h.2 (I, J) (Finset.mem_univ _), fun h ↦ ⟨hr, fun P _ ↦ h P.1 P.2⟩⟩

/-- At order `k = 0`, the unique empty minor gives `maxSubdet 0 M = 1`. -/
@[simp, grind =]
theorem maxSubdet_zero {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : maxSubdet 0 M = 1 := by
  refine le_antisymm ((maxSubdet_le_iff zero_le_one).mpr fun _ _ ↦ by simp) ?_
  simpa using abs_det_submatrix_orderEmb_le_maxSubdet M
    (Fin.castLEOrderEmb (Nat.zero_le p)) (Fin.castLEOrderEmb (Nat.zero_le q))

/-- When `min p q < k`, there are no `k × k` order-embedded submatrices and `maxSubdet k M = 0`. -/
theorem maxSubdet_eq_zero_of_lt {k p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (hk : min p q < k) :
    maxSubdet k M = 0 := by
  refine le_antisymm ((maxSubdet_le_iff le_rfl).mpr fun I J ↦ False.elim ?_) (maxSubdet_nonneg k M)
  have hp : k ≤ p := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective I I.injective
  have hq : k ≤ q := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective J J.injective
  omega

/-- For `1 ≤ k`, the zero matrix has `maxSubdet k 0 = 0`. -/
@[simp]
theorem maxSubdet_zero_matrix {k p q : ℕ} (hk : 1 ≤ k) :
    maxSubdet k (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  exact le_antisymm ((maxSubdet_le_iff le_rfl).mpr fun _ _ ↦ by simp) (maxSubdet_nonneg _ _)

private lemma exists_orderEmb_comp_perm {k n : ℕ} {f : Fin k → Fin n} (hf : Function.Injective f) :
    ∃ (I : Fin k ↪o Fin n) (σ : Equiv.Perm (Fin k)), f = I ∘ σ := by
  let s : Finset (Fin n) := Finset.univ.image f
  have hs : s.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let I : Fin k ↪o Fin n := s.orderEmbOfFin hs
  have hrange : Set.range f = Set.range I := by
    rw [show Set.range f = (s : Set (Fin n)) by ext x; simp [s], Finset.range_orderEmbOfFin]
  let ef : Fin k ≃ Set.range f := Equiv.ofInjective f hf
  let eI : Fin k ≃ Set.range I := Equiv.ofInjective I I.injective
  let esub : Set.range f ≃ Set.range I :=
    ⟨fun y ↦ ⟨y.val, hrange ▸ y.property⟩, fun y ↦ ⟨y.val, hrange.symm ▸ y.property⟩, fun _ ↦ rfl,
        fun _ ↦ rfl⟩
  refine ⟨I, ef.trans (esub.trans eI.symm), funext fun a ↦ ?_⟩
  change f a = (Subtype.val : Set.range I → Fin n) (eI (eI.symm (esub (ef a))))
  rw [eI.apply_symm_apply]; rfl

/-- Every generalized `k × k` submatrix `M.submatrix I J` has modulus at most `maxSubdet k M`. -/
theorem abs_det_submatrix_le_maxSubdet {k p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (I : Fin k → Fin p) (J : Fin k → Fin q) :
    |(M.submatrix I J).det| ≤ maxSubdet k M := by
  by_cases hI : Function.Injective I
  · by_cases hJ : Function.Injective J
    · obtain ⟨I₀, σ₁, rfl⟩ := exists_orderEmb_comp_perm hI
      obtain ⟨J₀, σ₂, rfl⟩ := exists_orderEmb_comp_perm hJ
      rw [show M.submatrix (I₀ ∘ σ₁) (J₀ ∘ σ₂) = (M.submatrix I₀ J₀).submatrix σ₁ σ₂ from rfl,
        abs_det_submatrix_equiv_equiv]
      exact abs_det_submatrix_orderEmb_le_maxSubdet M I₀ J₀
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hJ
      rw [det_zero_of_column_eq hne (fun _ ↦ by simp [hab]), abs_zero]; exact maxSubdet_nonneg k M
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hI
    rw [det_zero_of_row_eq hne (by ext; simp [hab]), abs_zero]; exact maxSubdet_nonneg k M

/-- For `0 ≤ r`, `maxSubdet k M ≤ r` iff every generalized `k × k` submatrix has modulus `≤ r`. -/
theorem maxSubdet_le_iff_forall_submatrix {k p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} {r : ℝ}
    (hr : 0 ≤ r) :
    maxSubdet k M ≤ r ↔
      ∀ (I : Fin k → Fin p) (J : Fin k → Fin q), |(M.submatrix I J).det| ≤ r :=
  ⟨fun h I J ↦ (abs_det_submatrix_le_maxSubdet M I J).trans h,
    fun h ↦ (maxSubdet_le_iff hr).mpr fun I J ↦ h I J⟩

/-- Every entry `|M i j|` is bounded above by `maxSubdet 1 M`. -/
theorem abs_apply_le_maxSubdet_one {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (i : Fin p) (j : Fin q) : |M i j| ≤ maxSubdet 1 M := by
  simpa only [det_fin_one, submatrix_apply] using
    abs_det_submatrix_le_maxSubdet (k := 1) M (fun _ ↦ i) (fun _ ↦ j)

/-- At order `k = 1`, `maxSubdet 1 M` equals the maximum of `|M i j|` over all matrix entries. -/
theorem maxSubdet_one {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    maxSubdet 1 M = Finset.fold max 0 (fun P : Fin p × Fin q ↦ |M P.1 P.2|) Finset.univ := by
  let r := Finset.fold max 0 (fun P : Fin p × Fin q ↦ |M P.1 P.2|) Finset.univ
  have hr := (Finset.fold_max_le r).mp le_rfl
  refine le_antisymm ((maxSubdet_le_iff hr.1).mpr fun I J ↦ ?_) ?_
  · simpa only [det_fin_one, submatrix_apply] using hr.2 (I 0, J 0) (Finset.mem_univ _)
  · exact (Finset.fold_max_le _).mpr ⟨maxSubdet_nonneg 1 M, fun P _ ↦
      abs_apply_le_maxSubdet_one M P.1 P.2⟩

/-- When `0 < p` and `0 < q`, some entry of `M` attains `maxSubdet 1 M` in absolute value. -/
theorem exists_abs_apply_eq_maxSubdet_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    ∃ (i : Fin p) (j : Fin q), |M i j| = maxSubdet 1 M := by
  have hne : (Finset.univ : Finset (Fin p × Fin q)).Nonempty :=
    ⟨(⟨0, hp⟩, ⟨0, hq⟩), Finset.mem_univ _⟩
  obtain ⟨P, -, hP⟩ := Finset.exists_mem_eq_sup' hne (fun P : Fin p × Fin q ↦ |M P.1 P.2|)
  refine ⟨P.1, P.2, le_antisymm (abs_apply_le_maxSubdet_one M P.1 P.2) ?_⟩
  rw [maxSubdet_one, Finset.fold_max_le]
  exact ⟨abs_nonneg _, fun Q hQ ↦
    (Finset.le_sup' (fun R : Fin p × Fin q ↦ |M R.1 R.2|) hQ).trans_eq hP⟩

/-- Pulling back a matrix along any row and column maps cannot increase `maxSubdet k`. -/
theorem maxSubdet_submatrix_le {p q p' q' : ℕ} (k : ℕ) (M : Matrix (Fin p) (Fin q) ℝ)
    (f : Fin p' → Fin p) (g : Fin q' → Fin q) :
    maxSubdet k (M.submatrix f g) ≤ maxSubdet k M :=
  (maxSubdet_le_iff (maxSubdet_nonneg k M)).mpr fun I J ↦ by
    simpa only [submatrix_submatrix] using abs_det_submatrix_le_maxSubdet M (f ∘ I) (g ∘ J)

/-- Reindexing rows and columns by equivalences preserves `maxSubdet k`. -/
@[simp, grind =]
theorem maxSubdet_submatrix_equiv {p q p' q' : ℕ} (k : ℕ) (M : Matrix (Fin p) (Fin q) ℝ)
    (e₁ : Fin p' ≃ Fin p) (e₂ : Fin q' ≃ Fin q) :
    maxSubdet k (M.submatrix e₁ e₂) = maxSubdet k M := by
  refine le_antisymm (maxSubdet_submatrix_le k M e₁ e₂) ?_
  conv_lhs => rw [show M = (M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm by ext; simp]
  exact maxSubdet_submatrix_le k (M.submatrix e₁ e₂) e₁.symm e₂.symm

/-- Transposition preserves `maxSubdet k` for every `k`. -/
@[simp, grind =]
theorem maxSubdet_transpose (k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    maxSubdet k Mᵀ = maxSubdet k M := by
  have hle : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ), maxSubdet k Aᵀ ≤ maxSubdet k A :=
    fun A ↦ (maxSubdet_le_iff (maxSubdet_nonneg k A)).mpr fun I J ↦ by
      rw [← transpose_submatrix, det_transpose]
      exact abs_det_submatrix_orderEmb_le_maxSubdet A J I
  exact le_antisymm (hle M) (by simpa only [transpose_transpose] using hle Mᵀ)

/-- Scalar multiplication scales `maxSubdet k M` by `|c| ^ k` for all `k : ℕ`. -/
theorem maxSubdet_smul (k : ℕ) {p q : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    maxSubdet k (c • M) = |c| ^ k * maxSubdet k M := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  by_cases hlt : min p q < k
  · rw [maxSubdet_eq_zero_of_lt (c • M) hlt, maxSubdet_eq_zero_of_lt M hlt, mul_zero]
  have hck : 0 ≤ |c| ^ k := pow_nonneg (abs_nonneg c) k
  have hsub_det : ∀ (I : Fin k ↪o Fin p) (J : Fin k ↪o Fin q) (A : Matrix (Fin p) (Fin q) ℝ),
      ((c • A).submatrix I J).det = c ^ k * (A.submatrix I J).det := fun I J A ↦ by
    change (c • A.submatrix I J).det = c ^ k * (A.submatrix I J).det
    rw [det_smul, Fintype.card_fin]
  have hub := (maxSubdet_le_iff (mul_nonneg hck (maxSubdet_nonneg k M))).mpr fun I J ↦ by
    rw [hsub_det I J M, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (abs_det_submatrix_orderEmb_le_maxSubdet M I J) hck
  refine le_antisymm hub ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [hk0, maxSubdet_zero_matrix (Nat.pos_of_ne_zero hk0)]
  have hpos : 0 < |c| ^ k := pow_pos (abs_pos.mpr hc0) k
  rw [← le_div_iff₀' hpos]
  refine (maxSubdet_le_iff (div_nonneg (maxSubdet_nonneg k (c • M)) hpos.le)).mpr fun I J ↦ ?_
  rw [le_div_iff₀' hpos, ← abs_pow, ← abs_mul, ← hsub_det I J M]
  exact abs_det_submatrix_orderEmb_le_maxSubdet (c • M) I J

/-- Negating a matrix leaves `maxSubdet k` unchanged. -/
@[simp, grind =]
theorem maxSubdet_neg (k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    maxSubdet k (-M) = maxSubdet k M := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_pow, one_mul] using maxSubdet_smul k (-1) M

/-- Largest absolute `k × k` subdeterminant $D_k^{(\ell)}(M)$ among the first `min l q` columns. -/
def prefixMaxSubdet (l k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  maxSubdet k (M.submatrix id (Fin.castLE (min_le_right l q)))

/-- Definitional expansion of `Matrix.prefixMaxSubdet`. -/
theorem prefixMaxSubdet_def (l k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    prefixMaxSubdet l k M = maxSubdet k (M.submatrix id (Fin.castLE (min_le_right l q))) :=
  rfl

/-- At order `k = 0`, `prefixMaxSubdet l 0 M = 1`. -/
@[simp, grind =]
theorem prefixMaxSubdet_zero_right (l : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    prefixMaxSubdet l 0 M = 1 :=
  maxSubdet_zero _

/-- With `0` retained columns and `1 ≤ k`, `prefixMaxSubdet 0 k M = 0`. -/
theorem prefixMaxSubdet_zero_left {k p q : ℕ} (hk : 1 ≤ k) (M : Matrix (Fin p) (Fin q) ℝ) :
    prefixMaxSubdet 0 k M = 0 :=
  maxSubdet_eq_zero_of_lt _ (by simp; omega)

/-- `Matrix.prefixMaxSubdet` is nonnegative. -/
theorem prefixMaxSubdet_nonneg (l k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    0 ≤ prefixMaxSubdet l k M :=
  maxSubdet_nonneg k _

/-- When `q ≤ l`, `prefixMaxSubdet l k M` coincides with `maxSubdet k M`. -/
theorem prefixMaxSubdet_of_cols_le {l p q : ℕ} (hl : q ≤ l) (k : ℕ)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    prefixMaxSubdet l k M = maxSubdet k M := by
  rw [prefixMaxSubdet_def, show M.submatrix id (Fin.castLE (min_le_right l q)) =
    M.submatrix (Equiv.refl _) (finCongr (min_eq_right hl)) by ext; rfl, maxSubdet_submatrix_equiv]

/-- Restricting to all `q` columns yields `prefixMaxSubdet q k M = maxSubdet k M`. -/
@[simp, grind =]
theorem prefixMaxSubdet_self_cols (k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    prefixMaxSubdet q k M = maxSubdet k M :=
  prefixMaxSubdet_of_cols_le le_rfl k M

/-- `prefixMaxSubdet l k M` is monotone in the column cutoff `l`. -/
theorem prefixMaxSubdet_mono_cols {l₁ l₂ p q : ℕ} (hl : l₁ ≤ l₂) (k : ℕ)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    prefixMaxSubdet l₁ k M ≤ prefixMaxSubdet l₂ k M := by
  rw [prefixMaxSubdet_def, prefixMaxSubdet_def,
    show M.submatrix id (Fin.castLE (min_le_right l₁ q)) =
      (M.submatrix id (Fin.castLE (min_le_right l₂ q))).submatrix id
        (Fin.castLE (min_le_min_right q hl)) by ext; rfl]
  exact maxSubdet_submatrix_le k _ id _

/-- Every prefix maximal subdeterminant is bounded above by `maxSubdet k M`. -/
theorem prefixMaxSubdet_le_maxSubdet (l k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    prefixMaxSubdet l k M ≤ maxSubdet k M :=
  maxSubdet_submatrix_le k M id _

/-- For `k ≤ l`, `k ≤ p`, and `l ≤ q`, the leading `k × k` minor is `≤ prefixMaxSubdet l k M`. -/
theorem abs_det_leading_le_prefixMaxSubdet {k l p q : ℕ} (hkl : k ≤ l) (hkp : k ≤ p)
    (hlq : l ≤ q) (M : Matrix (Fin p) (Fin q) ℝ) :
    |(M.submatrix (Fin.castLE hkp) (Fin.castLE (hkl.trans hlq))).det| ≤ prefixMaxSubdet l k M := by
  refine le_trans ?_ (prefixMaxSubdet_mono_cols hkl k M)
  rw [prefixMaxSubdet_def, show M.submatrix (Fin.castLE hkp) (Fin.castLE (hkl.trans hlq)) =
    (M.submatrix id (Fin.castLE (min_le_right k q))).submatrix
      (Fin.castLE hkp) (Fin.castLE (le_min le_rfl (hkl.trans hlq))) by ext; rfl]
  exact abs_det_submatrix_le_maxSubdet _ _ _

/-- Left matrix multiplication distributes into `Matrix.appendCol`. -/
@[simp, grind =]
theorem mul_appendCol {R α β : Type*} [Semiring R] [Fintype β] {n : ℕ}
    (B : Matrix α β R) (A : Matrix β (Fin n) R) (v : β → R) :
    B * appendCol A v = appendCol (B * A) (B *ᵥ v) := by
  ext i j
  refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [Matrix.mul_apply, mulVec, dotProduct]

/-- Restricting `appendCol A v` to its first `n` columns via `Fin.castSucc` recovers `A`. -/
@[simp, grind =]
theorem submatrix_appendCol_castSucc {R α α' : Type*} {n : ℕ}
    (A : Matrix α (Fin n) R) (v : α → R) (f : α' → α) :
    (appendCol A v).submatrix f Fin.castSucc = A.submatrix f id := by
  ext; simp

/-- Adjoining a column vector `x` cannot decrease `maxSubdet k`. -/
theorem maxSubdet_le_maxSubdet_appendCol (k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin p → ℝ) :
    maxSubdet k M ≤ maxSubdet k (appendCol M x) := by
  conv_lhs => rw [show M = (appendCol M x).submatrix id Fin.castSucc by ext; simp]
  exact maxSubdet_submatrix_le k (appendCol M x) id Fin.castSucc

end BasicSubdet

/-! ### 2. Indexed Matrix Singular Values and Rectangular SVD Invariance -/

section SingularValueBridge

/-- The `i`-th singular value $\sigma_i(M)$ (`0`-indexed) of a real `p × q` matrix `M`, equal to
`(toEuclideanLin M).singularValues i` for `i < min p q` and `0` for `min p q ≤ i`. -/
def matrixSingularValue {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : ℕ) : ℝ :=
  if i < min p q then (toEuclideanLin M).singularValues i else 0

/-- Definitional expansion of `Matrix.matrixSingularValue`. -/
theorem matrixSingularValue_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : ℕ) :
    matrixSingularValue M i = if i < min p q then (toEuclideanLin M).singularValues i else 0 :=
  rfl

/-- Below `min p q`, `matrixSingularValue M i` agrees with `(toEuclideanLin M).singularValues i`. -/
theorem matrixSingularValue_of_lt {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) {i : ℕ}
    (hi : i < min p q) :
    matrixSingularValue M i = (toEuclideanLin M).singularValues i := by
  simp [matrixSingularValue_def, hi]

/-- At and above `min p q`, `matrixSingularValue M i` vanishes. -/
theorem matrixSingularValue_of_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) {i : ℕ}
    (hi : min p q ≤ i) :
    matrixSingularValue M i = 0 := by
  simp [matrixSingularValue_def, not_lt_of_ge hi]

/-- For every `i : ℕ`, `matrixSingularValue M i = (toEuclideanLin M).singularValues i`. -/
theorem matrixSingularValue_eq_singularValues {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : ℕ) :
    matrixSingularValue M i = (toEuclideanLin M).singularValues i := by
  rw [matrixSingularValue_def]
  split_ifs with hi
  · rfl
  · symm
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← M.rank_eq_finrank_range_toEuclideanLin]
    have hrp : M.rank ≤ p := by simpa only [Fintype.card_fin] using M.rank_le_card_height
    have hrq : M.rank ≤ q := by simpa only [Fintype.card_fin] using M.rank_le_card_width
    omega

/-- In any full SVD `D` of `M`, `matrixSingularValue M i.1 = D.s i`. -/
theorem FullSVD.IsFullSVD.matrixSingularValue_eq {p q : ℕ} {D : FullSVD p q}
    {M : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD M) (i : Fin (min p q)) :
    matrixSingularValue M i.val = D.s i := by
  rw [matrixSingularValue_eq_singularValues, hD.singularValues_eq i]

/-- `matrixSingularValue M i` is nonnegative for every `i : ℕ`. -/
theorem matrixSingularValue_nonneg {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : ℕ) :
    0 ≤ matrixSingularValue M i := by
  rw [matrixSingularValue_eq_singularValues]
  exact (toEuclideanLin M).singularValues_nonneg i

/-- `i ↦ matrixSingularValue M i` is antitone on `ℕ`. -/
theorem matrixSingularValue_antitone {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    Antitone (matrixSingularValue M) := fun _ _ hij ↦ by
  rw [matrixSingularValue_eq_singularValues, matrixSingularValue_eq_singularValues]
  exact (toEuclideanLin M).singularValues_antitone hij

/-- Every singular value of the zero matrix vanishes. -/
@[simp, grind =]
theorem matrixSingularValue_zero {p q : ℕ} (i : ℕ) :
    matrixSingularValue (0 : Matrix (Fin p) (Fin q) ℝ) i = 0 := by
  rw [matrixSingularValue_eq_singularValues, map_zero, LinearMap.singularValues_zero,
    zero_apply]

/-- Transposing a matrix preserves all singular values. -/
@[simp, grind =]
theorem matrixSingularValue_transpose {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (i : ℕ) :
    matrixSingularValue Mᵀ i = matrixSingularValue M i := by
  rw [matrixSingularValue_eq_singularValues, matrixSingularValue_eq_singularValues,
    ← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

/-- Scaling `M` by `c : ℝ` scales every singular value by `|c|`. -/
theorem matrixSingularValue_smul {p q : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin q) ℝ) (i : ℕ) :
    matrixSingularValue (c • M) i = |c| * matrixSingularValue M i := by
  rw [matrixSingularValue_eq_singularValues, matrixSingularValue_eq_singularValues, map_smul]
  have h := congrArg ((↑) : NNReal → ℝ)
    (ContinuousLinearMap.singularValue_smul c (toEuclideanLin M).toContinuousLinearMap i)
  simpa only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.coe_toContinuousLinearMap] using h

private lemma mem_unitaryGroup_of_mem_orthogonalGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ orthogonalGroup (Fin n) ℝ) : U ∈ unitaryGroup (Fin n) ℝ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact (mem_orthogonalGroup_iff _ _).mp hU

/-- Transposition preserves membership in `Matrix.orthogonalGroup`. -/
theorem transpose_mem_orthogonalGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ orthogonalGroup (Fin n) ℝ) : Uᵀ ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff]
  simpa only [transpose_transpose] using (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU

/-- Every orthogonal matrix `U ∈ orthogonalGroup (Fin d) ℝ` has `|U.det| = 1`. -/
theorem abs_det_eq_one_of_mem_orthogonalGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ orthogonalGroup (Fin d) ℝ) : |U.det| = 1 := by
  have h1 : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hU
  have hsq : |U.det| ^ 2 = 1 ^ 2 := by
    rw [sq_abs, sq]
    conv_lhs => rhs; rw [← det_transpose U]
    rw [← det_mul, h1, det_one, one_pow]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq

/-- Left multiplication by an orthogonal matrix preserves every singular value. -/
@[simp]
theorem matrixSingularValue_orthogonal_mul {p q : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ orthogonalGroup (Fin p) ℝ) (M : Matrix (Fin p) (Fin q) ℝ) (i : ℕ) :
    matrixSingularValue (U * M) i = matrixSingularValue M i := by
  rw [matrixSingularValue_eq_singularValues, matrixSingularValue_eq_singularValues]
  exact congrFun (DFunLike.coe_fn_eq.mpr
    (singularValues_toEuclideanLin_unitary_mul M ⟨U, mem_unitaryGroup_of_mem_orthogonalGroup hU⟩)) i

/-- Right multiplication by an orthogonal matrix preserves every singular value. -/
@[simp]
theorem matrixSingularValue_mul_orthogonal {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    {V : Matrix (Fin q) (Fin q) ℝ} (hV : V ∈ orthogonalGroup (Fin q) ℝ) (i : ℕ) :
    matrixSingularValue (M * V) i = matrixSingularValue M i := by
  rw [matrixSingularValue_eq_singularValues, matrixSingularValue_eq_singularValues]
  exact congrFun (DFunLike.coe_fn_eq.mpr
    (singularValues_toEuclideanLin_mul_unitary M ⟨V, mem_unitaryGroup_of_mem_orthogonalGroup hV⟩)) i

/-- The leading singular value `matrixSingularValue M 0` equals the Euclidean operator norm. -/
theorem matrixSingularValue_zero_eq_l2_opNorm {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    matrixSingularValue M 0 = ‖(toEuclideanLin M).toContinuousLinearMap‖ := by
  rw [matrixSingularValue_eq_singularValues,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

/-- Entrywise expansion of `D.sigmaMatrix * D.Vᵀ` for any full SVD `D` of `M`. -/
theorem FullSVD.IsFullSVD.sigmaMatrix_mul_transpose_apply {p k : ℕ} {D : FullSVD p k}
    {M : Matrix (Fin p) (Fin k) ℝ} (hD : D.IsFullSVD M) (i : Fin p) (j : Fin k) :
    (D.sigmaMatrix * D.Vᵀ) i j =
      if hik : i.val < k then matrixSingularValue M i.val * D.Vᵀ ⟨i.val, hik⟩ j else 0 := by
  by_cases hik : i.val < k
  · simp only [hik, ↓reduceDIte]
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.val, hik⟩]
    · simp only [FullSVD.sigmaMatrix_apply, ↓reduceDIte, transpose_apply]
      rw [← hD.matrixSingularValue_eq ⟨i.val, Nat.lt_min.2 ⟨i.isLt, hik⟩⟩]
    · intro c _ hc
      simp [FullSVD.sigmaMatrix_apply, show i.val ≠ c.val from fun h ↦ hc (Fin.ext h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · simp only [hik, ↓reduceDIte, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ ↦ by
      simp [FullSVD.sigmaMatrix_apply, show i.val ≠ c.val by omega]

/-- Determinant factorization for submatrices of `D.sigmaMatrix * D.Vᵀ` on rows `< k`. -/
theorem FullSVD.IsFullSVD.det_submatrix_sigmaMatrix_mul_transpose {p k m : ℕ}
    {D : FullSVD p k} {M : Matrix (Fin p) (Fin k) ℝ} (hD : D.IsFullSVD M)
    (rowMap : Fin m → Fin p) (hrow : ∀ a : Fin m, (rowMap a).val < k) (colMap : Fin m → Fin k) :
    ((D.sigmaMatrix * D.Vᵀ).submatrix rowMap colMap).det =
      (∏ a : Fin m, matrixSingularValue M (rowMap a).val) *
        (D.Vᵀ.submatrix (fun a ↦ ⟨(rowMap a).val, hrow a⟩) colMap).det := by
  have heq : (D.sigmaMatrix * D.Vᵀ).submatrix rowMap colMap =
      diagonal (fun a : Fin m ↦ matrixSingularValue M (rowMap a).val) *
        D.Vᵀ.submatrix (fun a ↦ ⟨(rowMap a).val, hrow a⟩) colMap := by
    ext a b
    have ha : (rowMap a).val < k := hrow a
    simp [diagonal_mul, hD.sigmaMatrix_mul_transpose_apply, ha]
  rw [heq, det_mul, det_diagonal]

private lemma opNorm_toEuclideanLin_sq_le_sum_sq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖(toEuclideanLin A).toContinuousLinearMap‖ ^ 2 ≤ ∑ i : Fin p, ∑ j : Fin q, A i j ^ 2 := by
  have hsum_nn : 0 ≤ ∑ i : Fin p, ∑ j : Fin q, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤
      Real.sqrt (∑ i : Fin p, ∑ j : Fin q, A i j ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖(toEuclideanLin A).toContinuousLinearMap x‖ ^ 2 ≤
        (Real.sqrt (∑ i : Fin p, ∑ j : Fin q, A i j ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsum_nn, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Finset.sum_mul]
      simp only [Real.norm_eq_abs, sq_abs, LinearMap.coe_toContinuousLinearMap',
        toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [mulVec, dotProduct] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hsum_nn)

/-- **Eckart–Young column-norm singular-value bound.** If the squared Euclidean norm of column `a`
of `N : Matrix (Fin r) (Fin r) ℝ` is bounded by `g a ^ 2` with `g` nonnegative and antitone, then
`matrixSingularValue N k.1 ≤ √r * g k` for every `k : Fin r`. -/
theorem matrixSingularValue_le_sqrt_mul_col_norm {r : ℕ} (N : Matrix (Fin r) (Fin r) ℝ)
    {g : Fin r → ℝ} (hg_nn : ∀ a, 0 ≤ g a) (hg_anti : Antitone g)
    (hcol : ∀ a : Fin r, ∑ i : Fin r, N i a ^ 2 ≤ g a ^ 2) (k : Fin r) :
    matrixSingularValue N k.val ≤ Real.sqrt (r : ℝ) * g k := by
  let Nleft : Matrix (Fin r) (Fin k.val) ℝ := N.submatrix id (Fin.castLE k.isLt.le)
  let Ptop : Matrix (Fin k.val) (Fin r) ℝ :=
    (1 : Matrix (Fin r) (Fin r) ℝ).submatrix (Fin.castLE k.isLt.le) id
  let Nk : Matrix (Fin r) (Fin r) ℝ := Nleft * Ptop
  have hNk_apply : ∀ i j : Fin r, Nk i j = if j < k then N i j else 0 := fun i j ↦ by
    simp only [Nk, Nleft, Ptop, Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply]
    by_cases hj : j < k
    · rw [Finset.sum_eq_single ⟨j.val, hj⟩
        (fun a _ ha ↦ by
          have hne : Fin.castLE k.isLt.le a ≠ j :=
            fun h ↦ ha (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [hj]
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [show Fin.castLE k.isLt.le a ≠ j from fun h ↦ hj (h ▸ a.isLt)]
  let T : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (toEuclideanLin N).toContinuousLinearMap
  let Rk : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (toEuclideanLin Nk).toContinuousLinearMap
  have hRk_rank : Rk.rank ≤ k.val := by
    have hcomp : (Rk : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) =
        (toEuclideanLin Nleft).comp (toEuclideanLin Ptop) := by
      ext x i; simp [Rk, Nk, toEuclideanLin, toLpLin_apply, mulVec_mulVec]
    change LinearMap.rank (Rk : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) ≤ _
    rw [hcomp]
    refine (LinearMap.rank_comp_le_left _ _).trans ((LinearMap.rank_le_domain _).trans_eq ?_)
    rw [← Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin k.val)), finrank_euclideanSpace,
      Fintype.card_fin]
  have hsub_le : (T.singularValue k.val : ℝ) ≤ ‖T - Rk‖ := by
    exact_mod_cast T.singularValue_le_nnnorm_sub hRk_rank
  have hTRk : T - Rk = (toEuclideanLin (N - Nk)).toContinuousLinearMap := by
    ext x i; simp [T, Rk, toEuclideanLin, toLpLin_apply]
  have hnorm_sq : ‖T - Rk‖ ^ 2 ≤ (Real.sqrt (r : ℝ) * g k) ^ 2 := by
    rw [hTRk, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    refine (opNorm_toEuclideanLin_sq_le_sum_sq (N - Nk)).trans ?_
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin r, ∑ i : Fin r, (N - Nk) i j ^ 2 ≤ ∑ _ : Fin r, g k ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : j < k
        · rw [Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.sub_apply, hNk_apply, hj]]
          exact sq_nonneg (g k)
        · have hcol_eq : (∑ i : Fin r, (N - Nk) i j ^ 2) = ∑ i : Fin r, N i j ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.sub_apply, hNk_apply, hj]
          rw [hcol_eq]
          exact (hcol j).trans (pow_le_pow_left₀ (hg_nn j) (hg_anti (not_lt.mp hj)) 2)
      _ = (r : ℝ) * g k ^ 2 := by simp
  rw [matrixSingularValue_eq_singularValues,
    ← LinearMap.coe_toContinuousLinearMap (toEuclideanLin N),
    ← T.singularValue_eq_linearMap_singularValues]
  exact hsub_le.trans
    ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hg_nn k))).mp hnorm_sq)

/-- Extracting an injective subset of rows cannot increase any singular value. -/
theorem matrixSingularValue_submatrix_rows_le {p' p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    {f : Fin p' → Fin p} (hf : Function.Injective f) (k : ℕ) :
    matrixSingularValue (A.submatrix f id) k ≤ matrixSingularValue A k := by
  let P : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p') :=
    (toEuclideanLin ((1 : Matrix (Fin p) (Fin p) ℝ).submatrix f id)).toContinuousLinearMap
  have hP_apply : ∀ (x : EuclideanSpace ℝ (Fin p)) (a : Fin p'), (P x).ofLp a = x.ofLp (f a) :=
    fun x a ↦ by simp [P, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.one_apply]
  have hP_norm : ‖P‖₊ ≤ 1 := by
    change ‖P‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound P zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, hP_apply]
      rw [← Finset.sum_image (f := fun r : Fin p ↦ x.ofLp r ^ 2) hf.injOn]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hcomp : P.comp (toEuclideanLin A).toContinuousLinearMap =
      (toEuclideanLin (A.submatrix f id)).toContinuousLinearMap := by
    ext x a; simp [hP_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
  have hsv : ((P.comp (toEuclideanLin A).toContinuousLinearMap).singularValue k : ℝ) ≤
      ((toEuclideanLin A).toContinuousLinearMap.singularValue k : ℝ) := by
    exact_mod_cast (ContinuousLinearMap.singularValue_comp_le_left P
      (toEuclideanLin A).toContinuousLinearMap k).trans
      (mul_le_of_le_one_left zero_le hP_norm)
  rw [hcomp] at hsv
  simpa only [matrixSingularValue_eq_singularValues,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    LinearMap.coe_toContinuousLinearMap] using hsv

/-- For an invertible `r × r` real matrix `N`, the `(r - 1 - k)`-th singular value of `N⁻¹` equals
the reciprocal of the `k`-th singular value of `N`. -/
theorem matrixSingularValue_inv_eq_inv_rev {r : ℕ} {N : Matrix (Fin r) (Fin r) ℝ}
    (hN : IsUnit N.det) (k : Fin r) :
    matrixSingularValue N⁻¹ (Fin.rev k).val = (matrixSingularValue N k.val)⁻¹ := by
  let D := canonicalFullSVD N
  have hD : D.IsFullSVD N := isFullSVD_canonicalFullSVD N
  rcases hD with ⟨hU, hV, hs, hanti, hN_eq⟩
  let c : Fin r ≃ Fin (min r r) := finCongr (min_self r).symm
  have hsig_diag : D.sigmaMatrix = diagonal (fun i : Fin r ↦ D.s (c i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [FullSVD.sigmaMatrix_apply, ↓reduceDIte, diagonal_apply_eq, c, finCongr_apply]
      congr 1
    · simp [FullSVD.sigmaMatrix_apply, hij, Fin.val_ne_of_ne hij]
  have hs_pos : ∀ i : Fin (min r r), 0 < D.s i := fun i ↦ by
    refine lt_of_le_of_ne (hs i) fun h0 ↦ hN.ne_zero ?_
    rw [hN_eq, FullSVD.eval_def, hsig_diag, det_mul, det_mul, det_diagonal]
    rw [Finset.prod_eq_zero (Finset.mem_univ (c.symm i)) (by simp [← h0]), mul_zero, zero_mul]
  let e : Equiv.Perm (Fin r) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have horth_perm : ∀ {A : Matrix (Fin r) (Fin r) ℝ},
      A ∈ orthogonalGroup (Fin r) ℝ → A.submatrix id e ∈ orthogonalGroup (Fin r) ℝ :=
    fun {A} hA ↦ by
      rw [mem_orthogonalGroup_iff]; ext a b
      have h1 : (A.submatrix id e * (A.submatrix id e)ᵀ) a b = (A * Aᵀ) a b := by
        simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
        exact Equiv.sum_comp e fun j ↦ A a j * A b j
      rw [h1, (mem_orthogonalGroup_iff _ _).mp hA]
  let Dinv : FullSVD r r :=
    { U := D.V.submatrix id e
      V := D.U.submatrix id e
      s := fun i ↦ (D.s (c (e (c.symm i))))⁻¹ }
  have hDinv : Dinv.IsFullSVD N⁻¹ := by
    refine ⟨horth_perm hV, horth_perm hU, fun _ ↦ inv_nonneg.mpr (hs _), fun i j hij ↦ ?_, ?_⟩
    · have hrev : c (e (c.symm j)) ≤ c (e (c.symm i)) := by
        simp only [Fin.le_def, c, e, finCongr_apply, Fin.val_cast] at hij ⊢
        change r - (j.val + 1) ≤ r - (i.val + 1); omega
      exact inv_anti₀ (hs_pos _) (hanti hrev)
    · have hinv_sig : Dinv.sigmaMatrix = diagonal (fun a : Fin r ↦ (D.s (c (e a)))⁻¹) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Dinv, FullSVD.sigmaMatrix_apply, ↓reduceDIte, diagonal_apply_eq, c,
            finCongr_apply, finCongr_symm_apply]
          congr 2
        · simp [Dinv, FullSVD.sigmaMatrix_apply, hij, Fin.val_ne_of_ne hij]
      have hmid : D.Vᵀ * D.V.submatrix id e = (1 : Matrix (Fin r) (Fin r) ℝ).submatrix id e := by
        ext a b; exact congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin r) ℝ).mp hV) a) (e b)
      have hperm_diag : ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix id e *
          diagonal (fun a : Fin r ↦ (D.s (c (e a)))⁻¹)) * (D.U.submatrix id e)ᵀ =
          diagonal (fun a : Fin r ↦ (D.s (c a))⁻¹) * D.Uᵀ := by
        ext a b
        rw [diagonal_mul, Matrix.mul_apply]
        simp only [mul_diagonal, submatrix_apply, id_eq, transpose_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (e.symm a)
          (fun j _ hj ↦ by simp [show a ≠ e j from fun h ↦ hj (by rw [h, e.symm_apply_apply])])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      have hmul_one : N * Dinv.eval = 1 := by
        rw [hN_eq, FullSVD.eval_def, FullSVD.eval_def, hsig_diag, hinv_sig]
        calc
          D.U * diagonal (fun i ↦ D.s (c i)) * D.Vᵀ *
              (D.V.submatrix id e * diagonal (fun a ↦ (D.s (c (e a)))⁻¹) * (D.U.submatrix id e)ᵀ)
              = D.U * diagonal (fun i ↦ D.s (c i)) *
                  (((D.Vᵀ * D.V.submatrix id e) *
                    diagonal (fun a ↦ (D.s (c (e a)))⁻¹)) * (D.U.submatrix id e)ᵀ) := by
            simp only [Matrix.mul_assoc]
          _ = D.U * (diagonal (fun i ↦ D.s (c i)) * diagonal (fun a ↦ (D.s (c a))⁻¹)) * D.Uᵀ := by
            rw [hmid, hperm_diag]; simp only [Matrix.mul_assoc]
          _ = 1 := by
            rw [diagonal_mul_diagonal]
            have h1 : (diagonal fun i : Fin r ↦ D.s (c i) * (D.s (c i))⁻¹) = 1 := by
              rw [← diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hs_pos (c i)).ne'
            rw [h1, Matrix.mul_one, (mem_orthogonalGroup_iff _ _).mp hU]
      calc
        N⁻¹ = N⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = N⁻¹ * (N * Dinv.eval) := by rw [hmul_one]
        _ = Dinv.eval := by rw [← Matrix.mul_assoc, nonsing_inv_mul N hN, Matrix.one_mul]
  have h1 := hDinv.matrixSingularValue_eq (c (e k))
  have h2 : matrixSingularValue N k.val = D.s (c k) :=
    (isFullSVD_canonicalFullSVD N).matrixSingularValue_eq (c k)
  simp only [Dinv, c, e, finCongr_apply, Fin.val_cast, Equiv.coe_fn_mk] at h1 h2
  rw [h1, h2]
  congr 2; ext; simp [Fin.rev_rev]

end SingularValueBridge

/-! ### 3. Cauchy–Binet Submultiplicativity, Orthogonal Stability, and SVD Comparability -/

section OrthogonalAndSVDComparability

private lemma card_fin_orderEmb (k r : ℕ) : Fintype.card (Fin k ↪o Fin r) = r.choose k := by
  simpa only [Fintype.card_fin] using Fintype.card_congr
    (Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv r k))

private lemma choose_mul_choose_le_two_pow (p k q l : ℕ) :
    (p.choose k : ℝ) * (q.choose l : ℝ) ≤ (2 ^ p : ℝ) * (2 ^ q : ℝ) :=
  mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow p k)
    (by exact_mod_cast Nat.choose_le_two_pow q l) (Nat.cast_nonneg _) (pow_nonneg zero_le_two p)

private lemma choose_mul_choose_pos {k p q : ℕ} (hk : k ≤ min p q) :
    0 < (p.choose k : ℝ) * (q.choose k : ℝ) :=
  mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (hk.trans (min_le_left p q))))
    (Nat.cast_pos.mpr (Nat.choose_pos (hk.trans (min_le_right p q))))

private lemma sum_sq_det_submatrix_eq_one {k q : ℕ} {Q : Matrix (Fin k) (Fin q) ℝ}
    (hQ : Q * Qᵀ = 1) : ∑ J : Fin k ↪o Fin q, (Q.submatrix id J).det ^ 2 = 1 := by
  have hcb := det_submatrix_mul_eq_sum Q Qᵀ id id
  rw [submatrix_id_id, hQ, det_one] at hcb
  rw [hcb, ← Equiv.sum_comp (Set.powersetCard.ofFinEmbEquiv (n := k) (I := Fin q))]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [Equiv.symm_apply_apply]
  rw [← transpose_submatrix, det_transpose, sq]

/-- **Cauchy–Binet submultiplicativity of maximal subdeterminants.** -/
theorem maxSubdet_mul_le (k : ℕ) {p r q : ℕ} (A : Matrix (Fin p) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin q) ℝ) :
    maxSubdet k (A * B) ≤ (r.choose k : ℝ) * maxSubdet k A * maxSubdet k B := by
  have hnn : 0 ≤ (r.choose k : ℝ) * maxSubdet k A * maxSubdet k B :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (maxSubdet_nonneg k A)) (maxSubdet_nonneg k B)
  refine (maxSubdet_le_iff hnn).mpr fun I J ↦ ?_
  rw [det_submatrix_mul_eq_sum A B I J]
  calc
    |∑ T : Set.powersetCard (Fin r) k,
        (A.submatrix I (Set.powersetCard.ofFinEmbEquiv.symm T)).det *
          (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm T) J).det|
        ≤ ∑ _ : Set.powersetCard (Fin r) k, maxSubdet k A * maxSubdet k B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul (abs_det_submatrix_le_maxSubdet A _ _)
        (abs_det_submatrix_le_maxSubdet B _ _) (abs_nonneg _) (maxSubdet_nonneg k A)
    _ = (r.choose k : ℝ) * maxSubdet k A * maxSubdet k B := by
      rw [Finset.sum_const, Finset.card_univ,
        ← Fintype.card_congr Set.powersetCard.ofFinEmbEquiv, card_fin_orderEmb,
        nsmul_eq_mul, mul_assoc]

/-- Every generalized `k × k` submatrix of `U ∈ orthogonalGroup (Fin p) ℝ` has `|det| ≤ 1`. -/
theorem abs_det_submatrix_le_one_of_mem_orthogonalGroup {p k : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ orthogonalGroup (Fin p) ℝ) (I K : Fin k → Fin p) :
    |(U.submatrix I K).det| ≤ 1 := by
  by_cases hI : Function.Injective I
  · by_cases hK : Function.Injective K
    · obtain ⟨K₀, σ, rfl⟩ := exists_orderEmb_comp_perm hK
      rw [show U.submatrix I (K₀ ∘ σ) = (U.submatrix I K₀).submatrix (Equiv.refl _) σ from rfl,
        abs_det_submatrix_equiv_equiv]
      let R : Matrix (Fin k) (Fin p) ℝ := U.submatrix I id
      have hR : R * Rᵀ = 1 := by
        ext a b
        have hu := congrFun (congrFun ((mem_orthogonalGroup_iff _ _).mp hU) (I a)) (I b)
        simpa only [R, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
          Matrix.one_apply, hI.eq_iff] using hu
      have hsq : |(U.submatrix I K₀).det| ^ 2 ≤ 1 ^ 2 := by
        rw [sq_abs, one_pow, ← sum_sq_det_submatrix_eq_one hR]
        exact Finset.single_le_sum (f := fun J : Fin k ↪o Fin p ↦ (R.submatrix id J).det ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ K₀)
      exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hK
      rw [det_zero_of_column_eq hne (fun _ ↦ by simp [hab]), abs_zero]; exact zero_le_one
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hI
    rw [det_zero_of_row_eq hne (by ext; simp [hab]), abs_zero]; exact zero_le_one

/-- Cauchy–Binet pigeonhole minor bound: for `V ∈ orthogonalGroup (Fin k) ℝ` and `r ≤ k`, some
`r`-element column embedding `J : Fin r ↪o Fin k` gives
`(k.choose r : ℝ)⁻¹ ≤ |(Vᵀ.submatrix (Fin.castLE hr) J).det|`. -/
theorem exists_orderEmb_abs_det_ge_inv_choose {r k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : V ∈ orthogonalGroup (Fin k) ℝ) (hr : r ≤ k) :
    ∃ J : Fin r ↪o Fin k, (k.choose r : ℝ)⁻¹ ≤ |(Vᵀ.submatrix (Fin.castLE hr) J).det| := by
  let Q : Matrix (Fin r) (Fin k) ℝ := Vᵀ.submatrix (Fin.castLE hr) id
  have hQ : Q * Qᵀ = 1 := by
    ext a b
    have hv := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin k) ℝ).mp hV)
      (Fin.castLE hr a)) (Fin.castLE hr b)
    simpa only [Q, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      (Fin.castLE_injective hr).eq_iff] using hv
  have hpos : (0 : ℝ) < k.choose r := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have hsum : ∑ J : Fin r ↪o Fin k, (Q.submatrix id J).det ^ 2 ≥
      ∑ _ : Fin r ↪o Fin k, (k.choose r : ℝ)⁻¹ := by
    rw [sum_sq_det_submatrix_eq_one hQ, Finset.sum_const, Finset.card_univ, card_fin_orderEmb,
      nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  obtain ⟨J, -, hJ⟩ := Finset.exists_le_of_sum_le ⟨Fin.castLEOrderEmb hr, Finset.mem_univ _⟩ hsum
  have hsub_eq : Q.submatrix id J = Vᵀ.submatrix (Fin.castLE hr) J := rfl
  rw [hsub_eq] at hJ
  have hle1 := abs_det_submatrix_le_one_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hV)
    (Fin.castLE hr) J
  refine ⟨J, hJ.trans ?_⟩
  rw [← sq_abs, sq]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)

/-- For every orthogonal matrix `U ∈ orthogonalGroup (Fin p) ℝ`, `maxSubdet k U ≤ 1`. -/
theorem maxSubdet_le_one_of_mem_orthogonalGroup (k : ℕ) {p : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ orthogonalGroup (Fin p) ℝ) :
    maxSubdet k U ≤ 1 :=
  (maxSubdet_le_iff zero_le_one).mpr fun I K ↦
    abs_det_submatrix_le_one_of_mem_orthogonalGroup hU I K

/-- Left orthogonal multiplication multiplies `maxSubdet k` by at most `p.choose k`. -/
theorem maxSubdet_orthogonal_mul_le (k : ℕ) {p q : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ orthogonalGroup (Fin p) ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    maxSubdet k (U * M) ≤ (p.choose k : ℝ) * maxSubdet k M := by
  refine (maxSubdet_mul_le k U M).trans ?_
  simpa only [mul_one] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (maxSubdet_le_one_of_mem_orthogonalGroup k hU) (Nat.cast_nonneg _))
    (maxSubdet_nonneg k M)

/-- Left orthogonal multiplication decreases `maxSubdet k` by at most `(p.choose k)⁻¹` for
`k ≤ p`. -/
theorem inv_choose_mul_maxSubdet_le_orthogonal_mul {k p q : ℕ} (hk : k ≤ p)
    {U : Matrix (Fin p) (Fin p) ℝ} (hU : U ∈ orthogonalGroup (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    (p.choose k : ℝ)⁻¹ * maxSubdet k M ≤ maxSubdet k (U * M) := by
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hk))]
  conv_lhs => rw [show M = Uᵀ * (U * M) by
    rw [← Matrix.mul_assoc, (mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU, Matrix.one_mul]]
  exact maxSubdet_orthogonal_mul_le k (transpose_mem_orthogonalGroup hU) (U * M)

/-- Right orthogonal multiplication multiplies `maxSubdet k` by at most `q.choose k`. -/
theorem maxSubdet_mul_orthogonal_le (k : ℕ) {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    {V : Matrix (Fin q) (Fin q) ℝ} (hV : V ∈ orthogonalGroup (Fin q) ℝ) :
    maxSubdet k (M * V) ≤ (q.choose k : ℝ) * maxSubdet k M := by
  rw [← maxSubdet_transpose, transpose_mul, ← maxSubdet_transpose k M]
  exact maxSubdet_orthogonal_mul_le k (transpose_mem_orthogonalGroup hV) Mᵀ

/-- Right orthogonal multiplication decreases `maxSubdet k` by at most `(q.choose k)⁻¹` for
`k ≤ q`. -/
theorem inv_choose_mul_maxSubdet_le_mul_orthogonal {k p q : ℕ} (hk : k ≤ q)
    (M : Matrix (Fin p) (Fin q) ℝ) {V : Matrix (Fin q) (Fin q) ℝ}
    (hV : V ∈ orthogonalGroup (Fin q) ℝ) :
    (q.choose k : ℝ)⁻¹ * maxSubdet k M ≤ maxSubdet k (M * V) := by
  rw [← maxSubdet_transpose k (M * V), transpose_mul, ← maxSubdet_transpose k M]
  exact inv_choose_mul_maxSubdet_le_orthogonal_mul hk (transpose_mem_orthogonalGroup hV) Mᵀ

/-- Left orthogonal multiplication multiplies `prefixMaxSubdet l k` by at most `p.choose k`. -/
theorem prefixMaxSubdet_orthogonal_mul_le (l k : ℕ) {p q : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ orthogonalGroup (Fin p) ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    prefixMaxSubdet l k (U * M) ≤ (p.choose k : ℝ) * prefixMaxSubdet l k M := by
  rw [prefixMaxSubdet_def, prefixMaxSubdet_def,
    submatrix_mul U M id id _ Function.bijective_id, submatrix_id_id]
  exact maxSubdet_orthogonal_mul_le k hU _

/-- Left orthogonal multiplication decreases `prefixMaxSubdet l k` by at most `(p.choose k)⁻¹`. -/
theorem inv_choose_mul_prefixMaxSubdet_le_orthogonal_mul (l : ℕ) {k p q : ℕ} (hk : k ≤ p)
    {U : Matrix (Fin p) (Fin p) ℝ} (hU : U ∈ orthogonalGroup (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    (p.choose k : ℝ)⁻¹ * prefixMaxSubdet l k M ≤ prefixMaxSubdet l k (U * M) := by
  rw [prefixMaxSubdet_def, prefixMaxSubdet_def,
    submatrix_mul U M id id _ Function.bijective_id, submatrix_id_id]
  exact inv_choose_mul_maxSubdet_le_orthogonal_mul hk hU _

private lemma val_le_of_strictMono_fin {k n : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) :
    ∀ a : Fin k, a.val ≤ (f a).val := by
  intro ⟨a, ha⟩
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt ha))
      (hf (Fin.lt_def.mpr (Nat.lt_succ_self a))))

private lemma perm_eq_one_of_strictMono {k : ℕ} {σ : Equiv.Perm (Fin k)} (hσ : StrictMono σ) :
    σ = 1 := by
  have hsum : ∑ a : Fin k, a.val = ∑ a : Fin k, (σ a).val :=
    (Equiv.sum_comp σ fun x : Fin k ↦ x.val).symm
  have hall := (Finset.sum_eq_sum_iff_of_le (fun a _ ↦ val_le_of_strictMono_fin hσ a)).mp hsum
  ext a; exact (hall a (Finset.mem_univ a)).symm

/-- For `D : FullSVD p q` with nonnegative antitone `D.s` and `k ≤ min p q`,
`maxSubdet k D.sigmaMatrix` equals the product of the top `k` entries of `D.s`. -/
theorem FullSVD.maxSubdet_sigmaMatrix {p q k : ℕ} (D : FullSVD p q) (hs : ∀ i, 0 ≤ D.s i)
    (hanti : Antitone D.s) (hk : k ≤ min p q) :
    maxSubdet k D.sigmaMatrix = ∏ i : Fin k, D.s (Fin.castLE hk i) := by
  have hprod_nn : 0 ≤ ∏ i : Fin k, D.s (Fin.castLE hk i) := Finset.prod_nonneg fun i _ ↦ hs _
  refine le_antisymm ((maxSubdet_le_iff hprod_nn).mpr fun I J ↦ ?_) ?_
  · rw [det_apply]
    simp only [submatrix_apply]
    have hvanish : ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 →
        Equiv.Perm.sign σ • ∏ a : Fin k, D.sigmaMatrix (I (σ a)) (J a) = 0 := fun σ hne ↦ by
      have hex : ∃ a : Fin k, (I (σ a)).val ≠ (J a).val := by
        by_contra hall; push Not at hall; apply hne
        refine perm_eq_one_of_strictMono fun a b hab ↦ I.lt_iff_lt.mp (Fin.lt_def.mpr ?_)
        rw [hall a, hall b]; exact J.strictMono hab
      obtain ⟨a, ha⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ a), smul_zero]
      simp [FullSVD.sigmaMatrix_apply, ha]
    rw [Finset.sum_eq_single 1 (fun σ _ hne ↦ hvanish σ hne)
      (fun h ↦ absurd (Finset.mem_univ _) h), Equiv.Perm.sign_one, one_smul]
    simp only [Equiv.Perm.coe_one, id_eq]
    by_cases heq : ∀ a : Fin k, (I a).val = (J a).val
    · have hterm : ∀ a : Fin k,
          D.sigmaMatrix (I a) (J a) =
              D.s ⟨(I a).val, Nat.lt_min.2 ⟨(I a).isLt, heq a ▸ (J a).isLt⟩⟩ :=
        fun a ↦ by simp [FullSVD.sigmaMatrix_apply, heq a]
      rw [Finset.prod_congr rfl fun a _ ↦ hterm a,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hs _)]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hs _) fun a _ ↦
        hanti (Fin.le_def.mpr (val_le_of_strictMono_fin I.strictMono a))
    · push Not at heq; obtain ⟨a, ha⟩ := heq
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [FullSVD.sigmaMatrix_apply, ha]),
        abs_zero]
      exact hprod_nn
  · let Ip : Fin k ↪o Fin p := Fin.castLEOrderEmb (hk.trans (min_le_left p q))
    let Jq : Fin k ↪o Fin q := Fin.castLEOrderEmb (hk.trans (min_le_right p q))
    have hdiag : D.sigmaMatrix.submatrix Ip Jq =
        diagonal (fun i : Fin k ↦ D.s (Fin.castLE hk i)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Ip, Jq, submatrix_apply, Fin.coe_castLEOrderEmb, Fin.val_castLE,
          FullSVD.sigmaMatrix_apply, ↓reduceDIte, diagonal_apply_eq]
        congr 1
      · simp [Ip, Jq, FullSVD.sigmaMatrix_apply, hij, Fin.val_ne_of_ne hij]
    have hle := abs_det_submatrix_orderEmb_le_maxSubdet D.sigmaMatrix Ip Jq
    rwa [hdiag, det_diagonal, abs_of_nonneg hprod_nn] at hle

private lemma FullSVD.IsFullSVD.prod_s_eq_prod_range {p q k : ℕ} {D : FullSVD p q}
    {M : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsFullSVD M) (hk : k ≤ min p q) :
    (∏ i : Fin k, D.s (Fin.castLE hk i)) = ∏ i ∈ Finset.range k, matrixSingularValue M i := by
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ (hD.matrixSingularValue_eq (Fin.castLE hk i)).symm

/-- Upper comparability bound between `maxSubdet k M` and the top-`k` singular-value product. -/
theorem maxSubdet_le_choose_mul_prod_matrixSingularValue {p q k : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) (hk : k ≤ min p q) :
    maxSubdet k M ≤
      (p.choose k : ℝ) * (q.choose k : ℝ) * ∏ i ∈ Finset.range k, matrixSingularValue M i := by
  let D := canonicalFullSVD M
  rcases isFullSVD_canonicalFullSVD M with ⟨hU, hV, hs, hanti, hM⟩
  calc
    maxSubdet k M = maxSubdet k (D.U * D.sigmaMatrix * D.Vᵀ) := by rw [hM, FullSVD.eval_def]
    _ ≤ (q.choose k : ℝ) * ((p.choose k : ℝ) * maxSubdet k D.sigmaMatrix) :=
      (maxSubdet_mul_orthogonal_le k _ (transpose_mem_orthogonalGroup hV)).trans
        (mul_le_mul_of_nonneg_left (maxSubdet_orthogonal_mul_le k hU _) (Nat.cast_nonneg _))
    _ = (p.choose k : ℝ) * (q.choose k : ℝ) * ∏ i ∈ Finset.range k, matrixSingularValue M i := by
      rw [D.maxSubdet_sigmaMatrix hs hanti hk,
        (isFullSVD_canonicalFullSVD M).prod_s_eq_prod_range hk]; ring

/-- Lower comparability bound between `maxSubdet k M` and the top-`k` singular-value product. -/
theorem inv_choose_mul_prod_matrixSingularValue_le_maxSubdet {p q k : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) (hk : k ≤ min p q) :
    ((p.choose k : ℝ) * (q.choose k : ℝ))⁻¹ *
        (∏ i ∈ Finset.range k, matrixSingularValue M i) ≤
      maxSubdet k M := by
  let D := canonicalFullSVD M
  rcases isFullSVD_canonicalFullSVD M with ⟨hU, hV, hs, hanti, hM⟩
  calc
    ((p.choose k : ℝ) * (q.choose k : ℝ))⁻¹ * (∏ i ∈ Finset.range k, matrixSingularValue M i)
        = (q.choose k : ℝ)⁻¹ * ((p.choose k : ℝ)⁻¹ * maxSubdet k D.sigmaMatrix) := by
      rw [D.maxSubdet_sigmaMatrix hs hanti hk,
        (isFullSVD_canonicalFullSVD M).prod_s_eq_prod_range hk, mul_inv]; ring
    _ ≤ maxSubdet k (D.U * D.sigmaMatrix * D.Vᵀ) :=
      (mul_le_mul_of_nonneg_left
        (inv_choose_mul_maxSubdet_le_orthogonal_mul (hk.trans (min_le_left p q)) hU _)
        (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
        (inv_choose_mul_maxSubdet_le_mul_orthogonal (hk.trans (min_le_right p q)) _
          (transpose_mem_orthogonalGroup hV))
    _ = maxSubdet k M := by rw [← FullSVD.eval_def, ← hM]

/-- Uniform dimensional comparability between `maxSubdet k M` and the top-`k` singular-value
product for all `k ≤ min p q`. -/
theorem exists_pos_prod_matrixSingularValue_comparable_maxSubdet (p q : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ (M : Matrix (Fin p) (Fin q) ℝ) {k : ℕ}, k ≤ min p q →
      c * (∏ i ∈ Finset.range k, matrixSingularValue M i) ≤ maxSubdet k M ∧
        maxSubdet k M ≤ C * (∏ i ∈ Finset.range k, matrixSingularValue M i) := by
  let C : ℝ := (2 ^ p : ℝ) * (2 ^ q : ℝ)
  have hC : 0 < C := mul_pos (pow_pos zero_lt_two p) (pow_pos zero_lt_two q)
  refine ⟨C⁻¹, inv_pos.mpr hC, C, hC, fun M k hk ↦ ?_⟩
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range k, matrixSingularValue M i :=
    Finset.prod_nonneg fun i _ ↦ matrixSingularValue_nonneg M i
  exact ⟨(mul_le_mul_of_nonneg_right
      (inv_anti₀ (choose_mul_choose_pos hk) (choose_mul_choose_le_two_pow p k q k))
      hprod_nn).trans (inv_choose_mul_prod_matrixSingularValue_le_maxSubdet M hk),
    (maxSubdet_le_choose_mul_prod_matrixSingularValue M hk).trans
      (mul_le_mul_of_nonneg_right (choose_mul_choose_le_two_pow p k q k) hprod_nn)⟩

/-- If `1 ≤ k` and `maxSubdet (k - 1) M = 0`, then `maxSubdet k M = 0` and
`matrixSingularValue M (k - 1) = 0`. -/
theorem maxSubdet_eq_zero_and_matrixSingularValue_eq_zero_of_pred_eq_zero {p q k : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) (hk : 1 ≤ k) (h0 : maxSubdet (k - 1) M = 0) :
    maxSubdet k M = 0 ∧ matrixSingularValue M (k - 1) = 0 := by
  by_cases hpred : min p q < k - 1
  · exact ⟨maxSubdet_eq_zero_of_lt M (by omega), matrixSingularValue_of_le M hpred.le⟩
  push Not at hpred
  have hprod_le := inv_choose_mul_prod_matrixSingularValue_le_maxSubdet M hpred
  rw [h0] at hprod_le
  have hprod0 : ∏ i ∈ Finset.range (k - 1), matrixSingularValue M i = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hprod_le (inv_pos.mpr (choose_mul_choose_pos hpred)))
      (Finset.prod_nonneg fun i _ ↦ matrixSingularValue_nonneg M i)
  obtain ⟨i, hi, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hsv0 : matrixSingularValue M (k - 1) = 0 :=
    le_antisymm ((matrixSingularValue_antitone M (Finset.mem_range.mp hi).le).trans_eq hi0)
      (matrixSingularValue_nonneg M (k - 1))
  refine ⟨?_, hsv0⟩
  by_cases hkle : k ≤ min p q
  · have hrange : ∏ j ∈ Finset.range k, matrixSingularValue M j = 0 := by
      rw [← Nat.sub_add_cancel hk, Finset.prod_range_succ, hsv0, mul_zero]
    have hub := maxSubdet_le_choose_mul_prod_matrixSingularValue M hkle
    rw [hrange, mul_zero] at hub
    exact le_antisymm hub (maxSubdet_nonneg k M)
  · exact maxSubdet_eq_zero_of_lt M (by omega)

/-- Division-free upper recurrence `maxSubdet k M ≤ C * maxSubdet (k - 1) M * σ_{k-1}(M)`. -/
theorem maxSubdet_le_choose_mul_maxSubdet_pred_mul_matrixSingularValue {p q k : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) (hk1 : 1 ≤ k) (hk : k ≤ min p q) :
    maxSubdet k M ≤
      (p.choose k : ℝ) * (q.choose k : ℝ) * (p.choose (k - 1) : ℝ) * (q.choose (k - 1) : ℝ) *
        maxSubdet (k - 1) M * matrixSingularValue M (k - 1) := by
  have hpred : k - 1 ≤ min p q := by omega
  have hprod_pred : ∏ i ∈ Finset.range (k - 1), matrixSingularValue M i ≤
      (p.choose (k - 1) : ℝ) * (q.choose (k - 1) : ℝ) * maxSubdet (k - 1) M :=
    (inv_mul_le_iff₀ (choose_mul_choose_pos hpred)).mp
      (inv_choose_mul_prod_matrixSingularValue_le_maxSubdet M hpred)
  have hsplit : ∏ i ∈ Finset.range k, matrixSingularValue M i =
      (∏ i ∈ Finset.range (k - 1), matrixSingularValue M i) * matrixSingularValue M (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, Finset.prod_range_succ]
  have hub := maxSubdet_le_choose_mul_prod_matrixSingularValue M hk
  rw [hsplit] at hub
  refine hub.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hprod_pred (matrixSingularValue_nonneg M _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_)
  ring

/-- Division-free lower recurrence `C⁻¹ * maxSubdet (k - 1) M * σ_{k-1}(M) ≤ maxSubdet k M`. -/
theorem inv_choose_mul_maxSubdet_pred_mul_matrixSingularValue_le_maxSubdet {p q k : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) (hk1 : 1 ≤ k) (hk : k ≤ min p q) :
    ((p.choose k : ℝ) * (q.choose k : ℝ) * (p.choose (k - 1) : ℝ) * (q.choose (k - 1) : ℝ))⁻¹ *
        maxSubdet (k - 1) M * matrixSingularValue M (k - 1) ≤
      maxSubdet k M := by
  have hpred : k - 1 ≤ min p q := by omega
  have hpred_le : ((p.choose (k - 1) : ℝ) * (q.choose (k - 1) : ℝ))⁻¹ * maxSubdet (k - 1) M ≤
      ∏ i ∈ Finset.range (k - 1), matrixSingularValue M i :=
    (inv_mul_le_iff₀ (choose_mul_choose_pos hpred)).mpr
      (maxSubdet_le_choose_mul_prod_matrixSingularValue M hpred)
  have hsplit : ∏ i ∈ Finset.range k, matrixSingularValue M i =
      (∏ i ∈ Finset.range (k - 1), matrixSingularValue M i) * matrixSingularValue M (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, Finset.prod_range_succ]
  have hlb := inv_choose_mul_prod_matrixSingularValue_le_maxSubdet M hk
  rw [hsplit] at hlb
  refine (le_of_eq (by simp only [mul_inv]; ring)).trans
    ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpred_le (matrixSingularValue_nonneg M _))
      (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).trans hlb)

/-- Ratio upper comparability `(maxSubdet (k - 1) M)⁻¹ * maxSubdet k M ≤ C * σ_{k-1}(M)`. -/
theorem inv_maxSubdet_pred_mul_maxSubdet_le {p q k : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (hk1 : 1 ≤ k) (hk : k ≤ min p q) :
    (maxSubdet (k - 1) M)⁻¹ * maxSubdet k M ≤
      (p.choose k : ℝ) * (q.choose k : ℝ) * (p.choose (k - 1) : ℝ) * (q.choose (k - 1) : ℝ) *
        matrixSingularValue M (k - 1) := by
  rcases eq_or_lt_of_le (maxSubdet_nonneg (k - 1) M) with h0 | hpos
  · obtain ⟨hk0, hsv0⟩ :=
      maxSubdet_eq_zero_and_matrixSingularValue_eq_zero_of_pred_eq_zero M hk1 h0.symm
    simp [← h0, hk0, hsv0]
  · rw [inv_mul_le_iff₀ hpos]
    linarith [maxSubdet_le_choose_mul_maxSubdet_pred_mul_matrixSingularValue M hk1 hk]

/-- Ratio lower comparability `C⁻¹ * σ_{k-1}(M) ≤ (maxSubdet (k - 1) M)⁻¹ * maxSubdet k M`. -/
theorem le_inv_maxSubdet_pred_mul_maxSubdet {p q k : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (hk1 : 1 ≤ k) (hk : k ≤ min p q) :
    ((p.choose k : ℝ) * (q.choose k : ℝ) * (p.choose (k - 1) : ℝ) * (q.choose (k - 1) : ℝ))⁻¹ *
        matrixSingularValue M (k - 1) ≤
      (maxSubdet (k - 1) M)⁻¹ * maxSubdet k M := by
  rcases eq_or_lt_of_le (maxSubdet_nonneg (k - 1) M) with h0 | hpos
  · obtain ⟨hk0, hsv0⟩ :=
      maxSubdet_eq_zero_and_matrixSingularValue_eq_zero_of_pred_eq_zero M hk1 h0.symm
    simp [← h0, hk0, hsv0]
  · rw [le_inv_mul_iff₀ hpos]
    linarith [inv_choose_mul_maxSubdet_pred_mul_matrixSingularValue_le_maxSubdet M hk1 hk]

/-- Uniform dimensional comparability between `matrixSingularValue M (k - 1)` and
`(maxSubdet (k - 1) M)⁻¹ * maxSubdet k M` across all `1 ≤ k ≤ min p q`. -/
theorem exists_pos_matrixSingularValue_comparable_ratio_maxSubdet (p q : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ (M : Matrix (Fin p) (Fin q) ℝ) {k : ℕ}, 1 ≤ k → k ≤ min p q →
      c * matrixSingularValue M (k - 1) ≤ (maxSubdet (k - 1) M)⁻¹ * maxSubdet k M ∧
        (maxSubdet (k - 1) M)⁻¹ * maxSubdet k M ≤ C * matrixSingularValue M (k - 1) := by
  let C : ℝ := (2 ^ p : ℝ) ^ 2 * (2 ^ q : ℝ) ^ 2
  have hC : 0 < C :=
    mul_pos (pow_pos (pow_pos zero_lt_two p) 2) (pow_pos (pow_pos zero_lt_two q) 2)
  refine ⟨C⁻¹, inv_pos.mpr hC, C, hC, fun M k hk1 hk ↦ ?_⟩
  have hpred : k - 1 ≤ min p q := by omega
  have hchoose_le :
      (p.choose k : ℝ) * (q.choose k : ℝ) * (p.choose (k - 1) : ℝ) * (q.choose (k - 1) : ℝ) ≤
        C := by
    refine (le_of_eq (by ring)).trans ((mul_le_mul (choose_mul_choose_le_two_pow p k q k)
      (choose_mul_choose_le_two_pow p (k - 1) q (k - 1))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg zero_le_two p) (pow_nonneg zero_le_two q))).trans_eq ?_)
    dsimp [C]; ring
  have hchoose_pos : 0 < (p.choose k : ℝ) * (q.choose k : ℝ) *
      (p.choose (k - 1) : ℝ) * (q.choose (k - 1) : ℝ) := by
    have hmul := mul_pos (choose_mul_choose_pos hk) (choose_mul_choose_pos hpred)
    linarith [show (p.choose k : ℝ) * (q.choose k : ℝ) * (p.choose (k - 1) : ℝ) *
      (q.choose (k - 1) : ℝ) = ((p.choose k : ℝ) * (q.choose k : ℝ)) *
      ((p.choose (k - 1) : ℝ) * (q.choose (k - 1) : ℝ)) by ring]
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hchoose_pos hchoose_le)
      (matrixSingularValue_nonneg M _)).trans (le_inv_maxSubdet_pred_mul_maxSubdet M hk1 hk),
    (inv_maxSubdet_pred_mul_maxSubdet_le M hk1 hk).trans
      (mul_le_mul_of_nonneg_right hchoose_le (matrixSingularValue_nonneg M _))⟩

end OrthogonalAndSVDComparability

/-! ### 4. Simultaneous Column Pivoting for Prefix Minors and `Fin 2` Witness -/

section RearrangeColumns

private def snocSuccAbovePerm {m : ℕ} (j₀ : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.snoc j₀.succAbove j₀) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast b' =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact False.elim (Fin.succAbove_ne j₀ b' hab.symm)
      | cast a' =>
        induction b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact False.elim (Fin.succAbove_ne j₀ a' hab)
        | cast b' =>
          simp only [Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc ((Fin.strictMono_succAbove j₀).injective hab), rfl⟩

private lemma snocSuccAbovePerm_castSucc {m : ℕ} (j₀ : Fin (m + 1)) (i : Fin m) :
    snocSuccAbovePerm j₀ i.castSucc = j₀.succAbove i := by simp [snocSuccAbovePerm]

private def liftPermCastLE {m q : ℕ} (hmq : m ≤ q) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin q) :=
  { toFun := fun j ↦ if hj : j.val < m then Fin.castLE hmq (τ ⟨j.val, hj⟩) else j
    invFun := fun j ↦ if hj : j.val < m then Fin.castLE hmq (τ.symm ⟨j.val, hj⟩) else j
    left_inv := fun j ↦ by by_cases hj : j.val < m <;> simp [hj]
    right_inv := fun j ↦ by by_cases hj : j.val < m <;> simp [hj] }

private lemma liftPermCastLE_apply_castLE {m q : ℕ} (hmq : m ≤ q) (τ : Equiv.Perm (Fin m))
    (a : Fin m) : liftPermCastLE hmq τ (Fin.castLE hmq a) = Fin.castLE hmq (τ a) := by
  simp [liftPermCastLE, a.isLt]

private lemma exists_perm_extending_orderEmb {m q : ℕ} (hmq : m ≤ q) (J : Fin m ↪o Fin q) :
    ∃ π : Equiv.Perm (Fin q), ∀ a : Fin m, π (Fin.castLE hmq a) = J a := by
  let s : Finset (Fin q) := Finset.univ.image J
  have hs : sᶜ.card = q - m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ J.injective,
      Finset.card_univ, Fintype.card_fin]
  let Kc : Fin (q - m) ↪o Fin q := sᶜ.orderEmbOfFin hs
  let f : Fin q → Fin q := fun j ↦
    if hj : j.val < m then J ⟨j.val, hj⟩ else Kc ⟨j.val - m, by omega⟩
  have hf : Function.Injective f := fun a b hab ↦ by
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (J.injective hab))
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact False.elim ((Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem hs ⟨b.val - m, by omega⟩))
        (hab ▸ Finset.mem_image_of_mem J (Finset.mem_univ (⟨a.val, ha⟩ : Fin m))))
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact False.elim ((Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem hs ⟨a.val - m, by omega⟩))
        (hab.symm ▸ Finset.mem_image_of_mem J (Finset.mem_univ (⟨b.val, hb⟩ : Fin m))))
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have heq := congrArg (Fin.val : Fin (q - m) → ℕ) (Kc.injective hab)
      exact Fin.ext (by simp only at heq; omega)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩),
    fun a ↦ ?_⟩
  change f (Fin.castLE hmq a) = J a; simp [f, a.isLt]

/-- **Iterative Laplace column-pivoting theorem.** Every `A : Matrix (Fin m) (Fin m) ℝ` with
`|A i j| ≤ 1` admits a column permutation `τ` whose leading `k × k` minor has modulus at least
`|A.det| / m!` for every `k ≤ m`. -/
theorem exists_perm_leading_minor_ge :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ), (∀ i j, |A i j| ≤ 1) →
      ∃ τ : Equiv.Perm (Fin m), ∀ (k : ℕ) (hk : k ≤ m),
        |(A.submatrix (Fin.castLE hk) (τ ∘ Fin.castLE hk)).det| ≥ |A.det| / (m.factorial : ℝ)
  | 0, _, _ => ⟨1, fun k hk ↦ by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp⟩
  | m + 1, A, hA => by
    have hlap : |A.det| ≤
        ∑ j : Fin (m + 1), |(A.submatrix (Fin.last m).succAbove j.succAbove).det| := by
      rw [det_succ_row A (Fin.last m)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hA (Fin.last m) j)
    have hsum_ge : ∑ j : Fin (m + 1), |(A.submatrix (Fin.last m).succAbove j.succAbove).det| ≥
        ∑ _ : Fin (m + 1), |A.det| / ((m + 1 : ℕ) : ℝ) := by
      rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_le_of_sum_le ⟨0, Finset.mem_univ 0⟩ hsum_ge
    let A' : Matrix (Fin m) (Fin m) ℝ := A.submatrix Fin.castSucc j₀.succAbove
    have hA'_det : |A'.det| ≥ |A.det| / ((m + 1 : ℕ) : ℝ) := by
      simpa only [A', Fin.succAbove_last] using hj₀
    obtain ⟨τ', hτ'⟩ :=
      exists_perm_leading_minor_ge A' (fun i j ↦ hA i.castSucc (j₀.succAbove j))
    let τ : Equiv.Perm (Fin (m + 1)) :=
      (liftPermCastLE (Nat.le_succ m) τ').trans (snocSuccAbovePerm j₀)
    refine ⟨τ, fun k hk ↦ ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [show (Fin.castLE (le_refl (m + 1)) : Fin (m + 1) → Fin (m + 1)) = id from
        funext fun _ ↦ rfl, Function.comp_id]
      change |(A.submatrix (Equiv.refl _) τ).det| ≥ _
      rw [abs_det_submatrix_equiv_equiv]
      exact div_le_self (abs_nonneg _) (Nat.one_le_cast.mpr (Nat.factorial_pos (m + 1)))
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hsub_eq : A.submatrix (Fin.castLE hk) (τ ∘ Fin.castLE hk) =
          A'.submatrix (Fin.castLE hkm) (τ' ∘ Fin.castLE hkm) := by
        ext a b
        have hcol : τ (Fin.castLE hk b) = j₀.succAbove (τ' (Fin.castLE hkm b)) := by
          change snocSuccAbovePerm j₀ (liftPermCastLE (Nat.le_succ m) τ'
            (Fin.castLE (Nat.le_succ m) (Fin.castLE hkm b))) = _
          rw [liftPermCastLE_apply_castLE]
          exact snocSuccAbovePerm_castSucc j₀ (τ' (Fin.castLE hkm b))
        simp [A', hcol]
      rw [hsub_eq]
      exact ((div_le_div_of_nonneg_right hA'_det (Nat.cast_nonneg _)).trans (hτ' k hkm)).trans' <|
        le_of_eq (by rw [div_div, Nat.factorial_succ, Nat.cast_mul, mul_comm ((m + 1 : ℕ) : ℝ)])

/-- **Simultaneous prefix maximal subdeterminant column-rearrangement theorem.** There exists
`c > 0` depending only on `(p, q)` such that every `M : Matrix (Fin p) (Fin q) ℝ` admits a column
permutation `π` with `c * maxSubdet k M ≤ prefixMaxSubdet l k (M.submatrix id π) ≤ maxSubdet k M`
for all `k ≤ l ≤ min p q`. -/
theorem exists_pos_forall_exists_col_perm_prefixMaxSubdet_ge (p q : ℕ) :
    ∃ c > 0, ∀ M : Matrix (Fin p) (Fin q) ℝ, ∃ π : Equiv.Perm (Fin q),
      ∀ {k l : ℕ}, k ≤ l → l ≤ min p q →
        c * maxSubdet k M ≤ prefixMaxSubdet l k (M.submatrix id π) ∧
          prefixMaxSubdet l k (M.submatrix id π) ≤ maxSubdet k M := by
  let m := min p q
  let K : ℝ := (2 ^ p : ℝ) ^ 2 * (2 ^ q : ℝ) ^ 2 * (m.factorial : ℝ)
  have hK : 0 < K := mul_pos (mul_pos (pow_pos (pow_pos zero_lt_two p) 2)
    (pow_pos (pow_pos zero_lt_two q) 2)) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  refine ⟨K⁻¹, inv_pos.mpr hK, fun M ↦ ?_⟩
  let D := canonicalFullSVD M
  rcases isFullSVD_canonicalFullSVD M with ⟨hU, hV, hs, _, hM⟩
  have hVt : D.Vᵀ ∈ orthogonalGroup (Fin q) ℝ := transpose_mem_orthogonalGroup hV
  let Q : Matrix (Fin m) (Fin q) ℝ := D.Vᵀ.submatrix (Fin.castLE (min_le_right p q)) id
  have hcard_pos : (0 : ℝ) < q.choose m := Nat.cast_pos.mpr (Nat.choose_pos (min_le_right p q))
  obtain ⟨J₀, hJ₀_abs⟩ := exists_orderEmb_abs_det_ge_inv_choose hV (min_le_right p q)
  obtain ⟨π₁, hπ₁⟩ := exists_perm_extending_orderEmb (min_le_right p q) J₀
  let A : Matrix (Fin m) (Fin m) ℝ := Q.submatrix id J₀
  have hA_entries : ∀ i j : Fin m, |A i j| ≤ 1 := fun i j ↦ by
    simpa only [A, Q, det_fin_one, submatrix_apply, id_eq] using
      abs_det_submatrix_le_one_of_mem_orthogonalGroup (k := 1) hVt
        (fun _ ↦ Fin.castLE (min_le_right p q) i) (fun _ ↦ J₀ j)
  obtain ⟨τ, hτ⟩ := exists_perm_leading_minor_ge A hA_entries
  let π : Equiv.Perm (Fin q) := (liftPermCastLE (min_le_right p q) τ).trans π₁
  refine ⟨π, fun {k l} hkl hlm ↦ ⟨?_, ?_⟩⟩
  · have hkm : k ≤ m := hkl.trans hlm
    have hkp : k ≤ p := hkm.trans (min_le_left p q)
    have hkq : k ≤ q := hkm.trans (min_le_right p q)
    have hlq : l ≤ q := hlm.trans (min_le_right p q)
    let N : Matrix (Fin p) (Fin q) ℝ := D.sigmaMatrix * D.Vᵀ
    have hMN : M.submatrix id π = D.U * N.submatrix id π := by
      rw [hM, FullSVD.eval_def, Matrix.mul_assoc]
      exact submatrix_mul D.U N id id π Function.bijective_id
    have hN_lead : (N.submatrix id π).submatrix (Fin.castLE hkp) (Fin.castLE hkq) =
        diagonal (fun i : Fin k ↦ D.s (Fin.castLE hkm i)) *
          A.submatrix (Fin.castLE hkm) (τ ∘ Fin.castLE hkm) := by
      ext i j
      rw [diagonal_mul, submatrix_apply, submatrix_apply, id_eq]
      change (D.sigmaMatrix * D.Vᵀ) (Fin.castLE hkp i) (π (Fin.castLE hkq j)) = _
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hkq i)]
      · have hπ_eq : π (Fin.castLE hkq j) = J₀ (τ (Fin.castLE hkm j)) := by
          change π₁ (liftPermCastLE (min_le_right p q) τ
            (Fin.castLE (min_le_right p q) (Fin.castLE hkm j))) = _
          rw [liftPermCastLE_apply_castLE, hπ₁]
        simp only [FullSVD.sigmaMatrix_apply, Fin.val_castLE, ↓reduceDIte, transpose_apply, A, Q,
          submatrix_apply, id_eq, Function.comp_apply, hπ_eq]
        congr 2
      · intro c _ hc
        simp [FullSVD.sigmaMatrix_apply, show i.val ≠ c.val from fun h ↦ hc (Fin.ext h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hN_det : |((N.submatrix id π).submatrix (Fin.castLE hkp) (Fin.castLE hkq)).det| ≥
        ((q.choose m : ℝ) * (m.factorial : ℝ))⁻¹ *
          (∏ i ∈ Finset.range k, matrixSingularValue M i) := by
      rw [hN_lead, det_mul, det_diagonal, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hs _),
        (isFullSVD_canonicalFullSVD M).prod_s_eq_prod_range hkm, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.prod_nonneg fun i _ ↦ matrixSingularValue_nonneg M i)
      rw [show ((q.choose m : ℝ) * (m.factorial : ℝ))⁻¹ =
        (q.choose m : ℝ)⁻¹ / (m.factorial : ℝ) by rw [div_eq_mul_inv, mul_inv]]
      exact (div_le_div_of_nonneg_right hJ₀_abs (Nat.cast_nonneg _)).trans (hτ k hkm)
    have hN_pref := hN_det.trans (abs_det_leading_le_prefixMaxSubdet hkl hkp hlq (N.submatrix id π))
    have hM_pref : (p.choose k : ℝ)⁻¹ * (((q.choose m : ℝ) * (m.factorial : ℝ))⁻¹ *
        (∏ i ∈ Finset.range k, matrixSingularValue M i)) ≤
        prefixMaxSubdet l k (M.submatrix id π) := by
      rw [hMN]
      exact (mul_le_mul_of_nonneg_left hN_pref (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
        (inv_choose_mul_prefixMaxSubdet_le_orthogonal_mul l hkp hU _)
    have hpos_pq := choose_mul_choose_pos hkm
    have hprod_ge : ((p.choose k : ℝ) * (q.choose k : ℝ))⁻¹ * maxSubdet k M ≤
        ∏ i ∈ Finset.range k, matrixSingularValue M i :=
      (inv_mul_le_iff₀ hpos_pq).mpr (maxSubdet_le_choose_mul_prod_matrixSingularValue M hkm)
    let denom : ℝ := (p.choose k : ℝ) * ((q.choose m : ℝ) * (m.factorial : ℝ)) *
      ((p.choose k : ℝ) * (q.choose k : ℝ))
    have hdenom_pos : 0 < denom :=
      mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkp))
        (mul_pos hcard_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)))) hpos_pq
    have hK_ge : denom ≤ K := by
      have hprod4 := mul_le_mul (choose_mul_choose_le_two_pow p k q k)
        (choose_mul_choose_le_two_pow p k q m)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (pow_nonneg zero_le_two p) (pow_nonneg zero_le_two q))
      calc
        denom = (((p.choose k : ℝ) * (q.choose k : ℝ)) *
            ((p.choose k : ℝ) * (q.choose m : ℝ))) * (m.factorial : ℝ) := by dsimp [denom]; ring
        _ ≤ (((2 ^ p : ℝ) * (2 ^ q : ℝ)) * ((2 ^ p : ℝ) * (2 ^ q : ℝ))) * (m.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hprod4 (Nat.cast_nonneg _)
        _ = K := by dsimp [K]; ring
    calc
      K⁻¹ * maxSubdet k M ≤ denom⁻¹ * maxSubdet k M :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hdenom_pos hK_ge) (maxSubdet_nonneg k M)
      _ = (p.choose k : ℝ)⁻¹ * (((q.choose m : ℝ) * (m.factorial : ℝ))⁻¹ *
            (((p.choose k : ℝ) * (q.choose k : ℝ))⁻¹ * maxSubdet k M)) := by
        dsimp [denom]; simp only [mul_inv]; ring
      _ ≤ (p.choose k : ℝ)⁻¹ * (((q.choose m : ℝ) * (m.factorial : ℝ))⁻¹ *
            (∏ i ∈ Finset.range k, matrixSingularValue M i)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hprod_ge
            (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ prefixMaxSubdet l k (M.submatrix id π) := hM_pref
  · exact (prefixMaxSubdet_le_maxSubdet l k _).trans_eq
      (maxSubdet_submatrix_equiv k M (Equiv.refl _) π)

/-- **Concrete `2 × 2` separation witness for prefix column pivoting.** -/
theorem exists_fin_two_prefixMaxSubdet_lt_maxSubdet_and_perm_eq :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (π : Equiv.Perm (Fin 2)),
      prefixMaxSubdet 1 1 M = 0 ∧
        maxSubdet 1 M = 1 ∧
        prefixMaxSubdet 1 1 (M.submatrix id π) = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hM1 : maxSubdet 1 M = 1 := by
    refine le_antisymm ((maxSubdet_le_iff zero_le_one).mpr fun I J ↦ ?_) ?_
    · rw [det_fin_one, submatrix_apply]
      by_cases h : I 0 = 0 ∧ J 0 = 1 <;> simp [M, h]
    · simpa [M] using abs_apply_le_maxSubdet_one M 0 1
  refine ⟨M, π, ?_, hM1, ?_⟩
  · have hzero : M.submatrix id (Fin.castLE (min_le_right 1 2)) = 0 := by
      ext i j; fin_cases j; fin_cases i <;> simp [M]
    rw [prefixMaxSubdet_def, hzero, maxSubdet_zero_matrix le_rfl]
  · refine le_antisymm
      ((prefixMaxSubdet_le_maxSubdet 1 1 _).trans_eq
        ((maxSubdet_submatrix_equiv 1 M (Equiv.refl _) π).trans hM1)) ?_
    simpa [M, π, det_fin_one] using abs_det_leading_le_prefixMaxSubdet (k := 1) (l := 1) le_rfl
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) (M.submatrix id π)

end RearrangeColumns

end Matrix
