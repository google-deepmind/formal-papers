/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

/-!
# Exact Restricted Isometry Constants, Support-Partition Gram Bounds, and Rectangular Witnesses

This module develops the exact restricted isometry constant $\delta_s(A)$ of an arbitrary real
matrix $A \in \mathbb{R}^{m \times n}$, its attainment and least-element characterization,
support-union shifted-Gram, transpose, and block-partition $\ell_2$ bounds for partial-gradient and
optimal-thresholding analyses, and unnormalized column-coherence bounds instantiated on an explicit
underdetermined $m \times (m + 1)$ sensing matrix family:

1. **Exact restricted isometry constant (`PaperLib.Matrix.restrictedIsometryConst`)**: boundedness
   below and unconditional nonemptiness of
   $\{\delta \in \mathbb{R} : A\text{ satisfies RIP of order }s\}$, infimum attainment
   (`PaperLib.Matrix.isRestrictedIsometry_restrictedIsometryConst`), least-element and
   order-characterization theorems (`PaperLib.Matrix.isLeast_restrictedIsometryConst`,
   `PaperLib.Matrix.isRestrictedIsometry_iff_restrictedIsometryConst_le`), sparsity monotonicity,
   and vanishing at order $0$ and on matrices with orthonormal columns.
2. **Support-union shifted-Gram, transpose, and block-partition bounds**: subadditivity of
   coordinate restriction across finite set unions
   (`PaperLib.Matrix.vecL2Norm_vecRestrict_union_le`) and indexed covers
   (`PaperLib.Matrix.vecL2Norm_vecRestrict_le_sum_of_biUnion`), support-union identity-minus-Gram
   perturbation (`PaperLib.Matrix.vecL2Norm_vecRestrict_sub_gram_le`), restricted transpose
   operator control (`PaperLib.Matrix.vecL2Norm_vecRestrict_transpose_mulVec_le_ric`),
   pairwise-disjoint block covering of cardinality at most $q$ into $\lceil q / k \rceil$ blocks of
   size at most $k$ (`PaperLib.Matrix.exists_disjoint_cover_card_le`), and the combined noisy
   partial-gradient residual bound
   (`PaperLib.Matrix.vecL2Norm_vecRestrict_sub_gram_add_transpose_le_of_card_le`).
3. **Unnormalized column coherence and underdetermined rectangular witnesses**: general
   Gershgorin / mutual-coherence RIP bound
   (`PaperLib.Matrix.isRestrictedIsometry_of_unit_cols_and_abs_dotProduct_le`) and the
   $m \times (m + 1)$ augmented identity design (`PaperLib.Matrix.augmentedIdentityDesign`)
   satisfying $\delta_s \le (s - 1) / \sqrt{m}$ and $\delta_2 = 1 / \sqrt{m}$ for every $m \ge 2$.

## Main definitions

- `PaperLib.Matrix.restrictedIsometryConst`: exact $s$-th order restricted isometry constant
  $\delta_s(A) = \inf\{\delta \in \mathbb{R} : A\text{ satisfies RIP of order }s
  \text{ with }\delta\}$.
- `PaperLib.Matrix.augmentedIdentityDesign`: underdetermined $m \times (m + 1)$ sensing matrix
  $[I_m \mid m^{-1/2}\mathbf{1}_m]$.

## Main results

- `PaperLib.Matrix.bddBelow_setOf_isRestrictedIsometry`,
  `PaperLib.Matrix.isRestrictedIsometry_one_add_sum_row`,
  `PaperLib.Matrix.nonempty_setOf_isRestrictedIsometry`,
  `PaperLib.Matrix.restrictedIsometryConst_nonneg`,
  `PaperLib.Matrix.isRestrictedIsometry_restrictedIsometryConst`,
  `PaperLib.Matrix.isRestrictedIsometry_iff_restrictedIsometryConst_le`,
  `PaperLib.Matrix.isLeast_restrictedIsometryConst`,
  `PaperLib.Matrix.restrictedIsometryConst_mono`,
  `PaperLib.Matrix.restrictedIsometryConst_zero`,
  `PaperLib.Matrix.IsOrthonormalCols.restrictedIsometryConst_eq_zero`: attainment, least-element
  characterization, sparsity monotonicity, and vanishing of $\delta_s(A)$.
- `PaperLib.Matrix.vecL2Norm_vecRestrict_union_le`,
  `PaperLib.Matrix.vecL2Norm_vecRestrict_sub_gram_le`,
  `PaperLib.Matrix.vecL2Norm_vecRestrict_transpose_mulVec_le_ric`,
  `PaperLib.Matrix.exists_disjoint_cover_card_le`,
  `PaperLib.Matrix.vecL2Norm_vecRestrict_le_sum_of_biUnion`,
  `PaperLib.Matrix.vecL2Norm_vecRestrict_sub_gram_add_transpose_le_of_card_le`: support-union
  shifted-Gram, transpose, and block-partition residual bounds.
- `PaperLib.Matrix.isRestrictedIsometry_of_unit_cols_and_abs_dotProduct_le`,
  `PaperLib.Matrix.restrictedIsometryConst_le_of_unit_cols_and_abs_dotProduct_le`,
  `PaperLib.Matrix.isRestrictedIsometry_augmentedIdentityDesign`,
  `PaperLib.Matrix.restrictedIsometryConst_augmentedIdentityDesign_le`,
  `PaperLib.Matrix.inv_sqrt_le_restrictedIsometryConst_augmentedIdentityDesign`,
  `PaperLib.Matrix.restrictedIsometryConst_augmentedIdentityDesign_two`,
  `PaperLib.Matrix.restrictedIsometryConst_augmentedIdentityDesign_two_mem_Ioo`: column-coherence
  RIP bounds and exact $\delta_2$ evaluation on `PaperLib.Matrix.augmentedIdentityDesign`.

## References

- Simon Foucart and Holger Rauhut (2013), *A Mathematical Introduction to Compressive Sensing*,
  Birkhäuser, doi:10.1007/978-0-8176-4948-7.
- Emmanuel J. Candès and Terence Tao (2005), *Decoding by linear programming*,
  IEEE Trans. Inform. Theory **51**(12), 4203–4215, doi:10.1109/tit.2005.858979.
- Yun-Bin Zhao and Zhi-Quan Luo (2021), *Analysis of optimal thresholding algorithms for compressed
  sensing*, Signal Processing **187**, 108148, doi:10.1016/j.sigpro.2021.108148.
- Roman Vershynin (2018), *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge University Press, doi:10.1017/9781108231596.
- Roger A. Horn and Charles R. Johnson (2012), *Matrix Analysis*, Cambridge University Press,
  doi:10.1017/cbo9781139020411.
* Nan Meng, Yun-Bin Zhao, Michal Kocvara, *Partial Gradient Optimal Thresholding Algorithms for
  a Class of Sparse Optimization Problems*, arXiv:2107.04319 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Exact restricted isometry constant and attainment -/

section RestrictedIsometryConst

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Exact $s$-th order restricted isometry constant $\delta_s(A)$ of a real matrix
$A \in \mathbb{R}^{m \times n}$, defined as the infimum of all $\delta \in \mathbb{R}$ for which
$A$ satisfies RIP of order $s$ with constant $\delta$. -/
noncomputable def restrictedIsometryConst (A : Matrix m n ℝ) (s : ℕ) : ℝ :=
  sInf {δ : ℝ | A.IsRestrictedIsometry s δ}

/-- Definitional unfolding of `PaperLib.Matrix.restrictedIsometryConst`. -/
lemma restrictedIsometryConst_def (A : Matrix m n ℝ) (s : ℕ) :
    restrictedIsometryConst A s = sInf {δ : ℝ | A.IsRestrictedIsometry s δ} := by
  rfl

private lemma vecL2NormSq_mulVec_le_sum_row (A : Matrix m n ℝ) (v : n → ℝ) :
    vecL2NormSq (A *ᵥ v) ≤ (∑ i : m, vecL2NormSq (A i)) * vecL2NormSq v := by
  rw [vecL2NormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs : |(A *ᵥ v) i| ≤ vecL2Norm (A i) * vecL2Norm v :=
    abs_dotProduct_le_vecL2Norm_mul (A i) v
  have hsq : ((A *ᵥ v) i) ^ 2 ≤ (vecL2Norm (A i) * vecL2Norm v) ^ 2 := by
    rw [← sq_abs ((A *ᵥ v) i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rwa [mul_pow, sq_vecL2Norm, sq_vecL2Norm] at hsq

/-- The set of admissible order-$s$ restricted isometry constants of $A$ is bounded below by $0$. -/
theorem bddBelow_setOf_isRestrictedIsometry (A : Matrix m n ℝ) (s : ℕ) :
    BddBelow {δ : ℝ | A.IsRestrictedIsometry s δ} :=
  ⟨0, fun _ hδ ↦ hδ.delta_nonneg⟩

/-- Explicit Frobenius / row-norm upper witness: every matrix $A \in \mathbb{R}^{m \times n}$
satisfies the restricted isometry property of order $s$ with constant
$1 + \sum_{i \in m} \|A_{i,:}\|_2^2$. -/
theorem isRestrictedIsometry_one_add_sum_row (A : Matrix m n ℝ) (s : ℕ) :
    A.IsRestrictedIsometry s (1 + ∑ i : m, vecL2NormSq (A i)) := by
  rw [isRestrictedIsometry_iff]
  have hsum_nonneg : 0 ≤ ∑ i : m, vecL2NormSq (A i) :=
    Finset.sum_nonneg fun i _ ↦ vecL2NormSq_nonneg (A i)
  refine ⟨by linarith, fun v _ ↦ ⟨?_, ?_⟩⟩
  · have hle : (1 - (1 + ∑ i : m, vecL2NormSq (A i))) * vecL2NormSq v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (vecL2NormSq_nonneg v)
    exact hle.trans (vecL2NormSq_nonneg (A *ᵥ v))
  · exact (vecL2NormSq_mulVec_le_sum_row A v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (vecL2NormSq_nonneg v))

/-- For every matrix $A \in \mathbb{R}^{m \times n}$ and sparsity order $s \in \mathbb{N}$, the set
of admissible order-$s$ restricted isometry constants of $A$ is nonempty. -/
theorem nonempty_setOf_isRestrictedIsometry (A : Matrix m n ℝ) (s : ℕ) :
    {δ : ℝ | A.IsRestrictedIsometry s δ}.Nonempty :=
  ⟨1 + ∑ i : m, vecL2NormSq (A i), isRestrictedIsometry_one_add_sum_row A s⟩

/-- Nonnegativity of the exact restricted isometry constant: $0 \le \delta_s(A)$. -/
theorem restrictedIsometryConst_nonneg (A : Matrix m n ℝ) (s : ℕ) :
    0 ≤ restrictedIsometryConst A s :=
  le_csInf (nonempty_setOf_isRestrictedIsometry A s) fun _ hδ ↦ hδ.delta_nonneg

/-- Infimum attainment: every matrix $A \in \mathbb{R}^{m \times n}$ satisfies the restricted
isometry property of order $s$ with its own exact restricted isometry constant $\delta_s(A)$. -/
theorem isRestrictedIsometry_restrictedIsometryConst (A : Matrix m n ℝ) (s : ℕ) :
    A.IsRestrictedIsometry s (restrictedIsometryConst A s) := by
  rw [isRestrictedIsometry_iff]
  refine ⟨restrictedIsometryConst_nonneg A s, fun v hv ↦ ?_⟩
  rcases eq_or_lt_of_le (vecL2NormSq_nonneg v) with hv0 | hv_pos
  · have hv_eq : v = 0 := vecL2NormSq_eq_zero_iff.mp hv0.symm
    simp [hv_eq]
  · refine ⟨?_, ?_⟩
    · have hle : 1 - vecL2NormSq (A *ᵥ v) / vecL2NormSq v ≤ restrictedIsometryConst A s := by
        refine le_csInf (nonempty_setOf_isRestrictedIsometry A s) fun δ hδ ↦ ?_
        rw [sub_le_comm, le_div_iff₀ hv_pos]
        exact hδ.lower_bound hv
      rwa [sub_le_comm, le_div_iff₀ hv_pos] at hle
    · have hle : vecL2NormSq (A *ᵥ v) / vecL2NormSq v - 1 ≤ restrictedIsometryConst A s := by
        refine le_csInf (nonempty_setOf_isRestrictedIsometry A s) fun δ hδ ↦ ?_
        have hup := hδ.upper_bound hv
        rw [sub_le_iff_le_add, div_le_iff₀ hv_pos]
        linarith
      rw [sub_le_iff_le_add, div_le_iff₀ hv_pos] at hle
      linarith

/-- Order characterization of the restricted isometry property: $A$ satisfies RIP of order $s$ with
constant $\delta$ if and only if $\delta_s(A) \le \delta$. -/
@[grind =]
theorem isRestrictedIsometry_iff_restrictedIsometryConst_le {A : Matrix m n ℝ} {s : ℕ} {δ : ℝ} :
    A.IsRestrictedIsometry s δ ↔ restrictedIsometryConst A s ≤ δ :=
  ⟨fun h ↦ csInf_le (bddBelow_setOf_isRestrictedIsometry A s) h,
    fun h ↦ (isRestrictedIsometry_restrictedIsometryConst A s).mono le_rfl h⟩

/-- The exact restricted isometry constant $\delta_s(A)$ is the least element of the set of
admissible order-$s$ restricted isometry constants of $A$. -/
theorem isLeast_restrictedIsometryConst (A : Matrix m n ℝ) (s : ℕ) :
    IsLeast {δ : ℝ | A.IsRestrictedIsometry s δ} (restrictedIsometryConst A s) :=
  ⟨isRestrictedIsometry_restrictedIsometryConst A s,
    fun _ hδ ↦ csInf_le (bddBelow_setOf_isRestrictedIsometry A s) hδ⟩

/-- Monotonicity of the restricted isometry constant in the sparsity order:
$\delta_{s_1}(A) \le \delta_{s_2}(A)$ whenever $s_1 \le s_2$. -/
theorem restrictedIsometryConst_mono (A : Matrix m n ℝ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    restrictedIsometryConst A s₁ ≤ restrictedIsometryConst A s₂ :=
  csInf_le (bddBelow_setOf_isRestrictedIsometry A s₁)
    ((isRestrictedIsometry_restrictedIsometryConst A s₂).mono hs le_rfl)

/-- At sparsity order $0$, the exact restricted isometry constant of any matrix vanishes. -/
@[simp, grind =]
theorem restrictedIsometryConst_zero (A : Matrix m n ℝ) :
    restrictedIsometryConst A 0 = 0 := by
  refine le_antisymm (csInf_le (bddBelow_setOf_isRestrictedIsometry A 0) ?_)
    (restrictedIsometryConst_nonneg A 0)
  rw [Set.mem_ofPred_eq, isRestrictedIsometry_iff]
  refine ⟨le_rfl, fun v hv ↦ ?_⟩
  obtain ⟨S, hS, hvS⟩ := isSparseVec_iff.mp hv
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
  have hv0 : v = 0 := funext fun j ↦ hvS j (by simp [hS0])
  simp [hv0]

/-- Every matrix $W \in \mathbb{R}^{m \times n}$ with orthonormal columns ($W^\top W = I_n$) has
exact restricted isometry constant $\delta_s(W) = 0$ for all $s \in \mathbb{N}$. -/
theorem IsOrthonormalCols.restrictedIsometryConst_eq_zero [DecidableEq n] {W : Matrix m n ℝ}
    (hW : W.IsOrthonormalCols) (s : ℕ) : restrictedIsometryConst W s = 0 :=
  le_antisymm
    (csInf_le (bddBelow_setOf_isRestrictedIsometry W s) (hW.isRestrictedIsometry s le_rfl))
    (restrictedIsometryConst_nonneg W s)

end RestrictedIsometryConst

/-! ### 2. Support-union shifted-Gram, transpose, and block-partition bounds -/

section DisjointBlockCover

variable {n : Type*} [DecidableEq n]

private lemma exists_disjoint_cover_of_card_le_mul (k : ℕ) :
    ∀ (r : ℕ) {Ω : Finset n}, Ω.card ≤ r * k →
      ∃ T : Fin r → Finset n, Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
        Finset.univ.biUnion T = Ω ∧ ∀ i, (T i).card ≤ k
  | 0, Ω, hcard => by
      have hΩ : Ω = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using hcard))
      exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hΩ], fun i ↦ i.elim0⟩
  | r + 1, Ω, hcard => by
      obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq (min_le_right k Ω.card)
      have hsdiff_card : (Ω \ B).card ≤ r * k := by
        have hadd := Finset.card_sdiff_add_card_eq_card hB_sub
        rw [hB_card] at hadd
        have hmul : (r + 1) * k = r * k + k := Nat.succ_mul r k
        omega
      obtain ⟨T', hpair', hcov', hcard'⟩ := exists_disjoint_cover_of_card_le_mul k r hsdiff_card
      have hdisj_B : ∀ i : Fin r, Disjoint B (T' i) := fun i ↦ by
        refine Finset.disjoint_left.mpr fun x hxB hxT ↦ ?_
        have hxU : x ∈ Finset.univ.biUnion T' :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxT⟩
        rw [hcov'] at hxU
        exact (Finset.mem_sdiff.mp hxU).2 hxB
      refine ⟨Fin.cons B T', ?_, ?_, ?_⟩
      · intro i j hij
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact (hij rfl).elim
        · simpa using hdisj_B j'
        · simpa using (hdisj_B i').symm
        · have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
          simpa using hpair' hne
      · have hbi : Finset.univ.biUnion (Fin.cons B T') = B ∪ Finset.univ.biUnion T' := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
            Fin.cons_zero, Fin.cons_succ, Finset.mem_union]
        rw [hbi, hcov', Finset.union_sdiff_of_subset hB_sub]
      · intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · simp [hB_card]
        · simpa using hcard' i'

/-- Every finite subset $\Omega \subseteq n$ of cardinality at most $q$ can be partitioned (when
$k > 0$) into $\lceil q / k \rceil$ pairwise disjoint blocks $T_i$ each of cardinality at most
$k$. -/
theorem exists_disjoint_cover_card_le {k q : ℕ} (hk : 0 < k) {Ω : Finset n}
    (hΩ : Ω.card ≤ q) :
    ∃ T : Fin ⌈(q : ℝ) / (k : ℝ)⌉₊ → Finset n,
      Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
        Finset.univ.biUnion T = Ω ∧ ∀ i, (T i).card ≤ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hceil : (q : ℝ) ≤ (⌈(q : ℝ) / (k : ℝ)⌉₊ : ℝ) * (k : ℝ) :=
    (div_le_iff₀ hk_pos).mp (Nat.le_ceil ((q : ℝ) / (k : ℝ)))
  have hmul : q ≤ ⌈(q : ℝ) / (k : ℝ)⌉₊ * k := by
    exact_mod_cast hceil
  exact exists_disjoint_cover_of_card_le_mul k ⌈(q : ℝ) / (k : ℝ)⌉₊ (hΩ.trans hmul)

end DisjointBlockCover

section VecRestrictNormBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Euclidean norm subadditivity of coordinate restriction over a union:
$\|v_{\Lambda_1 \cup \Lambda_2}\|_2 \le \|v_{\Lambda_1}\|_2 + \|v_{\Lambda_2}\|_2$. -/
theorem vecL2Norm_vecRestrict_union_le (Λ₁ Λ₂ : Finset n) (v : n → ℝ) :
    vecL2Norm (vecRestrict (Λ₁ ∪ Λ₂) v) ≤
      vecL2Norm (vecRestrict Λ₁ v) + vecL2Norm (vecRestrict Λ₂ v) := by
  have hsplit : vecRestrict (Λ₁ ∪ Λ₂) v = vecRestrict Λ₁ v + vecRestrict (Λ₂ \ Λ₁) v := by
    ext j
    by_cases hj₁ : j ∈ Λ₁ <;> by_cases hj₂ : j ∈ Λ₂ <;> simp [hj₁, hj₂]
  have hsdiff : vecRestrict (Λ₂ \ Λ₁) v = vecRestrict (Λ₂ \ Λ₁) (vecRestrict Λ₂ v) := by
    rw [vecRestrict_vecRestrict, Finset.inter_eq_left.mpr Finset.sdiff_subset]
  rw [hsplit]
  exact (vecL2Norm_add_le _ _).trans
    (add_le_add le_rfl (hsdiff ▸ vecL2Norm_vecRestrict_le (Λ₂ \ Λ₁) (vecRestrict Λ₂ v)))

/-- Euclidean norm subadditivity of coordinate restriction over a finite indexed cover: if
$\Omega \subseteq \bigcup_{i \in \iota} T_i$, then
$\|v_\Omega\|_2 \le \sum_{i \in \iota} \|v_{T_i}\|_2$. -/
theorem vecL2Norm_vecRestrict_le_sum_of_biUnion {ι : Type*} [Fintype ι] (T : ι → Finset n)
    {Ω : Finset n} (hcov : Ω ⊆ Finset.univ.biUnion T) (v : n → ℝ) :
    vecL2Norm (vecRestrict Ω v) ≤ ∑ i : ι, vecL2Norm (vecRestrict (T i) v) := by
  classical
  have hbiUnion_sq : ∀ s : Finset ι,
      (∑ j ∈ s.biUnion T, v j ^ 2) ≤ ∑ i ∈ s, ∑ j ∈ T i, v j ^ 2 := by
    intro s₀
    refine Finset.induction_on s₀ (by simp) fun a s ha ih ↦ ?_
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ j ∈ T a ∪ s.biUnion T, v j ^ 2) ≤
        (∑ j ∈ T a, v j ^ 2) + ∑ j ∈ s.biUnion T, v j ^ 2 := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
      exact add_le_add le_rfl
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ sq_nonneg _)
    exact hunion.trans (add_le_add le_rfl ih)
  have hsum_sq : ∀ (f : ι → ℝ), (∀ i, 0 ≤ f i) → ∀ s : Finset ι,
      (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
    intro f hf s₀
    refine Finset.induction_on s₀ (by simp) fun a s ha ih ↦ ?_
    have ha0 : 0 ≤ f a := hf a
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i _ ↦ hf i
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith
  refine (sq_le_sq₀ (vecL2Norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ vecL2Norm_nonneg _)).mp ?_
  calc (vecL2Norm (vecRestrict Ω v)) ^ 2
    _ = ∑ j ∈ Ω, v j ^ 2 := by rw [sq_vecL2Norm, vecL2NormSq_vecRestrict]
    _ ≤ ∑ j ∈ Finset.univ.biUnion T, v j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ i : ι, ∑ j ∈ T i, v j ^ 2 := hbiUnion_sq Finset.univ
    _ = ∑ i : ι, (vecL2Norm (vecRestrict (T i) v)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq_vecL2Norm, vecL2NormSq_vecRestrict]
    _ ≤ (∑ i : ι, vecL2Norm (vecRestrict (T i) v)) ^ 2 :=
        hsum_sq _ (fun i ↦ vecL2Norm_nonneg _) Finset.univ

end VecRestrictNormBounds

section SupportRestrictedGramBounds

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Support-union identity-minus-Gram perturbation bound in terms of the exact restricted isometry
constant: if $|\Omega \cup \mathrm{supp}(v)| \le t$, then
$\|((I - A^\top A) v)_\Omega\|_2 \le \delta_t(A)\,\|v\|_2$. -/
theorem vecL2Norm_vecRestrict_sub_gram_le (A : Matrix m n ℝ) {t : ℕ} {Ω : Finset n}
    {v : n → ℝ} (hcard : (Ω ∪ sparseSupport v).card ≤ t) :
    vecL2Norm (vecRestrict Ω (v - Aᵀ *ᵥ (A *ᵥ v))) ≤
      restrictedIsometryConst A t * vecL2Norm v := by
  let J : Finset n := Ω ∪ sparseSupport v
  have hvJ : ∀ j ∉ J, v j = 0 := fun j hj ↦ by
    by_contra hne
    exact hj (Finset.mem_union_right Ω (mem_sparseSupport_iff.mpr hne))
  have hrew : vecRestrict Ω (v - Aᵀ *ᵥ (A *ᵥ v)) =
      -vecRestrict Ω (vecRestrict J (Aᵀ *ᵥ (A *ᵥ v)) - v) := by
    rw [vecRestrict_sub, vecRestrict_sub, vecRestrict_vecRestrict,
      Finset.inter_eq_left.mpr Finset.subset_union_left, neg_sub]
  rw [hrew, vecL2Norm_neg]
  exact (vecL2Norm_vecRestrict_le Ω _).trans
    ((isRestrictedIsometry_restrictedIsometryConst A t).vecL2Norm_vecRestrict_gram_sub_le hcard
      hvJ)

/-- Support-restricted transpose operator bound in terms of the exact restricted isometry constant:
if $|\Omega| \le t$, then $\|(A^\top u)_\Omega\|_2 \le \sqrt{1 + \delta_t(A)}\,\|u\|_2$. -/
theorem vecL2Norm_vecRestrict_transpose_mulVec_le_ric (A : Matrix m n ℝ) {t : ℕ}
    {Ω : Finset n} (hcard : Ω.card ≤ t) (u : m → ℝ) :
    vecL2Norm (vecRestrict Ω (Aᵀ *ᵥ u)) ≤
      Real.sqrt (1 + restrictedIsometryConst A t) * vecL2Norm u :=
  (isRestrictedIsometry_restrictedIsometryConst A t).vecL2Norm_vecRestrict_transpose_mulVec_le
    hcard u

/-- Block-partition partial-gradient residual bound: for $k > 0$, $|\Omega| \le q$, any $2k$-sparse
vector $v \in \mathbb{R}^n$, and any $\eta \in \mathbb{R}^m$,
$\|(v - A^\top A v + A^\top \eta)_\Omega\|_2 \le \lceil q / k \rceil\,\delta_{3k}(A)\,\|v\|_2 +
\lceil q / k \rceil \sqrt{1 + \delta_k(A)}\,\|\eta\|_2$. -/
theorem vecL2Norm_vecRestrict_sub_gram_add_transpose_le_of_card_le (A : Matrix m n ℝ) {k q : ℕ}
    (hk : 0 < k) {Ω : Finset n} (hΩ : Ω.card ≤ q) {v : n → ℝ} (hv : IsSparseVec (2 * k) v)
    (η : m → ℝ) :
    vecL2Norm (vecRestrict Ω (v - Aᵀ *ᵥ (A *ᵥ v) + Aᵀ *ᵥ η)) ≤
      (⌈(q : ℝ) / (k : ℝ)⌉₊ : ℝ) * restrictedIsometryConst A (3 * k) * vecL2Norm v +
        (⌈(q : ℝ) / (k : ℝ)⌉₊ : ℝ) *
          Real.sqrt (1 + restrictedIsometryConst A k) * vecL2Norm η := by
  obtain ⟨T, _, hcov, hTcard⟩ := exists_disjoint_cover_card_le hk hΩ
  have hv_card : (sparseSupport v).card ≤ 2 * k := isSparseVec_iff_card_sparseSupport_le.mp hv
  have hpiece : ∀ i : Fin ⌈(q : ℝ) / (k : ℝ)⌉₊,
      vecL2Norm (vecRestrict (T i) (v - Aᵀ *ᵥ (A *ᵥ v) + Aᵀ *ᵥ η)) ≤
        restrictedIsometryConst A (3 * k) * vecL2Norm v +
          Real.sqrt (1 + restrictedIsometryConst A k) * vecL2Norm η := fun i ↦ by
    have hcard_3k : (T i ∪ sparseSupport v).card ≤ 3 * k := by
      have hle := Finset.card_union_le (T i) (sparseSupport v)
      have hTi := hTcard i
      omega
    rw [vecRestrict_add]
    exact (vecL2Norm_add_le _ _).trans
      (add_le_add (vecL2Norm_vecRestrict_sub_gram_le A hcard_3k)
        (vecL2Norm_vecRestrict_transpose_mulVec_le_ric A (hTcard i) η))
  calc vecL2Norm (vecRestrict Ω (v - Aᵀ *ᵥ (A *ᵥ v) + Aᵀ *ᵥ η))
    _ ≤ ∑ i : Fin ⌈(q : ℝ) / (k : ℝ)⌉₊,
          vecL2Norm (vecRestrict (T i) (v - Aᵀ *ᵥ (A *ᵥ v) + Aᵀ *ᵥ η)) :=
        vecL2Norm_vecRestrict_le_sum_of_biUnion T hcov.symm.subset _
    _ ≤ ∑ _i : Fin ⌈(q : ℝ) / (k : ℝ)⌉₊,
          (restrictedIsometryConst A (3 * k) * vecL2Norm v +
            Real.sqrt (1 + restrictedIsometryConst A k) * vecL2Norm η) :=
        Finset.sum_le_sum fun i _ ↦ hpiece i
    _ = (⌈(q : ℝ) / (k : ℝ)⌉₊ : ℝ) * restrictedIsometryConst A (3 * k) * vecL2Norm v +
          (⌈(q : ℝ) / (k : ℝ)⌉₊ : ℝ) *
            Real.sqrt (1 + restrictedIsometryConst A k) * vecL2Norm η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end SupportRestrictedGramBounds

/-! ### 3. Unnormalized column coherence and underdetermined sensing matrix witness -/

section ColumnCoherenceToRIP

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma abs_vecL2NormSq_mulVec_sub_le_of_unit_cols {A : Matrix m n ℝ} {μ : ℝ}
    (hunit : ∀ j : n, vecL2NormSq (A.col j) = 1)
    (hcoh : ∀ j₁ j₂ : n, j₁ ≠ j₂ → |dotProduct (A.col j₁) (A.col j₂)| ≤ μ)
    (v : n → ℝ) :
    |vecL2NormSq (A *ᵥ v) - vecL2NormSq v| ≤ μ * ((vecL1Norm v) ^ 2 - vecL2NormSq v) := by
  classical
  have hgram : vecL2NormSq (A *ᵥ v) =
      ∑ j₁ : n, ∑ j₂ : n, dotProduct (A.col j₁) (A.col j₂) * (v j₁ * v j₂) := by
    rw [vecL2NormSq_def]
    simp only [sq, mulVec, dotProduct, Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hexpand : vecL2NormSq (A *ᵥ v) - vecL2NormSq v =
      ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁,
        dotProduct (A.col j₁) (A.col j₂) * (v j₁ * v j₂) := by
    have hsplit : (∑ j₁ : n, ∑ j₂ : n, dotProduct (A.col j₁) (A.col j₂) * (v j₁ * v j₂)) =
        ∑ j₁ : n, (v j₁ ^ 2 + ∑ j₂ ∈ Finset.univ.erase j₁,
          dotProduct (A.col j₁) (A.col j₂) * (v j₁ * v j₂)) := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ
        (fun j₂ ↦ dotProduct (A.col j₁) (A.col j₂) * (v j₁ * v j₂)) (Finset.mem_univ j₁),
        ← vecL2NormSq_eq_dotProduct, hunit j₁]
      exact congrArg₂ (· + ·) (by ring) rfl
    rw [hgram, hsplit, Finset.sum_add_distrib, vecL2NormSq_def, add_sub_cancel_left]
  have hl1_expand : (∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, |v j₁| * |v j₂|) =
      (vecL1Norm v) ^ 2 - vecL2NormSq v := by
    have hsq : (vecL1Norm v) ^ 2 =
        ∑ j₁ : n, (v j₁ ^ 2 + ∑ j₂ ∈ Finset.univ.erase j₁, |v j₁| * |v j₂|) := by
      rw [vecL1Norm_def, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun j₂ ↦ |v j₁| * |v j₂|)
        (Finset.mem_univ j₁), ← sq, sq_abs]
    rw [hsq, vecL2NormSq_def, Finset.sum_add_distrib, add_sub_cancel_left]
  rw [hexpand, ← hl1_expand, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ hj₂ ↦ ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hcoh j₁ j₂ (Finset.ne_of_mem_erase hj₂).symm)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Unnormalized Gershgorin / column-coherence restricted isometry bound: if every column of
$A \in \mathbb{R}^{m \times n}$ has unit Euclidean norm and all distinct column inner products are
bounded in absolute value by $\mu \ge 0$, then $A$ satisfies RIP of order $s \ge 1$ with constant
$(s - 1)\mu$. -/
theorem isRestrictedIsometry_of_unit_cols_and_abs_dotProduct_le {A : Matrix m n ℝ} {μ : ℝ}
    {s : ℕ} (hunit : ∀ j : n, vecL2NormSq (A.col j) = 1)
    (hcoh : ∀ j₁ j₂ : n, j₁ ≠ j₂ → |dotProduct (A.col j₁) (A.col j₂)| ≤ μ)
    (hμ : 0 ≤ μ) (hs : 1 ≤ s) :
    A.IsRestrictedIsometry s (((s : ℝ) - 1) * μ) := by
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  rw [isRestrictedIsometry_iff]
  refine ⟨mul_nonneg (by linarith) hμ, fun v hv ↦ ?_⟩
  obtain ⟨T, hT, hvT⟩ := isSparseVec_iff.mp hv
  have hv_l1 : (vecL1Norm v) ^ 2 ≤ (s : ℝ) * vecL2NormSq v := by
    rw [vecL1Norm_eq_vecL1NormOn_of_support_subset hvT]
    exact (sq_vecL1NormOn_le_card_mul_vecL2NormSq T v).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (vecL2NormSq_nonneg v))
  have habs : |vecL2NormSq (A *ᵥ v) - vecL2NormSq v| ≤ ((s : ℝ) - 1) * μ * vecL2NormSq v := calc
    |vecL2NormSq (A *ᵥ v) - vecL2NormSq v|
      ≤ μ * ((vecL1Norm v) ^ 2 - vecL2NormSq v) :=
          abs_vecL2NormSq_mulVec_sub_le_of_unit_cols hunit hcoh v
    _ ≤ μ * ((s : ℝ) * vecL2NormSq v - vecL2NormSq v) :=
          mul_le_mul_of_nonneg_left (by linarith) hμ
    _ = ((s : ℝ) - 1) * μ * vecL2NormSq v := by ring
  obtain ⟨hL, hU⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

/-- Column-coherence upper bound on the exact restricted isometry constant: if every column of
$A \in \mathbb{R}^{m \times n}$ has unit Euclidean norm and all distinct column inner products are
bounded in absolute value by $\mu \ge 0$, then $\delta_s(A) \le (s - 1)\mu$ for all $s \ge 1$. -/
theorem restrictedIsometryConst_le_of_unit_cols_and_abs_dotProduct_le {A : Matrix m n ℝ} {μ : ℝ}
    {s : ℕ} (hunit : ∀ j : n, vecL2NormSq (A.col j) = 1)
    (hcoh : ∀ j₁ j₂ : n, j₁ ≠ j₂ → |dotProduct (A.col j₁) (A.col j₂)| ≤ μ)
    (hμ : 0 ≤ μ) (hs : 1 ≤ s) :
    restrictedIsometryConst A s ≤ ((s : ℝ) - 1) * μ :=
  isRestrictedIsometry_iff_restrictedIsometryConst_le.mp
    (isRestrictedIsometry_of_unit_cols_and_abs_dotProduct_le hunit hcoh hμ hs)

end ColumnCoherenceToRIP

section AugmentedIdentityDesign

/-- Underdetermined $m \times (m + 1)$ sensing matrix
$A^{(m)} = [I_m \mid m^{-1/2} \mathbf{1}_m] \in \mathbb{R}^{m \times (m + 1)}$ obtained by
appending the unit-norm all-ones column $m^{-1/2} \mathbf{1}_m$ to the $m \times m$ identity
matrix. -/
noncomputable def augmentedIdentityDesign (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦ if j.val < m then (if i.val = j.val then 1 else 0) else (Real.sqrt m)⁻¹

/-- Definitional unfolding of `PaperLib.Matrix.augmentedIdentityDesign`. -/
lemma augmentedIdentityDesign_def (m : ℕ) :
    augmentedIdentityDesign m = Matrix.of fun (i : Fin m) (j : Fin (m + 1)) ↦
      if j.val < m then (if i.val = j.val then (1 : ℝ) else 0) else (Real.sqrt m)⁻¹ := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.augmentedIdentityDesign`. -/
@[simp, grind =]
lemma augmentedIdentityDesign_apply (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    augmentedIdentityDesign m i j =
      if j.val < m then (if i.val = j.val then 1 else 0) else (Real.sqrt m)⁻¹ := by
  rfl

private lemma vecL2NormSq_col_augmentedIdentityDesign {m : ℕ} (hm : 2 ≤ m)
    (j : Fin (m + 1)) : vecL2NormSq ((augmentedIdentityDesign m).col j) = 1 := by
  rw [vecL2NormSq_def]
  by_cases hj : j.val < m
  · let i₀ : Fin m := ⟨j.val, hj⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, hj]
    · intro i _ hne
      have hval : i.val ≠ j.val := fun hv ↦ hne (Fin.ext hv)
      simp [hj, hval]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  · simp only [Matrix.col_apply, augmentedIdentityDesign_apply, hj, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg m)]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_inv_cancel₀ hm_ne

private lemma dotProduct_col_augmentedIdentityDesign_of_lt_last {m : ℕ} {j : Fin (m + 1)}
    (hj : j.val < m) :
    dotProduct ((augmentedIdentityDesign m).col j)
      ((augmentedIdentityDesign m).col (Fin.last m)) = (Real.sqrt m)⁻¹ := by
  let i₀ : Fin m := ⟨j.val, hj⟩
  rw [dotProduct, Finset.sum_eq_single i₀]
  · simp [i₀, hj]
  · intro i _ hne
    have hval : i.val ≠ j.val := fun hv ↦ hne (Fin.ext hv)
    simp [hj, hval]
  · intro h; exact (h (Finset.mem_univ i₀)).elim

private lemma abs_dotProduct_col_augmentedIdentityDesign_le {m : ℕ}
    {j₁ j₂ : Fin (m + 1)} (hne : j₁ ≠ j₂) :
    |dotProduct ((augmentedIdentityDesign m).col j₁)
      ((augmentedIdentityDesign m).col j₂)| ≤ (Real.sqrt m)⁻¹ := by
  by_cases hj₁ : j₁.val < m <;> by_cases hj₂ : j₂.val < m
  · have hzero : dotProduct ((augmentedIdentityDesign m).col j₁)
        ((augmentedIdentityDesign m).col j₂) = 0 := by
      rw [dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Matrix.col_apply, augmentedIdentityDesign_apply, hj₁, hj₂, ↓reduceIte]
      have hne_val : j₁.val ≠ j₂.val := fun hv ↦ hne (Fin.ext hv)
      by_cases hi₁ : i.val = j₁.val
      · simp [hi₁, hne_val]
      · simp [hi₁]
    rw [hzero, abs_zero]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  · have hj₂_eq : j₂ = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    rw [hj₂_eq, dotProduct_col_augmentedIdentityDesign_of_lt_last hj₁,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  · have hj₁_eq : j₁ = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    rw [dotProduct_comm, hj₁_eq, dotProduct_col_augmentedIdentityDesign_of_lt_last hj₂,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  · exfalso; exact hne (Fin.ext (by omega))

/-- For every $m \ge 2$ and $s \ge 1$, the underdetermined $m \times (m + 1)$ matrix
`PaperLib.Matrix.augmentedIdentityDesign m` satisfies the restricted isometry property of order $s$
with constant $(s - 1) / \sqrt{m}$. -/
theorem isRestrictedIsometry_augmentedIdentityDesign {m s : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) :
    (augmentedIdentityDesign m).IsRestrictedIsometry s (((s : ℝ) - 1) / Real.sqrt m) := by
  rw [div_eq_mul_inv]
  exact isRestrictedIsometry_of_unit_cols_and_abs_dotProduct_le
    (vecL2NormSq_col_augmentedIdentityDesign hm)
    (fun _ _ hne ↦ abs_dotProduct_col_augmentedIdentityDesign_le hne)
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) hs

/-- Upper bound on the exact restricted isometry constant of
`PaperLib.Matrix.augmentedIdentityDesign m`: $\delta_s(A^{(m)}) \le (s - 1) / \sqrt{m}$ for all
$m \ge 2$ and $s \ge 1$. -/
theorem restrictedIsometryConst_augmentedIdentityDesign_le {m s : ℕ} (hm : 2 ≤ m)
    (hs : 1 ≤ s) :
    restrictedIsometryConst (augmentedIdentityDesign m) s ≤ ((s : ℝ) - 1) / Real.sqrt m :=
  csInf_le (bddBelow_setOf_isRestrictedIsometry _ _)
    (isRestrictedIsometry_augmentedIdentityDesign hm hs)

/-- Matching $2$-sparse lower bound $m^{-1/2} \le \delta_2(A^{(m)})$ for every $m \ge 2$, witnessed
by the $2$-sparse vector $e_0 - e_m \in \mathbb{R}^{m + 1}$. -/
theorem inv_sqrt_le_restrictedIsometryConst_augmentedIdentityDesign {m : ℕ} (hm : 2 ≤ m) :
    (Real.sqrt m)⁻¹ ≤ restrictedIsometryConst (augmentedIdentityDesign m) 2 := by
  let j₀ : Fin (m + 1) := 0
  let j₁ : Fin (m + 1) := Fin.last m
  have hj₀_ne_j₁ : j₀ ≠ j₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [j₀, j₁] at hv
    omega
  let v : Fin (m + 1) → ℝ := fun j ↦ if j = j₀ then 1 else if j = j₁ then -1 else 0
  have hv_sparse : IsSparseVec 2 v :=
    ⟨{j₀, j₁}, (Finset.card_insert_le j₀ {j₁}).trans (by simp), fun j hj ↦ by
      have hj₀ : j ≠ j₀ := fun h ↦ hj (by simp [h])
      have hj₁ : j ≠ j₁ := fun h ↦ hj (by simp [h])
      simp [v, hj₀, hj₁]⟩
  have hv_norm : vecL2NormSq v = 2 := by
    rw [vecL2NormSq_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ v j ^ 2)
      (Finset.mem_univ j₀), ← Finset.add_sum_erase (Finset.univ.erase j₀) (fun j ↦ v j ^ 2)
      (Finset.mem_erase.mpr ⟨hj₀_ne_j₁.symm, Finset.mem_univ j₁⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁, v j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
        have h0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [v, h0, h1]
    rw [hrest]
    simp only [v, ↓reduceIte, hj₀_ne_j₁.symm]
    norm_num
  have hmul : augmentedIdentityDesign m *ᵥ v =
      (augmentedIdentityDesign m).col j₀ - (augmentedIdentityDesign m).col j₁ := by
    ext i
    rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (Finset.univ.erase j₀) _
        (Finset.mem_erase.mpr ⟨hj₀_ne_j₁.symm, Finset.mem_univ j₁⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁,
        augmentedIdentityDesign m i j * v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
        have h0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [v, h0, h1]
    rw [hrest]
    simp only [v, ↓reduceIte, hj₀_ne_j₁.symm, Pi.sub_apply, Matrix.col_apply]
    ring
  have hAv_norm : vecL2NormSq (augmentedIdentityDesign m *ᵥ v) =
      2 - 2 * (Real.sqrt m)⁻¹ := by
    have hj₀_lt : j₀.val < m := by simp [j₀]; omega
    rw [hmul, vecL2NormSq_sub, vecL2NormSq_col_augmentedIdentityDesign hm j₀,
      vecL2NormSq_col_augmentedIdentityDesign hm j₁,
      dotProduct_col_augmentedIdentityDesign_of_lt_last hj₀_lt]
    ring
  have hlow := (isRestrictedIsometry_restrictedIsometryConst (augmentedIdentityDesign m) 2
    ).lower_bound hv_sparse
  rw [hv_norm, hAv_norm] at hlow
  linarith

/-- Exact second-order restricted isometry constant of the underdetermined sensing matrix
`PaperLib.Matrix.augmentedIdentityDesign m`: $\delta_2(A^{(m)}) = m^{-1/2}$ for every $m \ge 2$. -/
theorem restrictedIsometryConst_augmentedIdentityDesign_two {m : ℕ} (hm : 2 ≤ m) :
    restrictedIsometryConst (augmentedIdentityDesign m) 2 = (Real.sqrt m)⁻¹ := by
  refine le_antisymm ?_ (inv_sqrt_le_restrictedIsometryConst_augmentedIdentityDesign hm)
  exact (restrictedIsometryConst_augmentedIdentityDesign_le hm (by decide : 1 ≤ 2)).trans_eq
    (by norm_num [one_div])

/-- For every $m \ge 2$, the second-order restricted isometry constant of
`PaperLib.Matrix.augmentedIdentityDesign m` lies strictly in $(0, 1)$. -/
theorem restrictedIsometryConst_augmentedIdentityDesign_two_mem_Ioo {m : ℕ} (hm : 2 ≤ m) :
    restrictedIsometryConst (augmentedIdentityDesign m) 2 ∈ Set.Ioo 0 1 := by
  rw [restrictedIsometryConst_augmentedIdentityDesign_two hm]
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt m := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hm_gt1
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hsqrt_gt1⟩

end AugmentedIdentityDesign

end PaperLib.Matrix
