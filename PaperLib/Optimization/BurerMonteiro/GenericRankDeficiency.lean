module

public import PaperLib.Analysis.Calculus.QuantitativeSard.Federer
public import PaperLib.Optimization.BurerMonteiro.DualSlackOptimality
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Generic Column Rank Deficiency of First-Order Critical Points

Symmetric matrix rank-block Schur factorization, Federer quantitative Sard dimension counting above
the Barvinok–Pataki threshold $p(p + 1) / 2 > m$, and Lebesgue/Haar/Wigner generic column rank
deficiency of first-order critical points on regular Burer–Monteiro manifolds:

- `Optimization.exists_symm_rank_block_factorization`.
- `Optimization.badCostFinSvecSet`, `Optimization.badCostSvecSet`,
  `Optimization.volume_badCostFinSvecSet_eq_zero`, and `Optimization.volume_badCostSvecSet_eq_zero`.
- `Optimization.ae_firstOrderCritical_colRankDeficient_svec`,
  `Optimization.ae_firstOrderCritical_colRankDeficient_symmFrobenius`, and
  `Optimization.ae_wigner_firstOrderCritical_colRankDeficient`.

## Main declarations

- `Optimization.symmMatrixOfSvec`, `Optimization.exists_symm_rank_block_factorization`.
- `Optimization.badCostFinSvecSet`, `Optimization.badCostSvecSet`,
  `Optimization.volume_badCostFinSvecSet_eq_zero`, `Optimization.volume_badCostSvecSet_eq_zero`.
- `Optimization.ae_firstOrderCritical_colRankDeficient_svec`,
  `Optimization.ae_firstOrderCritical_colRankDeficient_symmFrobenius`,
  `Optimization.ae_wigner_firstOrderCritical_colRankDeficient`.
-/

@[expose] public section

open Matrix Set MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Optimization

section SymmBlockFactorization

/-- Canonical symmetric matrix on `ι` associated with an upper-triangular coordinate vector
$v : \mathrm{UpperTriIdx}\;(|\iota|) \to \mathbb{R}$ via
$e_\iota : \mathrm{Fin}\;(|\iota|) \simeq \iota$. -/
noncomputable def symmMatrixOfSvec {ι : Type*} [Fintype ι]
    (eι : Fin (Fintype.card ι) ≃ ι) (v : UpperTriIdx (Fintype.card ι) → ℝ) : Matrix ι ι ℝ :=
  Matrix.reindex eι eι (svecInv v)

theorem symmMatrixOfSvec_def {ι : Type*} [Fintype ι]
    (eι : Fin (Fintype.card ι) ≃ ι) (v : UpperTriIdx (Fintype.card ι) → ℝ) :
    symmMatrixOfSvec eι v = Matrix.reindex eι eι (svecInv v) := rfl

@[simp, grind =]
theorem symmMatrixOfSvec_apply {ι : Type*} [Fintype ι]
    (eι : Fin (Fintype.card ι) ≃ ι) (v : UpperTriIdx (Fintype.card ι) → ℝ) (i j : ι) :
    symmMatrixOfSvec eι v i j = svecInv v (eι.symm i) (eι.symm j) := rfl

/-- Every matrix `symmMatrixOfSvec eι v` is symmetric. -/
theorem isSymm_symmMatrixOfSvec {ι : Type*} [Fintype ι]
    (eι : Fin (Fintype.card ι) ≃ ι) (v : UpperTriIdx (Fintype.card ι) → ℝ) :
    (symmMatrixOfSvec eι v).IsSymm := by
  ext i j
  simp only [symmMatrixOfSvec_apply, transpose_apply]
  exact (isSymm_svecInv v).apply (eι.symm i) (eι.symm j)

/-- Reindexing `svec` of a symmetric matrix recovers the original matrix. -/
theorem symmMatrixOfSvec_svec_submatrix {ι : Type*} [Fintype ι]
    (eι : Fin (Fintype.card ι) ≃ ι) {C : Matrix ι ι ℝ} (hC : C.IsSymm) :
    symmMatrixOfSvec eι (C.submatrix eι eι).svec = C := by
  have hsub_symm : (C.submatrix eι eι).IsSymm := hC.submatrix eι
  rw [symmMatrixOfSvec_def, svecInv_svec hsub_symm]
  ext i j
  simp [reindex_apply, submatrix_apply]

/-- **Symmetric rank-$r$ block pivot factorization**: every symmetric matrix
$S \in \mathrm{Matrix}\;(\mathrm{Fin}\;n)\;(\mathrm{Fin}\;n)\;\mathbb{R}$ of rank $r$ admits
$r \le n$, a coordinate equivalence $e : \mathrm{Fin}\;r \oplus \mathrm{Fin}\;(n - r) \simeq
\mathrm{Fin}\;n$, an upper-triangular vector $a : \mathrm{UpperTriIdx}\;r \to \mathbb{R}$, and a
factor $W : \mathrm{Fin}\;r \to \mathrm{Fin}\;(n - r) \to \mathbb{R}$ such that
$S = \mathrm{reindex}\;e\;e\;(\mathrm{fromBlocks}\;(\mathrm{svecInv}\;a)\;
(\mathrm{svecInv}\;a * \mathrm{of}\;W)\;((\mathrm{of}\;W)^\top * \mathrm{svecInv}\;a)\;
((\mathrm{of}\;W)^\top * \mathrm{svecInv}\;a * \mathrm{of}\;W))$. -/
theorem exists_symm_rank_block_factorization {n r : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (hr : S.rank = r) :
    r ≤ n ∧
      ∃ (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
        (a : UpperTriIdx r → ℝ) (W : Fin r → Fin (n - r) → ℝ),
        S = Matrix.reindex e e
          (Matrix.fromBlocks (svecInv a) (svecInv a * Matrix.of W)
            ((Matrix.of W)ᵀ * svecInv a) ((Matrix.of W)ᵀ * svecInv a * Matrix.of W)) := by
  classical
  have hr_le : r ≤ n := by
    have h := rank_le_card_width S
    rwa [hr, Fintype.card_fin] at h
  refine ⟨hr_le, ?_⟩
  let col : Fin n → (Fin n → ℝ) := fun j i ↦ S i j
  have hrange_eq : LinearMap.range S.mulVecLin = Submodule.span ℝ (Set.range col) := by
    ext v
    rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun ℝ]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
    · rw [← hx]; ext i; simp [col, mulVec, dotProduct, mul_comm]
    · rw [← hx]; ext i; simp [col, mulVec, dotProduct, mul_comm]
  obtain ⟨κ_r, idx, hidx_inj, hspan, hli⟩ := exists_linearIndependent' ℝ col
  have : Finite κ_r := Finite.of_injective idx hidx_inj
  cases nonempty_fintype κ_r
  have hcard_r : Fintype.card κ_r = r := by
    have hf := finrank_span_eq_card hli
    have hrk : Module.finrank ℝ (LinearMap.range S.mulVecLin) = r :=
      S.finrank_range_mulVecLin.trans hr
    rw [hspan, ← hrange_eq, hrk] at hf
    exact hf.symm
  let e_r : Fin r ≃ κ_r := (Fintype.equivFinOfCardEq hcard_r).symm
  let f₁ : Fin r → Fin n := idx ∘ e_r
  have hf₁_inj : Function.Injective f₁ := hidx_inj.comp e_r.injective
  let img₁ : Finset (Fin n) := Finset.univ.image f₁
  have hcard_img₁ : img₁.card = r := by
    rw [Finset.card_image_of_injective _ hf₁_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_compl : Fintype.card {j : Fin n // j ∉ img₁} = n - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard_img₁]
  let e_c : Fin (n - r) ≃ {j : Fin n // j ∉ img₁} :=
    (Fintype.equivFinOfCardEq hcard_compl).symm
  let eFun : Fin r ⊕ Fin (n - r) → Fin n := Sum.elim f₁ (fun s ↦ (e_c s).val)
  have heFun_inj : Function.Injective eFun := by
    rintro (q₁ | s₁) (q₂ | s₂) h
    · exact congr_arg Sum.inl (hf₁_inj h)
    · exfalso; exact (e_c s₂).property (Finset.mem_image.mpr ⟨q₁, Finset.mem_univ q₁, h⟩)
    · exfalso; exact (e_c s₁).property (Finset.mem_image.mpr ⟨q₂, Finset.mem_univ q₂, h.symm⟩)
    · exact congr_arg Sum.inr (e_c.injective (Subtype.ext h))
  have heFun_bij : Function.Bijective eFun := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨heFun_inj, ?_⟩
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n := Equiv.ofBijective eFun heFun_bij
  have hrange_f₁ : Set.range (col ∘ f₁) = Set.range (col ∘ idx) := by
    ext v
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨e_r q, hq⟩, fun ⟨k, hk⟩ ↦ ⟨e_r.symm k, by simpa [f₁] using hk⟩⟩
  have hex_W : ∀ s : Fin (n - r), ∃ w : Fin r → ℝ,
      ∑ q : Fin r, w q • col (e (Sum.inl q)) = col (e (Sum.inr s)) := fun s ↦ by
    have hmem : col (e (Sum.inr s)) ∈ Submodule.span ℝ (Set.range (col ∘ f₁)) := by
      rw [hrange_f₁, hspan]; exact Submodule.subset_span ⟨e (Sum.inr s), rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  let W : Fin r → Fin (n - r) → ℝ := fun q s ↦ Classical.choose (hex_W s) q
  have hW_col : ∀ (s : Fin (n - r)) (i : Fin n),
      S i (e (Sum.inr s)) = ∑ q : Fin r, W q s * S i (e (Sum.inl q)) := fun s i ↦ by
    have h := congr_fun (Classical.choose_spec (hex_W s)) i
    simpa [col, W, mul_comm] using h.symm
  let A₁₁ : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun q₁ q₂ ↦ S (e (Sum.inl q₁)) (e (Sum.inl q₂))
  have hA₁₁_symm : A₁₁.IsSymm := by
    ext q₁ q₂; simp only [A₁₁, transpose_apply, of_apply]
    exact hS.apply (e (Sum.inl q₁)) (e (Sum.inl q₂))
  refine ⟨e, A₁₁.svec, W, ?_⟩
  rw [svecInv_svec hA₁₁_symm]
  have hsub : S.submatrix e e =
      Matrix.fromBlocks A₁₁ (A₁₁ * Matrix.of W)
        ((Matrix.of W)ᵀ * A₁₁) ((Matrix.of W)ᵀ * A₁₁ * Matrix.of W) := by
    ext (q₁ | s₁) (q₂ | s₂)
    · rfl
    · simp only [submatrix_apply, fromBlocks_apply₁₂, Matrix.mul_apply, A₁₁, of_apply]
      rw [hW_col s₂ (e (Sum.inl q₁))]
      exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    · simp only [submatrix_apply, fromBlocks_apply₂₁, Matrix.mul_apply, transpose_apply,
        A₁₁, of_apply]
      rw [hS.apply (e (Sum.inl q₂)) (e (Sum.inr s₁)), hW_col s₁ (e (Sum.inl q₂))]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [hS.apply (e (Sum.inl q)) (e (Sum.inl q₂))]
    · simp only [submatrix_apply, fromBlocks_apply₂₂, Matrix.mul_apply, transpose_apply,
        A₁₁, of_apply]
      rw [hW_col s₂ (e (Sum.inr s₁))]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [hS.apply (e (Sum.inl q₂)) (e (Sum.inr s₁)),
        hW_col s₁ (e (Sum.inl q₂)), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [hS.apply (e (Sum.inl q₁)) (e (Sum.inl q₂))]; ring
  rw [← hsub]; ext i j; simp [reindex_apply, submatrix_apply]

end SymmBlockFactorization

section BadCostMeasureZero

/-- Set of upper-triangular cost vectors $v : \mathrm{UpperTriIdx}\;n \to \mathbb{R}$ on `Fin n`
for which `svecInv v` admits a first-order critical point of full column rank
($\mathrm{rank}(Y) = |\tau|$). -/
def badCostFinSvecSet {n : ℕ} {κ : Type*} [Fintype κ]
    (A : κ → Matrix (Fin n) (Fin n) ℝ) (b : κ → ℝ) (τ : Type*) [Fintype τ] :
    Set (UpperTriIdx n → ℝ) :=
  {v | ∃ Y : Matrix (Fin n) τ ℝ,
    IsFirstOrderCritical A b (svecInv v) Y ∧ Y.rank = Fintype.card τ}

theorem badCostFinSvecSet_def {n : ℕ} {κ : Type*} [Fintype κ]
    (A : κ → Matrix (Fin n) (Fin n) ℝ) (b : κ → ℝ) (τ : Type*) [Fintype τ] :
    badCostFinSvecSet A b τ =
      {v | ∃ Y : Matrix (Fin n) τ ℝ,
        IsFirstOrderCritical A b (svecInv v) Y ∧ Y.rank = Fintype.card τ} := rfl

@[simp, grind =]
theorem mem_badCostFinSvecSet_iff {n : ℕ} {κ τ : Type*} [Fintype κ] [Fintype τ]
    {A : κ → Matrix (Fin n) (Fin n) ℝ} {b : κ → ℝ} {v : UpperTriIdx n → ℝ} :
    v ∈ badCostFinSvecSet A b τ ↔
      ∃ Y : Matrix (Fin n) τ ℝ,
        IsFirstOrderCritical A b (svecInv v) Y ∧ Y.rank = Fintype.card τ := Iff.rfl

/-- Set of upper-triangular cost vectors $v : \mathrm{UpperTriIdx}\;(|\iota|) \to \mathbb{R}$ for
which `symmMatrixOfSvec eι v` admits a first-order critical point of full column rank
($\mathrm{rank}(Y) = |\tau|$). -/
def badCostSvecSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (τ : Type*) [Fintype τ]
    (eι : Fin (Fintype.card ι) ≃ ι) : Set (UpperTriIdx (Fintype.card ι) → ℝ) :=
  {v | ∃ Y : Matrix ι τ ℝ,
    IsFirstOrderCritical A b (symmMatrixOfSvec eι v) Y ∧ Y.rank = Fintype.card τ}

theorem badCostSvecSet_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (τ : Type*) [Fintype τ]
    (eι : Fin (Fintype.card ι) ≃ ι) :
    badCostSvecSet A b τ eι =
      {v | ∃ Y : Matrix ι τ ℝ,
        IsFirstOrderCritical A b (symmMatrixOfSvec eι v) Y ∧ Y.rank = Fintype.card τ} := rfl

@[simp, grind =]
theorem mem_badCostSvecSet_iff {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {eι : Fin (Fintype.card ι) ≃ ι}
    {v : UpperTriIdx (Fintype.card ι) → ℝ} :
    v ∈ badCostSvecSet A b τ eι ↔
      ∃ Y : Matrix ι τ ℝ,
        IsFirstOrderCritical A b (symmMatrixOfSvec eι v) Y ∧ Y.rank = Fintype.card τ := Iff.rfl

private noncomputable def badParamMap {n r : ℕ} {κ : Type*} [Fintype κ]
    (A' : κ → Matrix (Fin n) (Fin n) ℝ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n)
    (x : (UpperTriIdx r → ℝ) × (Fin r → Fin (n - r) → ℝ) × (κ → ℝ)) :
    UpperTriIdx n → ℝ :=
  (Matrix.reindex e e
      (Matrix.fromBlocks (svecInv x.1) (svecInv x.1 * Matrix.of x.2.1)
        ((Matrix.of x.2.1)ᵀ * svecInv x.1)
        ((Matrix.of x.2.1)ᵀ * svecInv x.1 * Matrix.of x.2.1)) +
    sdpAdjoint A' x.2.2).svec

private lemma contDiff_badParamMap {n r : ℕ} {κ : Type*} [Fintype κ]
    (A' : κ → Matrix (Fin n) (Fin n) ℝ) (e : Fin r ⊕ Fin (n - r) ≃ Fin n) :
    ContDiff ℝ 1 (badParamMap A' e) := by
  let Dom := (UpperTriIdx r → ℝ) × (Fin r → Fin (n - r) → ℝ) × (κ → ℝ)
  have h_svecInv : ∀ q₁ q₂ : Fin r, ContDiff ℝ 1 (fun x : Dom ↦ svecInv x.1 q₁ q₂) :=
      fun q₁ q₂ ↦ by
    let L : (UpperTriIdx r → ℝ) →ₗ[ℝ] ℝ :=
      { toFun a := svecInv a q₁ q₂
        map_add' a₁ a₂ := by rw [svecInv_add]; rfl
        map_smul' c a := by rw [svecInv_smul]; rfl }
    exact L.toContinuousLinearMap.contDiff.comp contDiff_fst
  have h_W : ∀ (q : Fin r) (s : Fin (n - r)), ContDiff ℝ 1 (fun x : Dom ↦ x.2.1 q s) :=
      fun q s ↦ by
    let p₁ : (Fin r → Fin (n - r) → ℝ) →L[ℝ] (Fin (n - r) → ℝ) := ContinuousLinearMap.proj q
    let p₂ : (Fin (n - r) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj s
    exact p₂.contDiff.comp (p₁.contDiff.comp (contDiff_fst.comp contDiff_snd))
  have h_mu : ∀ k : κ, ContDiff ℝ 1 (fun x : Dom ↦ x.2.2 k) := fun k ↦ by
    let pk : (κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
    exact pk.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have h_block : ∀ u v : Fin r ⊕ Fin (n - r), ContDiff ℝ 1 (fun x : Dom ↦
      Matrix.fromBlocks (svecInv x.1) (svecInv x.1 * Matrix.of x.2.1)
        ((Matrix.of x.2.1)ᵀ * svecInv x.1)
        ((Matrix.of x.2.1)ᵀ * svecInv x.1 * Matrix.of x.2.1) u v) := by
    rintro (q₁ | s₁) (q₂ | s₂)
    · exact h_svecInv q₁ q₂
    · simp only [fromBlocks_apply₁₂, Matrix.mul_apply, of_apply]
      exact ContDiff.sum fun q _ ↦ (h_svecInv q₁ q).mul (h_W q s₂)
    · simp only [fromBlocks_apply₂₁, Matrix.mul_apply, transpose_apply, of_apply]
      exact ContDiff.sum fun q _ ↦ (h_W q s₁).mul (h_svecInv q q₂)
    · simp only [fromBlocks_apply₂₂, Matrix.mul_apply, transpose_apply, of_apply]
      exact ContDiff.sum fun q₂ _ ↦
        (ContDiff.sum fun q₁ _ ↦ (h_W q₁ s₁).mul (h_svecInv q₁ q₂)).mul (h_W q₂ s₂)
  have h_mat : ∀ i j : Fin n, ContDiff ℝ 1 (fun x : Dom ↦
      (Matrix.reindex e e
          (Matrix.fromBlocks (svecInv x.1) (svecInv x.1 * Matrix.of x.2.1)
            ((Matrix.of x.2.1)ᵀ * svecInv x.1)
            ((Matrix.of x.2.1)ᵀ * svecInv x.1 * Matrix.of x.2.1)) +
        sdpAdjoint A' x.2.2) i j) := fun i j ↦ by
    simp only [Matrix.add_apply, reindex_apply, submatrix_apply, sdpAdjoint_def,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (h_block (e.symm i) (e.symm j)).add
      (ContDiff.sum fun k _ ↦ (h_mu k).mul contDiff_const)
  let M_fn : Dom → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    Matrix.reindex e e
      (Matrix.fromBlocks (svecInv x.1) (svecInv x.1 * Matrix.of x.2.1)
        ((Matrix.of x.2.1)ᵀ * svecInv x.1)
        ((Matrix.of x.2.1)ᵀ * svecInv x.1 * Matrix.of x.2.1)) +
      sdpAdjoint A' x.2.2
  refine contDiff_pi.mpr fun idx ↦ ?_
  by_cases h : idx.val.1 = idx.val.2
  · have hfn : (fun x : Dom ↦ badParamMap A' e x idx) = fun x ↦ M_fn x idx.val.1 idx.val.2 :=
      funext fun x ↦ by change (M_fn x).svec idx = _; simp only [svec_apply, h, ↓reduceIte]
    rw [hfn]; exact h_mat idx.val.1 idx.val.2
  · have hfn : (fun x : Dom ↦ badParamMap A' e x idx) = fun x ↦ √2 * M_fn x idx.val.1 idx.val.2 :=
      funext fun x ↦ by change (M_fn x).svec idx = _; simp only [svec_apply, h, ↓reduceIte]
    rw [hfn]; exact contDiff_const.mul (h_mat idx.val.1 idx.val.2)

private lemma param_dim_lt_upperTri {n p r m : ℕ} (hp_le : p ≤ n) (hr_le : r ≤ n - p)
    (hm_lt : m < p * (p + 1) / 2) :
    r * (r + 1) / 2 + r * (n - r) + m < n * (n + 1) / 2 := by
  have hr_n : r ≤ n := hr_le.trans (Nat.sub_le n p)
  let ℓ := n - r
  have h_n_eq : r + ℓ = n := Nat.add_sub_of_le hr_n
  have hp_le_ℓ : p ≤ ℓ := by dsimp [ℓ]; omega
  obtain ⟨kr, hkr⟩ := Nat.even_mul_succ_self r
  obtain ⟨kℓ, hkℓ⟩ := Nat.even_mul_succ_self ℓ
  obtain ⟨kn, hkn⟩ := Nat.even_mul_succ_self n
  obtain ⟨kp, hkp⟩ := Nat.even_mul_succ_self p
  have hr2 : r * (r + 1) = 2 * kr := by omega
  have hℓ2 : ℓ * (ℓ + 1) = 2 * kℓ := by omega
  have hn2 : n * (n + 1) = 2 * kn := by omega
  have hp2 : p * (p + 1) = 2 * kp := by omega
  have hdiv_r : r * (r + 1) / 2 = kr := by rw [hr2, Nat.mul_div_right _ (by positivity)]
  have hdiv_n : n * (n + 1) / 2 = kn := by rw [hn2, Nat.mul_div_right _ (by positivity)]
  have hdiv_p : p * (p + 1) / 2 = kp := by rw [hp2, Nat.mul_div_right _ (by positivity)]
  have hmul_pℓ : p * (p + 1) ≤ ℓ * (ℓ + 1) := Nat.mul_le_mul hp_le_ℓ (by omega)
  have hkp_le_kℓ : kp ≤ kℓ := by omega
  have hid2 : 2 * (kr + r * ℓ + kℓ) = 2 * kn := by
    calc 2 * (kr + r * ℓ + kℓ)
        = 2 * kr + 2 * r * ℓ + 2 * kℓ := by ring
      _ = r * (r + 1) + 2 * r * ℓ + ℓ * (ℓ + 1) := by rw [← hr2, ← hℓ2]
      _ = (r + ℓ) * ((r + ℓ) + 1) := by ring
      _ = n * (n + 1) := by rw [h_n_eq]
      _ = 2 * kn := hn2
  rw [hdiv_r, hdiv_n]
  rw [hdiv_p] at hm_lt
  change kr + r * ℓ + m < kn
  omega

private lemma volume_iUnion_badParamMap_eq_zero {n p : ℕ} {κ : Type*} [Fintype κ]
    (A' : κ → Matrix (Fin n) (Fin n) ℝ) (hp_le : p ≤ n)
    (hm : Fintype.card κ < p * (p + 1) / 2) :
    volume (⋃ r : Fin (n - p + 1), ⋃ e : Fin r.val ⊕ Fin (n - r.val) ≃ Fin n,
      Set.range (badParamMap A' e)) = 0 := by
  refine measure_iUnion_null fun r ↦ measure_iUnion_null fun e ↦ ?_
  rw [← hausdorffMeasure_pi_real]
  refine MeasureTheory.hausdorffMeasure_range_eq_zero_of_finrank_lt (contDiff_badParamMap A' e) ?_
  have hfin : Module.finrank ℝ
      ((UpperTriIdx r.val → ℝ) × (Fin r.val → Fin (n - r.val) → ℝ) × (κ → ℝ)) =
      r.val * (r.val + 1) / 2 + r.val * (n - r.val) + Fintype.card κ := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, card_upperTriIdx,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, add_assoc]
  rw [hfin, card_upperTriIdx]
  exact Nat.cast_lt.mpr (param_dim_lt_upperTri hp_le (Nat.lt_succ_iff.mp r.isLt) hm)

/-- **Lebesgue nullity of `badCostFinSvecSet`**: whenever $|\kappa| < |\tau|(|\tau| + 1) / 2$ and
every $A_k$ is symmetric, `badCostFinSvecSet A b τ` has Lebesgue `volume` equal to `0`. -/
theorem volume_badCostFinSvecSet_eq_zero {n : ℕ} {κ τ : Type*} [Fintype κ] [Fintype τ]
    {A : κ → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k, (A k).IsSymm) (b : κ → ℝ)
    (hm : Fintype.card κ < Fintype.card τ * (Fintype.card τ + 1) / 2) :
    volume (badCostFinSvecSet A b τ) = 0 := by
  let p := Fintype.card τ
  by_cases hp_le : p ≤ n
  · refine measure_mono_null (fun v ⟨Y, hfoc, hY_rk⟩ ↦ ?_)
      (volume_iUnion_badParamMap_eq_zero A hp_le hm)
    let S := bmDualSlack A (svecInv v) Y
    have hS_symm : S.IsSymm := isSymm_bmDualSlack hA (isSymm_svecInv v) Y
    have hSY0 : S * Y = 0 := (isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero.mp hfoc).2
    have hrk_sum : S.rank + p ≤ n := by
      have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hSY0
      rwa [hY_rk, Fintype.card_fin] at h
    have hr_lt : S.rank < n - p + 1 := by omega
    obtain ⟨_, e, a, W, hS_fac⟩ := exists_symm_rank_block_factorization hS_symm rfl
    let μ := bmMultipliers A (svecInv v) Y
    have hv_eq : badParamMap A e (a, W, μ) = v := by
      have hsum_mat : S + sdpAdjoint A μ = svecInv v := by
        ext i j
        simp only [S, bmDualSlack_def, Matrix.add_apply, Matrix.sub_apply]
        abel
      unfold badParamMap
      rw [← hS_fac, hsum_mat, svec_svecInv]
    exact Set.mem_iUnion.mpr ⟨⟨S.rank, hr_lt⟩, Set.mem_iUnion.mpr ⟨e, ⟨(a, W, μ), hv_eq⟩⟩⟩
  · have hemp : badCostFinSvecSet A b τ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨Y, _, hY_rk⟩
      have hle := rank_le_card_height Y
      rw [hY_rk, Fintype.card_fin] at hle
      exact hp_le hle
    rw [hemp, measure_empty]

/-- **Lebesgue nullity of `badCostSvecSet`**: whenever $|\kappa| < |\tau|(|\tau| + 1) / 2$ and
every $A_k$ is symmetric, `badCostSvecSet A b τ eι` has Lebesgue `volume` equal to `0`. -/
theorem volume_badCostSvecSet_eq_zero {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) (b : κ → ℝ)
    (eι : Fin (Fintype.card ι) ≃ ι)
    (hm : Fintype.card κ < Fintype.card τ * (Fintype.card τ + 1) / 2) :
    volume (badCostSvecSet A b τ eι) = 0 := by
  let n := Fintype.card ι
  let p := Fintype.card τ
  by_cases hp_le : p ≤ n
  · let A' : κ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (A k).submatrix eι eι
    refine measure_mono_null (fun v ⟨Y, hfoc, hY_rk⟩ ↦ ?_)
      (volume_iUnion_badParamMap_eq_zero A' hp_le hm)
    let S := bmDualSlack A (symmMatrixOfSvec eι v) Y
    have hS_symm : S.IsSymm := isSymm_bmDualSlack hA (isSymm_symmMatrixOfSvec eι v) Y
    have hSY0 : S * Y = 0 := (isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero.mp hfoc).2
    have hrk_sum : S.rank + p ≤ n := by
      have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hSY0
      rwa [hY_rk] at h
    let S' : Matrix (Fin n) (Fin n) ℝ := S.submatrix eι eι
    have hS'_symm : S'.IsSymm := hS_symm.submatrix eι
    have hS'_rk : S'.rank = S.rank := S.rank_submatrix eι eι
    have hr_lt : S'.rank < n - p + 1 := by rw [hS'_rk]; omega
    obtain ⟨_, e, a, W, hS'_fac⟩ := exists_symm_rank_block_factorization hS'_symm rfl
    let μ := bmMultipliers A (symmMatrixOfSvec eι v) Y
    have hv_eq : badParamMap A' e (a, W, μ) = v := by
      have hC_sub : (symmMatrixOfSvec eι v).submatrix eι eι = svecInv v := by
        ext i j; simp [symmMatrixOfSvec_def, reindex_apply, submatrix_apply]
      have hsum_mat : S' + sdpAdjoint A' μ = svecInv v := by
        rw [← hC_sub]
        ext i j
        simp only [S', A', S, bmDualSlack_def, sdpAdjoint_def, submatrix_apply,
          Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]
        abel
      unfold badParamMap
      rw [← hS'_fac, hsum_mat, svec_svecInv]
    exact Set.mem_iUnion.mpr ⟨⟨S'.rank, hr_lt⟩, Set.mem_iUnion.mpr ⟨e, ⟨(a, W, μ), hv_eq⟩⟩⟩
  · have hemp : badCostSvecSet A b τ eι = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨Y, _, hY_rk⟩
      have hle := rank_le_card_height Y
      rw [hY_rk] at hle
      exact hp_le hle
    rw [hemp, measure_empty]

/-- **Generic rank deficiency (`svec` Lebesgue formulation)**: if $|\kappa| < |\tau|(|\tau|+1)/2$
and every $A_k$ is symmetric, then for `volume`-almost every
$v \in \mathrm{UpperTriIdx}\;(|\iota|) \to \mathbb{R}$, every first-order critical point of
`symmMatrixOfSvec eι v` on `bmManifold A b τ` has column rank strictly less than $|\tau|$. -/
theorem ae_firstOrderCritical_colRankDeficient_svec {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    [Fintype τ] {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) (b : κ → ℝ)
    (eι : Fin (Fintype.card ι) ≃ ι)
    (hm : Fintype.card κ < Fintype.card τ * (Fintype.card τ + 1) / 2) :
    ∀ᵐ v ∂(volume : Measure (UpperTriIdx (Fintype.card ι) → ℝ)),
      ∀ Y : Matrix ι τ ℝ,
        IsFirstOrderCritical A b (symmMatrixOfSvec eι v) Y → Y.rank < Fintype.card τ := by
  have hnull := volume_badCostSvecSet_eq_zero hA b eι hm
  rw [ae_iff]
  refine measure_mono_null (fun v hv ↦ ?_) hnull
  push Not at hv
  obtain ⟨Y, hfoc, hge⟩ := hv
  exact ⟨Y, hfoc, le_antisymm (rank_le_card_width Y) hge⟩

/-- **Generic rank deficiency (`SymmFrobenius` Haar-measure formulation)**: on `Fin n`, for *any*
additive Haar measure $\mu$ on $\mathbb{S}^n = \mathrm{Matrix.SymmFrobenius}\;(\mathrm{Fin}\;n)$,
if $|\kappa| < |\tau|(|\tau| + 1) / 2$ and every $A_k$ is symmetric, then for $\mu$-almost every
$C \in \mathrm{Matrix.SymmFrobenius}\;(\mathrm{Fin}\;n)$, every first-order critical point of
`C.toMatrix` on `bmManifold A b τ` has column rank strictly less than $|\tau|$. -/
theorem ae_firstOrderCritical_colRankDeficient_symmFrobenius {n : ℕ} {κ τ : Type*}
    [Fintype κ] [Fintype τ] {A : κ → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k, (A k).IsSymm)
    (b : κ → ℝ) (hm : Fintype.card κ < Fintype.card τ * (Fintype.card τ + 1) / 2)
    [MeasurableSpace (SymmFrobenius (Fin n))] [BorelSpace (SymmFrobenius (Fin n))]
    (μ : Measure (SymmFrobenius (Fin n))) [μ.IsAddHaarMeasure] :
    ∀ᵐ C ∂μ, ∀ Y : Matrix (Fin n) τ ℝ,
      IsFirstOrderCritical A b C.toMatrix Y → Y.rank < Fintype.card τ := by
  let L := (SymmFrobenius.svecLinearEquiv n).toContinuousLinearEquiv
  have : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  have hac : μ.map L ≪ (volume : Measure (UpperTriIdx n → ℝ)) :=
    absolutelyContinuous_isAddHaarMeasure (μ.map L) volume
  have hnull_map : (μ.map L) (badCostFinSvecSet A b τ) = 0 :=
    hac (volume_badCostFinSvecSet_eq_zero hA b hm)
  have hnull_pre : μ (L ⁻¹' badCostFinSvecSet A b τ) = 0 :=
    preimage_null_of_map_null L.continuous.aemeasurable hnull_map
  rw [ae_iff]
  refine measure_mono_null (fun C hC ↦ ?_) hnull_pre
  push Not at hC
  obtain ⟨Y, hfoc, hge⟩ := hC
  have hLC : svecInv (L C) = C.toMatrix := svecInv_svec C.isSymm_toMatrix
  refine ⟨Y, ?_, le_antisymm (rank_le_card_width Y) hge⟩
  rwa [hLC]

/-- **Generic rank deficiency under random symmetric perturbations (Wigner / smooth analysis)**:
for any deterministic symmetric cost matrix $C_0 \in \mathbb{S}^n$, nonzero scale $\sigma \ne 0$,
and random symmetric matrix
$W : \Omega \to \mathrm{Matrix}\;(\mathrm{Fin}\;n)\;(\mathrm{Fin}\;n)\;\mathbb{R}$
whose upper-triangular vectorization $\omega \mapsto (W\;\omega).\mathrm{svec}$ has law absolutely
continuous with respect to Lebesgue `volume` on `UpperTriIdx n → ℝ` (for instance, a Gaussian
Orthogonal Ensemble or continuous Wigner matrix), if $|\kappa| < |\tau|(|\tau| + 1) / 2$, then
for $P$-almost every $\omega$, every first-order critical point of $C_0 + \sigma \cdot W(\omega)$
on `bmManifold A b τ` has column rank strictly less than $|\tau|$. -/
theorem ae_wigner_firstOrderCritical_colRankDeficient {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {κ τ : Type*} [Fintype κ] [Fintype τ]
    {A : κ → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ k, (A k).IsSymm) (b : κ → ℝ)
    {C₀ : Matrix (Fin n) (Fin n) ℝ} (hC₀ : C₀.IsSymm) {σ : ℝ} (hσ : σ ≠ 0)
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW_symm : ∀ ω, (W ω).IsSymm)
    (hW_meas : AEMeasurable (fun ω ↦ (W ω).svec) P)
    (hW_ac : P.map (fun ω ↦ (W ω).svec) ≪ (volume : Measure (UpperTriIdx n → ℝ)))
    (hm : Fintype.card κ < Fintype.card τ * (Fintype.card τ + 1) / 2) :
    ∀ᵐ ω ∂P, ∀ Y : Matrix (Fin n) τ ℝ,
      IsFirstOrderCritical A b (C₀ + σ • W ω) Y → Y.rank < Fintype.card τ := by
  let S := badCostFinSvecSet A b τ
  have hS_null : volume S = 0 := volume_badCostFinSvecSet_eq_zero hA b hm
  let T : Set (UpperTriIdx n → ℝ) := (fun u ↦ C₀.svec + u) ⁻¹' S
  have hT_null : volume T = 0 := by
    rw [measure_preimage_add volume C₀.svec S]
    exact hS_null
  have hsmul_null : volume ((σ • ·) ⁻¹' T) = 0 := by
    rw [addHaar_preimage_smul volume hσ T, hT_null, mul_zero]
  have hpre_null : P ((fun ω ↦ (W ω).svec) ⁻¹' ((σ • ·) ⁻¹' T)) = 0 :=
    preimage_null_of_map_null hW_meas (hW_ac hsmul_null)
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hpre_null
  push Not at hω
  obtain ⟨Y, hfoc, hge⟩ := hω
  have hpert_symm : (C₀ + σ • W ω).IsSymm := hC₀.add ((hW_symm ω).smul σ)
  have hsvec_eq : svecInv (C₀.svec + σ • (W ω).svec) = C₀ + σ • W ω := by
    rw [← svec_smul, ← svec_add, svecInv_svec hpert_symm]
  change C₀.svec + σ • (W ω).svec ∈ S
  refine ⟨Y, ?_, le_antisymm (rank_le_card_width Y) hge⟩
  rwa [hsvec_eq]

end BadCostMeasureZero

section Fin2Witness

/-- Concrete `Fin 2` witness on $n = p = 2, m = 1$ ($1 < 2 \cdot 3 / 2 = 3$) exhibiting both a
degenerate cost matrix $C_{\mathrm{bad}} = I_2$ inside the measure-zero locus
`badCostFinSvecSet A b (Fin 2)` and a generic cost matrix $C_{\mathrm{good}} = \mathrm{diag}(1, 2)$
outside it. -/
theorem exists_bad_and_good_cost_fin2 :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 2
    let Cbad : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Cgood : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
    volume (badCostFinSvecSet A b (Fin 2)) = 0 ∧
      Cbad.svec ∈ badCostFinSvecSet A b (Fin 2) ∧
      Cgood.svec ∉ badCostFinSvecSet A b (Fin 2) := by
  dsimp only
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 2
  let Cbad : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Cgood : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  have hA : ∀ k, (A k).IsSymm := fun _ ↦ isSymm_one
  have hvol : volume (badCostFinSvecSet A b (Fin 2)) = 0 :=
    volume_badCostFinSvecSet_eq_zero hA b (by decide)
  have hbad : Cbad.svec ∈ badCostFinSvecSet A b (Fin 2) := by
    rw [mem_badCostFinSvecSet_iff, svecInv_svec isSymm_one]
    let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    have hY₀_mem : Y₀ ∈ bmManifold A b (Fin 2) := by
      rw [mem_bmManifold_iff]
      ext k; fin_cases k
      simp [sdpLinearMap_apply, A, b, Y₀, Matrix.trace, Matrix.diag_apply]
    have hG : bmGramMatrix A Y₀ = Matrix.of ![![2]] := by
      ext i j; fin_cases i; fin_cases j
      rw [bmGramMatrix_apply, Matrix.frobenius_real_inner_eq_sum_mul]
      simp [A, Y₀, Fin.sum_univ_two]; norm_num
    have hG_inv : (bmGramMatrix A Y₀)⁻¹ = Matrix.of ![![(1 / 2 : ℝ)]] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hG]; ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
    have hmu : bmMultipliers A Cbad Y₀ = fun _ ↦ 1 := by
      ext k; fin_cases k
      have hm : bmMultipliers A Cbad Y₀ =
          (bmGramMatrix A Y₀)⁻¹ *ᵥ sdpLinearMap A (Cbad * (Y₀ * Y₀ᵀ)) :=
        bmMultipliers_def A Cbad Y₀
      rw [hm, hG_inv]
      simp [sdpLinearMap_apply, A, Cbad, Y₀, Matrix.trace, Matrix.diag_apply, mulVec, dotProduct]
    have hS : bmDualSlack A Cbad Y₀ = 0 := by
      rw [bmDualSlack_def, hmu]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Cbad, sdpAdjoint_def, A]
    have hfoc : IsFirstOrderCritical A b Cbad Y₀ := by
      rw [isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero]
      exact ⟨hY₀_mem, by rw [hS, Matrix.zero_mul]⟩
    have hrk : Y₀.rank = Fintype.card (Fin 2) := by
      have htop : LinearMap.range Y₀.mulVecLin = ⊤ :=
        LinearMap.range_eq_top.mpr fun x ↦ ⟨x, by simp [Y₀]⟩
      rw [← Y₀.finrank_range_mulVecLin, htop, finrank_top, Module.finrank_pi]
    exact ⟨Y₀, hfoc, hrk⟩
  have hgood : Cgood.svec ∉ badCostFinSvecSet A b (Fin 2) := by
    have hCg_symm : Cgood.IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Cgood]
    rw [mem_badCostFinSvecSet_iff, svecInv_svec hCg_symm]
    rintro ⟨Y, hfoc, hY_rk⟩
    have hSY0 : bmDualSlack A Cgood Y * Y = 0 :=
      (isFirstOrderCritical_iff_bmDualSlack_mul_eq_zero.mp hfoc).2
    have hrk_le := Matrix.rank_add_rank_le_card_of_mul_eq_zero hSY0
    rw [hY_rk, Fintype.card_fin] at hrk_le
    have hS_rk0 : (bmDualSlack A Cgood Y).rank = 0 := by omega
    have hS0 : bmDualSlack A Cgood Y = 0 := by
      ext i j
      by_contra hij_ne
      have hv_ne : (bmDualSlack A Cgood Y).mulVecLin (Pi.single j 1) ≠ 0 := fun hv ↦ by
        have hij := congr_fun hv i
        apply hij_ne
        fin_cases j <;> simpa [mulVec, dotProduct, Fin.sum_univ_two] using hij
      have hmem : (bmDualSlack A Cgood Y).mulVecLin (Pi.single j 1) ∈
          LinearMap.range (bmDualSlack A Cgood Y).mulVecLin := ⟨Pi.single j 1, rfl⟩
      have h1 : 1 ≤ (bmDualSlack A Cgood Y).rank := by
        rw [← Matrix.finrank_range_mulVecLin]
        exact (finrank_span_singleton (K := ℝ) hv_ne).symm.le.trans
          (Submodule.finrank_mono (Submodule.span_le.mpr ∘ Set.singleton_subset_iff.mpr <| hmem))
      omega
    rw [bmDualSlack_def, sdpAdjoint_def, Fin.sum_univ_one] at hS0
    have h00 := congr_fun (congr_fun hS0 0) 0
    have h11 := congr_fun (congr_fun hS0 1) 1
    simp [Cgood, A] at h00 h11
    linarith
  exact ⟨hvol, hbad, hgood⟩

end Fin2Witness

end Optimization
