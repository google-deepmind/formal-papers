module

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Exact Tensor-Train Rank and Fixed-Rank TT Manifold

Prefix unfoldings (matricizations) of multiway tensors `((q : Fin d) → Fin (n q)) → R`, exact
tensor-train (TT) unfolding rank profiles `HasTTRank`, and the fixed-rank TT manifold
`lowRankTTManifold` over a field.

## Main declarations

* `TensorTrain.spliceIdx`, `TensorTrain.spliceIdxEquiv`, `TensorTrain.prefixUnfolding`,
  `TensorTrain.prefixUnfolding_eq_zero_iff`.
* `TensorTrain.one_le_rank_prefixUnfolding_of_ne_zero`,
  `TensorTrain.rank_prefixUnfolding_zero_of_ne_zero`,
  `TensorTrain.rank_prefixUnfolding_last_of_ne_zero`,
  `TensorTrain.rank_prefixUnfolding_eq_zero_iff`.
* `TensorTrain.rank_prefixUnfolding_eval_le`,
  `TensorTrain.rank_prefixUnfolding_le_of_admitsTTWithRanks`,
  `TensorTrain.rank_prefixUnfolding_eval_eq_of_isUnit_contractions`.
* `TensorTrain.HasTTRank`, `TensorTrain.hasTTRank_def`, `TensorTrain.lowRankTTManifold`,
  `TensorTrain.lowRankTTManifold_def`, `TensorTrain.mem_lowRankTTManifold_iff`,
  `TensorTrain.hasTTRank_unique`, `TensorTrain.ne_zero_of_hasTTRank`,
  `TensorTrain.not_hasTTRank_zero`, `TensorTrain.zero_not_mem_lowRankTTManifold`,
  `TensorTrain.le_of_hasTTRank_of_admitsTTWithRanks`, `TensorTrain.hasTTRank_smul_iff`,
  `TensorTrain.hasTTRank_outerProd`, `TensorTrain.hasTTRank_eval_of_isUnit_contractions`,
  `TensorTrain.mem_lowRankTTManifold_eval_of_isUnit_contractions`.
* `TensorTrain.mem_lowRankTTManifold_identity_fin_two`,
  `TensorTrain.zero_not_mem_lowRankTTManifold_fin_two`,
  `TensorTrain.outerProd_ones_not_mem_lowRankTTManifold_fin_two`,
  `TensorTrain.exists_hasTTRank_fin_two`, `TensorTrain.exists_not_hasTTRank_fin_two`.

## References

* Behzad Ghahremani, Hessam Babaee, *Implicit Tensor-Train Cross Integration of High-Dimensional
  Nonlinear PDEs via Fiber-Dependency Elimination*, arXiv:2607.23814 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace TensorTrain

/-! ### 1. Prefix-suffix index splicing and prefix unfoldings -/

section PrefixUnfolding
variable {d : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- Splices a prefix multi-index on modes `< k` and a suffix multi-index on modes `≥ k` into a
full multi-index on `Fin d`. -/
def spliceIdx (k : ℕ) (u : (q : {q : Fin d // q.val < k}) → Fin (n q.val))
    (v : (q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) (q : Fin d) : Fin (n q) :=
  if h : q.val < k then u ⟨q, h⟩ else v ⟨q, Nat.le_of_not_lt h⟩

/-- Definitional expansion of `TensorTrain.spliceIdx`. -/
theorem spliceIdx_def (k : ℕ) (u : (q : {q : Fin d // q.val < k}) → Fin (n q.val))
    (v : (q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) (q : Fin d) :
    spliceIdx k u v q = if h : q.val < k then u ⟨q, h⟩ else v ⟨q, Nat.le_of_not_lt h⟩ := by rfl

/-- Evaluating `TensorTrain.spliceIdx` at a prefix coordinate `q.1 < k`. -/
@[simp, grind =] theorem spliceIdx_of_lt {k : ℕ} (u : (q : {q : Fin d // q.val < k}) →
    Fin (n q.val))
    (v : (q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) {q : Fin d} (hq : q.val < k) :
    spliceIdx k u v q = u ⟨q, hq⟩ := dite_eq_left hq

/-- Evaluating `TensorTrain.spliceIdx` at a suffix coordinate `k ≤ q.1`. -/
@[simp, grind =] theorem spliceIdx_of_ge {k : ℕ} (u : (q : {q : Fin d // q.val < k}) →
    Fin (n q.val))
    (v : (q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) {q : Fin d} (hq : k ≤ q.val) :
    spliceIdx k u v q = v ⟨q, hq⟩ := dite_eq_right (Nat.not_lt_of_ge hq)

/-- Equivalence splitting a multi-index on `Fin d` at cut `k` into prefix (`< k`) and suffix
(`≥ k`) multi-indices. -/
def spliceIdxEquiv (d : ℕ) (n : Fin d → ℕ) (k : ℕ) :
    (((q : {q : Fin d // q.val < k}) → Fin (n q.val)) ×
      ((q : {q : Fin d // k ≤ q.val}) → Fin (n q.val))) ≃
    ((q : Fin d) → Fin (n q)) where
  toFun uv := spliceIdx k uv.1 uv.2
  invFun i := (fun q ↦ i q.val, fun q ↦ i q.val)
  left_inv := fun ⟨u, v⟩ ↦ Prod.ext
    (funext fun ⟨q, hq⟩ ↦ spliceIdx_of_lt u v hq)
    (funext fun ⟨q, hq⟩ ↦ spliceIdx_of_ge u v hq)
  right_inv i := funext fun q ↦ by
    by_cases h : q.val < k
    · simp [h]
    · simp [Nat.le_of_not_lt h]

/-- Forward application of `TensorTrain.spliceIdxEquiv`. -/
@[simp, grind =] theorem spliceIdxEquiv_apply (d : ℕ) (n : Fin d → ℕ) (k : ℕ)
    (u : (q : {q : Fin d // q.val < k}) → Fin (n q.val))
    (v : (q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) :
    spliceIdxEquiv d n k (u, v) = spliceIdx k u v := by rfl

/-- Inverse application of `TensorTrain.spliceIdxEquiv`. -/
@[simp, grind =] theorem spliceIdxEquiv_symm_apply (d : ℕ) (n : Fin d → ℕ) (k : ℕ)
    (i : (q : Fin d) → Fin (n q)) :
    (spliceIdxEquiv d n k).symm i =
      (fun q : {q : Fin d // q.val < k} ↦ i q.val, fun q : {q : Fin d // k ≤
          q.val} ↦ i q.val) := by rfl

/-- The `k`-th prefix unfolding (matricization) of a tensor `X`, grouping modes `< k` as rows and
modes `≥ k` as columns. -/
def prefixUnfolding (X : ((q : Fin d) → Fin (n q)) → R) (k : ℕ) :
    Matrix ((q : {q : Fin d // q.val < k}) → Fin (n q.val))
      ((q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) R :=
  Matrix.of fun u v ↦ X (spliceIdx k u v)

/-- Definitional expansion of `TensorTrain.prefixUnfolding`. -/
theorem prefixUnfolding_def (X : ((q : Fin d) → Fin (n q)) → R) (k : ℕ) :
    prefixUnfolding X k = Matrix.of fun u v ↦ X (spliceIdx k u v) := by rfl

/-- Entrywise evaluation of `TensorTrain.prefixUnfolding`. -/
@[simp, grind =] theorem prefixUnfolding_apply (X : ((q : Fin d) → Fin (n q)) → R) (k : ℕ)
    (u : (q : {q : Fin d // q.val < k}) → Fin (n q.val))
    (v : (q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) :
    prefixUnfolding X k u v = X (spliceIdx k u v) := by rfl

/-- The `k`-th prefix unfolding of the zero tensor is the zero matrix. -/
@[simp] theorem prefixUnfolding_zero [Zero R] (k : ℕ) :
    prefixUnfolding (0 : ((q : Fin d) → Fin (n q)) → R) k = 0 := by ext u v; rfl

/-- Scalar multiplication commutes with `TensorTrain.prefixUnfolding`. -/
@[simp] theorem prefixUnfolding_smul [SMul R R] (c : R)
    (X : ((q : Fin d) → Fin (n q)) → R) (k : ℕ) :
    prefixUnfolding (c • X) k = c • prefixUnfolding X k := by ext u v; rfl

/-- A prefix unfolding vanishes if and only if the underlying tensor is zero. -/
theorem prefixUnfolding_eq_zero_iff [Zero R] (X : ((q : Fin d) → Fin (n q)) → R) (k : ℕ) :
    prefixUnfolding X k = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ prefixUnfolding_zero k⟩
  have hsplit : spliceIdx k (fun q : {q : Fin d // q.val < k} ↦ i q.val)
      (fun q : {q : Fin d // k ≤ q.val} ↦ i q.val) = i :=
    (spliceIdxEquiv d n k).apply_symm_apply i
  simpa [hsplit] using congr_fun (congr_fun h (fun q ↦ i q.val)) (fun q ↦ i q.val)

end PrefixUnfolding

/-! ### 2. Unfolding rank bounds for tensor-train decompositions -/

section UnfoldingRank
variable {d : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- Every prefix unfolding of a nonzero tensor over an integral domain has rank at least `1`. -/
theorem one_le_rank_prefixUnfolding_of_ne_zero [CommRing R] [IsDomain R]
    {X : ((q : Fin d) → Fin (n q)) → R} (hX : X ≠ 0) (k : ℕ) :
    1 ≤ (prefixUnfolding X k).rank := by
  have hne : ∃ i, X i ≠ 0 := by by_contra hall; push Not at hall; exact hX (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  let rIdx : Fin 1 → ((q : {q : Fin d // q.val < k}) → Fin (n q.val)) := fun _ q ↦ i₀ q.val
  let cIdx : Fin 1 → ((q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) := fun _ q ↦ i₀ q.val
  have hsplit : spliceIdx k (rIdx 0) (cIdx 0) = i₀ := (spliceIdxEquiv d n k).apply_symm_apply i₀
  have hdet : ((prefixUnfolding X k).submatrix rIdx cIdx).det ≠ 0 := by
    rwa [Matrix.det_fin_one, Matrix.submatrix_apply, prefixUnfolding_apply, hsplit]
  calc 1 = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
    _ = ((prefixUnfolding X k).submatrix rIdx cIdx).rank := (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ (prefixUnfolding X k).rank := Matrix.rank_submatrix_le _ _ _

/-- The `0`-th prefix unfolding of any nonzero tensor over an integral domain has rank `1`. -/
theorem rank_prefixUnfolding_zero_of_ne_zero [CommRing R] [IsDomain R]
    {X : ((q : Fin d) → Fin (n q)) → R} (hX : X ≠ 0) : (prefixUnfolding X 0).rank = 1 := by
  have : IsEmpty {q : Fin d // q.val < 0} := ⟨fun ⟨_, h⟩ ↦ Nat.not_lt_zero _ h⟩
  exact le_antisymm ((Matrix.rank_le_card_height _).trans_eq Fintype.card_unique)
    (one_le_rank_prefixUnfolding_of_ne_zero hX 0)

/-- The `d`-th prefix unfolding of any nonzero tensor over an integral domain has rank `1`. -/
theorem rank_prefixUnfolding_last_of_ne_zero [CommRing R] [IsDomain R]
    {X : ((q : Fin d) → Fin (n q)) → R} (hX : X ≠ 0) : (prefixUnfolding X d).rank = 1 := by
  have : IsEmpty {q : Fin d // d ≤ q.val} := ⟨fun ⟨q, h⟩ ↦ Nat.not_lt_of_ge h q.isLt⟩
  exact le_antisymm ((Matrix.rank_le_card_width _).trans_eq Fintype.card_unique)
    (one_le_rank_prefixUnfolding_of_ne_zero hX d)

/-- A prefix unfolding has rank `0` over an integral domain if and only if the tensor is zero. -/
theorem rank_prefixUnfolding_eq_zero_iff [CommRing R] [IsDomain R]
    (X : ((q : Fin d) → Fin (n q)) → R) (k : ℕ) : (prefixUnfolding X k).rank = 0 ↔ X = 0 := by
  refine ⟨fun hr ↦ ?_, fun h ↦ by rw [h, prefixUnfolding_zero, Matrix.rank_zero]⟩
  by_contra hne; have h1 := one_le_rank_prefixUnfolding_of_ne_zero hne k; omega

/-- Every `k`-th prefix unfolding of `T.eval` has rank at most the `k`-th bond dimension `r k`. -/
theorem rank_prefixUnfolding_eval_le [CommSemiring R] [StrongRankCondition R]
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d) :
    (prefixUnfolding T.eval k).rank ≤ r ⟨k, Nat.lt_succ_of_le hk⟩ := by
  by_cases hα : Nonempty ((q : {q : Fin d // q.val < k}) → Fin (n q.val))
  · by_cases hβ : Nonempty ((q : {q : Fin d // k ≤ q.val}) → Fin (n q.val))
    · obtain ⟨u₀⟩ := hα; obtain ⟨v₀⟩ := hβ
      let P : Matrix ((q : {q : Fin d // q.val < k}) → Fin (n q.val))
          (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R :=
        Matrix.of fun u γ ↦ T.prefixMat k hk (spliceIdx k u v₀) ⟨0, NeZero.pos (r 0)⟩ γ
      let Q : Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩))
          ((q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) R :=
        Matrix.of fun γ v ↦ T.suffixMat k hk (spliceIdx k u₀ v) γ ⟨0, NeZero.pos (r (Fin.last d))⟩
      have hfac : prefixUnfolding T.eval k = P * Q := by
        ext u v
        rw [prefixUnfolding_apply, T.eval_eq_prefixMat_mul_suffixMat k hk, Matrix.mul_apply,
          Matrix.mul_apply]
        refine Finset.sum_congr rfl fun γ _ ↦ congr_arg₂ (· * ·)
          (congr_fun (congr_fun (T.prefixMat_eq_of_eq_lt k hk fun q hq ↦ by simp [hq]) _) _)
          (congr_fun (congr_fun (T.suffixMat_eq_of_eq_ge k hk fun q hq ↦ by simp [hq]) _) _)
      calc (prefixUnfolding T.eval k).rank = (P * Q).rank := by rw [hfac]
        _ ≤ P.rank := Matrix.rank_mul_le_left P Q
        _ ≤ Fintype.card (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) := Matrix.rank_le_card_width P
        _ = r ⟨k, Nat.lt_succ_of_le hk⟩ := Fintype.card_fin _
    · have : IsEmpty ((q : {q : Fin d // k ≤ q.val}) → Fin (n q.val)) := not_nonempty_iff.mp hβ
      exact ((Matrix.rank_le_card_width _).trans_eq Fintype.card_eq_zero).trans (Nat.zero_le _)
  · have : IsEmpty ((q : {q : Fin d // q.val < k}) → Fin (n q.val)) := not_nonempty_iff.mp hα
    exact ((Matrix.rank_le_card_height _).trans_eq Fintype.card_eq_zero).trans (Nat.zero_le _)

/-- If `X` admits a TT decomposition with bond ranks `r`, every `k`-th prefix unfolding of `X` has
rank at most `r k`. -/
theorem rank_prefixUnfolding_le_of_admitsTTWithRanks [CommSemiring R] [StrongRankCondition R]
    {r : Fin (d + 1) → ℕ} {X : ((q : Fin d) → Fin (n q)) → R}
    (hX : AdmitsTTWithRanks r X) (k : Fin (d + 1)) : (prefixUnfolding X k.val).rank ≤ r k := by
  obtain ⟨hr0, hrd, T, hT⟩ := (admitsTTWithRanks_def r X).mp hX
  have : NeZero (r 0) := ⟨by omega⟩; have : NeZero (r (Fin.last d)) := ⟨by omega⟩
  have hTe : T.eval = X := funext fun i ↦ by rw [TTDecomposition.eval_def]; exact hT i
  rw [← hTe]; exact rank_prefixUnfolding_eval_le T k.val (Nat.le_of_lt_succ k.isLt)

/-- If the `k`-th prefix and suffix contraction blocks of `T` at index sets `I` and `J` both have
unit determinant, then the `k`-th prefix unfolding of `T.eval` has exact rank `r k`. -/
theorem rank_prefixUnfolding_eval_eq_of_isUnit_contractions [CommRing R] [Nontrivial R]
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (k : Fin (d + 1))
    (I J : Fin (r k) → (q : Fin d) → Fin (n q))
    (hL : IsUnit (Matrix.of fun α γ : Fin (r k) ↦
      T.prefixMat k.val (Nat.le_of_lt_succ k.isLt) (I α) ⟨0, NeZero.pos (r 0)⟩ γ).det)
    (hR : IsUnit (Matrix.of fun γ β : Fin (r k) ↦
      T.suffixMat k.val (Nat.le_of_lt_succ k.isLt) (J β) γ ⟨0, NeZero.pos (r (Fin.last d))⟩).det) :
    (prefixUnfolding T.eval k.val).rank = r k := by
  let L : Matrix (Fin (r k)) (Fin (r k)) R :=
    Matrix.of fun α γ ↦ T.prefixMat k.val (Nat.le_of_lt_succ k.isLt) (I α) ⟨0, NeZero.pos (r 0)⟩ γ
  let Rmat : Matrix (Fin (r k)) (Fin (r k)) R :=
    Matrix.of fun γ β ↦
      T.suffixMat k.val (Nat.le_of_lt_succ k.isLt) (J β) γ ⟨0, NeZero.pos (r (Fin.last d))⟩
  let rIdx : Fin (r k) → ((q : {q : Fin d // q.val < k.val}) → Fin (n q.val)) := fun α q ↦ I α q.val
  let cIdx : Fin (r k) → ((q : {q : Fin d // k.val ≤ q.val}) → Fin (n q.val)) := fun β q ↦ J β q.val
  have hsub : (prefixUnfolding T.eval k.val).submatrix rIdx cIdx = L * Rmat := by
    ext α β
    simp only [Matrix.submatrix_apply, prefixUnfolding_apply, Matrix.mul_apply, Matrix.of_apply,
      L, Rmat, rIdx, cIdx]
    rw [T.eval_eq_prefixMat_mul_suffixMat k.val (Nat.le_of_lt_succ k.isLt), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ congr_arg₂ (· * ·)
      (congr_fun (congr_fun
        (T.prefixMat_eq_of_eq_lt k.val (Nat.le_of_lt_succ k.isLt) fun q hq ↦ by simp [hq]) _) _)
      (congr_fun (congr_fun
        (T.suffixMat_eq_of_eq_ge k.val (Nat.le_of_lt_succ k.isLt) fun q hq ↦ by simp [hq]) _) _)
  have hdet : IsUnit (L * Rmat).det := by rw [Matrix.det_mul]; exact hL.mul hR
  refine le_antisymm (rank_prefixUnfolding_eval_le T k.val (Nat.le_of_lt_succ k.isLt)) ?_
  calc r k = Fintype.card (Fin (r k)) := (Fintype.card_fin (r k)).symm
    _ = (L * Rmat).rank :=
      (Matrix.rank_of_det_mem_nonZeroDivisors hdet.mem_nonZeroDivisors).symm
    _ = ((prefixUnfolding T.eval k.val).submatrix rIdx cIdx).rank := by rw [hsub]
    _ ≤ (prefixUnfolding T.eval k.val).rank := Matrix.rank_submatrix_le _ _ _

end UnfoldingRank

/-! ### 3. Exact TT rank and fixed-rank TT manifold -/

/-- Predicate asserting that `X` has exact tensor-train rank profile `r : Fin (d + 1) → ℕ`:
unit boundary ranks `r 0 = 1`, `r (Fin.last d) = 1`, and every `k`-th prefix unfolding has
exact matrix rank `r k`. -/
def HasTTRank {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K] (r : Fin (d + 1) → ℕ)
    (X : ((q : Fin d) → Fin (n q)) → K) : Prop :=
  r 0 = 1 ∧ r (Fin.last d) = 1 ∧ ∀ k : Fin (d + 1), (prefixUnfolding X k.val).rank = r k

/-- Definitional expansion of `TensorTrain.HasTTRank`. -/
theorem hasTTRank_def {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K] (r : Fin (d + 1) → ℕ)
    (X : ((q : Fin d) → Fin (n q)) → K) :
    HasTTRank r X ↔
      r 0 = 1 ∧ r (Fin.last d) = 1 ∧ ∀ k : Fin (d + 1), (prefixUnfolding X k.val).rank = r k :=
  Iff.rfl

/-- The fixed-rank tensor-train manifold of tensors over `K` whose prefix unfoldings have exact
rank profile `r` (with unit boundary ranks `r 0 = r (Fin.last d) = 1`). -/
def lowRankTTManifold (d : ℕ) (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (K : Type*) [Field K] :
    Set (((q : Fin d) → Fin (n q)) → K) := {X | HasTTRank r X}

/-- Definitional expansion of `TensorTrain.lowRankTTManifold`. -/
theorem lowRankTTManifold_def (d : ℕ) (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (K : Type*)
    [Field K] : lowRankTTManifold d n r K = {X | HasTTRank r X} := by rfl

section FixedRankManifold
variable {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]

/-- Membership characterization for `TensorTrain.lowRankTTManifold`. -/
@[simp, grind =] theorem mem_lowRankTTManifold_iff {r : Fin (d + 1) → ℕ}
    {X : ((q : Fin d) → Fin (n q)) → K} :
    X ∈ lowRankTTManifold d n r K ↔ HasTTRank r X := Iff.rfl

/-- Exact tensor-train rank profiles are unique. -/
theorem hasTTRank_unique {r₁ r₂ : Fin (d + 1) → ℕ} {X : ((q : Fin d) → Fin (n q)) → K}
    (h₁ : HasTTRank r₁ X) (h₂ : HasTTRank r₂ X) : r₁ = r₂ :=
  funext fun k ↦ by rw [← h₁.2.2 k, h₂.2.2 k]

/-- Any tensor with an exact TT rank profile is nonzero. -/
theorem ne_zero_of_hasTTRank {r : Fin (d + 1) → ℕ} {X : ((q : Fin d) → Fin (n q)) → K}
    (hX : HasTTRank r X) : X ≠ 0 := fun h0 ↦ by
  have hr := hX.2.2 0; rw [h0, prefixUnfolding_zero, Matrix.rank_zero, hX.1] at hr
  exact Nat.zero_ne_one hr

/-- The zero tensor does not have any exact TT rank profile (since boundary rank `1` is
required). -/
theorem not_hasTTRank_zero (r : Fin (d + 1) → ℕ) :
    ¬ HasTTRank r (0 : ((q : Fin d) → Fin (n q)) → K) :=
  fun h ↦ ne_zero_of_hasTTRank h rfl

/-- The zero tensor never lies on the fixed-rank TT manifold. -/
theorem zero_not_mem_lowRankTTManifold (r : Fin (d + 1) → ℕ) :
    (0 : ((q : Fin d) → Fin (n q)) → K) ∉ lowRankTTManifold d n r K :=
  not_hasTTRank_zero r

/-- Minimality of exact TT ranks: if `X` has exact TT rank `r` and admits a TT decomposition with
bond ranks `r'`, then `r k ≤ r' k` for every `k`. -/
theorem le_of_hasTTRank_of_admitsTTWithRanks {r r' : Fin (d + 1) → ℕ}
    {X : ((q : Fin d) → Fin (n q)) → K} (hX : HasTTRank r X) (hX' : AdmitsTTWithRanks r' X)
    (k : Fin (d + 1)) : r k ≤ r' k :=
  hX.2.2 k ▸ rank_prefixUnfolding_le_of_admitsTTWithRanks hX' k

/-- Nonzero scalar multiplication preserves exact TT rank profiles. -/
theorem hasTTRank_smul_iff {r : Fin (d + 1) → ℕ} {X : ((q : Fin d) → Fin (n q)) → K}
    {c : K} (hc : c ≠ 0) : HasTTRank r (c • X) ↔ HasTTRank r X := by
  have hreg : c ∈ nonZeroDivisors K := mem_nonZeroDivisors_of_ne_zero hc
  simp only [HasTTRank, prefixUnfolding_smul, Matrix.rank_smul_of_mem_nonZeroDivisors _ hreg]

/-- Every nonzero outer product of mode vectors has exact TT rank profile `1`. -/
theorem hasTTRank_outerProd {u : (q : Fin d) → Fin (n q) → K} (hu : Matrix.outerProd u ≠ 0) :
    HasTTRank (fun _ ↦ 1) (Matrix.outerProd u) :=
  ⟨rfl, rfl, fun k ↦ le_antisymm
    (rank_prefixUnfolding_le_of_admitsTTWithRanks (admitsTTWithRanks_outerProd u) k)
    (one_le_rank_prefixUnfolding_of_ne_zero hu k.val)⟩

/-- A nonzero TT decomposition `T` with unit boundary ranks whose interior prefix and suffix
contraction blocks have unit determinant realizes the exact TT rank profile `r`. -/
theorem hasTTRank_eval_of_isUnit_contractions {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r K) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hTne : T.eval ≠ 0)
    (hint : ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
      ∃ I J : Fin (r k) → (q : Fin d) → Fin (n q),
        IsUnit (Matrix.of fun α γ : Fin (r k) ↦
          T.prefixMat k.val (Nat.le_of_lt_succ k.isLt) (I α) ⟨0, NeZero.pos (r 0)⟩ γ).det ∧
        IsUnit (Matrix.of fun γ β : Fin (r k) ↦
          T.suffixMat k.val (Nat.le_of_lt_succ k.isLt) (J β) γ ⟨0, NeZero.pos (r
              (Fin.last d))⟩).det) :
    HasTTRank r T.eval := by
  refine ⟨hr0, hrd, fun k ↦ ?_⟩
  by_cases hk0 : k.val = 0
  · have hkeq : k = 0 := Fin.ext hk0
    rw [hkeq, hr0]; exact rank_prefixUnfolding_zero_of_ne_zero hTne
  · by_cases hkd : k.val = d
    · have hkeq : k = Fin.last d := Fin.ext hkd
      rw [hkeq, hrd]; exact rank_prefixUnfolding_last_of_ne_zero hTne
    · obtain ⟨I, J, hL, hR⟩ := hint k (Nat.pos_of_ne_zero hk0) (by have := k.isLt; omega)
      exact rank_prefixUnfolding_eval_eq_of_isUnit_contractions T k I J hL hR

/-- A nonzero TT decomposition `T` with unit boundary ranks and invertible interior prefix/suffix
contraction blocks lies in `TensorTrain.lowRankTTManifold d n r K`. -/
theorem mem_lowRankTTManifold_eval_of_isUnit_contractions {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r K) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (hTne : T.eval ≠ 0)
    (hint : ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
      ∃ I J : Fin (r k) → (q : Fin d) → Fin (n q),
        IsUnit (Matrix.of fun α γ : Fin (r k) ↦
          T.prefixMat k.val (Nat.le_of_lt_succ k.isLt) (I α) ⟨0, NeZero.pos (r 0)⟩ γ).det ∧
        IsUnit (Matrix.of fun γ β : Fin (r k) ↦
          T.suffixMat k.val (Nat.le_of_lt_succ k.isLt) (J β) γ ⟨0, NeZero.pos (r
              (Fin.last d))⟩).det) :
    T.eval ∈ lowRankTTManifold d n r K :=
  hasTTRank_eval_of_isUnit_contractions T hr0 hrd hTne hint

end FixedRankManifold

/-! ### 4. Concrete exact-rank witnesses on `(Fin 2 → Fin 2) → ℝ` -/

/-- Positive witness: the `2 × 2` identity tensor lies in the fixed-rank TT manifold with exact
rank profile `![1, 2, 1]`. -/
theorem mem_lowRankTTManifold_identity_fin_two :
    (fun i : Fin 2 → Fin 2 ↦ if i 0 = i 1 then (1 : ℝ) else 0) ∈
      lowRankTTManifold 2 (fun _ ↦ 2) ![1, 2, 1] ℝ := by
  let X : (Fin 2 → Fin 2) → ℝ := fun i ↦ if i 0 = i 1 then (1 : ℝ) else 0
  have hXne : X ≠ 0 := fun h ↦ by have h0 := congr_fun h (fun _ ↦ 0); simp [X] at h0
  refine ⟨rfl, rfl, fun k ↦ ?_⟩
  fin_cases k
  · exact rank_prefixUnfolding_zero_of_ne_zero hXne
  · let eL : Fin 2 ≃ ((q : {q : Fin 2 // q.val < 1}) → Fin 2) :=
      { toFun := fun a _ ↦ a, invFun := fun u ↦ u ⟨0, Nat.zero_lt_one⟩, left_inv := fun _ ↦ rfl,
        right_inv := fun u ↦ funext fun ⟨q, hq⟩ ↦ by
          have hq0 : q = 0 := Fin.ext (by omega); subst hq0; rfl }
    let eR : Fin 2 ≃ ((q : {q : Fin 2 // 1 ≤ q.val}) → Fin 2) :=
      { toFun := fun b _ ↦ b, invFun := fun v ↦ v ⟨1, le_rfl⟩, left_inv := fun _ ↦ rfl,
        right_inv := fun v ↦ funext fun ⟨q, hq⟩ ↦ by
          have hq1 : q = 1 := Fin.ext (by have := q.isLt; omega); subst hq1; rfl }
    have hsub : (prefixUnfolding X 1).submatrix eL eR = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext a b; simp [X, eL, eR, Matrix.one_apply, spliceIdx_of_lt, spliceIdx_of_ge]
    rw [← Matrix.rank_submatrix (prefixUnfolding X 1) eL eR, hsub, Matrix.rank_one,
      Fintype.card_fin]; rfl
  · exact rank_prefixUnfolding_last_of_ne_zero hXne

/-- Negative witness: the zero tensor on `Fin 2 → Fin 2` does not lie in the fixed-rank TT
manifold with rank profile `![1, 2, 1]`. -/
theorem zero_not_mem_lowRankTTManifold_fin_two :
    (0 : (Fin 2 → Fin 2) → ℝ) ∉ lowRankTTManifold 2 (fun _ ↦ 2) ![1, 2, 1] ℝ :=
  zero_not_mem_lowRankTTManifold ![1, 2, 1]

/-- Negative witness: the rank-one all-ones outer product does not lie in the fixed-rank TT
manifold with exact rank profile `![1, 2, 1]`. -/
theorem outerProd_ones_not_mem_lowRankTTManifold_fin_two :
    Matrix.outerProd (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℝ)) ∉
      lowRankTTManifold 2 (fun _ ↦ 2) ![1, 2, 1] ℝ := fun hmem ↦ by
  have hne : Matrix.outerProd (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℝ)) ≠ 0 :=
    fun h ↦ by have h0 := congr_fun h (fun _ ↦ 0); simp at h0
  have h1 := congr_fun (hasTTRank_unique (hasTTRank_outerProd hne) hmem) 1; simp at h1

/-- Existential positive witness: there exists a nonzero tensor on `(Fin 2 → Fin 2) → ℝ` with
exact TT rank `![1, 2, 1]`. -/
theorem exists_hasTTRank_fin_two :
    ∃ X : (Fin 2 → Fin 2) → ℝ, X ≠ 0 ∧ HasTTRank ![1, 2, 1] X :=
  ⟨_, ne_zero_of_hasTTRank mem_lowRankTTManifold_identity_fin_two,
    mem_lowRankTTManifold_identity_fin_two⟩

/-- Existential negative witness: there exists a nonzero tensor on `(Fin 2 → Fin 2) → ℝ` failing
exact TT rank `![1, 2, 1]`. -/
theorem exists_not_hasTTRank_fin_two :
    ∃ X : (Fin 2 → Fin 2) → ℝ, X ≠ 0 ∧ ¬ HasTTRank ![1, 2, 1] X :=
  ⟨Matrix.outerProd (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℝ)),
    fun h ↦ by have h0 := congr_fun h (fun _ ↦ 0); simp at h0,
    outerProd_ones_not_mem_lowRankTTManifold_fin_two⟩

end TensorTrain
