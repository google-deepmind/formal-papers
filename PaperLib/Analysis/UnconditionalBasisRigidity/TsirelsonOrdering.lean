module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonConcavity
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Algebra.Order.Chebyshev

/-!
# Biorthogonal Matrix, Median Ordering, and Truncation Equivalence in `T^{(2)}`

Given a normalized unconditional Schauder basis `u` of `TsirelsonConvexified 𝕜 2`, we construct:
1. Row and column bounds for the biorthogonal weight matrix
   `biorthWeight u n j = ‖u n j‖ * ‖u.coord n (basisVec 𝕜 2 j)‖`.
2. The median index `medianIdx u hu n` splitting each row's mass at `1 / 2`, the counting bound
   `card_medianIdx_le`, and the lexicographic-rank bijection `permEquiv u hu : ℕ ≃ ℕ` making
   `medianIdx u hu ∘ (permEquiv u hu).symm` monotone.
3. **Truncation Equivalence** (`norm_sq_le_tNorm_trunc`, instantiated for both left tails
   `j ≤ medianIdx u hu n` and right tails `medianIdx u hu n ≤ j`), proved via Hahn–Banach,
   Rademacher orthogonality, the Rademacher `4`th moment bound, and `2`-concavity of `T`.
-/

public section

open Filter Function Set
open scoped BigOperators ENNReal NNReal

namespace Tsirelson

section Ordering

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Part 1: Biorthogonal Matrix Row and Column Bounds -/

/-- For a normalized unconditional Schauder basis `u` of `TsirelsonConvexified 𝕜 2`, every
coordinate functional has operator norm at most `u.nnnormProjBound`. -/
theorem norm_coord_le (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) :
    ‖u.coord n‖ ≤ (u.nnNormProjBound : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun x ↦ ?_
  have hproj : u.proj {n} x = u.coord n x • u n := by simp
  have hnorm : ‖u.coord n x‖ = ‖u.proj {n} x‖ := by
    rw [hproj, norm_smul, GeneralSchauderBasis.isNormalized_iff.1 hu n, mul_one]
  rw [hnorm]
  exact (u.proj {n}).le_of_opNorm_le (u.norm_proj_le_nnNormProjBound {n}) x

/-- The `(n, j)` entry of the biorthogonal weight matrix:
`‖u n j‖ * ‖u.coord n (basisVec 𝕜 2 j)‖`. -/
@[expose] noncomputable def biorthWeight
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2)) (n j : ℕ) : ℝ :=
  ‖u n j‖ * ‖u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j)‖

/-- Every biorthogonal weight is nonnegative. -/
theorem biorthWeight_nonneg (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (n j : ℕ) : 0 ≤ biorthWeight u n j :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Absolute value of a biorthogonal weight equals the weight itself. -/
@[simp] theorem abs_biorthWeight (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (n j : ℕ) : |biorthWeight u n j| = biorthWeight u n j :=
  abs_of_nonneg (biorthWeight_nonneg u n j)

private noncomputable def unitPhase (z : 𝕜) : 𝕜 :=
  if z = 0 then 0 else starRingEnd 𝕜 z / (‖z‖ : 𝕜)

private lemma norm_unitPhase_le_one (z : 𝕜) : ‖unitPhase z‖ ≤ 1 := by
  unfold unitPhase
  split_ifs with hz
  · simp
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
    rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hpos, div_self hpos.ne']

private lemma unitPhase_mul_eq_norm (z : 𝕜) : unitPhase z * z = (‖z‖ : 𝕜) := by
  unfold unitPhase
  split_ifs with hz
  · simp [hz]
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
    have hne : (‖z‖ : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
    calc (starRingEnd 𝕜 z / (‖z‖ : 𝕜)) * z
        = (starRingEnd 𝕜 z * z) / (‖z‖ : 𝕜) := by rw [div_mul_eq_mul_div]
      _ = ((‖z‖ : 𝕜) ^ 2) / (‖z‖ : 𝕜) := by rw [RCLike.conj_mul]
      _ = (‖z‖ : 𝕜) := by rw [sq, mul_div_cancel_left₀ _ hne]

/-- **Row-sum upper bound**: every finite row sum of `biorthWeight u` is at most
`u.nnnormProjBound`. -/
theorem sum_biorthWeight_row_le
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, biorthWeight u n j ≤ (u.nnNormProjBound : ℝ) := by
  let c (j : ℕ) : 𝕜 := u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j)
  let θ (j : ℕ) : 𝕜 := unitPhase (c j)
  let y : TsirelsonConvexified 𝕜 2 :=
    ∑ j ∈ s, (θ j * u n j) • TsirelsonConvexified.basisVec 𝕜 2 j
  have hy_coord (k : ℕ) : y k = if k ∈ s then θ k * u n k else 0 := by
    simp only [y, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
      TsirelsonConvexified.basisVec_apply, Pi.single_apply]
    by_cases hk : k ∈ s
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk; simp [hjk.symm]
      · intro h; exact absurd hk h
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
      simp [hjk]
  have hy_norm : ‖y‖ ≤ 1 := by
    calc ‖y‖ ≤ ‖u n‖ := by
          refine TsirelsonConvexified.norm_le_of_norm_coord_le fun k ↦ ?_
          rw [hy_coord k]
          split_ifs
          · calc ‖θ k * u n k‖ = ‖θ k‖ * ‖u n k‖ := norm_mul _ _
              _ ≤ 1 * ‖u n k‖ :=
                  mul_le_mul_of_nonneg_right (norm_unitPhase_le_one _) (norm_nonneg _)
              _ = ‖u n k‖ := one_mul _
          · simp
      _ = 1 := GeneralSchauderBasis.isNormalized_iff.1 hu n
  have hval : u.coord n y = ((∑ j ∈ s, biorthWeight u n j : ℝ) : 𝕜) := by
    simp only [y, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc θ j * u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j)
        = θ j * c j := by simp only [c, mul_assoc]
      _ = (‖c j‖ : 𝕜) := unitPhase_mul_eq_norm (c j)
      _ = (biorthWeight u n j : 𝕜) := by simp only [c, biorthWeight, norm_mul]
  have hnn : 0 ≤ ∑ j ∈ s, biorthWeight u n j :=
    Finset.sum_nonneg fun j _ ↦ biorthWeight_nonneg u n j
  calc ∑ j ∈ s, biorthWeight u n j
      = ‖((∑ j ∈ s, biorthWeight u n j : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hnn]
    _ = ‖u.coord n y‖ := by rw [hval]
    _ ≤ ‖u.coord n‖ * ‖y‖ := (u.coord n).le_opNorm y
    _ ≤ (u.nnNormProjBound : ℝ) * 1 :=
        mul_le_mul (norm_coord_le u hu n) hy_norm (norm_nonneg y) (NNReal.coe_nonneg _)
    _ = (u.nnNormProjBound : ℝ) := mul_one _

/-- Every row of `biorthWeight u` is summable. -/
theorem summable_biorthWeight_row
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) :
    Summable (fun j ↦ biorthWeight u n j) :=
  summable_of_sum_le (fun j ↦ biorthWeight_nonneg u n j)
    (fun s ↦ sum_biorthWeight_row_le u hu n s)

/-- **Row-sum lower bound**: every row of `biorthWeight u` has total sum at least `1`. -/
theorem one_le_tsum_biorthWeight_row
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) :
    1 ≤ ∑' j, biorthWeight u n j := by
  have hexp := (TsirelsonConvexified.unconditionalBasis 𝕜 2).expansion (u n)
  have hmap : HasSum (fun j ↦ u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j)) 1 := by
    have h1 := hexp.map (u.coord n) (u.coord n).continuous
    have hortho : u.coord n (u n) = 1 := by simpa using u.ortho n n
    rw [hortho] at h1
    refine h1.congr_fun fun j ↦ ?_
    simp [TsirelsonConvexified.unconditionalBasis_coord,
      TsirelsonConvexified.unconditionalBasis_apply, TsirelsonConvexified.coordCLM_apply]
  have htend : Tendsto
      (fun s : Finset ℕ ↦ ‖∑ j ∈ s, u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j)‖)
      (SummationFilter.unconditional ℕ).filter (nhds 1) := by
    simpa only [norm_one] using hmap.norm
  have hle : ∀ s : Finset ℕ,
      ‖∑ j ∈ s, u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j)‖ ≤
        ∑' j, biorthWeight u n j := fun s ↦ by
    calc ‖∑ j ∈ s, u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j)‖
        ≤ ∑ j ∈ s, ‖u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j)‖ :=
          norm_sum_le s _
      _ = ∑ j ∈ s, biorthWeight u n j :=
          Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ ∑' j, biorthWeight u n j :=
          (summable_biorthWeight_row u hu n).sum_le_tsum s (fun j _ ↦ biorthWeight_nonneg u n j)
  exact le_of_tendsto htend (Eventually.of_forall hle)

/-- **Column-sum upper bound**: every finite column sum of `biorthWeight u` is at most
`4 * u.nnnormProjBound`. -/
theorem sum_biorthWeight_col_le
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (j : ℕ) (s : Finset ℕ) :
    ∑ n ∈ s, biorthWeight u n j ≤ 4 * (u.nnNormProjBound : ℝ) := by
  let c (n : ℕ) : 𝕜 := u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j) * u n j
  let θ (n : ℕ) : 𝕜 := unitPhase (c n)
  let z : TsirelsonConvexified 𝕜 2 :=
    ∑ n ∈ s, θ n • u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j) • u n
  have hz_norm : ‖z‖ ≤ 4 * (u.nnNormProjBound : ℝ) := by
    have h := u.norm_sum_smul_coord_smul_le u.norm_proj_le_nnNormProjBound s zero_le_one
      (fun n _ ↦ norm_unitPhase_le_one (c n)) (TsirelsonConvexified.basisVec 𝕜 2 j)
    rw [TsirelsonConvexified.norm_basisVec, mul_one, mul_one] at h
    exact h
  have hz_j : z j = ((∑ n ∈ s, biorthWeight u n j : ℝ) : 𝕜) := by
    simp only [z, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc θ n * (u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j) * u n j)
        = θ n * c n := rfl
      _ = (‖c n‖ : 𝕜) := unitPhase_mul_eq_norm (c n)
      _ = (biorthWeight u n j : 𝕜) := by
          simp only [c, biorthWeight, norm_mul, mul_comm]
  have hnn : 0 ≤ ∑ n ∈ s, biorthWeight u n j :=
    Finset.sum_nonneg fun n _ ↦ biorthWeight_nonneg u n j
  calc ∑ n ∈ s, biorthWeight u n j
      = ‖((∑ n ∈ s, biorthWeight u n j : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hnn]
    _ = ‖z j‖ := by rw [hz_j]
    _ ≤ ‖z‖ := TsirelsonConvexified.coord_norm_le_norm z j
    _ ≤ 4 * (u.nnNormProjBound : ℝ) := hz_norm

/-! ### Part 2: Median Index, Counting Bound, and Lex-Rank Permutation -/

private lemma exists_medianIdx
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) :
    ∃ k : ℕ, (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), biorthWeight u n j := by
  have htend := (summable_biorthWeight_row u hu n).hasSum.tendsto_sum_nat
  have hlt : (1 / 2 : ℝ) < ∑' j, biorthWeight u n j :=
    lt_of_lt_of_le (by norm_num) (one_le_tsum_biorthWeight_row u hu n)
  have hev : ∀ᶠ k in atTop, (1 / 2 : ℝ) < ∑ j ∈ Finset.range k, biorthWeight u n j :=
    htend.eventually (lt_mem_nhds hlt)
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨k, hk.le.trans ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ k))
    fun j _ _ ↦ biorthWeight_nonneg u n j

/-- The median coordinate `m n` of `u n`: the least `k` such that the prefix sum of
`biorthWeight u n` through `k` is at least `1 / 2`. -/
noncomputable def medianIdx
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) : ℕ :=
  Nat.find (exists_medianIdx u hu n)

/-- The prefix sum of `biorthWeight u n` through `medianIdx u hu n` is at least `1 / 2`. -/
theorem half_le_sum_biorthWeight_left
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) :
    (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (medianIdx u hu n + 1), biorthWeight u n j :=
  Nat.find_spec (exists_medianIdx u hu n)

/-- The strict prefix sum of `biorthWeight u n` before `medianIdx u hu n` is less than `1 / 2`. -/
theorem sum_biorthWeight_strict_left_lt_half
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) :
    ∑ j ∈ Finset.range (medianIdx u hu n), biorthWeight u n j < 1 / 2 := by
  cases hm : medianIdx u hu n with
  | zero => simp
  | succ k =>
    have hlt : k < medianIdx u hu n := by rw [hm]; exact Nat.lt_succ_self k
    have hnot := Nat.find_min (exists_medianIdx u hu n) hlt
    exact lt_of_not_ge hnot

/-- The left-tail `tsum` of `biorthWeight u n` on `{j | j ≤ medianIdx u hu n}` is at least
`1 / 2`. -/
theorem half_le_tsum_biorthWeight_left
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) :
    (1 / 2 : ℝ) ≤ ∑' j, if j ≤ medianIdx u hu n then biorthWeight u n j else 0 := by
  have heq : (∑' j, if j ≤ medianIdx u hu n then biorthWeight u n j else 0) =
      ∑ j ∈ Finset.range (medianIdx u hu n + 1), biorthWeight u n j := by
    rw [tsum_eq_sum (s := Finset.range (medianIdx u hu n + 1))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)]
    · intro j hj
      have hnot : ¬ j ≤ medianIdx u hu n := fun hle ↦
        hj (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
      simp [hnot]
  rw [heq]
  exact half_le_sum_biorthWeight_left u hu n

/-- The right-tail `tsum` of `biorthWeight u n` on `{j | medianIdx u hu n ≤ j}` is at least
`1 / 2`. -/
theorem half_le_tsum_biorthWeight_right
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) :
    (1 / 2 : ℝ) ≤ ∑' j, if medianIdx u hu n ≤ j then biorthWeight u n j else 0 := by
  set m := medianIdx u hu n
  have hsum := summable_biorthWeight_row u hu n
  have hsum_lt : Summable (fun j ↦ if j < m then biorthWeight u n j else 0) :=
    Summable.of_nonneg_of_le
      (fun j ↦ by split_ifs <;> [exact biorthWeight_nonneg u n j; exact le_rfl])
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact biorthWeight_nonneg u n j]) hsum
  have hsum_ge : Summable (fun j ↦ if m ≤ j then biorthWeight u n j else 0) :=
    Summable.of_nonneg_of_le
      (fun j ↦ by split_ifs <;> [exact biorthWeight_nonneg u n j; exact le_rfl])
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact biorthWeight_nonneg u n j]) hsum
  have hsplit : (fun j ↦ biorthWeight u n j) =
      fun j ↦ (if j < m then biorthWeight u n j else 0) +
        (if m ≤ j then biorthWeight u n j else 0) := by
    ext j
    by_cases h : j < m
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  have htsum_eq : ∑' j, biorthWeight u n j =
      (∑ j ∈ Finset.range m, biorthWeight u n j) +
        ∑' j, if m ≤ j then biorthWeight u n j else 0 := by
    conv_lhs => rw [hsplit]
    rw [hsum_lt.tsum_add hsum_ge]
    congr 1
    rw [tsum_eq_sum (s := Finset.range m)]
    · refine Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.1 hj]
    · intro j hj; simp [Finset.mem_range.not.1 hj]
  have h1 := one_le_tsum_biorthWeight_row u hu n
  have h2 := sum_biorthWeight_strict_left_lt_half u hu n
  linarith

/-- Integer counting constant `⌈8 * K_u⌉` bounding how many indices share `medianIdx ≤ M`. -/
@[expose] noncomputable def countFactor
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2)) : ℕ :=
  Nat.ceil (8 * (u.nnNormProjBound : ℝ))

/-- `1 ≤ countFactor u`. -/
theorem one_le_countFactor (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2)) :
    1 ≤ countFactor u := by
  have hK := one_le_nnnormProjBound u
  exact Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have hle : 8 * (u.nnNormProjBound : ℝ) ≤ (countFactor u : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hle
    linarith

/-- **Counting bound**: at most `countFactor u * (M + 1)` basis indices have
`medianIdx u hu n ≤ M`. -/
theorem card_medianIdx_le
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (M : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, medianIdx u hu n ≤ M) :
    s.card ≤ countFactor u * (M + 1) := by
  have hreal : (s.card : ℝ) ≤ 8 * (u.nnNormProjBound : ℝ) * ((M : ℝ) + 1) := by
    have h1 : (1 / 2 : ℝ) * (s.card : ℝ) ≤
        ∑ n ∈ s, ∑ j ∈ Finset.range (M + 1), biorthWeight u n j := by
      calc (1 / 2 : ℝ) * (s.card : ℝ)
          = ∑ _n ∈ s, (1 / 2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ n ∈ s, ∑ j ∈ Finset.range (medianIdx u hu n + 1), biorthWeight u n j :=
            Finset.sum_le_sum fun n _ ↦ half_le_sum_biorthWeight_left u hu n
        _ ≤ ∑ n ∈ s, ∑ j ∈ Finset.range (M + 1), biorthWeight u n j :=
            Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ (hs n hn)))
              fun j _ _ ↦ biorthWeight_nonneg u n j
    have h2 : ∑ n ∈ s, ∑ j ∈ Finset.range (M + 1), biorthWeight u n j ≤
        ((M : ℝ) + 1) * (4 * (u.nnNormProjBound : ℝ)) := by
      rw [Finset.sum_comm]
      calc ∑ j ∈ Finset.range (M + 1), ∑ n ∈ s, biorthWeight u n j
          ≤ ∑ _j ∈ Finset.range (M + 1), (4 * (u.nnNormProjBound : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ sum_biorthWeight_col_le u j s
        _ = ((M : ℝ) + 1) * (4 * (u.nnNormProjBound : ℝ)) := by
            simp [Nat.cast_add]
    linarith
  have hnat : (s.card : ℝ) ≤ ((countFactor u * (M + 1) : ℕ) : ℝ) := by
    push_cast
    exact hreal.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  exact_mod_cast hnat

/-- For every `M : ℕ`, the set `{k : ℕ | medianIdx u hu k ≤ M}` is finite. -/
theorem finite_medianIdx_le
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (M : ℕ) :
    {k : ℕ | medianIdx u hu k ≤ M}.Finite := by
  by_contra hinf
  have hinf' : {k : ℕ | medianIdx u hu k ≤ M}.Infinite := hinf
  obtain ⟨s, hs_sub, hs_card⟩ := hinf'.exists_subset_card_eq (countFactor u * (M + 1) + 1)
  have hle := card_medianIdx_le u hu M s fun n hn ↦ hs_sub hn
  omega

private def lexLt (m : ℕ → ℕ) (a b : ℕ) : Prop :=
  m a < m b ∨ (m a = m b ∧ a < b)

private instance instDecidableLexLt (m : ℕ → ℕ) (a b : ℕ) : Decidable (lexLt m a b) :=
  inferInstanceAs (Decidable (m a < m b ∨ (m a = m b ∧ a < b)))

private noncomputable def rankSet (m : ℕ → ℕ) (hm : ∀ M, {k : ℕ | m k ≤ M}.Finite) (n : ℕ) :
    Finset ℕ :=
  (hm (m n)).toFinset.filter (fun k ↦ lexLt m k n)

private lemma mem_rankSet {m : ℕ → ℕ} {hm : ∀ M, {k : ℕ | m k ≤ M}.Finite} {k n : ℕ} :
    k ∈ rankSet m hm n ↔ lexLt m k n := by
  simp only [rankSet, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le

private noncomputable def lexRank (m : ℕ → ℕ) (hm : ∀ M, {k : ℕ | m k ≤ M}.Finite) (n : ℕ) : ℕ :=
  (rankSet m hm n).card

private lemma lexRank_lt_of_lexLt {m : ℕ → ℕ} {hm : ∀ M, {k : ℕ | m k ≤ M}.Finite}
    {a b : ℕ} (hab : lexLt m a b) : lexRank m hm a < lexRank m hm b := by
  refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_rankSet] at hk ⊢
    rcases hk with h1 | ⟨h1, h2⟩ <;> rcases hab with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩
  · have ha : a ∈ rankSet m hm a := hsub (mem_rankSet.2 hab)
    rw [mem_rankSet] at ha
    rcases ha with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt

private lemma lexRank_injective {m : ℕ → ℕ} (hm : ∀ M, {k : ℕ | m k ≤ M}.Finite) :
    Function.Injective (lexRank m hm) := by
  intro a b hab
  by_contra hne
  have htri : lexLt m a b ∨ lexLt m b a := by
    rcases lt_trichotomy (m a) (m b) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy a b with h' | h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact absurd h' hne
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  rcases htri with h | h
  · exact (lexRank_lt_of_lexLt h).ne hab
  · exact (lexRank_lt_of_lexLt h).ne hab.symm

private lemma lexRank_surjective {m : ℕ → ℕ} (hm : ∀ M, {k : ℕ | m k ≤ M}.Finite) :
    Function.Surjective (lexRank m hm) := by
  classical
  intro r
  have hex : ∃ n, r ≤ lexRank m hm n := by
    by_contra hall
    push Not at hall
    have hcard : (Finset.range (r + 1)).card ≤ (Finset.range r).card :=
      Finset.card_le_card_of_injOn (lexRank m hm)
        (fun k _ ↦ Finset.mem_range.2 (hall k))
        (fun a _ b _ h ↦ lexRank_injective hm h)
    simp at hcard
  have hexM : ∃ M, ∃ k, r ≤ lexRank m hm k ∧ m k = M := by
    obtain ⟨n₀, hn₀⟩ := hex
    exact ⟨m n₀, n₀, hn₀, rfl⟩
  let Mstar := Nat.find hexM
  have hMstar : ∃ k, r ≤ lexRank m hm k ∧ m k = Mstar := Nat.find_spec hexM
  let nstar := Nat.find hMstar
  have hnstar : r ≤ lexRank m hm nstar ∧ m nstar = Mstar := Nat.find_spec hMstar
  have hmin : ∀ k, lexLt m k nstar → lexRank m hm k < r := by
    intro k hk
    by_contra hge
    push Not at hge
    rcases hk with hlt | ⟨heq, hlt⟩
    · exact Nat.find_min hexM (by change m k < Mstar; rw [← hnstar.2]; exact hlt) ⟨k, hge, rfl⟩
    · exact Nat.find_min hMstar hlt ⟨hge, heq.trans hnstar.2⟩
  have hle : lexRank m hm nstar ≤ r := by
    have hcard : (rankSet m hm nstar).card ≤ (Finset.range r).card :=
      Finset.card_le_card_of_injOn (lexRank m hm)
        (fun k hk ↦ Finset.mem_range.2 (hmin k (mem_rankSet.1 hk)))
        (fun a _ b _ h ↦ lexRank_injective hm h)
    simpa [lexRank] using hcard
  exact ⟨nstar, le_antisymm hle hnstar.1⟩

/-- The lexicographic-rank permutation `π : ℕ ≃ ℕ` ordering the basis indices `u n` by
nondecreasing `medianIdx u hu n` (breaking ties by `n`). -/
noncomputable def permEquiv
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) : ℕ ≃ ℕ :=
  Equiv.ofBijective (lexRank (medianIdx u hu) (finite_medianIdx_le u hu))
    ⟨lexRank_injective (finite_medianIdx_le u hu), lexRank_surjective (finite_medianIdx_le u hu)⟩

/-- Strictly smaller `medianIdx` implies strictly smaller `permEquiv` image. -/
theorem permEquiv_lt_of_medianIdx_lt
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) {a b : ℕ}
    (h : medianIdx u hu a < medianIdx u hu b) :
    permEquiv u hu a < permEquiv u hu b :=
  lexRank_lt_of_lexLt (Or.inl h)

/-- Along the inverse permutation `(permEquiv u hu).symm`, `medianIdx u hu` is monotone. -/
theorem medianIdx_mono_permEquiv_symm
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    medianIdx u hu ((permEquiv u hu).symm k₁) ≤ medianIdx u hu ((permEquiv u hu).symm k₂) := by
  by_contra hlt
  push Not at hlt
  have h1 := permEquiv_lt_of_medianIdx_lt u hu hlt
  simp only [Equiv.apply_symm_apply] at h1
  omega

/-- Growth bound relating `permEquiv` to `medianIdx`:
`permEquiv u hu n + 1 ≤ countFactor u * (medianIdx u hu n + 1)`. -/
theorem permEquiv_add_one_le
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) :
    permEquiv u hu n + 1 ≤ countFactor u * (medianIdx u hu n + 1) := by
  let S : Finset ℕ := insert n (rankSet (medianIdx u hu) (finite_medianIdx_le u hu) n)
  have hnotmem : n ∉ rankSet (medianIdx u hu) (finite_medianIdx_le u hu) n := by
    rw [mem_rankSet]
    rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
  have hcard : S.card = permEquiv u hu n + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem]
    rfl
  rw [← hcard]
  refine card_medianIdx_le u hu (medianIdx u hu n) S fun k hk ↦ ?_
  rcases Finset.mem_insert.1 hk with rfl | hk'
  · exact le_rfl
  · rcases mem_rankSet.1 hk' with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le

/-! ### Part 3: Truncation Equivalence (Left-Tail and Right-Tail) -/

private lemma sum_boolSgn_pair_eq_zero' {ι : Type*} [DecidableEq ι] (A : Finset ι)
    {i k : A} (hik : i ≠ k) :
    ∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k) = 0 := by
  let flip : (A → Bool) ≃ (A → Bool) :=
    { toFun := fun ε ↦ Function.update ε i (!ε i)
      invFun := fun ε ↦ Function.update ε i (!ε i)
      left_inv := fun ε ↦ by ext j; by_cases hj : j = i <;> simp [hj]
      right_inv := fun ε ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
  have hneg : ∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k) =
      -(∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k)) := by
    calc _ = ∑ ε : A → Bool, boolSgn ((flip ε) i) * boolSgn ((flip ε) k) :=
              (Equiv.sum_comp flip _).symm
      _ = ∑ ε : A → Bool, -(boolSgn (ε i) * boolSgn (ε k)) := by
            refine Finset.sum_congr rfl fun ε _ ↦ ?_
            simp [flip, Function.update_of_ne hik.symm]
      _ = _ := by rw [Finset.sum_neg_distrib]
  linarith

/-- **General Truncation Equivalence**: if a decidable predicate `Q n j` captures at least `1 / 2`
of the biorthogonal row mass `biorthWeight u n` for every `n ∈ A`, then the `T^{(2)}` norm squared
of `∑ n ∈ A, a n • u n` is bounded by `138368 * K_u ^ 2` times the `T` norm of the `Q`-truncated
square function. -/
theorem norm_sq_le_tNorm_trunc
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (A : Finset ℕ) (a : ℕ → 𝕜)
    (Q : ℕ → ℕ → Prop) [∀ n j, Decidable (Q n j)]
    (hQ : ∀ n ∈ A, (1 / 2 : ℝ) ≤ ∑' j, if Q n j then biorthWeight u n j else 0) :
    ‖∑ n ∈ A, a n • u n‖ ^ 2 ≤
      138368 * (u.nnNormProjBound : ℝ) ^ 2 *
        tNorm (fun j ↦ ∑ n ∈ A, if Q n j then ‖a n‖ ^ 2 * ‖u n j‖ ^ 2 else 0) := by
  set x : TsirelsonConvexified 𝕜 2 := ∑ n ∈ A, a n • u n
  set K : ℝ := (u.nnNormProjBound : ℝ)
  set S_Q : ℕ → ℝ := fun j ↦ ∑ n ∈ A, if Q n j then ‖a n‖ ^ 2 * ‖u n j‖ ^ 2 else 0
  have hS_Q_nn (j : ℕ) : 0 ≤ S_Q j :=
    Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity
  have hS_Q_fin : tENorm S_Q < ⊤ := by
    refine lt_of_le_of_lt (tENorm_mono fun j ↦ ?_) (tENorm_sqFunc_lt_top u A a)
    rw [abs_of_nonneg (hS_Q_nn j),
      abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)]
  -- Step 1: Choose a finite set `F` capturing at least `1 / 4` of the `Q`-mass for all `n ∈ A`.
  have hexF (n : A) : ∃ F_n : Finset ℕ,
      (1 / 4 : ℝ) ≤ ∑ j ∈ F_n, if Q n.val j then biorthWeight u n.val j else 0 := by
    have hsumQ : Summable (fun j ↦ if Q n.val j then biorthWeight u n.val j else 0) :=
      Summable.of_nonneg_of_le
        (fun j ↦ by split_ifs <;> [exact biorthWeight_nonneg u n.val j; exact le_rfl])
        (fun j ↦ by split_ifs <;> [exact le_rfl; exact biorthWeight_nonneg u n.val j])
        (summable_biorthWeight_row u hu n.val)
    have hlt : (1 / 4 : ℝ) < ∑' j, if Q n.val j then biorthWeight u n.val j else 0 :=
      lt_of_lt_of_le (by norm_num) (hQ n.val n.property)
    obtain ⟨F_n, hFn⟩ := (hsumQ.hasSum.eventually (lt_mem_nhds hlt)).exists
    exact ⟨F_n, hFn.le⟩
  choose F_sub hF_sub using hexF
  let F : Finset ℕ := Finset.univ.biUnion F_sub
  let w (n : ℕ) : ℝ := ∑ j ∈ F, if Q n j then biorthWeight u n j else 0
  have hw_ge (n : A) : (1 / 4 : ℝ) ≤ w n.val := by
    refine (hF_sub n).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_biUnion_of_mem F_sub (Finset.mem_univ n)) fun j _ _ ↦ ?_)
    split_ifs <;> [exact biorthWeight_nonneg u n.val j; exact le_rfl]
  -- Step 2: Rescaled unit phases `θ̃ n j` of norm ≤ 1 normalizing each row's `F`-sum to `1 / 4`.
  let c (n j : ℕ) : 𝕜 := u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 2 j)
  let θ (n j : ℕ) : 𝕜 := ((1 / (4 * w n) : ℝ) : 𝕜) * unitPhase (c n j)
  have hθ_norm (n : A) (j : ℕ) : ‖θ n.val j‖ ≤ 1 := by
    have hw4 : (1 : ℝ) ≤ 4 * w n.val := by linarith [hw_ge n]
    have hpos : (0 : ℝ) < 4 * w n.val := by linarith
    have hdiv_le : 1 / (4 * w n.val) ≤ 1 := (div_le_one hpos).2 hw4
    calc ‖θ n.val j‖ = ‖((1 / (4 * w n.val) : ℝ) : 𝕜)‖ * ‖unitPhase (c n.val j)‖ := norm_mul _ _
      _ = (1 / (4 * w n.val)) * ‖unitPhase (c n.val j)‖ := by
          rw [RCLike.norm_ofReal, abs_of_pos (div_pos one_pos hpos)]
      _ ≤ 1 * 1 := mul_le_mul hdiv_le (norm_unitPhase_le_one _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hθ_sum (n : A) :
      ∑ j ∈ F, (if Q n.val j then
          θ n.val j * u n.val j * u.coord n.val (TsirelsonConvexified.basisVec 𝕜 2 j) else 0) =
        ((1 / 4 : ℝ) : 𝕜) := by
    have hpos : (0 : ℝ) < w n.val := lt_of_lt_of_le (by norm_num) (hw_ge n)
    have hne : (w n.val : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
    have hterm (j : ℕ) :
        (if Q n.val j then
            θ n.val j * u n.val j * u.coord n.val (TsirelsonConvexified.basisVec 𝕜 2 j) else 0) =
          ((1 / (4 * w n.val) : ℝ) : 𝕜) *
            ((if Q n.val j then biorthWeight u n.val j else 0 : ℝ) : 𝕜) := by
      split_ifs
      · simp only [θ, mul_assoc]
        congr 1
        calc unitPhase (c n.val j) * (u n.val j * u.coord n.val
            (TsirelsonConvexified.basisVec 𝕜 2 j))
            = unitPhase (c n.val j) * c n.val j := rfl
          _ = (‖c n.val j‖ : 𝕜) := unitPhase_mul_eq_norm (c n.val j)
          _ = (biorthWeight u n.val j : 𝕜) := by simp only [c, biorthWeight, norm_mul]
      · simp
    calc ∑ j ∈ F, (if Q n.val j then
            θ n.val j * u n.val j * u.coord n.val (TsirelsonConvexified.basisVec 𝕜 2 j) else 0)
        = ∑ j ∈ F, ((1 / (4 * w n.val) : ℝ) : 𝕜) *
            ((if Q n.val j then biorthWeight u n.val j else 0 : ℝ) : 𝕜) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ((1 / (4 * w n.val) : ℝ) : 𝕜) * (w n.val : 𝕜) := by
          rw [← Finset.mul_sum]; congr 1; simp only [w, map_sum]
      _ = (((1 / (4 * w n.val)) * w n.val : ℝ) : 𝕜) := by rw [← RCLike.ofReal_mul]
      _ = ((1 / 4 : ℝ) : 𝕜) := by
          congr 1; field_simp [hpos.ne']
  -- Step 3: Hahn–Banach dual functional `g` and Rademacher pairing `h ε (z ε)`.
  obtain ⟨g, hg_norm, hg_x⟩ := exists_dual_vector'' 𝕜 x
  let z (ε : A → Bool) : TsirelsonConvexified 𝕜 2 :=
    ∑ j ∈ F,
      (∑ n : A, if Q n.val j then (boolSgn (ε n) : 𝕜) * θ n.val j * a n.val * u n.val j else 0) •
        TsirelsonConvexified.basisVec 𝕜 2 j
  have hz_coord (ε : A → Bool) (k : ℕ) :
      z ε k = if k ∈ F then
        ∑ n : A, if Q n.val k then (boolSgn (ε n) : 𝕜) * θ n.val k * a n.val * u n.val k else 0
      else 0 := by
    simp only [z, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
      TsirelsonConvexified.basisVec_apply, Pi.single_apply]
    by_cases hk : k ∈ F
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk; simp [hjk.symm]
      · intro h; exact absurd hk h
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
      simp [hjk]
  let hval (ε : A → Bool) : 𝕜 :=
    g (∑ m : A, (boolSgn (ε m) : 𝕜) • u.coord m.val (z ε) • u m.val)
  have hhval_norm (ε : A → Bool) : ‖hval ε‖ ≤ 2 * K * ‖z ε‖ := by
    let sε (m : ℕ) : ℝ := if hm : m ∈ A then boolSgn (ε ⟨m, hm⟩) else 0
    have hsε : ∀ m ∈ A, |sε m| ≤ 1 := fun m hm ↦ by
      simp [sε, hm]
    have hsum_eq : ∑ m : A, (boolSgn (ε m) : 𝕜) • u.coord m.val (z ε) • u m.val =
        ∑ m ∈ A, (sε m : 𝕜) • u.coord m (z ε) • u m := by
      rw [← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [sε, m.property]
    have hproj := u.norm_sum_ofReal_smul_coord_smul_le u.norm_proj_le_nnNormProjBound A
      zero_le_one hsε (z ε)
    rw [mul_one] at hproj
    calc ‖hval ε‖
        ≤ ‖g‖ * ‖∑ m : A, (boolSgn (ε m) : 𝕜) • u.coord m.val (z ε) • u m.val‖ := g.le_opNorm _
      _ ≤ 1 * (2 * K * ‖z ε‖) :=
          mul_le_mul hg_norm (hsum_eq ▸ hproj) (norm_nonneg _) zero_le_one
      _ = 2 * K * ‖z ε‖ := one_mul _
  -- Expand `hval ε` as a quadratic form in `boolSgn (ε m) * boolSgn (ε n)`.
  let B (m n : A) : 𝕜 :=
    g (u m.val) * a n.val *
      ∑ j ∈ F, if Q n.val j then
        θ n.val j * u n.val j * u.coord m.val (TsirelsonConvexified.basisVec 𝕜 2 j) else 0
  have hhval_expand (ε : A → Bool) :
      hval ε = ∑ m : A, ∑ n : A,
        ((boolSgn (ε m) * boolSgn (ε n) : ℝ) : 𝕜) * B m n := by
    simp only [hval, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcoord_z : u.coord m.val (z ε) =
        ∑ n : A, (boolSgn (ε n) : 𝕜) * a n.val *
          ∑ j ∈ F, if Q n.val j then
            θ n.val j * u n.val j * u.coord m.val (TsirelsonConvexified.basisVec 𝕜 2 j) else 0 := by
      simp only [z, map_sum, map_smul, smul_eq_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hcoord_z, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [B, RCLike.ofReal_mul]
    ring
  -- Average `hval ε` over `ε : A → Bool`.
  let N : ℕ := Fintype.card (A → Bool)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A → Bool)
  have hN_ne_k : (N : 𝕜) ≠ 0 := by exact_mod_cast hN_pos.ne'
  have havg_hval : (∑ ε : A → Bool, hval ε) / (N : 𝕜) = (((1 / 4 : ℝ) * ‖x‖ : ℝ) : 𝕜) := by
    have hsum_hval : ∑ ε : A → Bool, hval ε = (N : 𝕜) * (((1 / 4 : ℝ) * ‖x‖ : ℝ) : 𝕜) := by
      simp_rw [hhval_expand]
      rw [Finset.sum_comm]
      calc ∑ m : A, ∑ ε : A → Bool, ∑ n : A,
              ((boolSgn (ε m) * boolSgn (ε n) : ℝ) : 𝕜) * B m n
          = ∑ m : A, (N : 𝕜) * B m m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_comm, Finset.sum_eq_single m]
            · simp only [boolSgn_sq, RCLike.ofReal_one, one_mul, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul, N]
            · intro n _ hnm
              rw [← Finset.sum_mul, ← map_sum, sum_boolSgn_pair_eq_zero' A hnm.symm,
                map_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ m) h
        _ = (N : 𝕜) * ∑ m : A, B m m := by rw [Finset.mul_sum]
        _ = (N : 𝕜) * (((1 / 4 : ℝ) * ‖x‖ : ℝ) : 𝕜) := by
            congr 1
            have hBdiag (m : A) : B m m = ((1 / 4 : ℝ) : 𝕜) * (a m.val * g (u m.val)) := by
              simp only [B, hθ_sum m]; ring
            simp_rw [hBdiag, ← Finset.mul_sum]
            rw [RCLike.ofReal_mul, ← hg_x]
            congr 1
            simp only [x, map_sum, map_smul, smul_eq_mul]
            rw [← Finset.sum_coe_sort A]
    rw [hsum_hval, mul_div_cancel_left₀ _ hN_ne_k]
  have hnorm_x_le : (1 / 4 : ℝ) * ‖x‖ ≤ 2 * K * radAvg A (fun ε ↦ ‖z ε‖) := by
    have h1 : (1 / 4 : ℝ) * ‖x‖ = ‖(∑ ε : A → Bool, hval ε) / (N : 𝕜)‖ := by
      rw [havg_hval, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg x))]
    rw [h1, norm_div, RCLike.norm_natCast]
    calc ‖∑ ε : A → Bool, hval ε‖ / (N : ℝ)
        ≤ (∑ ε : A → Bool, ‖hval ε‖) / (N : ℝ) :=
          div_le_div_of_nonneg_right (norm_sum_le _ _) hN_pos.le
      _ ≤ (∑ ε : A → Bool, 2 * K * ‖z ε‖) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun ε _ ↦ hhval_norm ε) hN_pos.le
      _ = 2 * K * radAvg A (fun ε ↦ ‖z ε‖) := by
          rw [radAvg_def, ← Finset.mul_sum, mul_div_assoc]
  -- Step 4: Bound `(radAvg A (fun ε ↦ ‖z ε‖)) ^ 2` via Cauchy–Schwarz, `2`-concavity, 4th moment.
  let e : Fin N ≃ (A → Bool) := (Fintype.equivFin (A → Bool)).symm
  let f (k : Fin N) (j : ℕ) : ℝ := ‖z (e k) j‖ ^ 2
  have hf_nn (k : Fin N) (j : ℕ) : 0 ≤ f k j := sq_nonneg _
  have hf_fin (k : Fin N) : tENorm (f k) < ⊤ := tENorm_sq_lt_top (z (e k))
  have hcs1 : (radAvg A (fun ε ↦ ‖z ε‖)) ^ 2 ≤ (∑ k : Fin N, ‖z (e k)‖ ^ 2) / (N : ℝ) := by
    have hsum_e : ∑ ε : A → Bool, ‖z ε‖ = ∑ k : Fin N, ‖z (e k)‖ :=
      (Equiv.sum_comp e fun ε ↦ ‖z ε‖).symm
    have hsq : (∑ k : Fin N, ‖z (e k)‖) ^ 2 ≤ (N : ℝ) * ∑ k : Fin N, ‖z (e k)‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
        (f := fun k ↦ ‖z (e k)‖)
      simpa using this
    rw [radAvg_def, div_pow]
    change (∑ ε : A → Bool, ‖z ε‖) ^ 2 / (N : ℝ) ^ 2 ≤ _
    rw [hsum_e, div_le_div_iff₀ (sq_pos_of_pos hN_pos) hN_pos]
    calc (∑ k : Fin N, ‖z (e k)‖) ^ 2 * (N : ℝ)
        ≤ ((N : ℝ) * ∑ k : Fin N, ‖z (e k)‖ ^ 2) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hsq hN_pos.le
      _ = (∑ k : Fin N, ‖z (e k)‖ ^ 2) * (N : ℝ) ^ 2 := by ring
  have hcs2 : (∑ k : Fin N, ‖z (e k)‖ ^ 2) / (N : ℝ) ≤
      (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (∑ k : Fin N, (tNorm (f k)) ^ 2) := by
    have hsq : (∑ k : Fin N, ‖z (e k)‖ ^ 2) ^ 2 ≤ (N : ℝ) * ∑ k : Fin N, (tNorm (f k)) ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
        (f := fun k ↦ ‖z (e k)‖ ^ 2)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      refine h1.trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_sq_eq_tNorm (z (e k))]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ sq_nonneg _),
      Real.sqrt_mul hN_pos.le] at hsqrt
    have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN_pos
    calc (∑ k : Fin N, ‖z (e k)‖ ^ 2) / (N : ℝ)
        ≤ (Real.sqrt (N : ℝ) * Real.sqrt (∑ k : Fin N, (tNorm (f k)) ^ 2)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hsqrt hN_pos.le
      _ = (Real.sqrt (N : ℝ) * Real.sqrt (∑ k : Fin N, (tNorm (f k)) ^ 2)) /
            (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
          rw [Real.mul_self_sqrt hN_pos.le]
      _ = (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (∑ k : Fin N, (tNorm (f k)) ^ 2) := by
          field_simp [hsqrtN_pos.ne']
  have hconc : Real.sqrt (∑ k : Fin N, (tNorm (f k)) ^ 2) ≤
      1081 * tNorm (fun j ↦ Real.sqrt (∑ k : Fin N, (f k j) ^ 2)) :=
    tNorm_two_concave hf_nn hf_fin
  have hrad4 (j : ℕ) :
      (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (∑ k : Fin N, (f k j) ^ 2) ≤ 2 * S_Q j := by
    by_cases hj : j ∈ F
    · let v (n : A) : 𝕜 := if Q n.val j then θ n.val j * a n.val * u n.val j else 0
      have hsum_eq : (∑ k : Fin N, (f k j) ^ 2) / (N : ℝ) =
          (∑ ε : A → Bool, ‖∑ n : A, (boolSgn (ε n) : 𝕜) * v n‖ ^ 4) / (N : ℝ) := by
        congr 1
        rw [← Equiv.sum_comp e (fun ε ↦ ‖∑ n : A, (boolSgn (ε n) : 𝕜) * v n‖ ^ 4)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hzk : z (e k) j = ∑ n : A, (boolSgn (e k n) : 𝕜) * v n := by
          rw [hz_coord (e k) j]
          simp only [hj, ↓reduceIte]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [v]
          split_ifs <;> ring
        change (‖z (e k) j‖ ^ 2) ^ 2 = _
        rw [hzk]; ring
      have h4m := radAvg_norm_four_le A v
      rw [radAvg_def] at h4m
      have hv_sum : ∑ n : A, ‖v n‖ ^ 2 ≤ S_Q j := by
        change ∑ n : A, ‖v n‖ ^ 2 ≤ ∑ n ∈ A, if Q n j then ‖a n‖ ^ 2 * ‖u n j‖ ^ 2 else 0
        rw [← Finset.sum_coe_sort A]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        simp only [v]
        split_ifs
        · calc ‖θ n.val j * a n.val * u n.val j‖ ^ 2
              = ‖θ n.val j‖ ^ 2 * (‖a n.val‖ ^ 2 * ‖u n.val j‖ ^ 2) := by
                rw [norm_mul, norm_mul, mul_pow, mul_pow]; ring
            _ ≤ 1 ^ 2 * (‖a n.val‖ ^ 2 * ‖u n.val j‖ ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (norm_nonneg _) (hθ_norm n j) 2) (by positivity)
            _ = ‖a n.val‖ ^ 2 * ‖u n.val j‖ ^ 2 := by ring
        · simp
      have hdiv_le : (∑ k : Fin N, (f k j) ^ 2) / (N : ℝ) ≤ 4 * (S_Q j) ^ 2 := by
        rw [hsum_eq]
        have h3 : (∑ ε : A → Bool, ‖∑ n : A, (boolSgn (ε n) : 𝕜) * v n‖ ^ 4) / (N : ℝ) ≤
            3 * (∑ n : A, ‖v n‖ ^ 2) ^ 2 := h4m
        have hsqv : (∑ n : A, ‖v n‖ ^ 2) ^ 2 ≤ (S_Q j) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hv_sum 2
        nlinarith [sq_nonneg (S_Q j)]
      have hsqrt := Real.sqrt_le_sqrt hdiv_le
      rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), div_eq_inv_mul,
        Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_sq (hS_Q_nn j)] at hsqrt
      exact hsqrt
    · have hzero : ∀ k : Fin N, f k j = 0 := fun k ↦ by
        simp [f, hz_coord (e k) j, hj]
      simp only [hzero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, Real.sqrt_zero,
        mul_zero]
      exact mul_nonneg (by norm_num) (hS_Q_nn j)
  have hnorm_rad4 : (Real.sqrt (N : ℝ))⁻¹ *
      tNorm (fun j ↦ Real.sqrt (∑ k : Fin N, (f k j) ^ 2)) ≤ 2 * tNorm S_Q := by
    have hsmul : (Real.sqrt (N : ℝ))⁻¹ *
        tNorm (fun j ↦ Real.sqrt (∑ k : Fin N, (f k j) ^ 2)) =
        tNorm ((Real.sqrt (N : ℝ))⁻¹ • fun j ↦ Real.sqrt (∑ k : Fin N, (f k j) ^ 2)) := by
      rw [tNorm_smul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hN_pos))]
    have h2smul : 2 * tNorm S_Q = tNorm ((2 : ℝ) • S_Q) := by
      rw [tNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hsmul, h2smul]
    have h2fin : tENorm ((2 : ℝ) • S_Q) < ⊤ := by
      rw [show tENorm ((2 : ℝ) • S_Q) = ‖(2 : ℝ)‖ₑ * tENorm S_Q from
        convexENorm_smul (p := 1) _ _]
      exact ENNReal.mul_lt_top eNorm_lt_top hS_Q_fin
    refine tNorm_mono h2fin fun j ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg (by norm_num) (hS_Q_nn j))]
    exact hrad4 j
  have hrad_sq_le : (radAvg A (fun ε ↦ ‖z ε‖)) ^ 2 ≤ 2162 * tNorm S_Q := by
    calc (radAvg A (fun ε ↦ ‖z ε‖)) ^ 2
        ≤ (∑ k : Fin N, ‖z (e k)‖ ^ 2) / (N : ℝ) := hcs1
      _ ≤ (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (∑ k : Fin N, (tNorm (f k)) ^ 2) := hcs2
      _ ≤ (Real.sqrt (N : ℝ))⁻¹ *
            (1081 * tNorm (fun j ↦ Real.sqrt (∑ k : Fin N, (f k j) ^ 2))) :=
          mul_le_mul_of_nonneg_left hconc (inv_nonneg.2 (Real.sqrt_nonneg _))
      _ = 1081 * ((Real.sqrt (N : ℝ))⁻¹ *
            tNorm (fun j ↦ Real.sqrt (∑ k : Fin N, (f k j) ^ 2))) := by ring
      _ ≤ 1081 * (2 * tNorm S_Q) := mul_le_mul_of_nonneg_left hnorm_rad4 (by norm_num)
      _ = 2162 * tNorm S_Q := by ring
  have hx_sq : ((1 / 4 : ℝ) * ‖x‖) ^ 2 ≤ (2 * K * radAvg A (fun ε ↦ ‖z ε‖)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (norm_nonneg x)) hnorm_x_le 2
  have hfinal : ((1 / 4 : ℝ) * ‖x‖) ^ 2 ≤ 8648 * K ^ 2 * tNorm S_Q := by
    calc ((1 / 4 : ℝ) * ‖x‖) ^ 2
        ≤ (2 * K * radAvg A (fun ε ↦ ‖z ε‖)) ^ 2 := hx_sq
      _ = 4 * K ^ 2 * (radAvg A (fun ε ↦ ‖z ε‖)) ^ 2 := by ring
      _ ≤ 4 * K ^ 2 * (2162 * tNorm S_Q) :=
          mul_le_mul_of_nonneg_left hrad_sq_le (by positivity)
      _ = 8648 * K ^ 2 * tNorm S_Q := by ring
  linarith

/-- **Left-Tail Truncation Equivalence**: the `T^{(2)}` norm squared of `∑ n ∈ A, a n • u n` is
bounded by `138368 * K_u ^ 2` times the `T` norm of the left-truncated square function on
`j ≤ medianIdx u hu n`. -/
theorem norm_sq_le_tNorm_leftTail
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ n ∈ A, a n • u n‖ ^ 2 ≤
      138368 * (u.nnNormProjBound : ℝ) ^ 2 *
        tNorm (fun j ↦ ∑ n ∈ A, if j ≤ medianIdx u hu n then ‖a n‖ ^ 2 * ‖u n j‖ ^ 2 else 0) :=
  norm_sq_le_tNorm_trunc u hu A a (fun n j ↦ j ≤ medianIdx u hu n)
    (fun n _ ↦ half_le_tsum_biorthWeight_left u hu n)

/-- **Right-Tail Truncation Equivalence**: the `T^{(2)}` norm squared of `∑ n ∈ A, a n • u n` is
bounded by `138368 * K_u ^ 2` times the `T` norm of the right-truncated square function on
`medianIdx u hu n ≤ j`. -/
theorem norm_sq_le_tNorm_rightTail
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ n ∈ A, a n • u n‖ ^ 2 ≤
      138368 * (u.nnNormProjBound : ℝ) ^ 2 *
        tNorm (fun j ↦ ∑ n ∈ A, if medianIdx u hu n ≤ j then ‖a n‖ ^ 2 * ‖u n j‖ ^ 2 else 0) :=
  norm_sq_le_tNorm_trunc u hu A a (fun n j ↦ medianIdx u hu n ≤ j)
    (fun n _ ↦ half_le_tsum_biorthWeight_right u hu n)

/-- **Single-vector Right-Tail Lower Bound**: for every `n : ℕ`, the right tail of `|u n|^2` on
`[medianIdx u hu n, ∞)` has `T`-norm at least `(138368 * K_u ^ 2)⁻¹`. -/
theorem one_div_le_tNorm_rightTail
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (n : ℕ) :
    1 / (138368 * (u.nnNormProjBound : ℝ) ^ 2) ≤
      tNorm (fun j ↦ if medianIdx u hu n ≤ j then ‖u n j‖ ^ 2 else 0) := by
  have h := norm_sq_le_tNorm_rightTail u hu {n} (fun _ ↦ 1)
  simp only [Finset.sum_singleton, one_smul, norm_one, one_pow, one_mul,
    GeneralSchauderBasis.isNormalized_iff.1 hu n] at h
  have hpos : (0 : ℝ) < 138368 * (u.nnNormProjBound : ℝ) ^ 2 := by
    have hK := one_le_nnnormProjBound u
    positivity
  exact (div_le_iff₀' hpos).2 h

end Ordering

end Tsirelson
