module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Sparse Matrix Discrepancy and Deterministic Heavy-Pairs Bounds

Real symmetric net discretization for the Euclidean operator norm and the deterministic
Kahn--Szemerédi / Lei--Rinaldo heavy-pairs quadratic form bound for sparse matrices satisfying
row-sum and bipartite edge-discrepancy conditions, under standard Lean axioms.

## Main declarations

* `Matrix.l2_opNorm_le_two_mul_sup_net_of_isSymm`,
  `Matrix.spectralNorm_le_two_mul_sup_net_of_isSymm`: `1/4`-net discretization bounds for the `ℓ²`
  operator norm and `Matrix.spectralNorm` of a real symmetric matrix.
* `Matrix.HasBoundedRowSum`, `Matrix.HasEdgeDiscrepancy`, `Matrix.HasSparseDiscrepancy`:
  row-sum bound and Kahn--Szemerédi bipartite edge-discrepancy predicates for nonnegative
  symmetric matrices.
* `Matrix.heavyPairs`, `Matrix.heavyPairsConst`,
  `Matrix.sum_heavyPairs_mul_abs_le_of_entry_le`, `Matrix.sum_heavyPairs_mul_abs_le`,
  `Matrix.abs_heavyPairsQuadForm_le`, `Matrix.abs_heavyPairsQuadForm_le_of_hasSparseDiscrepancy`:
  deterministic `O(√d)` heavy-pairs quadratic form bounds via dyadic bucketing and the
  five-case crossover argument.

## References

* Peng Wang, Huikang Liu, Zirui Zhou, Anthony Man-Cho So, *Optimal Non-Convex Exact Recovery in
  Stochastic Block Model via Projected Power Method*, arXiv:2106.05644 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Symmetric Net Discretization of the Euclidean Operator Norm -/

section SymmetricNet

/-- Net discretization bound for the `ℓ²` operator norm of a real symmetric matrix: if `S` is a
`1/4`-net in the closed Euclidean unit ball on which the Rayleigh quadratic form is bounded by
`B`, then `‖M‖ ≤ 2 * B` under the scoped `Matrix.Norms.L2Operator` norm. -/
theorem l2_opNorm_le_two_mul_sup_net_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) {S : Finset (EuclideanSpace ℝ ι)}
    (hball : ∀ y ∈ S, ‖y‖ ≤ 1)
    (hcov : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4)
    {B : ℝ} (hB : ∀ y ∈ S, |star y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| ≤ B) :
    ‖M‖ ≤ 2 * B := by
  by_cases hι : IsEmpty ι
  · have hM0 : M = 0 := Matrix.ext fun i _ ↦ hι.elim i
    rw [hM0, norm_zero]
    obtain ⟨y, hy, _⟩ := hcov 0 (by simp)
    have h0 := hB y hy
    simp only [hM0, Matrix.zero_mulVec, dotProduct_zero, abs_zero] at h0
    linarith
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    have hMherm : M.IsHermitian := by
      ext i j; simp [Matrix.conjTranspose_apply, hM.apply]
    have hB_nn : 0 ≤ B := by
      obtain ⟨y, hy, _⟩ := hcov 0 (by simp)
      exact (abs_nonneg _).trans (hB y hy)
    have hhalf : ‖hMherm.eigenvalues‖ ≤ B + (1 / 2 : ℝ) * ‖M‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
      let x : EuclideanSpace ℝ ι := hMherm.eigenvectorBasis k
      have hx_norm : ‖x‖ = 1 := hMherm.eigenvectorBasis.norm_eq_one k
      obtain ⟨y, hyS, hxy⟩ := hcov x hx_norm.le
      have hx_quad : star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = hMherm.eigenvalues k := by
        have heig : M *ᵥ x.ofLp = hMherm.eigenvalues k • x.ofLp := by
          simpa [x, RCLike.real_smul_eq_coe_smul] using hMherm.mulVec_eigenvectorBasis k
        have hunit : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
          have h1 : ⟪x, x⟫_ℝ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx_norm]; norm_num
          rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
        rw [heig, dotProduct_smul, smul_eq_mul, hunit, mul_one]
      let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M
      have hinner (u v : EuclideanSpace ℝ ι) : ⟪u, T v⟫_ℝ = star u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
        simp [T, PiLp.inner_apply, dotProduct, mul_comm]
      have hdiff : star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) - star y.ofLp ⬝ᵥ (M *ᵥ y.ofLp) =
          ⟪x - y, T x⟫_ℝ + ⟪y, T (x - y)⟫_ℝ := by
        rw [inner_sub_left, map_sub, inner_sub_right, hinner x x, hinner y x, hinner y y]; ring
      have hnorm_diff : |hMherm.eigenvalues k - star y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| ≤
          (1 / 2 : ℝ) * ‖M‖ := by
        rw [← hx_quad, hdiff]
        have hT : ‖T‖ = ‖M‖ := Matrix.l2_opNorm_toEuclideanCLM M
        calc |⟪x - y, T x⟫_ℝ + ⟪y, T (x - y)⟫_ℝ|
            ≤ |⟪x - y, T x⟫_ℝ| + |⟪y, T (x - y)⟫_ℝ| := abs_add_le _ _
          _ ≤ ‖x - y‖ * (‖T‖ * ‖x‖) + ‖y‖ * (‖T‖ * ‖x - y‖) := add_le_add
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T x) (norm_nonneg _)))
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T (x - y))
                  (norm_nonneg _)))
          _ ≤ (1 / 4) * (‖M‖ * 1) + 1 * (‖M‖ * (1 / 4)) := by
              rw [hT, hx_norm]; gcongr; exact hball y hyS
          _ = (1 / 2 : ℝ) * ‖M‖ := by ring
      rw [Real.norm_eq_abs]
      have htri : |hMherm.eigenvalues k| ≤
          |hMherm.eigenvalues k - star y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| +
          |star y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| := by
        simpa [sub_add_cancel] using abs_add_le
          (hMherm.eigenvalues k - star y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) (star y.ofLp ⬝ᵥ (M *ᵥ y.ofLp))
      linarith [hB y hyS]
    rw [← hMherm.l2_opNorm_eq_norm_eigenvalues] at hhalf
    linarith

/-- Corollary of `Matrix.l2_opNorm_le_two_mul_sup_net_of_isSymm` expressed in terms of
`Matrix.spectralNorm`. -/
theorem spectralNorm_le_two_mul_sup_net_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) {S : Finset (EuclideanSpace ℝ ι)}
    (hball : ∀ y ∈ S, ‖y‖ ≤ 1)
    (hcov : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4)
    {B : ℝ} (hB : ∀ y ∈ S, |star y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| ≤ B) :
    spectralNorm M ≤ 2 * B := by
  rw [spectralNorm_eq_l2OpNorm]
  exact l2_opNorm_le_two_mul_sup_net_of_isSymm hM hball hcov hB

end SymmetricNet

/-! ### 2. Sparse Discrepancy Predicates and Heavy Pairs -/

section DiscrepancyPredicates

/-- Bounded row-sum condition: every row of `A : Matrix (Fin n) (Fin n) ℝ` sums to at most
`C₁ * d`. -/
def HasBoundedRowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d C₁ : ℝ) : Prop :=
  ∀ i : Fin n, ∑ j : Fin n, A i j ≤ C₁ * d

/-- Definitional expansion of `Matrix.HasBoundedRowSum`. -/
theorem hasBoundedRowSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d C₁ : ℝ) :
    HasBoundedRowSum A d C₁ ↔ ∀ i : Fin n, ∑ j : Fin n, A i j ≤ C₁ * d :=
  Iff.rfl

@[simp]
theorem hasBoundedRowSum_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d C₁ : ℝ) :
    HasBoundedRowSum A d C₁ ↔ ∀ i : Fin n, ∑ j : Fin n, A i j ≤ C₁ * d :=
  Iff.rfl

/-- Kahn--Szemerédi bipartite edge-discrepancy condition with scale `d` and parameter `C₀`:
for all nonempty subsets `S, T ⊆ Fin n` with `S.card ≤ T.card`, writing
`e = ∑ i ∈ S, ∑ j ∈ T, A i j` and `μ₀ = (d / n) * S.card * T.card`, either
`e ≤ 2 * exp 2 * μ₀` or
`e * log (e / (2 * exp 1 * μ₀)) ≤ C₀ * T.card * log (exp 1 * n / T.card)`. -/
def HasEdgeDiscrepancy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d C₀ : ℝ) : Prop :=
  ∀ S T : Finset (Fin n), 1 ≤ S.card → S.card ≤ T.card →
    (∑ i ∈ S, ∑ j ∈ T, A i j) ≤ 2 * Real.exp 2 * ((d / n) * S.card * T.card) ∨
      (∑ i ∈ S, ∑ j ∈ T, A i j) *
        Real.log ((∑ i ∈ S, ∑ j ∈ T, A i j) /
          (2 * Real.exp 1 * ((d / n) * S.card * T.card))) ≤
        C₀ * (T.card : ℝ) * Real.log (Real.exp 1 * n / T.card)

/-- Definitional expansion of `Matrix.HasEdgeDiscrepancy`. -/
theorem hasEdgeDiscrepancy_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d C₀ : ℝ) :
    HasEdgeDiscrepancy A d C₀ ↔
      ∀ S T : Finset (Fin n), 1 ≤ S.card → S.card ≤ T.card →
        (∑ i ∈ S, ∑ j ∈ T, A i j) ≤ 2 * Real.exp 2 * ((d / n) * S.card * T.card) ∨
          (∑ i ∈ S, ∑ j ∈ T, A i j) *
            Real.log ((∑ i ∈ S, ∑ j ∈ T, A i j) /
              (2 * Real.exp 1 * ((d / n) * S.card * T.card))) ≤
            C₀ * (T.card : ℝ) * Real.log (Real.exp 1 * n / T.card) :=
  Iff.rfl

@[simp]
theorem hasEdgeDiscrepancy_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d C₀ : ℝ) :
    HasEdgeDiscrepancy A d C₀ ↔
      ∀ S T : Finset (Fin n), 1 ≤ S.card → S.card ≤ T.card →
        (∑ i ∈ S, ∑ j ∈ T, A i j) ≤ 2 * Real.exp 2 * ((d / n) * S.card * T.card) ∨
          (∑ i ∈ S, ∑ j ∈ T, A i j) *
            Real.log ((∑ i ∈ S, ∑ j ∈ T, A i j) /
              (2 * Real.exp 1 * ((d / n) * S.card * T.card))) ≤
            C₀ * (T.card : ℝ) * Real.log (Real.exp 1 * n / T.card) :=
  Iff.rfl

/-- Combined sparse matrix discrepancy predicate: `A` is symmetric and entrywise nonnegative,
`d, C₁, C₀ > 0`, `A` has row sums bounded by `C₁ * d`, and `A` satisfies bipartite edge
discrepancy with parameters `d` and `C₀`. -/
def HasSparseDiscrepancy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d C₁ C₀ : ℝ) : Prop :=
  A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ 0 < d ∧ 0 < C₁ ∧ 0 < C₀ ∧
    HasBoundedRowSum A d C₁ ∧ HasEdgeDiscrepancy A d C₀

/-- Definitional expansion of `Matrix.HasSparseDiscrepancy`. -/
theorem hasSparseDiscrepancy_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d C₁ C₀ : ℝ) :
    HasSparseDiscrepancy A d C₁ C₀ ↔
      A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ 0 < d ∧ 0 < C₁ ∧ 0 < C₀ ∧
        HasBoundedRowSum A d C₁ ∧ HasEdgeDiscrepancy A d C₀ :=
  Iff.rfl

@[simp]
theorem hasSparseDiscrepancy_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d C₁ C₀ : ℝ) :
    HasSparseDiscrepancy A d C₁ C₀ ↔
      A.IsSymm ∧ (∀ i j, 0 ≤ A i j) ∧ 0 < d ∧ 0 < C₁ ∧ 0 < C₀ ∧
        HasBoundedRowSum A d C₁ ∧ HasEdgeDiscrepancy A d C₀ :=
  Iff.rfl

/-- Heavy coordinate pairs `(i, j)` for `y : EuclideanSpace ℝ (Fin n)` at degree scale `d`,
defined by `Real.sqrt d / n < |y.ofLp i * y.ofLp j|`. -/
def heavyPairs {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (d : ℝ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ Real.sqrt d / n < |y.ofLp p.1 * y.ofLp p.2|

/-- Definitional expansion of `Matrix.heavyPairs`. -/
theorem heavyPairs_def {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (d : ℝ) :
    heavyPairs y d =
      Finset.univ.filter fun p ↦ Real.sqrt d / n < |y.ofLp p.1 * y.ofLp p.2| := by
  rfl

@[simp, grind =]
theorem mem_heavyPairs_iff {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (p : Fin n × Fin n) :
    p ∈ heavyPairs y d ↔ Real.sqrt d / n < |y.ofLp p.1| * |y.ofLp p.2| := by
  simp [heavyPairs_def, abs_mul]

/-- Universal constant `heavyPairsConst C₁ C₀` (independent of `n`, `d`, `y`) appearing in the
Kahn--Szemerédi / Lei--Rinaldo deterministic heavy-pairs bound. -/
def heavyPairsConst (C₁ C₀ : ℝ) : ℝ :=
  33 + 64 * Real.exp 2 + 16 * C₁ + 64 * C₀ + 100 * Real.exp 1 * (C₀ + 1)

/-- Definitional expansion of `Matrix.heavyPairsConst`. -/
theorem heavyPairsConst_def (C₁ C₀ : ℝ) :
    heavyPairsConst C₁ C₀ =
      33 + 64 * Real.exp 2 + 16 * C₁ + 64 * C₀ + 100 * Real.exp 1 * (C₀ + 1) := by
  rfl

/-- Nonnegativity of `Matrix.heavyPairsConst` for nonnegative parameters `C₁, C₀`. -/
theorem heavyPairsConst_nonneg {C₁ C₀ : ℝ} (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) :
    0 ≤ heavyPairsConst C₁ C₀ := by
  rw [heavyPairsConst_def]; positivity

/-- Positivity of `Matrix.heavyPairsConst` for nonnegative parameters `C₁, C₀`. -/
theorem heavyPairsConst_pos {C₁ C₀ : ℝ} (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) :
    0 < heavyPairsConst C₁ C₀ := by
  rw [heavyPairsConst_def]; positivity

end DiscrepancyPredicates

/-! ### 3. Deterministic Heavy-Pairs Quadratic Form Bound -/

section HeavyPairsBound

private lemma abs_coord_le_norm {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |y.ofLp i| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i

private lemma sum_sq_ofLp_eq_norm_sq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, y.ofLp i ^ 2 = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma inv_two_pow_eq (k : ℕ) : (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (-(k : ℤ)) := by
  simp

private lemma two_zpow_mul (a b : ℤ) : (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) :=
  (zpow_add₀ (by norm_num) a b).symm

private lemma two_zpow_neg (k : ℤ) : (2 : ℝ) ^ (-k) = ((2 : ℝ) ^ k)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [two_zpow_mul]; simp)

private lemma two_zpow_add_lt_of_cutoff {a b n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hcut : Real.sqrt d / n < (2 : ℝ) ^ (-(a + b : ℤ))) :
    (2 : ℝ) ^ ((a + b : ℕ) : ℤ) < n / Real.sqrt d := by
  rw [show (2 : ℝ) ^ ((a + b : ℕ) : ℤ) = ((2 : ℝ) ^ (-(a + b : ℤ)))⁻¹ by
    rw [← two_zpow_neg]; simp]
  exact inv_lt_of_inv_lt₀ (div_pos (Nat.cast_pos.mpr hn) (Real.sqrt_pos.mpr hd))
    (by simpa [inv_div] using hcut)

private lemma sum_union_le_add {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)]

private lemma sum_biUnion_le_sum {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (t : ι → Finset κ) {f : κ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_add (s := t i) (t := s.biUnion t) fun x _ ↦ hf x).trans
      (add_le_add le_rfl ih)

private lemma sum_pair_subset_first (N : ℕ) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ Finset.range N ×ˢ Finset.range N) (g : ℕ → ℕ → ℝ) :
    ∑ ab ∈ S, g ab.1 ab.2 =
      ∑ a ∈ Finset.range N, ∑ b ∈ (Finset.range N).filter (fun b ↦ (a, b) ∈ S), g a b := by
  classical
  have hflt : S = (Finset.range N ×ˢ Finset.range N).filter (· ∈ S) := by
    ext p; exact ⟨fun h ↦ Finset.mem_filter.mpr ⟨hS h, h⟩, fun h ↦ (Finset.mem_filter.mp h).2⟩
  conv_lhs => rw [hflt, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_filter _ _).symm

private lemma sum_pair_subset_second (N : ℕ) {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ Finset.range N ×ˢ Finset.range N) (g : ℕ → ℕ → ℝ) :
    ∑ ab ∈ S, g ab.1 ab.2 =
      ∑ b ∈ Finset.range N, ∑ a ∈ (Finset.range N).filter (fun a ↦ (a, b) ∈ S), g a b := by
  classical
  have hflt : S = (Finset.range N ×ˢ Finset.range N).filter (· ∈ S) := by
    ext p; exact ⟨fun h ↦ Finset.mem_filter.mpr ⟨hS h, h⟩, fun h ↦ (Finset.mem_filter.mp h).2⟩
  conv_lhs => rw [hflt, Finset.sum_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_filter _ _).symm

/-- Deterministic bound on the heavy-pairs contribution of a nonnegative matrix `P` whose
entries are uniformly bounded by `d / n`. -/
theorem sum_heavyPairs_mul_abs_le_of_entry_le {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {d : ℝ} (hd : 0 < d) (hP : ∀ i j, 0 ≤ P i j ∧ P i j ≤ d / n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) :
    ∑ p ∈ heavyPairs y d, P p.1 p.2 * |y.ofLp p.1| * |y.ofLp p.2| ≤ Real.sqrt d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [heavyPairs_def, Real.sqrt_nonneg]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
    have hdsq : d / Real.sqrt d = Real.sqrt d := by
      rw [div_eq_iff hsqd_pos.ne', Real.mul_self_sqrt hd.le]
    have hterm : ∀ p ∈ heavyPairs y d, P p.1 p.2 * |y.ofLp p.1| * |y.ofLp p.2| ≤
        Real.sqrt d * (y.ofLp p.1 ^ 2 * y.ofLp p.2 ^ 2) := fun p hp ↦ by
      rw [mem_heavyPairs_iff] at hp
      have h1 : 1 ≤ (n / Real.sqrt d) * (|y.ofLp p.1| * |y.ofLp p.2|) := by
        rw [div_mul_eq_mul_div, one_le_div hsqd_pos]; exact ((div_lt_iff₀' hn_pos).mp hp).le
      calc P p.1 p.2 * |y.ofLp p.1| * |y.ofLp p.2|
          = P p.1 p.2 * (|y.ofLp p.1| * |y.ofLp p.2|) := by ring
        _ ≤ (d / n) * (|y.ofLp p.1| * |y.ofLp p.2|) :=
            mul_le_mul_of_nonneg_right (hP p.1 p.2).2 (by positivity)
        _ ≤ (d / n) * (|y.ofLp p.1| * |y.ofLp p.2|) *
              ((n / Real.sqrt d) * (|y.ofLp p.1| * |y.ofLp p.2|)) :=
            le_mul_of_one_le_right (by positivity) h1
        _ = (d / Real.sqrt d) * (n / n) *
              ((|y.ofLp p.1| * |y.ofLp p.1|) * (|y.ofLp p.2| * |y.ofLp p.2|)) := by ring
        _ = Real.sqrt d * (y.ofLp p.1 ^ 2 * y.ofLp p.2 ^ 2) := by
            rw [hdsq, div_self hn_pos.ne', ← sq, sq_abs, ← sq, sq_abs]; ring
    calc ∑ p ∈ heavyPairs y d, P p.1 p.2 * |y.ofLp p.1| * |y.ofLp p.2|
        ≤ ∑ p : Fin n × Fin n, Real.sqrt d * (y.ofLp p.1 ^ 2 * y.ofLp p.2 ^ 2) :=
          (Finset.sum_le_sum hterm).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ by positivity)
      _ = Real.sqrt d * ((∑ i : Fin n, y.ofLp i ^ 2) * (∑ j : Fin n, y.ofLp j ^ 2)) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      _ = Real.sqrt d * (‖y‖ ^ 2 * ‖y‖ ^ 2) := by rw [sum_sq_ofLp_eq_norm_sq]
      _ ≤ Real.sqrt d * (1 * 1) := by gcongr <;> exact (sq_le_one_iff₀ (norm_nonneg y)).mpr hy
      _ = Real.sqrt d := by ring

private lemma exists_dyadic_cutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ aMax : ℕ, (2 : ℝ) ^ (-(aMax : ℤ)) ≤ δ := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  obtain ⟨aMax, haMax⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  exact ⟨aMax, by rw [← inv_two_pow_eq]; exact haMax.le⟩

private def dyadicBucket {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦
    (2 : ℝ) ^ (-(a + 1 : ℤ)) < |y.ofLp i| ∧ |y.ofLp i| ≤ (2 : ℝ) ^ (-(a : ℤ))

private lemma dyadicBucket_disjoint {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Pairwise fun a b ↦ Disjoint (dyadicBucket y a) (dyadicBucket y b) := by
  intro a b hab
  rw [Finset.disjoint_left]; intro i hia hib
  simp only [dyadicBucket, Finset.mem_filter, Finset.mem_univ, true_and] at hia hib
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have : (2 : ℝ) ^ (-(b : ℤ)) ≤ (2 : ℝ) ^ (-(a + 1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [hia.1, hib.2]
  · have : (2 : ℝ) ^ (-(a : ℤ)) ≤ (2 : ℝ) ^ (-(b + 1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [hib.1, hia.2]

private lemma exists_dyadicBucket_of_lt {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1)
    {δ : ℝ} {aMax : ℕ} (hcut : (2 : ℝ) ^ (-(aMax : ℤ)) ≤ δ) {i : Fin n} (hi : δ < |y.ofLp i|) :
    ∃ a ∈ Finset.range aMax, i ∈ dyadicBucket y a := by
  let S : Finset ℕ := (Finset.range (aMax + 1)).filter fun k ↦ (2 : ℝ) ^ (-(k : ℤ)) < |y.ofLp i|
  have hS : S.Nonempty := ⟨aMax, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self aMax), hcut.trans_lt hi⟩⟩
  let k := S.min' hS
  have hk_mem := Finset.min'_mem S hS
  have hk_le : k ≤ aMax :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
  have hk_lt : (2 : ℝ) ^ (-(k : ℤ)) < |y.ofLp i| := (Finset.mem_filter.mp hk_mem).2
  have hk_pos : 0 < k := by
    by_contra hk0
    rw [show k = 0 by omega] at hk_lt; simp at hk_lt; linarith [abs_coord_le_norm y i]
  refine ⟨k - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa [show ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) by omega] using hk_lt, ?_⟩⟩
  by_contra hgt; push Not at hgt
  exact absurd (Finset.min'_le S (k - 1) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hgt⟩)) (by omega)

private lemma sum_bucketMass_le {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1)
    (aMax : ℕ) :
    ∑ a ∈ Finset.range aMax, ((dyadicBucket y a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ)) ≤ 4 := by
  have hterm : ∀ a ∈ Finset.range aMax,
      ((dyadicBucket y a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ)) ≤
        4 * ∑ i ∈ dyadicBucket y a, y.ofLp i ^ 2 := fun a _ ↦ by
    calc ((dyadicBucket y a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
        = ∑ _i ∈ dyadicBucket y a, (2 : ℝ) ^ (-(2 * a : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ dyadicBucket y a, 4 * y.ofLp i ^ 2 := Finset.sum_le_sum fun i hi ↦ by
          have hsq : ((2 : ℝ) ^ (-(a + 1 : ℤ))) ^ 2 ≤ y.ofLp i ^ 2 := by
            rw [← sq_abs (y.ofLp i)]
            exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hi).2.1.le 2
          have hpow : (2 : ℝ) ^ (-(2 * a : ℤ)) = 4 * ((2 : ℝ) ^ (-(a + 1 : ℤ))) ^ 2 := by
            rw [sq, two_zpow_mul, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, two_zpow_mul]
            congr 1; omega
          linarith
      _ = 4 * ∑ i ∈ dyadicBucket y a, y.ofLp i ^ 2 := (Finset.mul_sum _ _ _).symm
  calc ∑ a ∈ Finset.range aMax, ((dyadicBucket y a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
      ≤ 4 * ∑ a ∈ Finset.range aMax, ∑ i ∈ dyadicBucket y a, y.ofLp i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ = 4 * ∑ i ∈ (Finset.range aMax).biUnion (dyadicBucket y), y.ofLp i ^ 2 := by
        congr 1; exact (Finset.sum_biUnion fun a _ b _ hab ↦ dyadicBucket_disjoint y hab).symm
    _ ≤ 4 * ∑ i : Fin n, y.ofLp i ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
        (by norm_num)
    _ ≤ 4 := by
        rw [sum_sq_ofLp_eq_norm_sq]; nlinarith [(sq_le_one_iff₀ (norm_nonneg y)).mpr hy]

private lemma sum_inv_two_pow_range_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ k ≤ 2 := by
  rw [geom_sum_eq (by norm_num) N,
    show ((2 : ℝ)⁻¹ ^ N - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - (2 : ℝ)⁻¹ ^ N) by ring]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) N]

private lemma sum_inv_two_pow_sub_le {S : Finset ℕ} (hS : S.Nonempty) :
    ∑ x ∈ S, (2 : ℝ)⁻¹ ^ (x - S.min' hS) ≤ 2 := by
  let m := S.min' hS; let M := S.max' hS
  have hinj : ∀ x ∈ S, ∀ y ∈ S, x - m = y - m → x = y := fun x hx y hy hxy ↦ by
    have := Finset.min'_le S x hx; have := Finset.min'_le S y hy; omega
  have himg : S.image (fun x ↦ x - m) ⊆ Finset.range (M + 1) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
    have := Finset.le_max' S x hx; exact Finset.mem_range.mpr (by omega)
  calc ∑ x ∈ S, (2 : ℝ)⁻¹ ^ (x - m)
      = ∑ k ∈ S.image (fun x ↦ x - m), (2 : ℝ)⁻¹ ^ k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.range (M + 1), (2 : ℝ)⁻¹ ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
    _ ≤ 2 := sum_inv_two_pow_range_le (M + 1)

private lemma sum_two_zpow_sub_le {S : Finset ℕ} (hS : S.Nonempty) (c : ℤ) {B : ℝ}
    (hB : ∀ x ∈ S, (2 : ℝ) ^ (c - x) ≤ B) : ∑ x ∈ S, (2 : ℝ) ^ (c - x) ≤ 2 * B := by
  let m := S.min' hS
  have hm : (2 : ℝ) ^ (c - m) ≤ B := hB m (Finset.min'_mem S hS)
  calc ∑ x ∈ S, (2 : ℝ) ^ (c - x)
      = (2 : ℝ) ^ (c - m) * ∑ x ∈ S, (2 : ℝ)⁻¹ ^ (x - m) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        have := Finset.min'_le S x hx; rw [inv_two_pow_eq, two_zpow_mul]; congr 1; omega
    _ ≤ B * 2 := mul_le_mul hm (sum_inv_two_pow_sub_le hS)
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (le_trans (by positivity) hm)
    _ = 2 * B := mul_comm _ _

private lemma sum_inv_two_pow_gt_le {S : Finset ℕ} (b : ℕ) (hgt : ∀ a ∈ S, b < a) :
    ∑ a ∈ S, (2 : ℝ)⁻¹ ^ (a - b) ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · let M := S.max' hS
    have hinj : ∀ x ∈ S, ∀ y ∈ S, x - (b + 1) = y - (b + 1) → x = y := fun x hx y hy hxy ↦ by
      have := hgt x hx; have := hgt y hy; omega
    have himg : S.image (fun a ↦ a - (b + 1)) ⊆ Finset.range (M + 1) := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
      have := Finset.le_max' S a ha; exact Finset.mem_range.mpr (by omega)
    calc ∑ a ∈ S, (2 : ℝ)⁻¹ ^ (a - b)
        = (2 : ℝ)⁻¹ * ∑ k ∈ S.image (fun a ↦ a - (b + 1)), (2 : ℝ)⁻¹ ^ k := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have := hgt a ha; rw [show a - b = (a - (b + 1)) + 1 by omega, pow_succ']
      _ ≤ (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range (M + 1), (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_two_pow_range_le (M + 1)) (by positivity)
      _ = 1 := by norm_num

private lemma add_one_mul_exp_neg_three_fourth_le (x : ℝ) :
    (x + 1) * Real.exp (-(3 * x / 4)) ≤ 4 / 3 := by
  have h1 : (3 / 4 : ℝ) * (x + 1) ≤ Real.exp (3 * x / 4) := by
    linarith [Real.add_one_le_exp (3 * x / 4)]
  rw [Real.exp_neg]
  calc (x + 1) * (Real.exp (3 * x / 4))⁻¹
      ≤ ((4 / 3 : ℝ) * Real.exp (3 * x / 4)) * (Real.exp (3 * x / 4))⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 4 / 3 := by rw [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

private lemma add_one_mul_exp_neg_three_fourth_le_of_le {c x : ℝ} (hc : 0 ≤ c) (hcx : c ≤ x) :
    (x + 1) * Real.exp (-(3 * x / 4)) ≤ (16 / 3 : ℝ) * Real.exp (-(c / 2)) := by
  let t := x - c; have ht : 0 ≤ t := sub_nonneg.mpr hcx
  have hx_eq : x = c + t := by simp [t]
  have hpoly : x + 1 ≤ (c + 1) * (t + 1) := by rw [hx_eq]; nlinarith
  have hc_bound : c + 1 ≤ 4 * Real.exp (c / 4) := by linarith [Real.add_one_le_exp (c / 4)]
  calc (x + 1) * Real.exp (-(3 * x / 4))
      ≤ ((c + 1) * (t + 1)) * (Real.exp (-(3 * c / 4)) * Real.exp (-(3 * t / 4))) := by
        rw [show -(3 * x / 4) = -(3 * c / 4) + -(3 * t / 4) by rw [hx_eq]; ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = ((c + 1) * Real.exp (-(3 * c / 4))) * ((t + 1) * Real.exp (-(3 * t / 4))) := by ring
    _ ≤ (4 * Real.exp (c / 4) * Real.exp (-(3 * c / 4))) * (4 / 3 : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc_bound (Real.exp_pos _).le)
          (add_one_mul_exp_neg_three_fourth_le t) (by positivity) (by positivity)
    _ = (16 / 3 : ℝ) * Real.exp (-(c / 2)) := by
        rw [mul_assoc 4, ← Real.exp_add, show c / 4 + -(3 * c / 4) = -(c / 2) by ring]; ring

private lemma sum_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, Real.sqrt (u i) * Real.sqrt (v i)) ^ 2 ≤ (∑ i ∈ s, u i) * (∑ i ∈ s, v i) := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (u i))
    (fun i ↦ Real.sqrt (v i))).trans_eq ?_
  congr 1 <;> exact Finset.sum_congr rfl fun i hi ↦
    Real.sq_sqrt (by first | exact hu i hi | exact hv i hi)

private lemma mul_sqrt_div {x y : ℝ} (hx : 0 < x) :
    x * Real.sqrt (y / x) = Real.sqrt (x * y) := by
  calc x * Real.sqrt (y / x) = Real.sqrt (x ^ 2) * Real.sqrt (y / x) := by rw [Real.sqrt_sq hx.le]
    _ = Real.sqrt (x ^ 2 * (y / x)) := (Real.sqrt_mul (sq_nonneg x) _).symm
    _ = Real.sqrt (x * y) := by congr 1; field_simp [hx.ne']

private lemma sqrt_AB_eq {C₀ d μ Mb : ℝ} (hC₀ : 0 ≤ C₀) (hd : 0 ≤ d) (hμ : 0 ≤ μ) :
    Real.sqrt ((C₀ * (Mb + 1) * μ) * (2 * Real.exp (5 / 4) * d * Real.exp (-(3 * Mb / 4)))) =
      Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d *
        (Real.sqrt μ * Real.sqrt ((Mb + 1) * Real.exp (-(3 * Mb / 4)))) := by
  have hp : (C₀ * (Mb + 1) * μ) * (2 * Real.exp (5 / 4) * d * Real.exp (-(3 * Mb / 4))) =
      (2 * Real.exp (5 / 4) * C₀) * d * (μ * ((Mb + 1) * Real.exp (-(3 * Mb / 4)))) := by ring
  rw [hp, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hμ]

private def edgeSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (S T : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, A i j

private lemma edgeSum_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) (S T : Finset (Fin n)) : 0 ≤ edgeSum A S T :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hAnn i j

private lemma edgeSum_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAsymm : A.IsSymm) (S T : Finset (Fin n)) : edgeSum A S T = edgeSum A T S :=
  Finset.sum_comm.trans
    (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ (hAsymm.apply i j).symm)

private lemma edgeSum_le_rowSum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) {d C₁ : ℝ} (hrow : ∀ i, ∑ j, A i j ≤ C₁ * d)
    (S T : Finset (Fin n)) : edgeSum A S T ≤ (S.card : ℝ) * (C₁ * d) := by
  calc edgeSum A S T
      ≤ ∑ i ∈ S, ∑ j : Fin n, A i j := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hAnn i j
    _ ≤ ∑ _i ∈ S, C₁ * d := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (S.card : ℝ) * (C₁ * d) := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma sum_mu_mul_const_le {aMax : ℕ} {μ : ℕ → ℝ} (hμ_nn : ∀ a, 0 ≤ μ a)
    (hμsum : ∑ a ∈ Finset.range aMax, μ a ≤ 4) {S : Finset (ℕ × ℕ)}
    (hsub : S ⊆ Finset.range aMax ×ˢ Finset.range aMax) {K : ℝ} (hK : 0 ≤ K) :
    ∑ ab ∈ S, μ ab.1 * μ ab.2 * K ≤ 16 * K := by
  calc ∑ ab ∈ S, μ ab.1 * μ ab.2 * K
      ≤ ((∑ a ∈ Finset.range aMax, μ a) * (∑ b ∈ Finset.range aMax, μ b)) * K :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          mul_nonneg (mul_nonneg (hμ_nn _) (hμ_nn _)) hK).trans_eq <| by
            rw [← Finset.sum_mul, Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ 16 * K := (mul_le_mul_of_nonneg_right (mul_le_mul hμsum hμsum
        (Finset.sum_nonneg fun _ _ ↦ hμ_nn _) (by norm_num)) hK).trans_eq (by ring)

private lemma discrepancy_log_bound {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    {d C₀ : ℝ} (hd : 0 < d) (hdisc : HasEdgeDiscrepancy A d C₀)
    {S T : Finset (Fin n)} (hS : 1 ≤ S.card) (hST : S.card ≤ T.card)
    (hlam : 2 * Real.exp 2 < edgeSum A S T / ((d / n) * S.card * T.card)) :
    let Mb := Real.log ((n : ℝ) / T.card)
    0 ≤ Mb ∧ Real.log (Real.exp 1 * n / T.card) = Mb + 1 ∧
      edgeSum A S T *
          Real.log (edgeSum A S T / (2 * Real.exp 1 * ((d / n) * S.card * T.card))) ≤
        C₀ * T.card * (Mb + 1) := by
  intro Mb
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
  have hT_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (hS.trans hST)
  have hT_le_n : (T.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  have hlog_en : Real.log (Real.exp 1 * n / T.card) = Mb + 1 := by
    rw [show Real.exp 1 * n / T.card = Real.exp 1 * ((n : ℝ) / T.card) by ring,
      Real.log_mul (Real.exp_pos 1).ne' (div_pos hn_pos hT_pos).ne', Real.log_exp]; ring
  have hμ₀_pos : 0 < (d / n) * S.card * T.card := by positivity
  have hnot1 : ¬ edgeSum A S T ≤ 2 * Real.exp 2 * ((d / n) * S.card * T.card) := fun hc ↦ by
    have := (div_le_iff₀ hμ₀_pos).mpr hc; linarith
  rcases (hasEdgeDiscrepancy_def A d C₀).mp hdisc S T hS hST with h1 | h2
  · exact absurd h1 hnot1
  · exact ⟨Real.log_nonneg ((one_le_div hT_pos).mpr hT_le_n), hlog_en, by rwa [← hlog_en]⟩

private lemma heavyPairs_sum_le_dyadic_pairsLe {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hAsymm : A.IsSymm) (hAnn : ∀ i j, 0 ≤ A i j)
    {d : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1)
    {aMax : ℕ} (hcut : (2 : ℝ) ^ (-(aMax : ℤ)) ≤ Real.sqrt d / n) :
    let I := dyadicBucket y
    let pairs := ((Finset.range aMax) ×ˢ (Finset.range aMax)).filter fun ab ↦
      1 ≤ (I ab.1).card ∧ 1 ≤ (I ab.2).card ∧
        Real.sqrt d / n < (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ))
    let pairsLe := pairs.filter fun ab ↦ (I ab.1).card ≤ (I ab.2).card
    ∑ p ∈ heavyPairs y d, A p.1 p.2 * |y.ofLp p.1| * |y.ofLp p.2| ≤
      2 * ∑ ab ∈ pairsLe, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) := by
  intro I pairs pairsLe
  have hsub : heavyPairs y d ⊆ pairs.biUnion (fun ab ↦ I ab.1 ×ˢ I ab.2) := by
    intro ⟨i, j⟩ hp; rw [mem_heavyPairs_iff] at hp
    obtain ⟨a, ha, hia⟩ := exists_dyadicBucket_of_lt hy hcut
      (hp.trans_le (mul_le_of_le_one_right (abs_nonneg _) ((abs_coord_le_norm y j).trans hy)))
    obtain ⟨b, hb, hjb⟩ := exists_dyadicBucket_of_lt hy hcut
      (hp.trans_le (mul_le_of_le_one_left (abs_nonneg _) ((abs_coord_le_norm y i).trans hy)))
    have hm := mul_le_mul (Finset.mem_filter.mp hia).2.2 (Finset.mem_filter.mp hjb).2.2
      (abs_nonneg _) (by positivity)
    rw [two_zpow_mul, show (-(a : ℤ) + -(b : ℤ)) = -(a + b : ℤ) by omega] at hm
    exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
      Finset.card_pos.mpr ⟨i, hia⟩, Finset.card_pos.mpr ⟨j, hjb⟩, hp.trans_le hm⟩,
      Finset.mem_product.mpr ⟨hia, hjb⟩⟩
  have hbox : ∀ ab ∈ pairs, ∑ p ∈ I ab.1 ×ˢ I ab.2, A p.1 p.2 * |y.ofLp p.1| * |y.ofLp p.2| ≤
      (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) := fun ⟨a, b⟩ _ ↦ by
    rw [Finset.sum_product, edgeSum, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hm := mul_le_mul (Finset.mem_filter.mp hi).2.2 (Finset.mem_filter.mp hj).2.2
      (abs_nonneg _) (by positivity)
    rw [two_zpow_mul, show (-(a : ℤ) + -(b : ℤ)) = -(a + b : ℤ) by omega] at hm
    calc A i j * |y.ofLp i| * |y.ofLp j| = A i j * (|y.ofLp i| * |y.ofLp j|) := by ring
      _ ≤ (2 : ℝ) ^ (-(a + b : ℤ)) * A i j :=
          (mul_le_mul_of_nonneg_left hm (hAnn i j)).trans_eq (mul_comm _ _)
  let f : ℕ × ℕ → ℝ := fun ab ↦ (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2)
  have hf_nn : ∀ ab, 0 ≤ f ab := fun ab ↦ mul_nonneg (by positivity) (edgeSum_nonneg hAnn _ _)
  have hf_swap : ∀ ab, f ab.swap = f ab := fun ⟨a, b⟩ ↦ by
    simp only [f, Prod.swap_prod_mk, edgeSum_symm hAsymm]; rw [add_comm (b : ℤ) (a : ℤ)]
  have hcov_pairs : pairs ⊆ pairsLe ∪ pairsLe.image Prod.swap := fun ⟨a, b⟩ hab ↦ by
    by_cases hle : (I a).card ≤ (I b).card
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hab, hle⟩)
    · simp only [pairs, Finset.mem_filter, Finset.mem_product] at hab
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hab.1.2, hab.1.1⟩, hab.2.2.1, hab.2.1,
          by rw [add_comm (b : ℤ) (a : ℤ)]; exact hab.2.2.2⟩, Nat.le_of_not_ge hle⟩, rfl⟩)
  calc ∑ p ∈ heavyPairs y d, A p.1 p.2 * |y.ofLp p.1| * |y.ofLp p.2|
      ≤ ∑ ab ∈ pairs, f ab :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (mul_nonneg (hAnn p.1 p.2) (abs_nonneg _)) (abs_nonneg _)).trans <|
          (sum_biUnion_le_sum pairs (fun ab ↦ I ab.1 ×ˢ I ab.2) fun p ↦
            mul_nonneg (mul_nonneg (hAnn p.1 p.2) (abs_nonneg _)) (abs_nonneg _)).trans
            (Finset.sum_le_sum hbox)
    _ ≤ ∑ ab ∈ pairsLe, f ab + ∑ ab ∈ pairsLe, f ab.swap :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov_pairs fun _ _ _ ↦ hf_nn _).trans <|
          (sum_union_le_add (f := f) fun _ _ ↦ hf_nn _).trans
            (add_le_add le_rfl (Finset.sum_image_le_of_nonneg fun _ _ ↦ hf_nn _))
    _ = 2 * ∑ ab ∈ pairsLe, f ab := by simp_rw [hf_swap]; ring

private lemma term_eq_alpha {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (d : ℝ) (hd : 0 < d) (I : ℕ → Finset (Fin n)) {a b : ℕ}
    (ha : 1 ≤ (I a).card) (hb : 1 ≤ (I b).card) :
    let e := edgeSum A (I a) (I b)
    let μ₀ := (d / n) * (I a).card * (I b).card
    let α := e * (2 : ℝ) ^ ((a + b : ℕ) : ℤ) / ((I a).card * (I b).card)
    let μa := ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
    let μb := ((I b).card : ℝ) * (2 : ℝ) ^ (-(2 * b : ℤ))
    (2 : ℝ) ^ (-(a + b : ℤ)) * e = μa * μb * α ∧
      α = (e / μ₀) * (d / n) * (2 : ℝ) ^ ((a + b : ℕ) : ℤ) := by
  intro e μ₀ α μa μb
  have ha_pos : (0 : ℝ) < (I a).card := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (I b).card := Nat.cast_pos.mpr hb
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow1 : (2 : ℝ) ^ (-(2 * a : ℤ)) * (2 : ℝ) ^ (-(2 * b : ℤ)) *
      (2 : ℝ) ^ ((a + b : ℕ) : ℤ) = (2 : ℝ) ^ (-(a + b : ℤ)) := by
    rw [two_zpow_mul, two_zpow_mul]; congr 1; omega
  constructor
  · dsimp [μa, μb, α]
    calc (2 : ℝ) ^ (-(a + b : ℤ)) * e
        = e * (2 : ℝ) ^ (-(a + b : ℤ)) *
            (((I a).card * (I b).card) / ((I a).card * (I b).card)) := by
          rw [div_self (mul_pos ha_pos hb_pos).ne']; ring
      _ = μa * μb * α := by dsimp [μa, μb, α]; rw [← hpow1]; push_cast; ring
  · dsimp [α, μ₀]; field_simp [ha_pos.ne', hb_pos.ne', hd.ne', hn_pos.ne']

private lemma case1_sum_le {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (d : ℝ) (hd : 0 < d) (I : ℕ → Finset (Fin n)) (aMax : ℕ)
    (hμsum : ∑ a ∈ Finset.range aMax, ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ)) ≤ 4)
    (S₁ : Finset (ℕ × ℕ)) (hsub : S₁ ⊆ Finset.range aMax ×ˢ Finset.range aMax)
    (hcard : ∀ ab ∈ S₁, 1 ≤ (I ab.1).card ∧ 1 ≤ (I ab.2).card)
    (hS₁ : ∀ ab ∈ S₁, edgeSum A (I ab.1) (I ab.2) * (2 : ℝ) ^ ((ab.1 + ab.2 : ℕ) : ℤ) /
      ((I ab.1).card * (I ab.2).card) ≤ Real.sqrt d) :
    ∑ ab ∈ S₁, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
      16 * Real.sqrt d := by
  let μ : ℕ → ℝ := fun a ↦ ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
  have hμ_nn : ∀ a, 0 ≤ μ a := fun a ↦ by dsimp [μ]; positivity
  refine (Finset.sum_le_sum fun ⟨a, b⟩ hab ↦ ?_).trans
    (sum_mu_mul_const_le hμ_nn hμsum hsub (Real.sqrt_nonneg d))
  obtain ⟨ha, hb⟩ := hcard (a, b) hab
  rw [(@term_eq_alpha n hn A d hd I a b ha hb).1]
  exact mul_le_mul_of_nonneg_left (hS₁ (a, b) hab) (mul_nonneg (hμ_nn a) (hμ_nn b))

private lemma case2_sum_le {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (d : ℝ) (hd : 0 < d) (I : ℕ → Finset (Fin n)) (aMax : ℕ)
    (hμsum : ∑ a ∈ Finset.range aMax, ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ)) ≤ 4)
    (S₂ : Finset (ℕ × ℕ)) (hsub : S₂ ⊆ Finset.range aMax ×ˢ Finset.range aMax)
    (hcard : ∀ ab ∈ S₂, 1 ≤ (I ab.1).card ∧ 1 ≤ (I ab.2).card)
    (hcut : ∀ ab ∈ S₂, Real.sqrt d / n < (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)))
    (hS₂ : ∀ ab ∈ S₂,
      edgeSum A (I ab.1) (I ab.2) / ((d / n) * (I ab.1).card * (I ab.2).card) ≤
        2 * Real.exp 2) :
    ∑ ab ∈ S₂, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
      32 * Real.exp 2 * Real.sqrt d := by
  let μ : ℕ → ℝ := fun a ↦ ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
  have hμ_nn : ∀ a, 0 ≤ μ a := fun a ↦ by dsimp [μ]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  calc ∑ ab ∈ S₂, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2)
      ≤ ∑ ab ∈ S₂, μ ab.1 * μ ab.2 * (2 * Real.exp 2 * Real.sqrt d) := Finset.sum_le_sum fun
        ⟨a, b⟩ hab ↦ by
          obtain ⟨ha, hb⟩ := hcard (a, b) hab
          have hdn_lt : (d / n) * (2 : ℝ) ^ ((a + b : ℕ) : ℤ) < Real.sqrt d :=
            (mul_lt_mul_of_pos_left (two_zpow_add_lt_of_cutoff hn hd (hcut (a, b) hab))
              (by positivity)).trans_eq <| by
                rw [show (d / n) * (n / Real.sqrt d) = d / Real.sqrt d by
                  field_simp [hn_pos.ne', hsqd_pos.ne'], div_eq_iff hsqd_pos.ne',
                  Real.mul_self_sqrt hd.le]
          obtain ⟨h1, h2⟩ := @term_eq_alpha n hn A d hd I a b ha hb
          rw [h1, h2, mul_assoc ((edgeSum A (I a) (I b) / _))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hS₂ (a, b) hab) hdn_lt.le (by positivity) (by positivity))
            (mul_nonneg (hμ_nn a) (hμ_nn b))
    _ ≤ 16 * (2 * Real.exp 2 * Real.sqrt d) :=
        sum_mu_mul_const_le hμ_nn hμsum hsub (by positivity)
    _ = 32 * Real.exp 2 * Real.sqrt d := by ring

private lemma case3_sum_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) {d C₁ : ℝ} (hd : 0 < d) (hC₁ : 0 < C₁)
    (hrow : ∀ i, ∑ j, A i j ≤ C₁ * d) (I : ℕ → Finset (Fin n)) (aMax : ℕ)
    (hμsum : ∑ a ∈ Finset.range aMax, ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ)) ≤ 4)
    (S₃ : Finset (ℕ × ℕ)) (hsub : S₃ ⊆ Finset.range aMax ×ˢ Finset.range aMax)
    (hS₃ : ∀ ab ∈ S₃, Real.sqrt d < (2 : ℝ) ^ ((ab.2 : ℤ) - ab.1)) :
    ∑ ab ∈ S₃, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
      8 * C₁ * Real.sqrt d := by
  let μ : ℕ → ℝ := fun a ↦ ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
  have hμ_nn : ∀ a, 0 ≤ μ a := fun a ↦ by dsimp [μ]; positivity
  have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  let B_a : ℕ → Finset ℕ := fun a ↦ (Finset.range aMax).filter fun b ↦ (a, b) ∈ S₃
  have hterm : ∀ ab ∈ S₃, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
      C₁ * d * μ ab.1 * (2 : ℝ) ^ ((ab.1 : ℤ) - ab.2) := fun ⟨a, b⟩ _ ↦ by
    have hpow : (2 : ℝ) ^ (-(a + b : ℤ)) =
        (2 : ℝ) ^ (-(2 * a : ℤ)) * (2 : ℝ) ^ ((a : ℤ) - b) := by
      rw [two_zpow_mul]; congr 1; omega
    calc (2 : ℝ) ^ (-(a + b : ℤ)) * edgeSum A (I a) (I b)
        ≤ (2 : ℝ) ^ (-(a + b : ℤ)) * ((I a).card * (C₁ * d)) :=
          mul_le_mul_of_nonneg_left (edgeSum_le_rowSum hAnn hrow (I a) (I b)) (by positivity)
      _ = C₁ * d * μ a * (2 : ℝ) ^ ((a : ℤ) - b) := by dsimp [μ]; rw [hpow]; ring
  have hinner : ∀ a ∈ Finset.range aMax,
      ∑ b ∈ B_a a, C₁ * d * μ a * (2 : ℝ) ^ ((a : ℤ) - b) ≤
        2 * C₁ * Real.sqrt d * μ a := fun a _ ↦ by
    rcases (B_a a).eq_empty_or_nonempty with hE | hne
    · rw [hE, Finset.sum_empty]; positivity
    · have hsum_b := sum_two_zpow_sub_le hne (a : ℤ) fun b hb ↦ by
        rw [show (2 : ℝ) ^ ((a : ℤ) - b) = ((2 : ℝ) ^ ((b : ℤ) - a))⁻¹ by
          rw [← two_zpow_neg]; congr 1; omega]
        exact ((inv_lt_inv₀ (by positivity) hsqd_pos).mpr
          (hS₃ (a, b) (Finset.mem_filter.mp hb).2)).le
      have hdsq : d * (Real.sqrt d)⁻¹ = Real.sqrt d := by
        rw [← div_eq_mul_inv, div_eq_iff hsqd_pos.ne', Real.mul_self_sqrt hd.le]
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum_b (mul_nonneg (mul_nonneg hC₁.le hd.le)
        (hμ_nn a))).trans_eq (by rw [show C₁ * d * μ a * (2 * (Real.sqrt d)⁻¹) =
          2 * C₁ * (d * (Real.sqrt d)⁻¹) * μ a by ring, hdsq])
  calc ∑ ab ∈ S₃, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2)
      ≤ ∑ a ∈ Finset.range aMax, ∑ b ∈ B_a a, C₁ * d * μ a * (2 : ℝ) ^ ((a : ℤ) - b) :=
        (Finset.sum_le_sum hterm).trans_eq
          (sum_pair_subset_first aMax hsub fun a b ↦ C₁ * d * μ a * (2 : ℝ) ^ ((a : ℤ) - b))
    _ ≤ 2 * C₁ * Real.sqrt d * ∑ a ∈ Finset.range aMax, μ a :=
        (Finset.sum_le_sum hinner).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * C₁ * Real.sqrt d := by
        nlinarith [show (0 : ℝ) ≤ C₁ * Real.sqrt d by positivity]

private lemma case4_sum_le {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) {d C₀ : ℝ} (hd : 0 < d) (hC₀ : 0 < C₀)
    (hdisc : HasEdgeDiscrepancy A d C₀) (I : ℕ → Finset (Fin n)) (aMax : ℕ)
    (hμsum : ∑ a ∈ Finset.range aMax, ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ)) ≤ 4)
    (S₄ : Finset (ℕ × ℕ)) (hsub : S₄ ⊆ Finset.range aMax ×ˢ Finset.range aMax)
    (hcard : ∀ ab ∈ S₄, 1 ≤ (I ab.1).card ∧ 1 ≤ (I ab.2).card)
    (hcard_le : ∀ ab ∈ S₄, (I ab.1).card ≤ (I ab.2).card)
    (hS₄ : ∀ ab ∈ S₄, (2 : ℝ) ^ ((ab.2 : ℤ) - ab.1) ≤ Real.sqrt d ∧
      2 * Real.exp 2 < edgeSum A (I ab.1) (I ab.2) / ((d / n) * (I ab.1).card * (I ab.2).card) ∧
      (1 / 4 : ℝ) * Real.log (Real.exp 1 * n / (I ab.2).card) ≤
        Real.log (edgeSum A (I ab.1) (I ab.2) / ((d / n) * (I ab.1).card * (I ab.2).card) /
          (2 * Real.exp 1))) :
    ∑ ab ∈ S₄, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
      32 * C₀ * Real.sqrt d := by
  let μ : ℕ → ℝ := fun a ↦ ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
  have hμ_nn : ∀ a, 0 ≤ μ a := fun a ↦ by dsimp [μ]; positivity
  let A_b : ℕ → Finset ℕ := fun b ↦ (Finset.range aMax).filter fun a ↦ (a, b) ∈ S₄
  have hterm : ∀ ab ∈ S₄, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
      4 * C₀ * μ ab.2 * (2 : ℝ) ^ ((ab.2 : ℤ) - ab.1) := fun ⟨a, b⟩ hab ↦ by
    obtain ⟨ha, _⟩ := hcard (a, b) hab; obtain ⟨_, hlam_gt, hlog_ge⟩ := hS₄ (a, b) hab
    obtain ⟨hMb_nn, hlog_en, hdisc2⟩ :=
      discrepancy_log_bound hn hd hdisc ha (hcard_le (a, b) hab) hlam_gt
    rw [hlog_en, show edgeSum A (I a) (I b) / ((d / n) * (I a).card * (I b).card) /
        (2 * Real.exp 1) = edgeSum A (I a) (I b) /
        (2 * Real.exp 1 * ((d / n) * (I a).card * (I b).card)) by ring] at hlog_ge
    have he_le : (1 / 4 : ℝ) * edgeSum A (I a) (I b) * (Real.log ((n : ℝ) / (I b).card) + 1) ≤
        C₀ * (I b).card * (Real.log ((n : ℝ) / (I b).card) + 1) :=
      ((mul_le_mul_of_nonneg_left hlog_ge (edgeSum_nonneg hAnn _ _)).trans'
        (by ring_nf; exact le_rfl)).trans hdisc2
    have he_bound : edgeSum A (I a) (I b) ≤ 4 * C₀ * (I b).card := by
      linarith [le_of_mul_le_mul_right he_le (by linarith [hMb_nn])]
    have hpow : (2 : ℝ) ^ (-(a + b : ℤ)) =
        (2 : ℝ) ^ (-(2 * b : ℤ)) * (2 : ℝ) ^ ((b : ℤ) - a) := by
      rw [two_zpow_mul]; congr 1; omega
    exact (mul_le_mul_of_nonneg_left he_bound (by positivity)).trans_eq
      (by dsimp [μ]; rw [hpow]; ring)
  have hinner : ∀ b ∈ Finset.range aMax,
      ∑ a ∈ A_b b, 4 * C₀ * μ b * (2 : ℝ) ^ ((b : ℤ) - a) ≤
        8 * C₀ * Real.sqrt d * μ b := fun b _ ↦ by
    rcases (A_b b).eq_empty_or_nonempty with hE | hne
    · rw [hE, Finset.sum_empty]; positivity
    · have hsum_a := sum_two_zpow_sub_le hne (b : ℤ) fun a ha ↦
        (hS₄ (a, b) (Finset.mem_filter.mp ha).2).1
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum_a (mul_nonneg (by positivity) (hμ_nn b))).trans_eq
        (by ring)
  calc ∑ ab ∈ S₄, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2)
      ≤ ∑ b ∈ Finset.range aMax, ∑ a ∈ A_b b, 4 * C₀ * μ b * (2 : ℝ) ^ ((b : ℤ) - a) :=
        (Finset.sum_le_sum hterm).trans_eq
          (sum_pair_subset_second aMax hsub fun a b ↦ 4 * C₀ * μ b * (2 : ℝ) ^ ((b : ℤ) - a))
    _ ≤ 8 * C₀ * Real.sqrt d * ∑ b ∈ Finset.range aMax, μ b :=
        (Finset.sum_le_sum hinner).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 32 * C₀ * Real.sqrt d := by
        nlinarith [show (0 : ℝ) ≤ C₀ * Real.sqrt d by positivity]

private lemma case5_bounds {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) {d C₀ : ℝ} (hd : 0 < d)
    (hdisc : HasEdgeDiscrepancy A d C₀) (I : ℕ → Finset (Fin n))
    {a b : ℕ} (ha : 1 ≤ (I a).card) (hb : 1 ≤ (I b).card) (hle : (I a).card ≤ (I b).card)
    (hlam : 2 * Real.exp 2 < edgeSum A (I a) (I b) / ((d / n) * (I a).card * (I b).card))
    (hlog : Real.log (edgeSum A (I a) (I b) / ((d / n) * (I a).card * (I b).card) /
      (2 * Real.exp 1)) < (1 / 4 : ℝ) * Real.log (Real.exp 1 * n / (I b).card)) :
    let e := edgeSum A (I a) (I b)
    let μa := ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
    let μb := ((I b).card : ℝ) * (2 : ℝ) ^ (-(2 * b : ℤ))
    let Mb := Real.log ((n : ℝ) / (I b).card)
    let Ab := C₀ * (Mb + 1) * μb
    let Bb := 2 * Real.exp (5 / 4) * d * Real.exp (-(3 * Mb / 4))
    (2 : ℝ) ^ (-(a + b : ℤ)) * e ≤ Bb * μa * (2 : ℝ) ^ (-((b : ℤ) - a)) ∧
      (2 : ℝ) ^ (-(a + b : ℤ)) * e ≤ Ab * (2 : ℝ) ^ ((b : ℤ) - a) ∧ 0 ≤ Mb := by
  intro e μa μb Mb Ab Bb
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha_pos : (0 : ℝ) < (I a).card := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (I b).card := Nat.cast_pos.mpr hb
  obtain ⟨hMb_nn, hlog_en, hdisc2⟩ := discrepancy_log_bound hn hd hdisc ha hle hlam
  let μ₀ := (d / n) * (I a).card * (I b).card; let lam := e / μ₀
  have hlam_upper : lam ≤ 2 * Real.exp (5 / 4) * Real.exp (Mb / 4) := by
    rw [hlog_en] at hlog
    have hlam_pos : 0 < lam := (by positivity : (0 : ℝ) < 2 * Real.exp 2).trans hlam
    have hexp_lt : lam / (2 * Real.exp 1) < Real.exp ((Mb + 1) / 4) := by
      calc lam / (2 * Real.exp 1) = Real.exp (Real.log (lam / (2 * Real.exp 1))) :=
            (Real.exp_log (div_pos hlam_pos (by positivity))).symm
        _ < Real.exp ((1 / 4 : ℝ) * (Mb + 1)) := Real.exp_lt_exp.mpr hlog
        _ = Real.exp ((Mb + 1) / 4) := by ring_nf
    have hlam_lt := (div_lt_iff₀' (by positivity : (0 : ℝ) < 2 * Real.exp 1)).mp hexp_lt
    have hexp_eq :
        Real.exp 1 * Real.exp ((Mb + 1) / 4) = Real.exp (5 / 4) * Real.exp (Mb / 4) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith [hexp_eq]
  have hbound1 : (2 : ℝ) ^ (-(a + b : ℤ)) * e ≤ Bb * μa * (2 : ℝ) ^ (-((b : ℤ) - a)) := by
    have hpow : (2 : ℝ) ^ (-(a + b : ℤ)) =
        (2 : ℝ) ^ (-(2 * a : ℤ)) * (2 : ℝ) ^ (-((b : ℤ) - a)) := by
      rw [two_zpow_mul]; congr 1; omega
    have hexp_neg_Mb : Real.exp (-Mb) = (I b).card / (n : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (div_pos hn_pos hb_pos), inv_div]
    have hT_eq : (2 : ℝ) ^ (-(a + b : ℤ)) * e =
        μa * d * (2 : ℝ) ^ (-((b : ℤ) - a)) * Real.exp (-Mb) * lam := by
      dsimp [μa, lam, μ₀]; rw [hexp_neg_Mb, hpow]
      field_simp [hb_pos.ne', hn_pos.ne', hd.ne', ha_pos.ne']
    have hexp_comb : Real.exp (-Mb) * Real.exp (Mb / 4) = Real.exp (-(3 * Mb / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hT_eq]
    refine (mul_le_mul_of_nonneg_left hlam_upper (by positivity)).trans_eq ?_
    dsimp [Bb]; rw [← hexp_comb]; ring
  have hbound2 : (2 : ℝ) ^ (-(a + b : ℤ)) * e ≤ Ab * (2 : ℝ) ^ ((b : ℤ) - a) := by
    have hlog_gt_one : 1 < Real.log (e / (2 * Real.exp 1 * μ₀)) := by
      rw [show e / (2 * Real.exp 1 * μ₀) = lam / (2 * Real.exp 1) by dsimp [lam]; ring]
      conv_lhs => rw [← Real.log_exp 1]
      refine Real.log_lt_log (Real.exp_pos 1) ((lt_div_iff₀ (by positivity)).mpr ?_)
      calc Real.exp 1 * (2 * Real.exp 1) = 2 * Real.exp 2 := by
            rw [show Real.exp 1 * (2 * Real.exp 1) = 2 * (Real.exp 1 * Real.exp 1) by ring,
              ← Real.exp_add]; norm_num
        _ < lam := hlam
    have he_le : e ≤ C₀ * (I b).card * (Mb + 1) :=
      (le_mul_of_one_le_right (edgeSum_nonneg hAnn _ _) hlog_gt_one.le).trans hdisc2
    have hpow : (2 : ℝ) ^ (-(a + b : ℤ)) =
        (2 : ℝ) ^ (-(2 * b : ℤ)) * (2 : ℝ) ^ ((b : ℤ) - a) := by
      rw [two_zpow_mul]; congr 1; omega
    exact (mul_le_mul_of_nonneg_left he_le (by positivity)).trans_eq
      (by dsimp [Ab, μb]; rw [hpow]; ring)
  exact ⟨hbound1, hbound2, hMb_nn⟩

private lemma case5_gt_sum_le {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) {d C₀ : ℝ} (hd : 0 < d) (hC₀ : 0 < C₀)
    (hdisc : HasEdgeDiscrepancy A d C₀) (I : ℕ → Finset (Fin n)) (aMax : ℕ)
    (hμsum : ∑ a ∈ Finset.range aMax, ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ)) ≤ 4)
    (S₅gt : Finset (ℕ × ℕ)) (hsub : S₅gt ⊆ Finset.range aMax ×ˢ Finset.range aMax)
    (hcard : ∀ ab ∈ S₅gt, 1 ≤ (I ab.1).card ∧ 1 ≤ (I ab.2).card)
    (hcard_le : ∀ ab ∈ S₅gt, (I ab.1).card ≤ (I ab.2).card)
    (hS₅gt : ∀ ab ∈ S₅gt, ab.2 < ab.1 ∧
      2 * Real.exp 2 < edgeSum A (I ab.1) (I ab.2) / ((d / n) * (I ab.1).card * (I ab.2).card) ∧
      Real.log (edgeSum A (I ab.1) (I ab.2) / ((d / n) * (I ab.1).card * (I ab.2).card) /
        (2 * Real.exp 1)) < (1 / 4 : ℝ) * Real.log (Real.exp 1 * n / (I ab.2).card)) :
    ∑ ab ∈ S₅gt, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
      8 * Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d := by
  let μ : ℕ → ℝ := fun a ↦ ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
  have hμ_nn : ∀ a, 0 ≤ μ a := fun a ↦ by dsimp [μ]; positivity
  let M : ℕ → ℝ := fun b ↦ Real.log ((n : ℝ) / (I b).card)
  let A_b : ℕ → ℝ := fun b ↦ C₀ * (M b + 1) * μ b
  let B_b : ℕ → ℝ := fun b ↦ 2 * Real.exp (5 / 4) * d * Real.exp (-(3 * M b / 4))
  let A_gt : ℕ → Finset ℕ := fun b ↦ (Finset.range aMax).filter fun a ↦ (a, b) ∈ S₅gt
  have hterm : ∀ ab ∈ S₅gt, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
      Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d * 2 *
        μ ab.2 * (2 : ℝ)⁻¹ ^ (ab.1 - ab.2) := fun ⟨a, b⟩ hab ↦ by
    obtain ⟨ha, hb⟩ := hcard (a, b) hab; have hle := hcard_le (a, b) hab
    obtain ⟨_, hlam, hlog⟩ := hS₅gt (a, b) hab
    obtain ⟨hb1, hb2, _⟩ := case5_bounds hn hAnn hd hdisc I ha hb hle hlam hlog
    dsimp only at hb1 hb2
    have hgm : (2 : ℝ) ^ (-(a + b : ℤ)) * edgeSum A (I a) (I b) ≤
        Real.sqrt (μ a) * Real.sqrt (A_b b * B_b b) := by
      have hm := mul_le_mul hb1 hb2 (mul_nonneg (by positivity) (edgeSum_nonneg hAnn _ _))
        (by positivity)
      rw [← sq] at hm
      have hsq_prod : ((2 : ℝ) ^ (-(a + b : ℤ)) * edgeSum A (I a) (I b)) ^ 2 ≤
          μ a * (A_b b * B_b b) := hm.trans_eq <| by
        rw [show (B_b b * μ a * (2 : ℝ) ^ (-((b : ℤ) - a))) * (A_b b * (2 : ℝ) ^ ((b : ℤ) - a)) =
          μ a * (A_b b * B_b b) * ((2 : ℝ) ^ (-((b : ℤ) - a)) * (2 : ℝ) ^ ((b : ℤ) - a)) by ring,
          two_zpow_mul]; simp
      have hs := Real.le_sqrt_of_sq_le hsq_prod; rwa [Real.sqrt_mul (hμ_nn a)] at hs
    have hμ_le : μ a ≤ μ b * ((2 : ℝ)⁻¹ ^ (a - b)) ^ 2 := by
      dsimp [μ]
      rw [show (2 : ℝ) ^ (-(2 * a : ℤ)) = (2 : ℝ) ^ (-(2 * b : ℤ)) * ((2 : ℝ)⁻¹ ^ (a - b)) ^ 2 by
        rw [inv_two_pow_eq, sq, two_zpow_mul, two_zpow_mul]; congr 1; omega]
      nlinarith [show ((I a).card : ℝ) ≤ (I b).card by exact_mod_cast hle,
        show (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * b : ℤ)) * ((2 : ℝ)⁻¹ ^ (a - b)) ^ 2 by positivity]
    have hsqrt_μ : Real.sqrt (μ a) * Real.sqrt (μ b) ≤ μ b * (2 : ℝ)⁻¹ ^ (a - b) := by
      rw [← Real.sqrt_mul (hμ_nn a)]
      exact (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hμ_le (hμ_nn b)).trans_eq
        (by ring))).trans_eq (Real.sqrt_sq (mul_nonneg (hμ_nn b) (by positivity)))
    have hM_bound : Real.sqrt ((M b + 1) * Real.exp (-(3 * M b / 4))) ≤ 2 :=
      (Real.sqrt_le_left (by norm_num)).mpr ((add_one_mul_exp_neg_three_fourth_le (M b)).trans
        (by norm_num))
    calc (2 : ℝ) ^ (-(a + b : ℤ)) * edgeSum A (I a) (I b)
        ≤ Real.sqrt (μ a) * Real.sqrt (A_b b * B_b b) := hgm
      _ = Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d *
            (Real.sqrt (μ a) * Real.sqrt (μ b)) *
            Real.sqrt ((M b + 1) * Real.exp (-(3 * M b / 4))) := by
          rw [sqrt_AB_eq hC₀.le hd.le (hμ_nn b)]; ring
      _ ≤ Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d * (μ b * (2 : ℝ)⁻¹ ^ (a - b)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_μ (by positivity))
            hM_bound (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d * 2 * μ b *
            (2 : ℝ)⁻¹ ^ (a - b) := by ring
  let C := Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d * 2
  have hC_nn : 0 ≤ C := by positivity
  calc ∑ ab ∈ S₅gt, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2)
      ≤ ∑ b ∈ Finset.range aMax, ∑ a ∈ A_gt b, C * μ b * (2 : ℝ)⁻¹ ^ (a - b) :=
        (Finset.sum_le_sum hterm).trans_eq
          (sum_pair_subset_second aMax hsub fun a b ↦ C * μ b * (2 : ℝ)⁻¹ ^ (a - b))
    _ ≤ C * ∑ b ∈ Finset.range aMax, μ b :=
        (Finset.sum_le_sum fun b _ ↦ by
          rw [← Finset.mul_sum]
          simpa using mul_le_mul_of_nonneg_left
            (sum_inv_two_pow_gt_le (S := A_gt b) b
              fun a ha ↦ (hS₅gt (a, b) (Finset.mem_filter.mp ha).2).1)
            (mul_nonneg hC_nn (hμ_nn b))).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d := by
        have : 0 ≤ Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d := by positivity
        nlinarith

private lemma case5_tail_term_le {n : ℕ} (_hn : 0 < n) (I : ℕ → Finset (Fin n))
    {b bMax : ℕ} (hb_lt : b < bMax) (hb_card : 1 ≤ (I b).card)
    (h2bMax : (2 : ℝ) ^ (2 * bMax : ℕ) < n)
    (hμb : ((I b).card : ℝ) * (2 : ℝ) ^ (-(2 * b : ℤ)) ≤ 4) :
    let Mb := Real.log ((n : ℝ) / (I b).card)
    (Mb + 1) * Real.exp (-(3 * Mb / 4)) ≤ (16 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (bMax - b - 1) := by
  intro Mb
  have hb_pos : (0 : ℝ) < (I b).card := Nat.cast_pos.mpr hb_card
  have hIb_le_pow : ((I b).card : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * b : ℕ) := by
    have := mul_le_mul_of_nonneg_right hμb (by positivity : 0 ≤ (2 : ℝ) ^ (2 * b : ℕ))
    rwa [mul_assoc, ← zpow_natCast, two_zpow_mul,
      show -(2 * (b : ℤ)) + ((2 * b : ℕ) : ℤ) = 0 by omega, zpow_zero, mul_one] at this
  let k := bMax - b; have hk_pos : 1 ≤ k := Nat.sub_pos_of_lt hb_lt
  have hratio : (2 : ℝ) ^ (2 * k - 2 : ℕ) ≤ (n : ℝ) / (I b).card := by
    have hpow_div : (2 : ℝ) ^ (2 * k - 2 : ℕ) =
        (2 : ℝ) ^ (2 * bMax : ℕ) / (4 * (2 : ℝ) ^ (2 * b : ℕ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add, eq_div_iff (by positivity),
        ← pow_add]; congr 1; omega
    rw [hpow_div]; exact div_le_div₀ (by positivity) h2bMax.le hb_pos hIb_le_pow
  let c : ℝ := ((2 * k - 2 : ℕ) : ℝ) * Real.log 2
  have hc_le : c ≤ Mb := by
    dsimp [c]; rw [← Real.log_pow (2 : ℝ) (2 * k - 2)]
    exact Real.log_le_log (by positivity) hratio
  have hexp_c : Real.exp (-(c / 2)) = (2 : ℝ)⁻¹ ^ (bMax - b - 1) := by
    have hk2 : ((2 * k - 2 : ℕ) : ℝ) = 2 * ((bMax - b - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * k - 2 = 2 * (bMax - b - 1))
    rw [show -(c / 2) = -(((bMax - b - 1 : ℕ) : ℝ) * Real.log 2) by dsimp [c]; rw [hk2]; ring,
      Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num), ← inv_pow]
  exact (add_one_mul_exp_neg_three_fourth_le_of_le
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) hc_le).trans_eq
    (by rw [hexp_c])

private lemma case5_B5_sum_le {n : ℕ} (hn : 0 < n) {d C₀ : ℝ} (hd : 0 < d) (hC₀ : 0 < C₀)
    (I : ℕ → Finset (Fin n)) (aMax : ℕ)
    (hμsum : ∑ a ∈ Finset.range aMax, ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ)) ≤ 4)
    (B₅ : Finset ℕ) (hB₅_sub : B₅ ⊆ Finset.range aMax)
    (hB₅_info : ∀ b ∈ B₅, 1 ≤ (I b).card ∧
      ∃ a ≤ b, Real.sqrt d / n < (2 : ℝ) ^ (-(a + b : ℤ)) ∧
        (2 : ℝ) ^ ((b : ℤ) - a) ≤ Real.sqrt d) :
    let μ : ℕ → ℝ := fun a ↦ ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
    let M : ℕ → ℝ := fun b ↦ Real.log ((n : ℝ) / (I b).card)
    let A_b : ℕ → ℝ := fun b ↦ C₀ * (M b + 1) * μ b
    let B_b : ℕ → ℝ := fun b ↦ 2 * Real.exp (5 / 4) * d * Real.exp (-(3 * M b / 4))
    ∑ b ∈ B₅, Real.sqrt (A_b b * B_b b) ≤
      7 * Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d := by
  intro μ M A_b B_b
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ_nn : ∀ a, 0 ≤ μ a := fun a ↦ by dsimp [μ]; positivity
  rcases B₅.eq_empty_or_nonempty with hE | hB₅ne
  · rw [hE, Finset.sum_empty]; positivity
  · let bMax := B₅.max' hB₅ne; have hbMax_mem : bMax ∈ B₅ := Finset.max'_mem B₅ hB₅ne
    have h2bMax_lt_n : (2 : ℝ) ^ (2 * bMax : ℕ) < n := by
      obtain ⟨_, a, _, hcut_a, h3_a⟩ := hB₅_info bMax hbMax_mem
      have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
      have hprod := (mul_lt_mul_of_pos_right (two_zpow_add_lt_of_cutoff hn hd hcut_a)
        (by positivity : 0 < (2 : ℝ) ^ ((bMax : ℤ) - a))).trans_le
        (mul_le_mul_of_nonneg_left h3_a (div_pos hn_pos hsqd_pos).le)
      rwa [show (2 : ℝ) ^ ((a + bMax : ℕ) : ℤ) * (2 : ℝ) ^ ((bMax : ℤ) - a) =
          (2 : ℝ) ^ (2 * bMax : ℕ) by rw [two_zpow_mul, ← zpow_natCast]; congr 1; omega,
        div_mul_cancel₀ _ hsqd_pos.ne'] at hprod
    have hB₅_nn : ∀ b ∈ B₅, 0 ≤ M b := fun b hbB ↦ Real.log_nonneg <|
      (one_le_div (Nat.cast_pos.mpr (hB₅_info b hbB).1)).mpr
        (by exact_mod_cast (Finset.card_le_univ (I b)).trans_eq (Fintype.card_fin n))
    have hM_sum : ∑ b ∈ B₅, (M b + 1) * Real.exp (-(3 * M b / 4)) ≤ 12 := by
      have herase_le : ∑ b ∈ B₅.erase bMax, (M b + 1) * Real.exp (-(3 * M b / 4)) ≤ 32 / 3 := by
        have hinj : ∀ x ∈ B₅.erase bMax, ∀ y ∈ B₅.erase bMax,
            bMax - x - 1 = bMax - y - 1 → x = y := fun x hx y hy hxy ↦ by
          have := lt_of_le_of_ne (Finset.le_max' B₅ x (Finset.mem_of_mem_erase hx))
            (Finset.ne_of_mem_erase hx)
          have := lt_of_le_of_ne (Finset.le_max' B₅ y (Finset.mem_of_mem_erase hy))
            (Finset.ne_of_mem_erase hy); omega
        have himg : (B₅.erase bMax).image (fun b ↦ bMax - b - 1) ⊆ Finset.range (bMax + 1) :=
          fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨b, _, rfl⟩; exact Finset.mem_range.mpr (by omega)
        calc ∑ b ∈ B₅.erase bMax, (M b + 1) * Real.exp (-(3 * M b / 4))
            ≤ ∑ b ∈ B₅.erase bMax, (16 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (bMax - b - 1) :=
              Finset.sum_le_sum fun b hb ↦ case5_tail_term_le hn I
                (lt_of_le_of_ne (Finset.le_max' B₅ b (Finset.mem_of_mem_erase hb))
                  (Finset.ne_of_mem_erase hb))
                (hB₅_info b (Finset.mem_of_mem_erase hb)).1 h2bMax_lt_n
                ((Finset.single_le_sum (fun c _ ↦ hμ_nn c)
                  (hB₅_sub (Finset.mem_of_mem_erase hb))).trans hμsum)
          _ = (16 / 3 : ℝ) * ∑ m ∈ (B₅.erase bMax).image (fun b ↦ bMax - b - 1),
                (2 : ℝ)⁻¹ ^ m := by rw [Finset.mul_sum, Finset.sum_image hinj]
          _ ≤ (16 / 3 : ℝ) * 2 := mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity).trans
                (sum_inv_two_pow_range_le (bMax + 1))) (by positivity)
          _ = 32 / 3 := by norm_num
      rw [← Finset.insert_erase hbMax_mem, Finset.sum_insert (Finset.notMem_erase _ _)]
      linarith [add_one_mul_exp_neg_three_fourth_le (M bMax)]
    have hcs :
        ∑ b ∈ B₅, Real.sqrt (μ b) * Real.sqrt ((M b + 1) * Real.exp (-(3 * M b / 4))) ≤ 7 := by
      have hsq := sum_cauchy_schwarz_sq B₅ μ (fun b ↦ (M b + 1) * Real.exp (-(3 * M b / 4)))
        (fun b _ ↦ hμ_nn b) (fun b hb ↦ by have := hB₅_nn b hb; positivity)
      have hμ_B₅ : ∑ b ∈ B₅, μ b ≤ 4 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hB₅_sub fun _ _ _ ↦ hμ_nn _).trans hμsum
      have hprod_le : (∑ b ∈ B₅, Real.sqrt (μ b) *
          Real.sqrt ((M b + 1) * Real.exp (-(3 * M b / 4)))) ^ 2 ≤ 7 ^ 2 :=
        hsq.trans <| (mul_le_mul hμ_B₅ hM_sum
          (Finset.sum_nonneg fun b hb ↦ by have := hB₅_nn b hb; positivity)
          (by norm_num)).trans (by norm_num)
      exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm.le.trans
        ((Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by norm_num)))
    calc ∑ b ∈ B₅, Real.sqrt (A_b b * B_b b)
        = Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d *
            ∑ b ∈ B₅, Real.sqrt (μ b) * Real.sqrt ((M b + 1) * Real.exp (-(3 * M b / 4))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ sqrt_AB_eq hC₀.le hd.le (hμ_nn b)
      _ ≤ 7 * Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d :=
          (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)

private lemma case5_sum_le {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) {d C₀ : ℝ} (hd : 0 < d) (hC₀ : 0 < C₀)
    (hdisc : HasEdgeDiscrepancy A d C₀) (I : ℕ → Finset (Fin n)) (aMax : ℕ)
    (hμsum : ∑ a ∈ Finset.range aMax, ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ)) ≤ 4)
    (S₅ : Finset (ℕ × ℕ)) (hsub : S₅ ⊆ Finset.range aMax ×ˢ Finset.range aMax)
    (hcard : ∀ ab ∈ S₅, 1 ≤ (I ab.1).card ∧ 1 ≤ (I ab.2).card)
    (hcard_le : ∀ ab ∈ S₅, (I ab.1).card ≤ (I ab.2).card)
    (hcut : ∀ ab ∈ S₅, Real.sqrt d / n < (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)))
    (hS₅ : ∀ ab ∈ S₅, (2 : ℝ) ^ ((ab.2 : ℤ) - ab.1) ≤ Real.sqrt d ∧
      2 * Real.exp 2 < edgeSum A (I ab.1) (I ab.2) / ((d / n) * (I ab.1).card * (I ab.2).card) ∧
      Real.log (edgeSum A (I ab.1) (I ab.2) / ((d / n) * (I ab.1).card * (I ab.2).card) /
        (2 * Real.exp 1)) < (1 / 4 : ℝ) * Real.log (Real.exp 1 * n / (I ab.2).card)) :
    ∑ ab ∈ S₅, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
      50 * Real.exp 1 * (C₀ + 1) * Real.sqrt d := by
  classical
  let μ : ℕ → ℝ := fun a ↦ ((I a).card : ℝ) * (2 : ℝ) ^ (-(2 * a : ℤ))
  have hμ_nn : ∀ a, 0 ≤ μ a := fun a ↦ by dsimp [μ]; positivity
  let M : ℕ → ℝ := fun b ↦ Real.log ((n : ℝ) / (I b).card)
  let A_b : ℕ → ℝ := fun b ↦ C₀ * (M b + 1) * μ b
  let B_b : ℕ → ℝ := fun b ↦ 2 * Real.exp (5 / 4) * d * Real.exp (-(3 * M b / 4))
  let S₅gt := S₅.filter fun ab ↦ ab.2 < ab.1
  let S₅le := S₅.filter fun ab ↦ ab.1 ≤ ab.2
  let S₅a := S₅le.filter fun ab ↦ (2 : ℝ) ^ (2 * ((ab.2 : ℤ) - ab.1)) ≤ B_b ab.2 / A_b ab.2
  let S₅b := S₅le.filter fun ab ↦ B_b ab.2 / A_b ab.2 < (2 : ℝ) ^ (2 * ((ab.2 : ℤ) - ab.1))
  have hS₅_cov : S₅ ⊆ S₅gt ∪ (S₅a ∪ S₅b) := fun ⟨a, b⟩ hab ↦ by
    simp only [S₅gt, S₅le, S₅a, S₅b, Finset.mem_union, Finset.mem_filter]
    rcases lt_or_ge b a with hba | hle
    · exact Or.inl ⟨hab, hba⟩
    · rcases le_or_gt ((2 : ℝ) ^ (2 * ((b : ℤ) - a))) (B_b b / A_b b) with hcr | hcr
      · exact Or.inr (Or.inl ⟨⟨hab, hle⟩, hcr⟩)
      · exact Or.inr (Or.inr ⟨⟨hab, hle⟩, hcr⟩)
  have hAb_pos : ∀ b, 1 ≤ (I b).card → 0 ≤ M b → 0 < A_b b := fun b hb hMb ↦ by
    have : (0 : ℝ) < (I b).card := Nat.cast_pos.mpr hb; dsimp [A_b, μ]; positivity
  have hBb_pos : ∀ b, 0 < B_b b := fun b ↦ by dsimp [B_b]; positivity
  have hgt_bound := case5_gt_sum_le hn hAnn hd hC₀ hdisc I aMax hμsum S₅gt
    ((Finset.filter_subset _ _).trans hsub) (fun ab hab ↦ hcard ab (Finset.mem_filter.mp hab).1)
    (fun ab hab ↦ hcard_le ab (Finset.mem_filter.mp hab).1)
    (fun ab hab ↦ ⟨(Finset.mem_filter.mp hab).2, (hS₅ ab (Finset.mem_filter.mp hab).1).2⟩)
  let B₅ : Finset ℕ := (Finset.range aMax).filter fun b ↦ ∃ a, (a, b) ∈ S₅le
  have hB₅_bound : ∑ b ∈ B₅, Real.sqrt (A_b b * B_b b) ≤
      7 * Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d :=
    case5_B5_sum_le hn hd hC₀ I aMax hμsum B₅ (Finset.filter_subset _ _) fun b hbB ↦ by
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hbB).2; have ha5 := (Finset.mem_filter.mp ha).1
      exact ⟨(hcard (a, b) ha5).2, a, (Finset.mem_filter.mp ha).2, hcut (a, b) ha5,
        (hS₅ (a, b) ha5).1⟩
  have hS₅a_bound : ∑ ab ∈ S₅a, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
      2 * ∑ b ∈ B₅, Real.sqrt (A_b b * B_b b) := by
    let A_a : ℕ → Finset ℕ := fun b ↦ (Finset.range aMax).filter fun a ↦ (a, b) ∈ S₅a
    have hinner_a : ∀ b ∈ Finset.range aMax, ∑ a ∈ A_a b, A_b b * (2 : ℝ) ^ ((b : ℤ) - a) ≤
        if b ∈ B₅ then 2 * Real.sqrt (A_b b * B_b b) else 0 := fun b hb_range ↦ by
      rcases (A_a b).eq_empty_or_nonempty with hE | hne
      · rw [hE, Finset.sum_empty]; split_ifs <;> positivity
      · let aMin := (A_a b).min' hne
        have haMin_le := (Finset.mem_filter.mp (Finset.mem_filter.mp
          (Finset.min'_mem (A_a b) hne)).2).1
        have haMin_5 := (Finset.mem_filter.mp haMin_le).1
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd
          (Finset.mem_filter.mpr ⟨hb_range, ⟨aMin, haMin_le⟩⟩) hc]
        obtain ⟨haMin_c, hb_c⟩ := hcard (aMin, b) haMin_5
        have h5' := hS₅ (aMin, b) haMin_5
        have hAb_pos_b := hAb_pos b hb_c (case5_bounds hn hAnn hd hdisc I haMin_c hb_c
          (hcard_le (aMin, b) haMin_5) h5'.2.1 h5'.2.2).2.2
        have hsum_a : ∑ a ∈ A_a b, (2 : ℝ) ^ ((b : ℤ) - a) ≤ 2 * Real.sqrt (B_b b / A_b b) :=
          sum_two_zpow_sub_le hne (b : ℤ) fun a ha ↦ Real.le_sqrt_of_sq_le <|
            (by rw [sq, two_zpow_mul]; congr 1; omega :
              ((2 : ℝ) ^ ((b : ℤ) - a)) ^ 2 = (2 : ℝ) ^ (2 * ((b : ℤ) - a))).trans_le
              (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hsum_a hAb_pos_b.le).trans_eq
          (by rw [← mul_sqrt_div hAb_pos_b]; ring)
    calc ∑ ab ∈ S₅a, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2)
        ≤ ∑ b ∈ Finset.range aMax, ∑ a ∈ A_a b, A_b b * (2 : ℝ) ^ ((b : ℤ) - a) :=
          (Finset.sum_le_sum fun ⟨a, b⟩ hab ↦ by
            have hab5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).1
            obtain ⟨ha, hb⟩ := hcard (a, b) hab5; have h5' := hS₅ (a, b) hab5
            exact (case5_bounds hn hAnn hd hdisc I ha hb
              (hcard_le (a, b) hab5) h5'.2.1 h5'.2.2).2.1).trans_eq
            (sum_pair_subset_second aMax
              ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
              fun a b ↦ A_b b * (2 : ℝ) ^ ((b : ℤ) - a))
      _ ≤ ∑ b ∈ Finset.range aMax, (if b ∈ B₅ then 2 * Real.sqrt (A_b b * B_b b) else 0) :=
          Finset.sum_le_sum hinner_a
      _ = 2 * ∑ b ∈ B₅, Real.sqrt (A_b b * B_b b) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr (by ext b; simp [B₅]) fun _ _ ↦ rfl
  have hS₅b_bound : ∑ ab ∈ S₅b, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
      4 * ∑ b ∈ B₅, Real.sqrt (A_b b * B_b b) := by
    have hterm_b : ∀ ab ∈ S₅b, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2) ≤
        μ ab.1 * Real.sqrt (A_b ab.2 * B_b ab.2) := fun ⟨a, b⟩ hab ↦ by
      have hab5 := (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).1
      obtain ⟨ha, hb⟩ := hcard (a, b) hab5; have h5' := hS₅ (a, b) hab5
      obtain ⟨hb1, _, _⟩ := case5_bounds hn hAnn hd hdisc I ha hb
        (hcard_le (a, b) hab5) h5'.2.1 h5'.2.2
      have hinv : B_b b / A_b b < ((2 : ℝ) ^ ((b : ℤ) - a)) ^ 2 := by
        rw [sq, two_zpow_mul]; simpa [two_mul] using (Finset.mem_filter.mp hab).2
      have hpow_le : (2 : ℝ) ^ (-((b : ℤ) - a)) ≤ Real.sqrt (A_b b / B_b b) :=
        Real.le_sqrt_of_sq_le <| by
          rw [two_zpow_neg, inv_pow, ← inv_div (B_b b) (A_b b)]
          exact (inv_strictAnti₀ (by positivity) hinv).le
      exact hb1.trans <| (mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg (hBb_pos b).le (hμ_nn a))).trans_eq <| by
        rw [mul_assoc, mul_comm (μ a), ← mul_assoc, mul_sqrt_div (hBb_pos b),
          mul_comm (B_b b) (A_b b)]; ring
    have hS₅b_sub : S₅b ⊆ Finset.range aMax ×ˢ B₅ := fun ⟨a, b⟩ hab ↦ by
      have hab_le := (Finset.mem_filter.mp hab).1
      have hmem := Finset.mem_product.mp (hsub ((Finset.filter_subset _ _) hab_le))
      exact Finset.mem_product.mpr ⟨hmem.1, Finset.mem_filter.mpr ⟨hmem.2, ⟨a, hab_le⟩⟩⟩
    calc ∑ ab ∈ S₅b, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2)
        ≤ ∑ ab ∈ Finset.range aMax ×ˢ B₅, μ ab.1 * Real.sqrt (A_b ab.2 * B_b ab.2) :=
          (Finset.sum_le_sum hterm_b).trans (Finset.sum_le_sum_of_subset_of_nonneg hS₅b_sub
            fun _ _ _ ↦ mul_nonneg (hμ_nn _) (Real.sqrt_nonneg _))
      _ = (∑ a ∈ Finset.range aMax, μ a) * ∑ b ∈ B₅, Real.sqrt (A_b b * B_b b) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ 4 * ∑ b ∈ B₅, Real.sqrt (A_b b * B_b b) :=
          mul_le_mul_of_nonneg_right hμsum (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  have hK_const : Real.sqrt (2 * Real.exp (5 / 4) * C₀) ≤ Real.exp 1 * (C₀ + 1) := by
    have h2 : Real.sqrt (2 * Real.exp 2 * C₀) = Real.exp 1 * Real.sqrt (2 * C₀) := by
      rw [show 2 * Real.exp 2 * C₀ = (Real.exp 1) ^ 2 * (2 * C₀) by
        rw [← Real.exp_natCast_mul]; norm_num; ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Real.exp_pos 1).le]
    have h3 : Real.sqrt (2 * C₀) ≤ C₀ + 1 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
    exact (Real.sqrt_le_sqrt (by gcongr; norm_num)).trans <| h2.le.trans (by gcongr)
  let f : ℕ × ℕ → ℝ := fun ab ↦ (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2)
  have hf_nn : ∀ ab, 0 ≤ f ab := fun ab ↦ mul_nonneg (by positivity) (edgeSum_nonneg hAnn _ _)
  have hu : ∑ ab ∈ S₅, f ab ≤ ∑ ab ∈ S₅gt, f ab + (∑ ab ∈ S₅a, f ab + ∑ ab ∈ S₅b, f ab) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS₅_cov fun _ _ _ ↦ hf_nn _).trans <|
      (sum_union_le_add (f := f) fun _ _ ↦ hf_nn _).trans <|
        add_le_add le_rfl (sum_union_le_add (f := f) fun _ _ ↦ hf_nn _)
  dsimp only [f] at hu
  calc ∑ ab ∈ S₅, (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2)
      ≤ 50 * Real.sqrt (2 * Real.exp (5 / 4) * C₀) * Real.sqrt d := by linarith
    _ ≤ 50 * (Real.exp 1 * (C₀ + 1)) * Real.sqrt d := by gcongr
    _ = 50 * Real.exp 1 * (C₀ + 1) * Real.sqrt d := by ring

/-- Deterministic heavy-pairs bound for the nonnegative symmetric matrix `A` satisfying row-sum
and Kahn--Szemerédi bipartite edge-discrepancy conditions. -/
theorem sum_heavyPairs_mul_abs_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAsymm : A.IsSymm) (hAnn : ∀ i j, 0 ≤ A i j) {d C₁ C₀ : ℝ}
    (hd : 0 < d) (hC₁ : 0 < C₁) (hC₀ : 0 < C₀)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, A i j ≤ C₁ * d)
    (hdisc : HasEdgeDiscrepancy A d C₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) :
    ∑ p ∈ heavyPairs y d, A p.1 p.2 * |y.ofLp p.1| * |y.ofLp p.2| ≤
      (heavyPairsConst C₁ C₀ - 1) * Real.sqrt d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [heavyPairs_def, Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty]
    have hconst : 0 ≤ heavyPairsConst C₁ C₀ - 1 := by
      rw [heavyPairsConst_def]; have : 0 ≤ 100 * Real.exp 1 * (C₀ + 1) := by positivity
      linarith [Real.exp_pos 2]
    exact mul_nonneg hconst (Real.sqrt_nonneg _)
  · obtain ⟨aMax, hcut⟩ :=
      exists_dyadic_cutoff (div_pos (Real.sqrt_pos.mpr hd) (Nat.cast_pos.mpr hn))
    let I := dyadicBucket y
    let pairs := ((Finset.range aMax) ×ˢ (Finset.range aMax)).filter fun ab ↦
      1 ≤ (I ab.1).card ∧ 1 ≤ (I ab.2).card ∧ Real.sqrt d / n < (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ))
    let pairsLe := pairs.filter fun ab ↦ (I ab.1).card ≤ (I ab.2).card
    have hsub : pairsLe ⊆ Finset.range aMax ×ˢ Finset.range aMax :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hcard : ∀ ab ∈ pairsLe, 1 ≤ (I ab.1).card ∧ 1 ≤ (I ab.2).card := fun ab hab ↦
      let h := (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2; ⟨h.1, h.2.1⟩
    have hcard_le : ∀ ab ∈ pairsLe, (I ab.1).card ≤ (I ab.2).card :=
      fun ab hab ↦ (Finset.mem_filter.mp hab).2
    have hcut_le : ∀ ab ∈ pairsLe, Real.sqrt d / n < (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) :=
      fun ab hab ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2.2.2
    have hμsum := sum_bucketMass_le hy aMax
    let alpha : ℕ × ℕ → ℝ := fun ab ↦ edgeSum A (I ab.1) (I ab.2) *
      (2 : ℝ) ^ ((ab.1 + ab.2 : ℕ) : ℤ) / ((I ab.1).card * (I ab.2).card)
    let lam : ℕ × ℕ → ℝ := fun ab ↦
      edgeSum A (I ab.1) (I ab.2) / ((d / n) * (I ab.1).card * (I ab.2).card)
    let S₁ := pairsLe.filter fun ab ↦ alpha ab ≤ Real.sqrt d
    let S₂ := pairsLe.filter fun ab ↦ lam ab ≤ 2 * Real.exp 2
    let S₃ := pairsLe.filter fun ab ↦ Real.sqrt d < (2 : ℝ) ^ ((ab.2 : ℤ) - ab.1)
    let S₄ := pairsLe.filter fun ab ↦
      (2 : ℝ) ^ ((ab.2 : ℤ) - ab.1) ≤ Real.sqrt d ∧ 2 * Real.exp 2 < lam ab ∧
      (1 / 4 : ℝ) * Real.log (Real.exp 1 * n / (I ab.2).card) ≤
        Real.log (lam ab / (2 * Real.exp 1))
    let S₅ := pairsLe.filter fun ab ↦
      (2 : ℝ) ^ ((ab.2 : ℤ) - ab.1) ≤ Real.sqrt d ∧ 2 * Real.exp 2 < lam ab ∧
      Real.log (lam ab / (2 * Real.exp 1)) <
        (1 / 4 : ℝ) * Real.log (Real.exp 1 * n / (I ab.2).card)
    have hcov : pairsLe ⊆ S₁ ∪ (S₂ ∪ (S₃ ∪ (S₄ ∪ S₅))) := fun ab hab ↦ by
      simp only [S₁, S₂, S₃, S₄, S₅, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : alpha ab ≤ Real.sqrt d; · exact Or.inl ⟨hab, h1⟩
      by_cases h2 : lam ab ≤ 2 * Real.exp 2; · exact Or.inr (Or.inl ⟨hab, h2⟩)
      by_cases h3 : Real.sqrt d < (2 : ℝ) ^ ((ab.2 : ℤ) - ab.1)
      · exact Or.inr (Or.inr (Or.inl ⟨hab, h3⟩))
      by_cases h4 : (1 / 4 : ℝ) * Real.log (Real.exp 1 * n / (I ab.2).card) ≤
          Real.log (lam ab / (2 * Real.exp 1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hab, le_of_not_gt h3, lt_of_not_ge h2, h4⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hab, le_of_not_gt h3, lt_of_not_ge h2,
          lt_of_not_ge h4⟩)))
    let f : ℕ × ℕ → ℝ := fun ab ↦ (2 : ℝ) ^ (-(ab.1 + ab.2 : ℤ)) * edgeSum A (I ab.1) (I ab.2)
    have hf_nn : ∀ ab, 0 ≤ f ab := fun ab ↦ mul_nonneg (by positivity) (edgeSum_nonneg hAnn _ _)
    have hm1 : ∀ {P : ℕ × ℕ → Prop} [DecidablePred P],
        ∀ ab ∈ pairsLe.filter P, ab ∈ pairsLe := fun ab hab ↦ (Finset.mem_filter.mp hab).1
    have h1 := case1_sum_le hn d hd I aMax hμsum S₁ ((Finset.filter_subset _ _).trans hsub)
      (fun ab hab ↦ hcard ab (hm1 ab hab)) fun ab hab ↦ (Finset.mem_filter.mp hab).2
    have h2 := case2_sum_le hn d hd I aMax hμsum S₂ ((Finset.filter_subset _ _).trans hsub)
      (fun ab hab ↦ hcard ab (hm1 ab hab)) (fun ab hab ↦ hcut_le ab (hm1 ab hab))
      fun ab hab ↦ (Finset.mem_filter.mp hab).2
    have h3 := case3_sum_le hAnn hd hC₁ hrow I aMax hμsum S₃
      ((Finset.filter_subset _ _).trans hsub) fun ab hab ↦ (Finset.mem_filter.mp hab).2
    have h4 := case4_sum_le hn hAnn hd hC₀ hdisc I aMax hμsum S₄
      ((Finset.filter_subset _ _).trans hsub) (fun ab hab ↦ hcard ab (hm1 ab hab))
      (fun ab hab ↦ hcard_le ab (hm1 ab hab)) fun ab hab ↦ (Finset.mem_filter.mp hab).2
    have h5 := case5_sum_le hn hAnn hd hC₀ hdisc I aMax hμsum S₅
      ((Finset.filter_subset _ _).trans hsub) (fun ab hab ↦ hcard ab (hm1 ab hab))
      (fun ab hab ↦ hcard_le ab (hm1 ab hab)) (fun ab hab ↦ hcut_le ab (hm1 ab hab))
      fun ab hab ↦ (Finset.mem_filter.mp hab).2
    have hu : ∑ ab ∈ pairsLe, f ab ≤ ∑ ab ∈ S₁, f ab +
        (∑ ab ∈ S₂, f ab + (∑ ab ∈ S₃, f ab + (∑ ab ∈ S₄, f ab + ∑ ab ∈ S₅, f ab))) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ hf_nn _).trans <|
        (sum_union_le_add (f := f) fun _ _ ↦ hf_nn _).trans <| add_le_add le_rfl <|
          (sum_union_le_add (f := f) fun _ _ ↦ hf_nn _).trans <| add_le_add le_rfl <|
            (sum_union_le_add (f := f) fun _ _ ↦ hf_nn _).trans <| add_le_add le_rfl <|
              sum_union_le_add (f := f) fun _ _ ↦ hf_nn _
    dsimp only [f] at hu
    have hheavy := heavyPairs_sum_le_dyadic_pairsLe hAsymm hAnn hy hcut
    rw [heavyPairsConst_def]; linarith

/-- Deterministic Kahn--Szemerédi / Lei--Rinaldo heavy-pairs quadratic form bound: for a
symmetric entrywise nonnegative matrix `A` with row sums bounded by `C₁ * d` and bipartite edge
discrepancy `C₀`, and any matrix `P` with `0 ≤ P i j ≤ d / n`, the quadratic form of `A - P`
restricted to `Matrix.heavyPairs y d` is bounded by `heavyPairsConst C₁ C₀ * Real.sqrt d` for
every `y` in the Euclidean unit ball. -/
theorem abs_heavyPairsQuadForm_le {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hAsymm : A.IsSymm) (hAnn : ∀ i j, 0 ≤ A i j)
    {d C₁ C₀ : ℝ} (hP : ∀ i j, 0 ≤ P i j ∧ P i j ≤ d / n)
    (hd : 0 < d) (hC₁ : 0 < C₁) (hC₀ : 0 < C₀)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, A i j ≤ C₁ * d)
    (hdisc : HasEdgeDiscrepancy A d C₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) :
    |∑ p ∈ heavyPairs y d, (A p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2| ≤
      heavyPairsConst C₁ C₀ * Real.sqrt d := by
  calc |∑ p ∈ heavyPairs y d, (A p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2|
      ≤ ∑ p ∈ heavyPairs y d, (A p.1 p.2 + P p.1 p.2) * |y.ofLp p.1| * |y.ofLp p.2| :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun p _ ↦ by
          have hAP : |A p.1 p.2 - P p.1 p.2| ≤ A p.1 p.2 + P p.1 p.2 :=
            (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hAnn _ _), abs_of_nonneg (hP _ _).1])
          simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_right hAP
            (by positivity : 0 ≤ |y.ofLp p.1| * |y.ofLp p.2|)
    _ = ∑ p ∈ heavyPairs y d, A p.1 p.2 * |y.ofLp p.1| * |y.ofLp p.2| +
          ∑ p ∈ heavyPairs y d, P p.1 p.2 * |y.ofLp p.1| * |y.ofLp p.2| := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ (heavyPairsConst C₁ C₀ - 1) * Real.sqrt d + Real.sqrt d :=
        add_le_add (sum_heavyPairs_mul_abs_le hAsymm hAnn hd hC₁ hC₀ hrow hdisc hy)
          (sum_heavyPairs_mul_abs_le_of_entry_le P hd hP hy)
    _ = heavyPairsConst C₁ C₀ * Real.sqrt d := by ring

/-- Heavy-pairs quadratic form bound formulated directly from `Matrix.HasSparseDiscrepancy`. -/
theorem abs_heavyPairsQuadForm_le_of_hasSparseDiscrepancy {n : ℕ}
    {A P : Matrix (Fin n) (Fin n) ℝ} {d C₁ C₀ : ℝ}
    (hsparse : HasSparseDiscrepancy A d C₁ C₀)
    (hP : ∀ i j, 0 ≤ P i j ∧ P i j ≤ d / n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) :
    |∑ p ∈ heavyPairs y d, (A p.1 p.2 - P p.1 p.2) * y.ofLp p.1 * y.ofLp p.2| ≤
      heavyPairsConst C₁ C₀ * Real.sqrt d := by
  rcases (hasSparseDiscrepancy_def A d C₁ C₀).mp hsparse with
    ⟨hAsymm, hAnn, hd, hC₁, hC₀, hrow, hdisc⟩
  exact abs_heavyPairsQuadForm_le hAsymm hAnn hP hd hC₁ hC₀
    ((hasBoundedRowSum_def A d C₁).mp hrow) hdisc hy

end HeavyPairsBound

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

private noncomputable def truncSixth (t : ℝ) : ℤ :=
  if 0 ≤ t then ⌊6 * t⌋ else -⌊6 * (-t)⌋

private lemma truncSixth_bounds {t : ℝ} (ht : |t| ≤ 1) :
    -6 ≤ truncSixth t ∧ truncSixth t ≤ 6 ∧
      |(truncSixth t : ℝ) / 6| ≤ |t| ∧ |t - (truncSixth t : ℝ) / 6| ≤ 1 / 6 := by
  by_cases h0 : 0 ≤ t
  · have h1 := (abs_le.mp ht).2
    have hfl0 : 0 ≤ ⌊6 * t⌋ := Int.floor_nonneg.mpr (by linarith)
    have hfl6 : ⌊6 * t⌋ ≤ 6 := Int.le_of_lt_add_one (Int.floor_lt.mpr (by norm_num; linarith))
    have hlo := Int.lt_floor_add_one (6 * t); have hhi := Int.floor_le (6 * t)
    simp only [truncSixth, h0, ↓reduceIte]
    exact ⟨by omega, hfl6, by rw [abs_of_nonneg (by positivity), abs_of_nonneg h0]; linarith,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · have hlt := lt_of_not_ge h0; have h1 : -t ≤ 1 := by linarith [(abs_le.mp ht).1]
    have hfl0 : 0 ≤ ⌊6 * (-t)⌋ := Int.floor_nonneg.mpr (by linarith)
    have hfl6 : ⌊6 * (-t)⌋ ≤ 6 := Int.le_of_lt_add_one (Int.floor_lt.mpr (by norm_num; linarith))
    have hlo := Int.lt_floor_add_one (6 * (-t)); have hhi := Int.floor_le (6 * (-t))
    simp only [truncSixth, h0, ↓reduceIte]; push_cast
    refine ⟨by omega, by omega, ?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [abs_of_nonpos (by linarith [show (0 : ℝ) ≤ ⌊6 * (-t)⌋ by exact_mod_cast hfl0]),
      abs_of_neg hlt]; linarith

/-- Concrete `Fin 2` operator-norm net witness for
`Matrix.l2_opNorm_le_two_mul_sup_net_of_isSymm`: explicit `1/6`-grid `1/4`-net on the closed
Euclidean unit ball in `ℝ²` certifying
`‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • 1‖ ≤ 1`. -/
theorem l2_opNorm_sub_half_one_fin_two_witness :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ y ∈ S, ‖y‖ ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4) ∧
      (∀ y ∈ S,
        |star y.ofLp ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • 1) *ᵥ y.ofLp)| ≤
          (1 / 2 : ℝ)) ∧
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • 1‖ ≤ 2 * (1 / 2 : ℝ) := by
  classical
  let gridPt : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) := fun p ↦
    WithLp.toLp 2 ![((p.1 : ℝ) / 6), ((p.2 : ℝ) / 6)]
  let S : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (((Finset.Icc (-6 : ℤ) 6) ×ˢ (Finset.Icc (-6 : ℤ) 6)).image gridPt).filter fun y ↦ ‖y‖ ≤ 1
  have hball : ∀ y ∈ S, ‖y‖ ≤ 1 := fun y hy ↦ (Finset.mem_filter.mp hy).2
  have hcov : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 4 := fun x hx ↦ by
    obtain ⟨h0l, h0h, h0a, h0e⟩ := truncSixth_bounds ((abs_coord_le_norm x 0).trans hx)
    obtain ⟨h1l, h1h, h1a, h1e⟩ := truncSixth_bounds ((abs_coord_le_norm x 1).trans hx)
    let y := gridPt (truncSixth (x.ofLp 0), truncSixth (x.ofLp 1))
    have hsq_le : ∀ a b : ℝ, |a| ≤ |b| → a ^ 2 ≤ b ^ 2 := fun a b h ↦ by
      rw [← sq_abs a, ← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hy_norm : ‖y‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), ← sum_sq_ofLp_eq_norm_sq, Fin.sum_univ_two]
      have hx_sq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ 1 := by
        rw [← Fin.sum_univ_two (fun i ↦ x.ofLp i ^ 2), sum_sq_ofLp_eq_norm_sq]
        exact (sq_le_one_iff₀ (norm_nonneg x)).mpr hx
      linarith [hsq_le (y.ofLp 0) (x.ofLp 0) (by simpa [y, gridPt] using h0a),
        hsq_le (y.ofLp 1) (x.ofLp 1) (by simpa [y, gridPt] using h1a)]
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨h0l, h0h⟩, Finset.mem_Icc.mpr ⟨h1l, h1h⟩⟩, rfl⟩, hy_norm⟩, ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← sum_sq_ofLp_eq_norm_sq, Fin.sum_univ_two]
    linarith [hsq_le ((x - y).ofLp 0) (1 / 6 : ℝ) (by simpa [y, gridPt] using h0e),
      hsq_le ((x - y).ofLp 1) (1 / 6 : ℝ) (by simpa [y, gridPt] using h1e)]
  let M : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • 1
  have hB : ∀ y ∈ S, |star y.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| ≤ (1 / 2 : ℝ) := fun y hy ↦ by
    have hM_eq : M = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by ext i j; simp [M]; ring
    have hunit : star y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hM_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec, hunit,
      abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _)]
    linarith [(sq_le_one_iff₀ (norm_nonneg y)).mpr (hball y hy)]
  exact ⟨S, hball, hcov, hB, l2_opNorm_le_two_mul_sup_net_of_isSymm
    (Matrix.isSymm_one.sub (Matrix.isSymm_one.smul _)) hball hcov hB⟩

/-- Positive `Fin 2` witness: the `2 × 2` identity matrix satisfies `HasSparseDiscrepancy 1 1 1 1`
(hence `HasEdgeDiscrepancy 1 1 1`) and the heavy-pairs bound with `P = (1 / 2 : ℝ) • 1`. -/
theorem hasSparseDiscrepancy_one_fin_two :
    HasSparseDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 ∧
      ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 →
        |∑ p ∈ heavyPairs y 1,
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) p.1 p.2 -
            ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p.1 p.2) *
            y.ofLp p.1 * y.ofLp p.2| ≤ heavyPairsConst 1 1 * Real.sqrt 1 := by
  have hnn : ∀ i j : Fin 2, 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j ↦ by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hrow1 : ∀ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 1 := fun i ↦ by
    rw [Fin.sum_univ_two]; fin_cases i <;> simp [Matrix.one_apply]
  have hdisc : HasEdgeDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := fun S T hS hST ↦ by
    left
    have he_le : (∑ i ∈ S, ∑ j ∈ T, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ≤ S.card :=
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ ↦ hnn i j).trans_eq (by simp [hrow1])
    have hET : (1 : ℝ) ≤ Real.exp 2 * T.card := by
      simpa using mul_le_mul (Real.one_le_exp (by norm_num))
        (by exact_mod_cast hS.trans hST : (1 : ℝ) ≤ T.card) zero_le_one (by positivity)
    rw [show 2 * Real.exp 2 * ((1 / (2 : ℕ) : ℝ) * S.card * T.card) =
        (Real.exp 2 * T.card) * S.card by norm_num; ring]
    exact he_le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hET)
  have hsparse : HasSparseDiscrepancy (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 :=
    ⟨Matrix.isSymm_one, hnn, zero_lt_one, zero_lt_one, zero_lt_one,
      fun i ↦ by simpa using (hrow1 i).le, hdisc⟩
  refine ⟨hsparse, fun y hy ↦ abs_heavyPairsQuadForm_le_of_hasSparseDiscrepancy hsparse ?_ hy⟩
  intro i j; by_cases h : i = j <;> simp [Matrix.smul_apply, h]

/-- Negative `Fin 2` witness: the constant matrix with all entries `30` fails
`HasEdgeDiscrepancy A 1 1`. -/
theorem not_hasEdgeDiscrepancy_const_fin_two :
    ¬ HasEdgeDiscrepancy (Matrix.of (fun _ _ : Fin 2 ↦ (30 : ℝ))) 1 1 := by
  intro h; have h00 := h {0} {0} (by simp) (by simp)
  simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, Matrix.of_apply,
    Nat.cast_ofNat, mul_one] at h00
  have hexp1_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2_lt_exp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  rcases h00 with h1 | h2
  · linarith
  · have hlog1 : 1 < Real.log (30 / (2 * Real.exp 1 * (1 / 2))) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr
        (by rw [show (2 * Real.exp 1 * (1 / 2 : ℝ)) = Real.exp 1 by ring,
          lt_div_iff₀ (Real.exp_pos 1)]; nlinarith [Real.exp_pos 1])
    have hexp3_gt : (6 : ℝ) < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]; nlinarith
    have hlog2 : Real.log (Real.exp 1 * 2 / 1) < 3 := by
      rw [div_one, ← Real.log_exp 3]; exact Real.log_lt_log (by linarith) (by linarith)
    linarith

end Witnesses

end Matrix
