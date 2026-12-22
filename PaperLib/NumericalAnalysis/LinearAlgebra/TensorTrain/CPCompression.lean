module

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.Concentration.GaussianBilinearCompression
import PaperLib.Probability.Concentration.GaussianQuadraticProjection
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Entrywise Tensor-Train Compression of Canonical Polyadic Tensors

This module formalizes canonical polyadic (CP) tensor factorizations, bounded tensor-train
(TT) rank predicates, and Budzinskiy's probabilistic entrywise low-rank TT approximation theorem
for CP tensors via sequential Gaussian random embeddings:

1. **CP tensors**: `TensorTrain.cpTensor` evaluates the length-$m$ CP contraction
   $\sum_{\alpha=1}^m \prod_{p=0}^{d-1} A_p(i_p, \alpha)$ with outer-product and scaling
   identities.
2. **Bounded TT rank and compression rank**: `TensorTrain.AdmitsTTRankLe` asserts a TT
   decomposition with all bond dimensions at most $r$ (equivalently uniform interior bond rank $r$
   for $r \ge 1$), and `TensorTrain.cpCompressionRank` specifies
   $\lceil (c_d / \varepsilon^2) \log(2 e \prod_p n_p) \rceil$ with $c_d = 9 \max(d, 1)^2 9^d$.
3. **Entrywise TT compression of CP tensors**:
   `TensorTrain.exists_admitsTTRankLe_norm_cpTensor_sub_le` proves that every CP tensor on nonempty
   finite modes admits a TT approximation $G$ of bond rank at most `cpCompressionRank n ε` with
   $\| \llbracket A_0, \dots, A_{d-1} \rrbracket - G \|_\infty \le \varepsilon \prod_p
   \|A_p\|_{2,\infty}$, paired with a concrete $3$-mode strict rank-compression example.

## Main declarations

* `TensorTrain.cpTensor`, `TensorTrain.cpTensor_eq_sum_outerProd`,
  `TensorTrain.cpTensor_smul_factor`
* `TensorTrain.AdmitsTTRankLe`, `TensorTrain.admitsTTRankLe_iff`,
  `TensorTrain.admitsTTRankLe_mono`, `TensorTrain.admitsTTRankLe_zero`,
  `TensorTrain.admitsTTRankLe_smul`,
  `TensorTrain.rank_prefixUnfolding_le_of_admitsTTRankLe`,
  `TensorTrain.le_of_hasTTRank_of_admitsTTRankLe`
* `TensorTrain.cpCompressionConst`, `TensorTrain.cpCompressionRank`,
  `TensorTrain.one_le_cpCompressionRank`
* `TensorTrain.exists_admitsTTRankLe_norm_cpTensor_sub_le`,
  `TensorTrain.exists_strict_ttRank_lt_cpCompression_witness`

## References

* Stanislav Budzinskiy, *When big data actually are low-rank, or entrywise approximation of
  certain function-generated matrices*, arXiv:2407.03250 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace TensorTrain

open MeasureTheory Set
open scoped Matrix NNReal RealInnerProductSpace

/-! ### 1. Canonical polyadic tensors -/

section CPTensor

variable {d m : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- Canonical polyadic (CP) contraction of a family of mode factor matrices
`A : (p : Fin d) → Matrix (Fin (n p)) (Fin m) R` of length `m`. -/
def cpTensor [CommSemiring R] (A : (p : Fin d) → Matrix (Fin (n p)) (Fin m) R) :
    ((p : Fin d) → Fin (n p)) → R :=
  fun i ↦ ∑ α : Fin m, ∏ p : Fin d, A p (i p) α

/-- Definitional expansion of `TensorTrain.cpTensor`. -/
theorem cpTensor_def [CommSemiring R] (A : (p : Fin d) → Matrix (Fin (n p)) (Fin m) R) :
    cpTensor A = fun i ↦ ∑ α : Fin m, ∏ p : Fin d, A p (i p) α := by rfl

/-- Entrywise evaluation of `TensorTrain.cpTensor` at multi-index `i`. -/
@[simp, grind =] theorem cpTensor_apply [CommSemiring R]
    (A : (p : Fin d) → Matrix (Fin (n p)) (Fin m) R) (i : (p : Fin d) → Fin (n p)) :
    cpTensor A i = ∑ α : Fin m, ∏ p : Fin d, A p (i p) α := by rfl

/-- Decomposition of `TensorTrain.cpTensor A` as a sum of `m` rank-one outer products. -/
theorem cpTensor_eq_sum_outerProd [CommSemiring R]
    (A : (p : Fin d) → Matrix (Fin (n p)) (Fin m) R) :
    cpTensor A = ∑ α : Fin m, Matrix.outerProd (fun p s ↦ A p s α) := by
  ext i; simp [cpTensor_apply, Matrix.outerProd_apply]

/-- Scaling each factor matrix `A p` by `c p` scales `TensorTrain.cpTensor A` by `∏ p, c p`. -/
theorem cpTensor_smul_factor [CommSemiring R] (c : Fin d → R)
    (A : (p : Fin d) → Matrix (Fin (n p)) (Fin m) R) :
    cpTensor (fun p ↦ c p • A p) = (∏ p : Fin d, c p) • cpTensor A := by
  ext i; simp only [cpTensor_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.prod_mul_distrib, ← Finset.mul_sum]

/-- A CP decomposition of length `m = 0` represents the zero tensor. -/
@[simp] theorem cpTensor_zero_len [CommSemiring R]
    (A : (p : Fin d) → Matrix (Fin (n p)) (Fin 0) R) : cpTensor A = 0 := by
  ext i; simp [cpTensor_apply]

end CPTensor

/-! ### 2. Bounded TT rank and compression rank parameters -/

section BoundedTTRank

variable {d : ℕ} {n : Fin d → ℕ} {R : Type*}

/-- Predicate asserting that `X` admits a tensor-train decomposition whose bond dimensions are all
at most `r`. -/
def AdmitsTTRankLe [Semiring R] (r : ℕ) (X : ((p : Fin d) → Fin (n p)) → R) : Prop :=
  ∃ b : Fin (d + 1) → ℕ, (∀ k : Fin (d + 1), b k ≤ r) ∧ AdmitsTTWithRanks b X

/-- Definitional characterization of `TensorTrain.AdmitsTTRankLe`. -/
theorem admitsTTRankLe_def [Semiring R] (r : ℕ) (X : ((p : Fin d) → Fin (n p)) → R) :
    AdmitsTTRankLe r X ↔
      ∃ b : Fin (d + 1) → ℕ, (∀ k : Fin (d + 1), b k ≤ r) ∧ AdmitsTTWithRanks b X := Iff.rfl

/-- Zero-padding equivalence: `X` admits TT bond ranks at most `r` if and only if `1 ≤ r` and `X`
admits a TT decomposition with uniform interior bond dimensions `r` (and boundary ranks `1`). -/
theorem admitsTTRankLe_iff [Semiring R] (r : ℕ) (X : ((p : Fin d) → Fin (n p)) → R) :
    AdmitsTTRankLe r X ↔
      1 ≤ r ∧ AdmitsTTWithRanks (fun k : Fin (d + 1) ↦ if k.val = 0 ∨
          k.val = d then 1 else r) X := by
  let r' : Fin (d + 1) → ℕ := fun k ↦ if k.val = 0 ∨ k.val = d then 1 else r
  constructor
  · rintro ⟨b, hb, hXb⟩
    obtain ⟨hb0, hbd, T, hT⟩ := (admitsTTWithRanks_def b X).mp hXb
    refine ⟨hb0 ▸ hb 0, ?_⟩
    have hr'0 : r' 0 = 1 := by simp [r']
    have hr'd : r' (Fin.last d) = 1 := by simp [r']
    have hr'0_pos : 0 < r' ⟨0, Nat.zero_lt_succ d⟩ := by change 0 < r' 0; rw [hr'0]; decide
    have hb0_pos : 0 < b ⟨0, Nat.zero_lt_succ d⟩ := by change 0 < b 0; rw [hb0]; decide
    have hr'd_pos : 0 < r' ⟨d, Nat.lt_succ_self d⟩ := by
      change 0 < r' (Fin.last d); rw [hr'd]; decide
    have hb_le_r' : ∀ k : Fin (d + 1), b k ≤ r' k := fun k ↦ by
      by_cases hk0 : k.val = 0
      · rw [show k = 0 from Fin.ext hk0, hb0, hr'0]
      · by_cases hkd : k.val = d
        · rw [show k = Fin.last d from Fin.ext hkd, hbd, hr'd]
        · simp only [r', hk0, hkd, or_self, ↓reduceIte]; exact hb k
    let T' : TTDecomposition d n r' R :=
      { cores := fun p α s β ↦
          if hα : α.val < b p.castSucc then
            if hβ : β.val < b p.succ then T.cores p ⟨α.val, hα⟩ s ⟨β.val, hβ⟩ else 0
          else 0 }
    have hpref : ∀ (k : ℕ) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p))
        (β : Fin (r' ⟨k, Nat.lt_succ_of_le hk⟩)),
        T'.prefixMat k hk i ⟨0, hr'0_pos⟩ β =
          if hβ : β.val < b ⟨k, Nat.lt_succ_of_le hk⟩ then
            T.prefixMat k hk i ⟨0, hb0_pos⟩ ⟨β.val, hβ⟩
          else 0 := by
      intro k hk i
      induction k with
      | zero =>
        intro β
        have hβ0 : β.val = 0 := by
          have hβlt : β.val < r' ⟨0, Nat.zero_lt_succ d⟩ := β.isLt
          change β.val < r' 0 at hβlt; rw [hr'0] at hβlt; omega
        have hlt : β.val < b ⟨0, Nat.lt_succ_of_le hk⟩ := by
          change β.val < b 0; rw [hb0, hβ0]; exact Nat.zero_lt_one
        rw [dite_eq_left hlt, TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
        simp only [Matrix.one_apply, Fin.ext_iff, hβ0, ↓reduceIte]
      | succ k ih =>
        intro β
        have hk_le : k ≤ d := Nat.le_of_succ_le hk
        let k_fin : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
        let k1_fin : Fin (d + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
        have hsum_eq : r' k_fin = b k_fin + (r' k_fin - b k_fin) :=
          (Nat.add_sub_cancel' (hb_le_r' k_fin)).symm
        rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
        by_cases hβ : β.val < b k1_fin
        · rw [dite_eq_left hβ, TTDecomposition.prefixMat_succ, Matrix.mul_apply,
            ← (finCongr hsum_eq).symm.sum_comp, Fin.sum_univ_add]
          have hright : (∑ y : Fin (r' k_fin - b k_fin),
              T'.prefixMat k hk_le i ⟨0, hr'0_pos⟩
                ((finCongr hsum_eq).symm (Fin.natAdd (b k_fin) y)) *
              T'.slice ⟨k, hk⟩ (i ⟨k, hk⟩)
                ((finCongr hsum_eq).symm (Fin.natAdd (b k_fin) y)) β) = 0 := by
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have hnot : ¬ ((finCongr hsum_eq).symm (Fin.natAdd (b k_fin) y)).val <
                b (⟨k, hk⟩ : Fin d).castSucc := by
              change ¬ (Fin.cast hsum_eq.symm (Fin.natAdd (b k_fin) y)).val < b k_fin
              simp only [Fin.val_cast, Fin.val_natAdd]; omega
            rw [TTDecomposition.slice_apply]
            change _ * (if hα : _ < b (⟨k, hk⟩ : Fin d).castSucc then _ else 0) = 0
            rw [dite_eq_right hnot, mul_zero]
          rw [hright, add_zero]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          have hγ : ((finCongr hsum_eq).symm (Fin.castAdd _ γ)).val < b k_fin := by
            change (Fin.cast hsum_eq.symm (Fin.castAdd _ γ)).val < b k_fin
            simp only [Fin.val_cast, Fin.val_castAdd]; exact γ.isLt
          rw [ih hk_le _, dite_eq_left hγ, TTDecomposition.slice_apply,
            TTDecomposition.slice_apply]
          have hval : (⟨((finCongr hsum_eq).symm (Fin.castAdd _ γ)).val, hγ⟩ : Fin (b k_fin)) =
              γ := Fin.ext rfl
          have hγ' : ((finCongr hsum_eq).symm (Fin.castAdd _ γ)).val <
              b (⟨k, hk⟩ : Fin d).castSucc := hγ
          have hβ' : β.val < b (⟨k, hk⟩ : Fin d).succ := hβ
          change T.prefixMat k hk_le i ⟨0, hb0_pos⟩
              ⟨((finCongr hsum_eq).symm (Fin.castAdd _ γ)).val, hγ⟩ *
            (if hα : _ < b (⟨k, hk⟩ : Fin d).castSucc
              then if hβ'' : β.val < b (⟨k, hk⟩ : Fin d).succ then
                T.cores ⟨k, hk⟩ ⟨_, hα⟩ (i ⟨k, hk⟩) ⟨β.val, hβ''⟩ else 0 else 0) =
            T.prefixMat k hk_le i ⟨0, hb0_pos⟩ γ *
              T.cores ⟨k, hk⟩ γ (i ⟨k, hk⟩) ⟨β.val, hβ⟩
          rw [dite_eq_left hγ', dite_eq_left hβ', hval]
        · rw [dite_eq_right hβ]
          refine Finset.sum_eq_zero fun γ _ ↦ ?_
          rw [TTDecomposition.slice_apply]
          change _ * (if hα : γ.val < b (⟨k, hk⟩ : Fin d).castSucc then
            if hβ' : β.val < b (⟨k, hk⟩ : Fin d).succ then _ else 0 else 0) = 0
          split_ifs with hα hβ' <;> first | exact absurd hβ' hβ | exact mul_zero _
    refine (admitsTTWithRanks_def r' X).mpr ⟨hr'0, hr'd, T', fun i ↦ ?_⟩
    have hlt : (⟨0, hr'd_pos⟩ : Fin (r' ⟨d, Nat.lt_succ_self d⟩)).val <
        b ⟨d, Nat.lt_succ_self d⟩ := by change 0 < b (Fin.last d); rw [hbd]; exact Nat.zero_lt_one
    have hlast := hpref d le_rfl i ⟨0, hr'd_pos⟩
    rw [dite_eq_left hlt] at hlast; exact hlast.trans (hT i)
  · rintro ⟨hr1, hXr'⟩
    refine ⟨r', fun k ↦ ?_, hXr'⟩
    by_cases hk : k.val = 0 ∨ k.val = d
    · simp only [r', hk, ↓reduceIte]; exact hr1
    · simp only [r', hk, ↓reduceIte, le_rfl]

/-- Monotonicity of `TensorTrain.AdmitsTTRankLe` in the rank bound `r`. -/
theorem admitsTTRankLe_mono [Semiring R] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    {X : ((p : Fin d) → Fin (n p)) → R} (hX : AdmitsTTRankLe r₁ X) : AdmitsTTRankLe r₂ X := by
  obtain ⟨b, hb, hXb⟩ := hX
  exact ⟨b, fun k ↦ (hb k).trans h, hXb⟩

/-- For `d > 0` and `r ≥ 1`, the zero tensor admits a TT decomposition of bond rank ≤ `r`. -/
theorem admitsTTRankLe_zero [Semiring R] {r : ℕ} (hd : 0 < d) (hr : 1 ≤ r) :
    AdmitsTTRankLe r (0 : ((p : Fin d) → Fin (n p)) → R) := by
  let T : TTDecomposition d n (fun _ ↦ 1) R := { cores := fun _ _ _ _ ↦ 0 }
  have hzero : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p)),
      T.prefixMat k hk i 0 0 = 0 := fun k hk1 hk i ↦ by
    cases k with
    | zero => omega
    | succ k =>
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, Fin.sum_univ_one,
        TTDecomposition.slice_apply]
      change _ * (0 : R) = 0; rw [mul_zero]
  exact ⟨fun _ ↦ 1, fun _ ↦ hr, (admitsTTWithRanks_def _ _).mpr
    ⟨rfl, rfl, T, fun i ↦ hzero d hd le_rfl i⟩⟩

/-- No tensor admits TT bond rank at most `0` (since boundary ranks must equal `1`). -/
theorem not_admitsTTRankLe_zero [Semiring R] (X : ((p : Fin d) → Fin (n p)) → R) :
    ¬ AdmitsTTRankLe 0 X := by
  rintro ⟨b, hb, hXb⟩
  obtain ⟨hr0, _⟩ := (admitsTTWithRanks_def b X).mp hXb; have := hb 0; omega

/-- Any rank-one outer product admits TT bond rank at most `r` whenever `1 ≤ r`. -/
theorem admitsTTRankLe_outerProd [CommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (u : (p : Fin d) → Fin (n p) → R) : AdmitsTTRankLe r (Matrix.outerProd u) :=
  ⟨fun _ ↦ 1, fun _ ↦ hr, admitsTTWithRanks_outerProd u⟩

/-- Scalar multiplication preserves `TensorTrain.AdmitsTTRankLe r` when `d > 0`. -/
theorem admitsTTRankLe_smul [CommSemiring R] {r : ℕ} {X : ((p : Fin d) → Fin (n p)) → R}
    (hd : 0 < d) (c : R) (hX : AdmitsTTRankLe r X) : AdmitsTTRankLe r (c • X) := by
  obtain ⟨b, hb, hXb⟩ := hX
  exact ⟨b, hb, admitsTTWithRanks_smul hd c hXb⟩

/-- Every prefix unfolding of a tensor satisfying `AdmitsTTRankLe r X` has matrix rank at most
`r`. -/
theorem rank_prefixUnfolding_le_of_admitsTTRankLe [CommSemiring R] [StrongRankCondition R]
    {r : ℕ} {X : ((p : Fin d) → Fin (n p)) → R} (hX : AdmitsTTRankLe r X) (k : Fin (d + 1)) :
    (prefixUnfolding X k.val).rank ≤ r := by
  obtain ⟨b, hb, hXb⟩ := hX
  exact (rank_prefixUnfolding_le_of_admitsTTWithRanks hXb k).trans (hb k)

/-- Minimality of exact TT rank profiles against `TensorTrain.AdmitsTTRankLe`. -/
theorem le_of_hasTTRank_of_admitsTTRankLe {K : Type*} [Field K] {rExact : Fin (d + 1) → ℕ}
    {r : ℕ} {X : ((p : Fin d) → Fin (n p)) → K} (hX : HasTTRank rExact X)
    (hX' : AdmitsTTRankLe r X) (k : Fin (d + 1)) : rExact k ≤ r :=
  hX.2.2 k ▸ rank_prefixUnfolding_le_of_admitsTTRankLe hX' k

end BoundedTTRank

section CompressionParams

/-- Dimension-dependent constant `c_d = 9 * max(d, 1)^2 * 9^d` appearing in Budzinskiy's CP-to-TT
entrywise compression rank bound. -/
noncomputable def cpCompressionConst (d : ℕ) : ℝ :=
  9 * ((max d 1 : ℕ) : ℝ) ^ 2 * (9 : ℝ) ^ d

/-- Definitional expansion of `TensorTrain.cpCompressionConst`. -/
theorem cpCompressionConst_def (d : ℕ) :
    cpCompressionConst d = 9 * ((max d 1 : ℕ) : ℝ) ^ 2 * (9 : ℝ) ^ d := by rfl

/-- Positivity of `TensorTrain.cpCompressionConst` for all `d : ℕ`. -/
theorem cpCompressionConst_pos (d : ℕ) : 0 < cpCompressionConst d := by
  rw [cpCompressionConst_def]
  have h1 : (1 : ℝ) ≤ ((max d 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right d 1
  positivity

/-- Target tensor-train bond rank `⌈(cpCompressionConst d / ε^2) * log (2 * e * ∏ p, n p)⌉₊`
for entrywise `ε`-approximation of a CP tensor of shape `n : Fin d → ℕ`. -/
noncomputable def cpCompressionRank {d : ℕ} (n : Fin d → ℕ) (ε : ℝ) : ℕ :=
  ⌈(cpCompressionConst d / ε ^ 2) * Real.log (2 * Real.exp 1 * ∏ p : Fin d, (n p : ℝ))⌉₊

/-- Definitional expansion of `TensorTrain.cpCompressionRank`. -/
theorem cpCompressionRank_def {d : ℕ} (n : Fin d → ℕ) (ε : ℝ) :
    cpCompressionRank n ε =
      ⌈(cpCompressionConst d / ε ^ 2) *
        Real.log (2 * Real.exp 1 * ∏ p : Fin d, (n p : ℝ))⌉₊ := by rfl

/-- When all mode dimensions are nonzero and `ε ≠ 0`, `1 ≤ cpCompressionRank n ε`. -/
theorem one_le_cpCompressionRank {d : ℕ} (n : Fin d → ℕ) [∀ p, NeZero (n p)]
    {ε : ℝ} (hε : ε ≠ 0) : 1 ≤ cpCompressionRank n ε := by
  rw [cpCompressionRank_def]; apply Nat.ceil_pos.mpr
  have hprod : (1 : ℝ) ≤ ∏ p : Fin d, (n p : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast Finset.one_le_prod fun p _ ↦ NeZero.one_le
  have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hlog : 0 < Real.log (2 * Real.exp 1 * ∏ p : Fin d, (n p : ℝ)) :=
    Real.log_pos (by nlinarith)
  have hc : 0 < cpCompressionConst d := cpCompressionConst_pos d
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  positivity

end CompressionParams

/-! ### 3. Budzinskiy entrywise CP-to-TT compression theorem -/

section CompressionTheorem

private lemma sq_div_nine_lt_bilinear_rate {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ^ 2 / 9 < (δ - Real.log (1 + δ)) / 2 := by
  let φ : ℝ → ℝ := fun x ↦ x - Real.log (1 + x) - 2 / 9 * x ^ 2
  have hderiv : ∀ x ∈ Icc (0 : ℝ) δ,
      HasDerivAt φ (x * (5 - 4 * x) / (9 * (1 + x))) x := fun x hx ↦ by
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have h1 := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_add 1).log hx1.ne')
    have h2 := (((hasDerivAt_id' x).pow 2).const_mul (2 / 9 : ℝ)).congr_deriv
      (by norm_num; ring : (2 / 9 : ℝ) * ((2 : ℕ) * x ^ (2 - 1) * 1) = 4 / 9 * x)
    exact (h1.sub h2).congr_deriv (by field_simp; ring)
  have hlt : φ 0 < φ δ := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 δ)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1; have hx5 : 0 < 5 - 4 * x := by linarith [hx.2]
      have hx1 : 0 < 9 * (1 + x) := by linarith [hx.1]
      positivity)
    (left_mem_Icc.mpr hδ0.le) (right_mem_Icc.mpr hδ0.le) hδ0
  simp only [φ, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero] at hlt
  linarith

private lemma norm_toLp_mul_le_one {m : ℕ} {u v : EuclideanSpace ℝ (Fin m)}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖WithLp.toLp 2 (fun q : Fin m ↦ u q * v q)‖ ≤ 1 := by
  have hu_sq : ∑ q : Fin m, (u q) ^ 2 ≤ 1 := by
    have h2 : ∑ q : Fin m, (u q) ^ 2 = ‖u‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq u).symm
    nlinarith [norm_nonneg u]
  have hv_sq : ∀ q : Fin m, (v q) ^ 2 ≤ 1 := fun q ↦ by
    have h1 := Finset.single_le_sum (fun p _ ↦ sq_nonneg (v p)) (Finset.mem_univ q)
    have h2 : ∑ p : Fin m, (v p) ^ 2 = ‖v‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq v).symm
    nlinarith [norm_nonneg v]
  rw [PiLp.norm_eq_of_L2]; refine Real.sqrt_le_one.mpr ?_
  calc ∑ q : Fin m, ‖u q * v q‖ ^ 2
      = ∑ q : Fin m, (u q) ^ 2 * (v q) ^ 2 :=
        Finset.sum_congr rfl fun q _ ↦ by rw [Real.norm_eq_abs, sq_abs, mul_pow]
    _ ≤ ∑ q : Fin m, (u q) ^ 2 * 1 :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hv_sq q) (sq_nonneg _)
    _ ≤ 1 := by simpa using hu_sq

private def tailProd {d m : ℕ} {n : Fin d → ℕ} (B : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ)
    (k : ℕ) (i : (p : Fin d) → Fin (n p)) (q : Fin m) : ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin d ↦ k ≤ p.val), B p (i p) q

private def tailVec {d m : ℕ} {n : Fin d → ℕ} (B : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ)
    (k : ℕ) (i : (p : Fin d) → Fin (n p)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (tailProd B k i)

private lemma tailProd_step {d m : ℕ} {n : Fin d → ℕ}
    (B : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ) {k : ℕ} (hk : k < d)
    (i : (p : Fin d) → Fin (n p)) (q : Fin m) :
    tailProd B k i q = B ⟨k, hk⟩ (i ⟨k, hk⟩) q * tailProd B (k + 1) i q := by
  have hfilt : Finset.univ.filter (fun p : Fin d ↦ k ≤ p.val) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun p : Fin d ↦ k + 1 ≤ p.val)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [tailProd, hfilt, Finset.prod_insert (by simp)]; rfl

private lemma tailProd_last {d m : ℕ} {n : Fin d → ℕ} (hd : 1 ≤ d)
    (B : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ) (i : (p : Fin d) → Fin (n p)) (q : Fin m) :
    tailProd B (d - 1) i q = B ⟨d - 1, by omega⟩ (i ⟨d - 1, by omega⟩) q := by
  have hfilt : Finset.univ.filter (fun p : Fin d ↦ d - 1 ≤ p.val) = {⟨d - 1, by omega⟩} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]
    have hp := p.isLt; omega
  rw [tailProd, hfilt, Finset.prod_singleton]

private lemma norm_tailVec_le_one {d m : ℕ} {n : Fin d → ℕ}
    (B : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ)
    (hB : ∀ (p : Fin d) (s : Fin (n p)), ‖WithLp.toLp 2 (B p s)‖ ≤ 1) :
    ∀ (t k : ℕ), k < d → d - 1 - k = t →
      ∀ i : (p : Fin d) → Fin (n p), ‖tailVec B k i‖ ≤ 1 := by
  intro t
  induction t with
  | zero =>
    intro k hk hdiff i
    have hkd : k = d - 1 := by omega
    have hlast : tailVec B k i = WithLp.toLp 2 (B ⟨k, hk⟩ (i ⟨k, hk⟩)) := by
      apply PiLp.ext; intro q
      rw [show (tailVec B k i) q = tailProd B (d - 1) i q by rw [hkd]; rfl,
        tailProd_last (by omega) B i q,
        show (⟨k, hk⟩ : Fin d) = ⟨d - 1, by omega⟩ from Fin.ext hkd]
    exact hlast ▸ hB ⟨k, hk⟩ (i ⟨k, hk⟩)
  | succ t ih =>
    intro k hk hdiff i
    have hih := ih (k + 1) (by omega) (by omega) i
    have hstep : tailVec B k i = WithLp.toLp 2 (fun q : Fin m ↦
        (WithLp.toLp 2 (B ⟨k, hk⟩ (i ⟨k, hk⟩))) q * (tailVec B (k + 1) i) q) :=
      PiLp.ext fun q ↦ tailProd_step B hk i q
    exact hstep ▸ norm_toLp_mul_le_one (hB ⟨k, hk⟩ (i ⟨k, hk⟩)) hih

private noncomputable def vSeq {d m r : ℕ} {n : Fin d → ℕ}
    (B : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ)
    (hd : 0 < d) (G : ℕ → Fin r → Fin m → ℝ) :
    ℕ → ((p : Fin d) → Fin (n p)) → EuclideanSpace ℝ (Fin m)
  | 0, i => WithLp.toLp 2 (B ⟨0, hd⟩ (i ⟨0, hd⟩))
  | k + 1, i =>
      if hk : k + 1 < d then
        WithLp.toLp 2 (fun q : Fin m ↦ B ⟨k + 1, hk⟩ (i ⟨k + 1, hk⟩) q *
          ∑ l : Fin r, (1 / (r : ℝ)) * (∑ p : Fin m, G k l p * (vSeq B hd G k i) p) * G k l q)
      else 0

private lemma vSeq_congr_lt {d m r : ℕ} {n : Fin d → ℕ}
    (B : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ) (hd : 0 < d)
    {G₁ G₂ : ℕ → Fin r → Fin m → ℝ} :
    ∀ (k : ℕ), (∀ s < k, G₁ s = G₂ s) → ∀ i, vSeq B hd G₁ k i = vSeq B hd G₂ k i
  | 0, _, _ => rfl
  | k + 1, hk, i => by
    simp only [vSeq, vSeq_congr_lt B hd k (fun s hs ↦ hk s (Nat.lt_succ_of_lt hs)) i,
      hk k (Nat.lt_succ_self k)]

private lemma inner_gaussianProjection_eq {r m : ℕ} (G : Fin r → Fin m → ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) :
    @inner ℝ _ _ (ProbabilityTheory.gaussianProjectionLinearMap G a)
        (ProbabilityTheory.gaussianProjectionLinearMap G b) =
      ∑ l : Fin r, ((1 / √(r : ℝ)) * ∑ p : Fin m, G l p * a p) *
        ((1 / √(r : ℝ)) * ∑ q : Fin m, G l q * b q) := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    ProbabilityTheory.gaussianProjectionLinearMap_apply,
    ProbabilityTheory.gaussianProjectionLinearMap_apply, mul_comm]

private lemma inner_vSeq_succ_tailVec_eq {d m r : ℕ} {n : Fin d → ℕ}
    (B : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ) (hd : 0 < d)
    (G : ℕ → Fin r → Fin m → ℝ) {k : ℕ} (hk1 : k + 1 < d) (i : (p : Fin d) → Fin (n p)) :
    @inner ℝ _ _ (vSeq B hd G (k + 1) i) (tailVec B (k + 2) i) =
      @inner ℝ _ _ (ProbabilityTheory.gaussianProjectionLinearMap (G k) (vSeq B hd G k i))
        (ProbabilityTheory.gaussianProjectionLinearMap (G k) (tailVec B (k + 1) i)) := by
  have hsq : √(r : ℝ) * √(r : ℝ) = (r : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg r)
  rw [PiLp.inner_apply, inner_gaussianProjection_eq]
  have hleft : (∑ q : Fin m, @inner ℝ _ _ (vSeq B hd G (k + 1) i q) (tailVec B (k + 2) i q)) =
      ∑ q : Fin m, ∑ l : Fin r,
        (1 / (r : ℝ)) * (∑ p : Fin m, G k l p * (vSeq B hd G k i) p) *
          (G k l q * (B ⟨k + 1, hk1⟩ (i ⟨k + 1, hk1⟩) q * tailProd B (k + 2) i q)) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    have hv_q : vSeq B hd G (k + 1) i q = B ⟨k + 1, hk1⟩ (i ⟨k + 1, hk1⟩) q *
        ∑ l : Fin r, (1 / (r : ℝ)) *
          (∑ p : Fin m, G k l p * (vSeq B hd G k i) p) * G k l q := by
      simp only [vSeq, hk1, ↓reduceDIte, PiLp.toLp_apply]
    rw [hv_q, show (tailVec B (k + 2) i) q = tailProd B (k + 2) i q from rfl,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hleft, Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have htail : ∀ q : Fin m, B ⟨k + 1, hk1⟩ (i ⟨k + 1, hk1⟩) q * tailProd B (k + 2) i q =
      (tailVec B (k + 1) i) q := fun q ↦ (tailProd_step B hk1 i q).symm
  simp_rw [htail, ← Finset.mul_sum]
  conv_lhs => rw [← hsq]
  ring

private lemma exists_good_gaussian_sequence {d m r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    {n : Fin d → ℕ} [∀ p, NeZero (n p)] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hr_bound : 9 / δ ^ 2 * Real.log (2 * Real.exp 1 * ∏ p : Fin d, (n p : ℝ)) ≤ (r : ℝ))
    (B : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ)
    (hB : ∀ (p : Fin d) (s : Fin (n p)), ‖WithLp.toLp 2 (B p s)‖ ≤ 1) :
    ∃ G : ℕ → Fin r → Fin m → ℝ,
      (∀ k ≤ d - 1, ∀ i : (p : Fin d) → Fin (n p),
        ‖vSeq B (by omega) G k i‖ ≤ (3 : ℝ) ^ k) ∧
      (∀ k < d - 1, ∀ i : (p : Fin d) → Fin (n p),
        |@inner ℝ _ _ (ProbabilityTheory.gaussianProjectionLinearMap (G k)
              (vSeq B (by omega) G k i))
            (ProbabilityTheory.gaussianProjectionLinearMap (G k) (tailVec B (k + 1) i)) -
          @inner ℝ _ _ (vSeq B (by omega) G k i) (tailVec B (k + 1) i)| ≤
          δ * ‖vSeq B (by omega) G k i‖ * ‖tailVec B (k + 1) i‖) := by
  have hhd : 0 < d := by omega
  let N : ℕ := ∏ p : Fin d, n p
  have hN_cast : (N : ℝ) = ∏ p : Fin d, (n p : ℝ) := Nat.cast_prod _ _
  have hcard : (Fintype.card ((p : Fin d) → Fin (n p)) : ℝ) = (N : ℝ) := by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin, N]
  have hrate : δ ^ 2 / 9 < (δ - Real.log (1 + δ)) / 2 :=
    sq_div_nine_lt_bilinear_rate hδ0 (by linarith)
  have hrate8 : δ ^ 2 / 9 ≤ 1 / 8 := by nlinarith
  have hexp_bilin : 2 * Real.exp (-(r : ℝ) * (δ - Real.log (1 + δ)) / 2) ≤
      2 * Real.exp (-(r : ℝ) * δ ^ 2 / 9) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
  have hexp_quad :
      Real.exp (-(r : ℝ) * (2 - 1 - Real.log 2) / 2) +
          (1 - (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) *
            Real.exp (-(r : ℝ) * (1 / 2 * 1 ^ 2 / (2 * 2))) ≤
        3 * Real.exp (-(r : ℝ) * δ ^ 2 / 9) := by
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hexp1 : Real.exp (-(r : ℝ) * (2 - 1 - Real.log 2) / 2) ≤
        Real.exp (-(r : ℝ) * δ ^ 2 / 9) :=
      Real.exp_le_exp.mpr (by nlinarith [hr_nn, hlog2, hrate8])
    have hcoeff : (1 - (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) ≤ 2 := by
      rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv,
        ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hexp2 : Real.exp (-(r : ℝ) * (1 / 2 * 1 ^ 2 / (2 * 2))) ≤
        Real.exp (-(r : ℝ) * δ ^ 2 / 9) :=
      Real.exp_le_exp.mpr (by nlinarith [hr_nn, hrate8])
    have hmul2 : (1 - (1 / 2 : ℝ)) ^ (-1 / 2 : ℝ) *
          Real.exp (-(r : ℝ) * (1 / 2 * 1 ^ 2 / (2 * 2))) ≤
        2 * Real.exp (-(r : ℝ) * δ ^ 2 / 9) :=
      mul_le_mul hcoeff hexp2 (Real.exp_pos _).le (by norm_num)
    linarith
  have hexp_total : 5 * (N : ℝ) * Real.exp (-(r : ℝ) * δ ^ 2 / 9) < 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (Finset.one_le_prod fun _ _ ↦ NeZero.one_le)
    have hlog_le : Real.log (2 * Real.exp 1 * (N : ℝ)) ≤ (r : ℝ) * δ ^ 2 / 9 := by
      have hm := mul_le_mul_of_nonneg_right hr_bound (by positivity : 0 ≤ δ ^ 2 / 9)
      rw [← hN_cast] at hm
      have : 9 / δ ^ 2 * Real.log (2 * Real.exp 1 * (N : ℝ)) * (δ ^ 2 / 9) =
          Real.log (2 * Real.exp 1 * (N : ℝ)) := by field_simp
      linarith
    have hexp_inv : Real.exp (-(r : ℝ) * δ ^ 2 / 9) ≤ (2 * Real.exp 1 * (N : ℝ))⁻¹ := by
      rw [show -(r : ℝ) * δ ^ 2 / 9 = -((r : ℝ) * δ ^ 2 / 9) by ring, Real.exp_neg,
        ← Real.exp_log (by positivity : 0 < 2 * Real.exp 1 * (N : ℝ))]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hlog_le)
    have hmul : 5 * (N : ℝ) * Real.exp (-(r : ℝ) * δ ^ 2 / 9) ≤ 5 / (2 * Real.exp 1) :=
      (mul_le_mul_of_nonneg_left hexp_inv (by positivity)).trans_eq (by field_simp)
    have he1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    exact hmul.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hind : ∀ t : ℕ, t ≤ d - 1 →
      ∃ G : ℕ → Fin r → Fin m → ℝ,
        (∀ k ≤ t, ∀ i : (p : Fin d) → Fin (n p), ‖vSeq B hhd G k i‖ ≤ (3 : ℝ) ^ k) ∧
        (∀ k < t, ∀ i : (p : Fin d) → Fin (n p),
          |@inner ℝ _ _ (ProbabilityTheory.gaussianProjectionLinearMap (G k)
                (vSeq B hhd G k i))
              (ProbabilityTheory.gaussianProjectionLinearMap (G k) (tailVec B (k + 1) i)) -
            @inner ℝ _ _ (vSeq B hhd G k i) (tailVec B (k + 1) i)| ≤
            δ * ‖vSeq B hhd G k i‖ * ‖tailVec B (k + 1) i‖) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun _ _ _ ↦ 0, fun k hk i ↦ ?_, fun k hk _ ↦ absurd hk (Nat.not_lt_zero k)⟩
      obtain rfl := Nat.le_zero.mp hk; simpa [vSeq] using hB ⟨0, hhd⟩ (i ⟨0, hhd⟩)
    | succ t ih =>
      obtain ⟨G, hGnorm, hGbilin⟩ := ih (Nat.le_of_succ_le ht)
      have ht1 : t + 1 < d := by omega
      let P := ProbabilityTheory.jlGaussianMatrixMeasure r m
      let BadA : ((p : Fin d) → Fin (n p)) → Set (Fin r → Fin m → ℝ) := fun i ↦
        {M | δ * ‖vSeq B hhd G t i‖ * ‖tailVec B (t + 1) i‖ <
          |@inner ℝ _ _ (ProbabilityTheory.gaussianProjectionLinearMap M (vSeq B hhd G t i))
              (ProbabilityTheory.gaussianProjectionLinearMap M (tailVec B (t + 1) i)) -
            @inner ℝ _ _ (vSeq B hhd G t i) (tailVec B (t + 1) i)|}
      let BadB : ((p : Fin d) → Fin (n p)) → Set (Fin r → Fin m → ℝ) := fun i ↦
        {M | 3 * ‖vSeq B hhd G t i‖ < ‖WithLp.toLp 2 (fun q : Fin m ↦
          (WithLp.toLp 2 (B ⟨t + 1, ht1⟩ (i ⟨t + 1, ht1⟩))) q * (∑ l : Fin r, (1 / (r : ℝ)) *
            (∑ p : Fin m, M l p * (vSeq B hhd G t i) p) * M l q))‖}
      let Bad : ((p : Fin d) → Fin (n p)) → Set (Fin r → Fin m → ℝ) := fun i ↦ BadA i ∪ BadB i
      have hbad_i : ∀ i : (p : Fin d) → Fin (n p),
          P.real (Bad i) ≤ 5 * Real.exp (-(r : ℝ) * δ ^ 2 / 9) := fun i ↦ by
        have hA := (ProbabilityTheory.measureReal_bilinear_gaussianProjection_abs_ge_le_exp hr hδ0
          (vSeq B hhd G t i) (tailVec B (t + 1) i)).trans hexp_bilin
        have hB_sub : BadB i ⊆
            {M | (2 + 1) * ‖WithLp.toLp 2 (B ⟨t + 1, ht1⟩ (i ⟨t + 1, ht1⟩))‖ *
                ‖vSeq B hhd G t i‖ <
              ‖WithLp.toLp 2 (fun q : Fin m ↦
                (WithLp.toLp 2 (B ⟨t + 1, ht1⟩ (i ⟨t + 1, ht1⟩))) q *
                  (∑ l : Fin r, (1 / (r : ℝ)) *
                    (∑ p : Fin m, M l p * (vSeq B hhd G t i) p) * M l q))‖} := by
          intro M hM
          simp only [BadB, Set.mem_ofPred_eq] at hM ⊢
          have hv : ‖WithLp.toLp 2 (B ⟨t + 1, ht1⟩ (i ⟨t + 1, ht1⟩))‖ ≤ 1 :=
            hB ⟨t + 1, ht1⟩ (i ⟨t + 1, ht1⟩)
          calc (2 + 1) * ‖WithLp.toLp 2 (B ⟨t + 1, ht1⟩ (i ⟨t + 1, ht1⟩))‖ *
                ‖vSeq B hhd G t i‖
              ≤ (2 + 1) * 1 * ‖vSeq B hhd G t i‖ := by gcongr
            _ = 3 * ‖vSeq B hhd G t i‖ := by ring
            _ < _ := hM
        have hB_tail : P.real (BadB i) ≤ 3 * Real.exp (-(r : ℝ) * δ ^ 2 / 9) :=
          (measureReal_mono hB_sub (measure_ne_top P _)).trans
            ((PaperLib.ProbabilityTheory.measureReal_diag_gaussianProjection_norm_gt_le_exp
              (r := r) (c₁ := 2) (c₂ := 1) (θ := 1 / 2)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (WithLp.toLp 2 (B ⟨t + 1, ht1⟩ (i ⟨t + 1, ht1⟩))) (vSeq B hhd G t i)).trans
              hexp_quad)
        exact (measureReal_union_le (BadA i) (BadB i)).trans (by linarith)
      have hunion_lt :
          P.real (⋃ i ∈ (Finset.univ : Finset ((p : Fin d) → Fin (n p))), Bad i) < 1 :=
        calc P.real (⋃ i ∈ (Finset.univ : Finset ((p : Fin d) → Fin (n p))), Bad i)
            ≤ ∑ i : (p : Fin d) → Fin (n p), P.real (Bad i) :=
              measureReal_biUnion_finset_le Finset.univ Bad
          _ ≤ ∑ _i : (p : Fin d) → Fin (n p), 5 * Real.exp (-(r : ℝ) * δ ^ 2 / 9) :=
              Finset.sum_le_sum fun i _ ↦ hbad_i i
          _ = 5 * (N : ℝ) * Real.exp (-(r : ℝ) * δ ^ 2 / 9) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
          _ < 1 := hexp_total
      have hexists_M : ∃ M : Fin r → Fin m → ℝ, ∀ i, M ∉ Bad i := by
        by_contra! h_all
        have huniv : (Set.univ : Set (Fin r → Fin m → ℝ)) ⊆
            ⋃ i ∈ (Finset.univ : Finset ((p : Fin d) → Fin (n p))), Bad i := fun M _ ↦
          Set.mem_biUnion (Finset.mem_univ (h_all M).choose) (h_all M).choose_spec
        have h1 : (1 : ℝ) ≤
            P.real (⋃ i ∈ (Finset.univ : Finset ((p : Fin d) → Fin (n p))), Bad i) :=
          (probReal_univ (μ := P)) ▸ measureReal_mono huniv (measure_ne_top P _)
        linarith
      obtain ⟨M, hM⟩ := hexists_M
      let G' : ℕ → Fin r → Fin m → ℝ := Function.update G t M
      have hG'_lt : ∀ s < t, G' s = G s := fun s hs ↦ Function.update_of_ne hs.ne _ G
      have hG'_t : G' t = M := Function.update_self t M G
      refine ⟨G', fun k hk i ↦ ?_, fun k hk i ↦ ?_⟩
      · by_cases hkt : k ≤ t
        · rw [vSeq_congr_lt B hhd k (fun s hs ↦ hG'_lt s (hs.trans_le hkt)) i]
          exact hGnorm k hkt i
        · have hkeq : k = t + 1 := by omega
          subst hkeq; have hv_t := vSeq_congr_lt B hhd t hG'_lt i
          have hnotB : M ∉ BadB i := fun h ↦ hM i (Or.inr h)
          simp only [BadB, Set.mem_ofPred_eq, not_lt] at hnotB
          calc ‖vSeq B hhd G' (t + 1) i‖
              ≤ 3 * ‖vSeq B hhd G t i‖ := by
                simpa only [vSeq, ht1, ↓reduceDIte, hv_t, hG'_t] using hnotB
            _ ≤ 3 * (3 : ℝ) ^ t := by gcongr; exact hGnorm t le_rfl i
            _ = (3 : ℝ) ^ (t + 1) := by ring
      · by_cases hkt : k < t
        · rw [vSeq_congr_lt B hhd k (fun s hs ↦ hG'_lt s (hs.trans hkt)) i, hG'_lt k hkt]
          exact hGbilin k hkt i
        · have hkeq : k = t := by omega
          have hv_t := vSeq_congr_lt B hhd t hG'_lt i
          have hnotA : M ∉ BadA i := fun h ↦ hM i (Or.inl h)
          simp only [BadA, Set.mem_ofPred_eq, not_lt] at hnotA
          rwa [hkeq, hv_t, hG'_t]
  exact hind (d - 1) le_rfl

private lemma exists_admitsTTRankLe_norm_cpTensor_sub_le_normalized {d m : ℕ} (hd : 2 ≤ d)
    {n : Fin d → ℕ} [∀ p, NeZero (n p)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (B : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ)
    (hB : ∀ (p : Fin d) (s : Fin (n p)), ‖WithLp.toLp 2 (B p s)‖ ≤ 1) :
    ∃ G : ((p : Fin d) → Fin (n p)) → ℝ,
      AdmitsTTRankLe (cpCompressionRank n ε) G ∧ ‖cpTensor B - G‖ ≤ ε := by
  have hhd : 0 < d := by omega
  let r : ℕ := cpCompressionRank n ε
  have hr1 : 1 ≤ r := one_le_cpCompressionRank n hε0.ne'
  let δ : ℝ := ε / ((d : ℝ) * (3 : ℝ) ^ d)
  have hd3_ge : (18 : ℝ) ≤ (d : ℝ) * (3 : ℝ) ^ d := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : (9 : ℝ) ≤ (3 : ℝ) ^ d :=
      (by norm_num : (9 : ℝ) = (3 : ℝ) ^ 2).le.trans (pow_le_pow_right₀ (by norm_num) hd)
    nlinarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 2 :=
    (div_le_div_of_nonneg_left hε0.le (by norm_num) hd3_ge).trans_lt (by linarith)
  have hdiv_eq : cpCompressionConst d / ε ^ 2 = 9 / δ ^ 2 := by
    have hc_eq : cpCompressionConst d = 9 * (d : ℝ) ^ 2 * (9 : ℝ) ^ d := by
      rw [cpCompressionConst_def, Nat.max_eq_left (by omega)]
    have h9 : (9 : ℝ) ^ d = ((3 : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hc_eq, h9]; simp only [δ]; have : (d : ℝ) ≠ 0 := by positivity
    have : ε ≠ 0 := hε0.ne'; field_simp
  have hr_bound : 9 / δ ^ 2 * Real.log (2 * Real.exp 1 * ∏ p : Fin d, (n p : ℝ)) ≤ (r : ℝ) :=
    hdiv_eq ▸ Nat.le_ceil _
  obtain ⟨G, hGnorm, hGbilin⟩ := exists_good_gaussian_sequence hd hr1 hδ0 hδ1 hr_bound B hB
  let r' : Fin (d + 1) → ℕ := fun k ↦ if k.val = 0 ∨ k.val = d then 1 else r
  have hr'0 : r' 0 = 1 := by simp [r']
  have hr'd : r' (Fin.last d) = 1 := by simp [r']
  have hr'0_pos : 0 < r' ⟨0, Nat.zero_lt_succ d⟩ := by change 0 < r' 0; rw [hr'0]; decide
  have hr'd_pos : 0 < r' ⟨d, Nat.lt_succ_self d⟩ := by
    change 0 < r' (Fin.last d); rw [hr'd]; decide
  have hr'k : ∀ (k : ℕ) (_ : 1 ≤ k) (hk2 : k < d), r' ⟨k, Nat.lt_succ_of_le hk2.le⟩ = r :=
    fun k hk1 hk2 ↦ by simp only [r']; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hcast_lt : ∀ {p : Fin d}, p.val ≠ 0 → ∀ {α : Fin (r' p.castSucc)}, α.val < r :=
    fun {p} hp0 {α} ↦ Nat.lt_of_lt_of_eq α.isLt (by
      have := p.isLt; simp only [r', Fin.val_castSucc]; exact ite_eq_right_iff.mpr fun h ↦ by omega)
  have hsucc_lt : ∀ {p : Fin d}, p.val + 1 ≠ d → ∀ {β : Fin (r' p.succ)}, β.val < r :=
    fun {p} hpd {β} ↦ Nat.lt_of_lt_of_eq β.isLt
      (by simp only [r', Fin.val_succ]; exact ite_eq_right_iff.mpr fun h ↦ by omega)
  let T : TTDecomposition d n r' ℝ :=
    { cores := fun p α s β ↦
        if hp0 : p.val = 0 then
          (1 / √(r : ℝ)) * ∑ q : Fin m, G 0 ⟨β.val, hsucc_lt (by omega)⟩ q * B p s q
        else if hpd : p.val + 1 = d then
          (1 / √(r : ℝ)) * ∑ q : Fin m, G (d - 2) ⟨α.val, hcast_lt hp0⟩ q * B p s q
        else (1 / (r : ℝ)) * ∑ q : Fin m,
          G (p.val - 1) ⟨α.val, hcast_lt hp0⟩ q * B p s q * G p.val ⟨β.val, hsucc_lt hpd⟩ q }
  have hpref : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ d - 1) (i : (p : Fin d) → Fin (n p))
      (β : Fin (r' ⟨k, Nat.lt_succ_of_le (by omega)⟩)),
      T.prefixMat k (by omega) i ⟨0, hr'0_pos⟩ β =
        ProbabilityTheory.gaussianProjectionLinearMap (G (k - 1)) (vSeq B hhd G (k - 1) i)
          ⟨β.val, by have := hr'k k hk1 (by omega); have hβ := β.isLt; omega⟩ := by
    intro k hk1 hk2 i
    induction k with
    | zero => omega
    | succ k ih =>
      intro β
      by_cases hk0 : k = 0
      · subst hk0
        rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
          TTDecomposition.slice_apply]
        simp only [T, ↓reduceDIte, Nat.add_sub_cancel, vSeq,
          ProbabilityTheory.gaussianProjectionLinearMap_apply]
      · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hk_lt : k < d := by omega
        have hk1_lt : k + 1 < d := by omega
        have hrk : r' ⟨k, Nat.lt_succ_of_le hk_lt.le⟩ = r := hr'k k hk1' hk_lt
        have hrk1 : r' ⟨k + 1, Nat.lt_succ_of_le hk1_lt.le⟩ = r :=
          hr'k (k + 1) (Nat.succ_pos k) hk1_lt
        have hβ_lt : β.val < r := hrk1 ▸ β.isLt
        have hkm1 : k - 1 + 1 = k := Nat.sub_add_cancel hk1'
        rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, ← (finCongr hrk).symm.sum_comp]
        have hsum_cores :
            (∑ α : Fin r,
              T.prefixMat k (by omega) i ⟨0, hr'0_pos⟩ ((finCongr hrk).symm α) *
              T.slice ⟨k, hk_lt⟩ (i ⟨k, hk_lt⟩) ((finCongr hrk).symm α) β) =
            ∑ α : Fin r,
              ((1 / √(r : ℝ)) * ∑ p : Fin m, G (k - 1) α p * (vSeq B hhd G (k - 1) i) p) *
              ((1 / (r : ℝ)) * ∑ q : Fin m,
                G (k - 1) α q * B ⟨k, hk_lt⟩ (i ⟨k, hk_lt⟩) q * G k ⟨β.val, hβ_lt⟩ q) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have hα_fin : (⟨((finCongr hrk).symm α).val, by
              have h1 := ((finCongr hrk).symm α).isLt; omega⟩ : Fin r) = α := Fin.ext rfl
          rw [ih hk1' (by omega) ((finCongr hrk).symm α), hα_fin,
            ProbabilityTheory.gaussianProjectionLinearMap_apply, TTDecomposition.slice_apply]
          congr 1
          have hp0 : (⟨k, hk_lt⟩ : Fin d).val ≠ 0 := hk0
          have hpd : (⟨k, hk_lt⟩ : Fin d).val + 1 ≠ d := by dsimp; omega
          simp only [T, hp0, hpd, ↓reduceDIte, hα_fin]
        have hstep_eq :
            (∑ α : Fin r,
              ((1 / √(r : ℝ)) * ∑ p : Fin m, G (k - 1) α p * (vSeq B hhd G (k - 1) i) p) *
              ((1 / (r : ℝ)) * ∑ q : Fin m,
                G (k - 1) α q * B ⟨k, hk_lt⟩ (i ⟨k, hk_lt⟩) q * G k ⟨β.val, hβ_lt⟩ q)) =
            (1 / √(r : ℝ)) * ∑ q : Fin m, G k ⟨β.val, hβ_lt⟩ q * (B ⟨k, hk_lt⟩ (i ⟨k, hk_lt⟩) q *
              ∑ α : Fin r, (1 / (r : ℝ)) *
                (∑ p : Fin m, G (k - 1) α p * (vSeq B hhd G (k - 1) i) p) * G (k - 1) α q) := by
          have h1 : ∀ α : Fin r,
              ((1 / √(r : ℝ)) * ∑ p : Fin m, G (k - 1) α p * (vSeq B hhd G (k - 1) i) p) *
              ((1 / (r : ℝ)) * ∑ q : Fin m,
                G (k - 1) α q * B ⟨k, hk_lt⟩ (i ⟨k, hk_lt⟩) q * G k ⟨β.val, hβ_lt⟩ q) =
              ∑ q : Fin m, (1 / √(r : ℝ)) * G k ⟨β.val, hβ_lt⟩ q *
                (B ⟨k, hk_lt⟩ (i ⟨k, hk_lt⟩) q * ((1 / (r : ℝ)) *
                  (∑ p : Fin m, G (k - 1) α p * (vSeq B hhd G (k - 1) i) p) *
                  G (k - 1) α q)) := fun α ↦ by
            rw [← mul_assoc _ (1 / (r : ℝ)), Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ ↦ by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, mul_assoc (1 / √(r : ℝ)), ← Finset.mul_sum]
        rw [hsum_cores, hstep_eq, ProbabilityTheory.gaussianProjectionLinearMap_apply]
        simp only [Nat.add_sub_cancel]; congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_; congr 1
        have hfin : (⟨k, hk_lt⟩ : Fin d) = ⟨k - 1 + 1, by omega⟩ := Fin.ext hkm1.symm
        calc B ⟨k, hk_lt⟩ (i ⟨k, hk_lt⟩) q * ∑ α : Fin r, (1 / (r : ℝ)) *
                (∑ p : Fin m, G (k - 1) α p * (vSeq B hhd G (k - 1) i) p) * G (k - 1) α q
            = (vSeq B hhd G (k - 1 + 1) i) q := by
                rw [hfin]; simp only [vSeq, hkm1 ▸ hk_lt, ↓reduceDIte, PiLp.toLp_apply]
          _ = (vSeq B hhd G k i) q := by simp only [hkm1]
  have heval_eq : ∀ i : (p : Fin d) → Fin (n p),
      T.prefixMat d le_rfl i ⟨0, hr'0_pos⟩ ⟨0, hr'd_pos⟩ =
        @inner ℝ _ _
          (ProbabilityTheory.gaussianProjectionLinearMap (G (d - 2)) (vSeq B hhd G (d - 2) i))
          (ProbabilityTheory.gaussianProjectionLinearMap (G (d - 2))
            (tailVec B (d - 1) i)) := fun i ↦ by
    have hd_succ : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    have hdm1_lt : d - 1 < d := by omega
    have hdm1_ge1 : 1 ≤ d - 1 := by omega
    have hrdm1 : r' ⟨d - 1, Nat.lt_succ_of_le hdm1_lt.le⟩ = r := hr'k (d - 1) hdm1_ge1 hdm1_lt
    have hr'dm1_succ_pos : 0 < r' ⟨(⟨d - 1, hdm1_lt⟩ : Fin d).val + 1, by omega⟩ := by
      simp only [r', hd_succ, or_true, ↓reduceIte]; decide
    have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h1 : k₁ ≤ d) (h2 : k₂ ≤ d)
        (α : Fin (r' ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r' ⟨k₁, Nat.lt_succ_of_le h1⟩)),
        T.prefixMat k₁ h1 i α β =
          T.prefixMat k₂ h2 i α (Fin.cast (congr_arg r' (Fin.ext (by simp [hk]))) β) := by
      rintro k₁ _ rfl h1 h2 α β; rfl
    have hlast_mat : T.prefixMat d le_rfl i ⟨0, hr'0_pos⟩ ⟨0, hr'd_pos⟩ =
        ∑ α : Fin r, T.prefixMat (d - 1) hdm1_lt.le i ⟨0, hr'0_pos⟩ ((finCongr hrdm1).symm α) *
          T.slice ⟨d - 1, hdm1_lt⟩ (i ⟨d - 1, hdm1_lt⟩) ((finCongr hrdm1).symm α)
            ⟨0, hr'dm1_succ_pos⟩ := by
      rw [hcast hd_succ.symm le_rfl (by omega) ⟨0, hr'0_pos⟩ ⟨0, hr'd_pos⟩,
        TTDecomposition.prefixMat_succ, Matrix.mul_apply, ← (finCongr hrdm1).symm.sum_comp]; rfl
    rw [hlast_mat, inner_gaussianProjection_eq]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hα_fin : (⟨((finCongr hrdm1).symm α).val, by
        have h1 := ((finCongr hrdm1).symm α).isLt; omega⟩ : Fin r) = α := Fin.ext rfl
    rw [hpref (d - 1) hdm1_ge1 le_rfl i ((finCongr hrdm1).symm α), hα_fin,
      show d - 1 - 1 = d - 2 by omega, ProbabilityTheory.gaussianProjectionLinearMap_apply,
      TTDecomposition.slice_apply]
    congr 1
    have hp0 : (⟨d - 1, hdm1_lt⟩ : Fin d).val ≠ 0 := by dsimp; omega
    have hpd : (⟨d - 1, hdm1_lt⟩ : Fin d).val + 1 = d := by dsimp; omega
    simp only [T, hp0, hpd, ↓reduceDIte]; congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [tailVec, PiLp.toLp_apply, tailProd_last hhd B i q]; rfl
  have hbase_cp : ∀ i : (p : Fin d) → Fin (n p),
      @inner ℝ _ _ (vSeq B hhd G 0 i) (tailVec B 1 i) = cpTensor B i := fun i ↦ by
    rw [PiLp.inner_apply, cpTensor_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    simp only [vSeq, WithLp.ofLp_toLp, tailVec, mul_comm]
    have h0_full : tailProd B 0 i q = ∏ p : Fin d, B p (i p) q := by
      rw [tailProd]; congr 1; ext p; simp
    rw [← h0_full, tailProd_step B hhd i q]
  have herr_all : ∀ i : (p : Fin d) → Fin (n p),
      |cpTensor B i - T.prefixMat d le_rfl i ⟨0, hr'0_pos⟩ ⟨0, hr'd_pos⟩| ≤ ε := fun i ↦ by
    let a : ℕ → ℝ := fun k ↦
      if k < d - 1 then @inner ℝ _ _ (vSeq B hhd G k i) (tailVec B (k + 1) i)
      else T.prefixMat d le_rfl i ⟨0, hr'0_pos⟩ ⟨0, hr'd_pos⟩
    have ha0 : a 0 = cpTensor B i := by
      simp only [a, show 0 < d - 1 by omega, ↓reduceIte]; exact hbase_cp i
    have had : a (d - 1) = T.prefixMat d le_rfl i ⟨0, hr'0_pos⟩ ⟨0, hr'd_pos⟩ := by simp [a]
    have hstep_a : ∀ k ∈ Finset.range (d - 1), a (k + 1) - a k =
        @inner ℝ _ _ (ProbabilityTheory.gaussianProjectionLinearMap (G k) (vSeq B hhd G k i))
            (ProbabilityTheory.gaussianProjectionLinearMap (G k) (tailVec B (k + 1) i)) -
          @inner ℝ _ _ (vSeq B hhd G k i) (tailVec B (k + 1) i) := fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp only [a, hk, ↓reduceIte]; congr 1
      by_cases hk1 : k + 1 < d - 1
      · simp only [hk1, ↓reduceIte]; exact inner_vSeq_succ_tailVec_eq B hhd G (by omega) i
      · have hk_eq : k + 1 = d - 1 := by omega
        have hkeq : k = d - 2 := by omega
        subst hkeq; rw [hk_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _), heval_eq i]
    have hdiff_eq : T.prefixMat d le_rfl i ⟨0, hr'0_pos⟩ ⟨0, hr'd_pos⟩ - cpTensor B i =
        ∑ k ∈ Finset.range (d - 1), (a (k + 1) - a k) := by
      rw [← had, ← ha0, (Finset.sum_range_sub a (d - 1)).symm]
    rw [abs_sub_comm, hdiff_eq]
    calc |∑ k ∈ Finset.range (d - 1), (a (k + 1) - a k)|
        ≤ ∑ k ∈ Finset.range (d - 1), |a (k + 1) - a k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range (d - 1), δ * (3 : ℝ) ^ d := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [hstep_a k hk, Finset.mem_range] at *
          have h1 := hGbilin k hk i
          have h2 := hGnorm k hk.le i
          have h3 := norm_tailVec_le_one B hB (d - 1 - (k + 1)) (k + 1) (by omega) rfl i
          have hpow : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
          calc _ ≤ δ * ‖vSeq B hhd G k i‖ * ‖tailVec B (k + 1) i‖ := h1
            _ ≤ δ * (3 : ℝ) ^ k * 1 := by gcongr
            _ ≤ δ * (3 : ℝ) ^ d := by rw [mul_one]; gcongr
      _ = ((d - 1 : ℕ) : ℝ) * (δ * (3 : ℝ) ^ d) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (δ * (3 : ℝ) ^ d) := by gcongr; exact_mod_cast Nat.sub_le d 1
      _ = ε := by
          simp only [δ]; have : (d : ℝ) ≠ 0 := by positivity
          have : (3 : ℝ) ^ d ≠ 0 := by positivity
          field_simp
  refine ⟨fun i ↦ T.prefixMat d le_rfl i ⟨0, hr'0_pos⟩ ⟨0, hr'd_pos⟩, ?_, ?_⟩
  · rw [admitsTTRankLe_iff]
    exact ⟨hr1, (admitsTTWithRanks_def _ _).mpr ⟨hr'0, hr'd, T, fun _ ↦ rfl⟩⟩
  · rw [pi_norm_le_iff_of_nonneg hε0.le]
    intro i
    rw [Real.norm_eq_abs]
    exact herr_all i

/-- **Budzinskiy entrywise CP-to-TT compression theorem** (SIAM J. Matrix Anal. Appl., 2025,
Corollary 1.8): for `d ≥ 1`, nonempty finite mode dimensions `n : Fin d → ℕ`, `0 < ε < 1`, and
any CP decomposition `A` of length `m`, there exists a tensor `G` admitting TT bond ranks at most
`cpCompressionRank n ε` such that
`‖cpTensor A - G‖ ≤ ε * ∏ p, (A p).maxRowEuclideanNorm`. -/
theorem exists_admitsTTRankLe_norm_cpTensor_sub_le {d m : ℕ} (hd : 1 ≤ d)
    {n : Fin d → ℕ} [∀ p, NeZero (n p)] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (A : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ) :
    ∃ G : ((p : Fin d) → Fin (n p)) → ℝ,
      AdmitsTTRankLe (cpCompressionRank n ε) G ∧
        ‖cpTensor A - G‖ ≤ ε * ∏ p : Fin d, (A p).maxRowEuclideanNorm := by
  by_cases hd1 : d = 1
  · have hr1 : 1 ≤ cpCompressionRank n ε := one_le_cpCompressionRank n hε0.ne'
    let T : TTDecomposition d n (fun _ ↦ 1) ℝ := { cores := fun p _ s _ ↦ ∑ α : Fin m, A p s α }
    have hT : ∀ i : (p : Fin d) → Fin (n p),
        T.prefixMat d le_rfl i ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
          cpTensor A i := fun i ↦ by
      have hcast : T.prefixMat d le_rfl i ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
          T.prefixMat 1 hd i ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := by subst hd1; rfl
      rw [hcast, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
        TTDecomposition.slice_apply, cpTensor_apply]
      dsimp only [T]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.prod_eq_single ⟨0, hd⟩ (fun p _ hp ↦ absurd (Fin.ext (by omega)) hp)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    refine ⟨cpTensor A,
      ⟨fun _ ↦ 1, fun _ ↦ hr1, (admitsTTWithRanks_def _ _).mpr ⟨rfl, rfl, T, hT⟩⟩, ?_⟩
    rw [sub_self, norm_zero]
    exact mul_nonneg hε0.le (Finset.prod_nonneg fun p _ ↦ (A p).maxRowEuclideanNorm_nonneg)
  · have hd2 : 2 ≤ d := by omega
    by_cases hzero : m = 0 ∨ ∃ p : Fin d, (A p).maxRowEuclideanNorm = 0
    · have hcp_zero : cpTensor A = 0 := by
        rcases hzero with rfl | ⟨p₀, hp₀⟩
        · exact cpTensor_zero_len A
        · ext i; rw [cpTensor_apply, Pi.zero_apply]; refine Finset.sum_eq_zero fun α _ ↦ ?_
          have hsq_le := (A p₀).sum_norm_sq_row_le_maxRowEuclideanNorm_sq (i p₀)
          rw [hp₀, zero_pow two_ne_zero] at hsq_le
          have hsq : ∑ β : Fin m, (A p₀ (i p₀) β) ^ 2 = 0 := le_antisymm
            (by simpa only [Real.norm_eq_abs, sq_abs] using hsq_le)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hα : (A p₀ (i p₀) α) ^ 2 = 0 := le_antisymm
            ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)).trans_eq hsq)
            (sq_nonneg _)
          exact Finset.prod_eq_zero (Finset.mem_univ p₀) (sq_eq_zero_iff.mp hα)
      refine ⟨0, admitsTTRankLe_zero (by omega) (one_le_cpCompressionRank n hε0.ne'), ?_⟩
      rw [hcp_zero, sub_zero, norm_zero]
      exact mul_nonneg hε0.le (Finset.prod_nonneg fun p _ ↦ (A p).maxRowEuclideanNorm_nonneg)
    · push Not at hzero
      have hpos : ∀ p : Fin d, 0 < (A p).maxRowEuclideanNorm := fun p ↦
        lt_of_le_of_ne (A p).maxRowEuclideanNorm_nonneg (Ne.symm (hzero.2 p))
      let c : Fin d → ℝ := fun p ↦ (A p).maxRowEuclideanNorm
      let B : (p : Fin d) → Matrix (Fin (n p)) (Fin m) ℝ := fun p ↦ (c p)⁻¹ • A p
      have hB : ∀ (p : Fin d) (s : Fin (n p)), ‖WithLp.toLp 2 (B p s)‖ ≤ 1 := fun p s ↦ by
        have hsum_A : ∑ α : Fin m, (A p s α) ^ 2 ≤ (c p) ^ 2 := by
          simpa only [Real.norm_eq_abs, sq_abs] using
            (A p).sum_norm_sq_row_le_maxRowEuclideanNorm_sq s
        rw [PiLp.norm_eq_of_L2]; refine Real.sqrt_le_one.mpr ?_
        calc ∑ α : Fin m, ‖B p s α‖ ^ 2
            = (c p ^ 2)⁻¹ * ∑ α : Fin m, (A p s α) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
                simp only [B, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring
          _ ≤ (c p ^ 2)⁻¹ * (c p) ^ 2 := by gcongr
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (hpos p).ne')
      obtain ⟨H, hHrank, hHerr⟩ :=
        exists_admitsTTRankLe_norm_cpTensor_sub_le_normalized hd2 hε0 hε1 B hB
      have hA_eq : A = fun p ↦ c p • B p := funext fun p ↦ by
        ext s α; simp only [B, Matrix.smul_apply, smul_eq_mul, c, ← mul_assoc,
          mul_inv_cancel₀ (hpos p).ne', one_mul]
      have hcp_eq : cpTensor A = (∏ p : Fin d, c p) • cpTensor B := by
        conv_lhs => rw [hA_eq]; exact cpTensor_smul_factor c B
      have hprod_nn : 0 ≤ ∏ p : Fin d, c p := Finset.prod_nonneg fun p _ ↦ (hpos p).le
      refine ⟨(∏ p : Fin d, c p) • H, admitsTTRankLe_smul (by omega) _ hHrank, ?_⟩
      calc ‖cpTensor A - (∏ p : Fin d, c p) • H‖
          = (∏ p : Fin d, c p) * ‖cpTensor B - H‖ := by
            rw [hcp_eq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hprod_nn]
        _ ≤ (∏ p : Fin d, c p) * ε := by gcongr
        _ = ε * ∏ p : Fin d, (A p).maxRowEuclideanNorm := by ring

end CompressionTheorem

/-! ### 4. Concrete strict rank-compression example -/

section Witness

private lemma witness_cp_val (N : ℕ) (i : Fin 3 → Fin N) :
    cpTensor (fun _ : Fin 3 ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) i =
      if i 0 = i 1 ∧ i 1 = i 2 then (1 : ℝ) else 0 := by
  rw [cpTensor_apply]
  by_cases h : i 0 = i 1 ∧ i 1 = i 2
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd h hne, Finset.sum_eq_single (i 0)]
    · simp only [Fin.prod_univ_three]; rw [← h.2, ← h.1]; simp only [Matrix.one_apply_eq, mul_one]
    · intro α _ hα; simp [Fin.prod_univ_three, Matrix.one_apply, Ne.symm hα]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    simp only [Fin.prod_univ_three, Matrix.one_apply]
    split_ifs with h0 h1 h2 <;> [exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ h;
      ring; ring; ring; ring; ring; ring; ring]

private lemma witness_rank_one_two (N : ℕ) :
    let X := cpTensor (fun _ : Fin 3 ↦ (1 : Matrix (Fin N) (Fin N) ℝ))
    (prefixUnfolding X 1).rank = N ∧ (prefixUnfolding X 2).rank = N := by
  intro X
  have hlower : ∀ k : ℕ, k = 1 ∨ k = 2 → N ≤ (prefixUnfolding X k).rank := by
    intro k hk
    let rIdx : Fin N → ((q : {q : Fin 3 // q.val < k}) → Fin N) := fun a _ ↦ a
    let cIdx : Fin N → ((q : {q : Fin 3 // k ≤ q.val}) → Fin N) := fun b _ ↦ b
    have hsub : (prefixUnfolding X k).submatrix rIdx cIdx = (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext a b
      simp only [X, Matrix.submatrix_apply, prefixUnfolding_apply, witness_cp_val,
        Matrix.one_apply]
      rcases hk with rfl | rfl
      · rw [spliceIdx_of_lt (n := fun _ ↦ N) (rIdx a) (cIdx b) (by omega : (0 : Fin 3).val < 1),
          spliceIdx_of_ge (n := fun _ ↦ N) (rIdx a) (cIdx b) (by omega : 1 ≤ (1 : Fin 3).val),
          spliceIdx_of_ge (n := fun _ ↦ N) (rIdx a) (cIdx b) (by omega : 1 ≤ (2 : Fin 3).val)]
        simp [rIdx, cIdx]
      · rw [spliceIdx_of_lt (n := fun _ ↦ N) (rIdx a) (cIdx b) (by omega : (0 : Fin 3).val < 2),
          spliceIdx_of_lt (n := fun _ ↦ N) (rIdx a) (cIdx b) (by omega : (1 : Fin 3).val < 2),
          spliceIdx_of_ge (n := fun _ ↦ N) (rIdx a) (cIdx b) (by omega : 2 ≤ (2 : Fin 3).val)]
        simp [rIdx, cIdx]
    calc N = Fintype.card (Fin N) := (Fintype.card_fin N).symm
      _ = (1 : Matrix (Fin N) (Fin N) ℝ).rank := Matrix.rank_one.symm
      _ = ((prefixUnfolding X k).submatrix rIdx cIdx).rank := by rw [hsub]
      _ ≤ (prefixUnfolding X k).rank := Matrix.rank_submatrix_le _ _ _
  have hu1 : Unique {q : Fin 3 // q.val < 1} :=
    { default := ⟨0, by decide⟩, uniq :=
        fun q ↦ Subtype.ext (Fin.ext (Nat.lt_one_iff.mp q.property)) }
  have hu2 : Unique {q : Fin 3 // 2 ≤ q.val} :=
    { default := ⟨2, by decide⟩
      uniq := fun q ↦ Subtype.ext (Fin.ext (le_antisymm
          (Nat.le_of_lt_succ q.val.isLt) q.property)) }
  refine ⟨le_antisymm ((Matrix.rank_le_card_height _).trans_eq ?_) (hlower 1 (Or.inl rfl)),
      le_antisymm ((Matrix.rank_le_card_width _).trans_eq ?_) (hlower 2 (Or.inr rfl))⟩
  · rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, @Fintype.card_unique _ hu1,
      pow_one, Fintype.card_fin]
  · rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, @Fintype.card_unique _ hu2,
      pow_one, Fintype.card_fin]

private lemma witness_cpCompressionRank_lt :
    cpCompressionRank (fun _ : Fin 3 ↦ (20000000 : ℕ)) (1 / 2) < 20000000 := by
  suffices h : cpCompressionRank (fun _ : Fin 3 ↦ (20000000 : ℕ)) (1 / 2) ≤ 19999999 by omega
  rw [cpCompressionRank_def, Nat.ceil_le]
  have hc3 : cpCompressionConst 3 = 59049 := by rw [cpCompressionConst_def]; norm_num
  have hprod3 : (∏ _p : Fin 3, ((20000000 : ℕ) : ℝ)) = (20000000 : ℝ) ^ 3 := by simp
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have harg_lt : 2 * Real.exp 1 * (20000000 : ℝ) ^ 3 < (2 : ℝ) ^ (76 : ℕ) :=
    (by gcongr : 2 * Real.exp 1 * (20000000 : ℝ) ^ 3 < 2 * 3 * (20000000 : ℝ) ^ 3).trans
      (by norm_num)
  have hlog_lt : Real.log (2 * Real.exp 1 * (20000000 : ℝ) ^ 3) < 76 * Real.log 2 :=
    (by rw [Real.log_pow]; norm_num : Real.log ((2 : ℝ) ^ (76 : ℕ)) = 76 * Real.log 2) ▸
      Real.log_lt_log (by positivity) harg_lt
  have hlog2 : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
  rw [hc3, hprod3]
  calc (59049 : ℝ) / (1 / 2 : ℝ) ^ 2 * Real.log (2 * Real.exp 1 * (20000000 : ℝ) ^ 3)
      = 236196 * Real.log (2 * Real.exp 1 * (20000000 : ℝ) ^ 3) := by norm_num
    _ ≤ 236196 * (76 * (7 / 10)) := by gcongr; exact hlog_lt.le.trans (by gcongr)
    _ ≤ ((19999999 : ℕ) : ℝ) := by norm_num

/-- Concrete strict TT-rank compression witness on `3`-mode identity diagonal CP tensors of side
dimension `N = 20000000` at `ε = 1 / 2`: the exact TT rank profile is `![1, N, N, 1]`, while
`cpCompressionRank (fun _ ↦ N) (1 / 2) < N`, yielding a nonzero compressed tensor `G` with all
interior unfolding ranks strictly below `N` and entrywise error at most `1 / 2`. -/
theorem exists_strict_ttRank_lt_cpCompression_witness :
    let N : ℕ := 20000000
    let A : (p : Fin 3) → Matrix (Fin N) (Fin N) ℝ := fun _ ↦ 1
    cpCompressionRank (fun _ : Fin 3 ↦ N) (1 / 2) < N ∧
      HasTTRank ![1, N, N, 1] (cpTensor A) ∧
      ∃ G : (Fin 3 → Fin N) → ℝ,
        G ≠ 0 ∧
        AdmitsTTRankLe (cpCompressionRank (fun _ : Fin 3 ↦ N) (1 / 2)) G ∧
        (prefixUnfolding G 1).rank < (prefixUnfolding (cpTensor A) 1).rank ∧
        (prefixUnfolding G 2).rank < (prefixUnfolding (cpTensor A) 2).rank ∧
        ‖cpTensor A - G‖ ≤ 1 / 2 := by
  intro N A
  have hNpos : 0 < N := by dsimp [N]; norm_num
  have hcp_ne : cpTensor A ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (fun _ ↦ ⟨0, hNpos⟩); rw [witness_cp_val] at h0; simp at h0
  obtain ⟨hrank1, hrank2⟩ := witness_rank_one_two N
  have hTTRank : HasTTRank ![1, N, N, 1] (cpTensor A) :=
    (hasTTRank_def ![1, N, N, 1] (cpTensor A)).mpr ⟨rfl, rfl, fun k ↦ match k with
      | ⟨0, _⟩ => rank_prefixUnfolding_zero_of_ne_zero hcp_ne
      | ⟨1, _⟩ => hrank1 | ⟨2, _⟩ => hrank2
      | ⟨3, _⟩ => rank_prefixUnfolding_last_of_ne_zero hcp_ne⟩
  have hmaxA : ∀ p : Fin 3, (A p).maxRowEuclideanNorm ≤ 1 := fun p ↦ by
    rw [Matrix.maxRowEuclideanNorm_le_iff _ zero_le_one]; intro s
    have hrow : (∑ α : Fin N, ‖A p s α‖ ^ 2) = 1 :=
      (Finset.sum_eq_single s (fun α _ hα ↦ by simp [A, Matrix.one_apply_ne (Ne.symm hα)])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [A, Matrix.one_apply_eq])
    rw [hrow, Real.sqrt_one]
  obtain ⟨G, hGrank, hGerr⟩ := @exists_admitsTTRankLe_norm_cpTensor_sub_le 3 N
    (by omega) (fun _ ↦ N) (fun _ ↦ ⟨hNpos.ne'⟩) (1 / 2) (by norm_num) (by norm_num) A
  have herr_half : ‖cpTensor A - G‖ ≤ 1 / 2 :=
    hGerr.trans ((mul_le_mul_of_nonneg_left (Finset.prod_le_one₀
      (fun p _ ↦ (A p).maxRowEuclideanNorm_nonneg) fun p _ ↦ hmaxA p) (by norm_num)).trans_eq
      (mul_one _))
  have hG_ne : G ≠ 0 := fun hG0 ↦ by
    subst hG0
    have hdiag := norm_le_pi_norm (cpTensor A - 0) (fun _ ↦ ⟨0, hNpos⟩)
    rw [sub_zero] at herr_half hdiag
    rw [Real.norm_eq_abs, witness_cp_val] at hdiag
    simp only [and_self, ↓reduceIte, abs_one] at hdiag; linarith
  have hr_lt : cpCompressionRank (fun _ : Fin 3 ↦ N) (1 / 2) < N := witness_cpCompressionRank_lt
  refine ⟨hr_lt, hTTRank, G, hG_ne, hGrank, ?_, ?_, herr_half⟩
  · rw [hrank1]; exact (rank_prefixUnfolding_le_of_admitsTTRankLe hGrank 1).trans_lt hr_lt
  · rw [hrank2]; exact (rank_prefixUnfolding_le_of_admitsTTRankLe hGrank 2).trans_lt hr_lt

end Witness

end TensorTrain
