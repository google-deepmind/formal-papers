module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.EquiangularTightFrame.CoherenceBounds
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.LinearAlgebra.Projectivization.AngularMetricExt

/-!
# Mutual Coherence, the Welch Bound, and Strohmer–Heath Equality

Mutual coherence (`FiniteFrame.maxCoherence`) of finite vector families over `[RCLike 𝕜]`, its
cosine bridge to projective angular minimum pairwise distance on `ℙ 𝕜 E`, the Welch lower bound
(`FiniteFrame.welch_bound_sq`, `FiniteFrame.welch_bound`), the Strohmer–Heath equality
characterization (`FiniteFrame.maxCoherence_sq_eq_welch_iff`,
`FiniteFrame.maxCoherence_eq_welch_iff`), the regular simplex ETF (`FiniteFrame.simplexETF`),
and an icosahedral four-vector equiangular non-tight frame witness
(`FiniteFrame.icosahedralEquiangularFrame`), proved under standard Lean axioms.

## Main declarations & source correspondence

- `def:etf-welch-coherence` / `prop:etf-welch-coherence-angular`: `maxCoherence`,
  `maxCoherence_eq_mutualCoherence`, `maxCoherence_def`, `maxCoherence_eq_zero_of_card_le_one`,
  `isGreatest_norm_inner_maxCoherence`, `exists_ne_norm_inner_eq_maxCoherence`,
  `norm_inner_le_maxCoherence`, `maxCoherence_nonneg`, `maxCoherence_le_iff`,
  `maxCoherence_eq_of_hasConstantCoherence`, `cos_minPairwiseDist_eq_maxCoherence`.
- `thm:etf-welch-strohmer-heath`: `IsTight.bound_eq_card_div_finrank`, `welch_bound_sq`,
  `welch_bound`, `maxCoherence_sq_eq_welch_iff`, `maxCoherence_eq_welch_iff`,
  `maxCoherence_sq_eq_welch_iff_exists`, `maxCoherence_eq_welch_iff_exists`,
  `inv_finrank_le_maxCoherence`, `maxCoherence_eq_inv_finrank_iff`.
- `thm:etf-welch-simplex-icosahedral`: `simplexETF`, `norm_simplexETF`, `inner_simplexETF_of_ne`,
  `hasConstantCoherence_simplexETF`, `maxCoherence_simplexETF`, `isTight_simplexETF`,
  `isFrame_simplexETF`, `inGeneralLinearPosition_simplexETF`, `icosahedralEquiangularFrame`,
  `icosahedralEquiangularFrame_def`, `norm_icosahedralEquiangularFrame`,
  `hasConstantCoherence_icosahedralEquiangularFrame`, `maxCoherence_icosahedralEquiangularFrame`,
  `inv_three_lt_maxCoherence_icosahedralEquiangularFrame`,
  `maxCoherence_icosahedralEquiangularFrame_ne_inv_three`,
  `inGeneralLinearPosition_icosahedralEquiangularFrame`, `isFrame_icosahedralEquiangularFrame`,
  `not_isTight_icosahedralEquiangularFrame`.

## References

* Wedad Alharbi, Daniel Freeman, Dorsa Ghoreishi, Brody Johnson, N. Lovasoa Randrianarivony,
  *Declipping and the recovery of vectors from saturated measurements*, arXiv:2402.03237 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexConjugate Projectivization.Angular

namespace FiniteFrame

/-! ### Mutual coherence and projective angular packing bridge -/

section MutualCoherence

variable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [Fintype ι] (𝕜)

/-- Mutual coherence `max_{i ≠ j} ‖⟪Φ i, Φ j⟫_𝕜‖` of `Φ : ι → E`, or `0` when `card ι ≤ 1`. -/
@[expose] noncomputable def maxCoherence (Φ : ι → E) : ℝ :=
  InnerProductSpace.mutualCoherence 𝕜 Φ

theorem maxCoherence_eq_mutualCoherence (Φ : ι → E) :
    maxCoherence 𝕜 Φ = InnerProductSpace.mutualCoherence 𝕜 Φ := rfl

/-- Definitional equation for `FiniteFrame.maxCoherence`. -/
theorem maxCoherence_def (Φ : ι → E) :
    maxCoherence 𝕜 Φ = if 1 < Fintype.card ι then
      sSup ((fun p : ι × ι ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖) '' {p : ι × ι | p.1 ≠ p.2}) else 0 :=
  InnerProductSpace.mutualCoherence_def 𝕜 Φ

/-- When `Fintype.card ι ≤ 1`, `FiniteFrame.maxCoherence 𝕜 Φ = 0`. -/
theorem maxCoherence_eq_zero_of_card_le_one (hι : Fintype.card ι ≤ 1) (Φ : ι → E) :
    maxCoherence 𝕜 Φ = 0 :=
  InnerProductSpace.mutualCoherence_eq_zero_of_card_le_one 𝕜 hι Φ

/-- When `1 < Fintype.card ι`, `maxCoherence 𝕜 Φ` is the greatest off-diagonal inner norm. -/
theorem isGreatest_norm_inner_maxCoherence (hι : 1 < Fintype.card ι) (Φ : ι → E) :
    IsGreatest {t : ℝ | ∃ i j : ι, i ≠ j ∧ t = ‖⟪Φ i, Φ j⟫_𝕜‖} (maxCoherence 𝕜 Φ) :=
  InnerProductSpace.isGreatest_norm_inner_mutualCoherence 𝕜 hι Φ

/-- When `1 < Fintype.card ι`, `FiniteFrame.maxCoherence 𝕜 Φ` is attained on some `i ≠ j`. -/
theorem exists_ne_norm_inner_eq_maxCoherence (hι : 1 < Fintype.card ι) (Φ : ι → E) :
    ∃ i j : ι, i ≠ j ∧ ‖⟪Φ i, Φ j⟫_𝕜‖ = maxCoherence 𝕜 Φ :=
  InnerProductSpace.exists_ne_norm_inner_eq_mutualCoherence 𝕜 hι Φ

/-- For any distinct indices `i ≠ j`, `‖⟪Φ i, Φ j⟫_𝕜‖ ≤ FiniteFrame.maxCoherence 𝕜 Φ`. -/
theorem norm_inner_le_maxCoherence (Φ : ι → E) {i j : ι} (hij : i ≠ j) :
    ‖⟪Φ i, Φ j⟫_𝕜‖ ≤ maxCoherence 𝕜 Φ :=
  InnerProductSpace.norm_inner_le_mutualCoherence 𝕜 Φ hij

/-- `FiniteFrame.maxCoherence 𝕜 Φ` is always nonnegative. -/
theorem maxCoherence_nonneg (Φ : ι → E) : 0 ≤ maxCoherence 𝕜 Φ :=
  InnerProductSpace.mutualCoherence_nonneg 𝕜 Φ

/-- When `1 < Fintype.card ι`, `maxCoherence 𝕜 Φ ≤ r` iff `‖⟪Φ i, Φ j⟫_𝕜‖ ≤ r` for `i ≠ j`. -/
theorem maxCoherence_le_iff (hι : 1 < Fintype.card ι) (Φ : ι → E) {r : ℝ} :
    maxCoherence 𝕜 Φ ≤ r ↔ ∀ i j : ι, i ≠ j → ‖⟪Φ i, Φ j⟫_𝕜‖ ≤ r :=
  InnerProductSpace.mutualCoherence_le_iff 𝕜 hι Φ

variable {𝕜}

/-- When `1 < Fintype.card ι` and `Φ` has constant coherence `a`, `maxCoherence 𝕜 Φ = a`. -/
theorem maxCoherence_eq_of_hasConstantCoherence (hι : 1 < Fintype.card ι) {Φ : ι → E} {a : ℝ}
    (h : InnerProductSpace.HasConstantCoherence 𝕜 Φ a) : maxCoherence 𝕜 Φ = a := by
  obtain ⟨i, j, hij, heq⟩ := exists_ne_norm_inner_eq_maxCoherence 𝕜 hι Φ
  rw [← heq, h.norm_inner_of_ne hij]

/-- Cosine bridge between `Metric.minPairwiseDist` on `ℙ 𝕜 E` and `FiniteFrame.maxCoherence`. -/
theorem cos_minPairwiseDist_eq_maxCoherence (hι : 1 < Fintype.card ι) {Φ : ι → E}
    (hΦ : ∀ i, ‖Φ i‖ = 1) :
    Real.cos (Metric.minPairwiseDist fun i ↦
      Projectivization.mk 𝕜 (Φ i) (norm_ne_zero_iff.mp (by simp [hΦ i]))) = maxCoherence 𝕜 Φ :=
  (Projectivization.Angular.isGreatest_norm_inner_cos_minPairwiseDist_mk hι
    (fun i ↦ norm_ne_zero_iff.mp (by simp [hΦ i])) hΦ).unique
    (isGreatest_norm_inner_maxCoherence 𝕜 hι Φ)

private lemma sum_sq_norm_inner_bound_and_eq_iff (hι : 1 ≤ Fintype.card ι) {Φ : ι → E}
    (hΦ : ∀ i, ‖Φ i‖ = 1) :
    (∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 ≤ (Fintype.card ι : ℝ) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (maxCoherence 𝕜 Φ) ^ 2) ∧
    ((∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = (Fintype.card ι : ℝ) +
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (maxCoherence 𝕜 Φ) ^ 2) ↔
      InnerProductSpace.HasConstantCoherence 𝕜 Φ (maxCoherence 𝕜 Φ)) := by
  classical
  let μ : ℝ := maxCoherence 𝕜 Φ
  have hμ : 0 ≤ μ := maxCoherence_nonneg 𝕜 Φ
  have hsplit (i : ι) : ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 =
      1 + ∑ j ∈ Finset.univ.erase i, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), inner_self_eq_norm_sq_to_K,
      hΦ i, RCLike.ofReal_one, one_pow, norm_one, one_pow]
  have hle (i j : ι) (hj : j ∈ Finset.univ.erase i) : ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 ≤ μ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_inner_le_maxCoherence 𝕜 Φ (Finset.ne_of_mem_erase hj).symm) 2
  have hcsum (i : ι) :
      (∑ _j ∈ Finset.univ.erase i, μ ^ 2) = ((Fintype.card ι : ℝ) - 1) * μ ^ 2 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub hι, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · calc ∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2
        ≤ ∑ i : ι, (1 + ∑ _j ∈ Finset.univ.erase i, μ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by rw [hsplit i]; linarith [Finset.sum_le_sum (hle i)]
      _ = (Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * μ ^ 2 := by
          simp_rw [hcsum]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · rw [InnerProductSpace.hasConstantCoherence_iff]
    refine ⟨fun heq ↦ ⟨hμ, fun i j hij ↦ ?_⟩, fun ⟨_, hconst⟩ ↦ ?_⟩
    · have hdiff : ∑ i' : ι, ((1 + ∑ _j ∈ Finset.univ.erase i', μ ^ 2) -
          ∑ j' : ι, ‖⟪Φ i', Φ j'⟫_𝕜‖ ^ 2) = 0 := by
        simp_rw [Finset.sum_sub_distrib, heq, hcsum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]; ring
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ by
        rw [hsplit i']; linarith [Finset.sum_le_sum (hle i')]).mp hdiff i (Finset.mem_univ i)
      rw [hsplit i, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hrow
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' hj' ↦ sub_nonneg.mpr (hle i j' hj')).mp
        hrow j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      exact (sq_eq_sq₀ (norm_nonneg _) hμ).mp (sub_eq_zero.mp hj).symm
    · have hoff (i : ι) : ∑ j ∈ Finset.univ.erase i, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 =
          ((Fintype.card ι : ℝ) - 1) * μ ^ 2 := by
        rw [← hcsum i]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hconst i j (Finset.ne_of_mem_erase hj).symm]
      simp_rw [hsplit, hoff, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]; ring

end MutualCoherence

/-! ### Welch bound and Strohmer–Heath equality characterization -/

section WelchAndStrohmerHeath

variable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

private lemma eigenvalue_eq_sum_norm_inner_sq (Φ : ι → E) (k : Fin (Module.finrank 𝕜 E)) :
    (isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvalues rfl k =
      ∑ i : ι, ‖⟪Φ i, (isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvectorBasis rfl k⟫_𝕜‖ ^ 2 := by
  set hsym := isSymmetric_frameOp (𝕜 := 𝕜) Φ; set b := hsym.eigenvectorBasis rfl
  have hbk : frameOp 𝕜 Φ (b k) = (hsym.eigenvalues rfl k : 𝕜) • b k :=
    hsym.apply_eigenvectorBasis rfl k
  have hre : RCLike.re ⟪frameOp 𝕜 Φ (b k), b k⟫_𝕜 = hsym.eigenvalues rfl k := by
    rw [hbk, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one k, one_pow, mul_one]
  rw [← hre, re_inner_frameOp_self]

private lemma re_inner_frameOp_eq_sum_eigenvalues (Φ : ι → E) (x : E) :
    RCLike.re ⟪frameOp 𝕜 Φ x, x⟫_𝕜 = ∑ k : Fin (Module.finrank 𝕜 E),
      (isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvalues rfl k *
        ‖⟪(isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvectorBasis rfl k, x⟫_𝕜‖ ^ 2 := by
  set hsym := isSymmetric_frameOp (𝕜 := 𝕜) Φ; set b := hsym.eigenvectorBasis rfl
  have hexp : ⟪frameOp 𝕜 Φ x, x⟫_𝕜 = ∑ k : Fin (Module.finrank 𝕜 E),
      (hsym.eigenvalues rfl k : 𝕜) * ((‖⟪b k, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← b.sum_inner_mul_inner (frameOp 𝕜 Φ x) x]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym_k : ⟪frameOp 𝕜 Φ x, b k⟫_𝕜 = ⟪x, frameOp 𝕜 Φ (b k)⟫_𝕜 := hsym x (b k)
    have hbk : frameOp 𝕜 Φ (b k) = (hsym.eigenvalues rfl k : 𝕜) • b k :=
      hsym.apply_eigenvectorBasis rfl k
    rw [hsym_k, hbk, inner_smul_right, mul_assoc]
    congr 1; rw [← inner_conj_symm x (b k), RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hexp, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.re_ofReal_mul, RCLike.ofReal_re]

private lemma sum_eigenvalues_frameOp (Φ : ι → E) :
    ∑ k : Fin (Module.finrank 𝕜 E), (isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvalues rfl k =
      ∑ i : ι, ‖Φ i‖ ^ 2 := by
  simp_rw [eigenvalue_eq_sum_norm_inner_sq Φ]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [norm_inner_symm (Φ i)]
  exact ((isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvectorBasis rfl).sum_sq_norm_inner_right (Φ i)

private lemma sum_sq_eigenvalues_frameOp (Φ : ι → E) :
    ∑ k : Fin (Module.finrank 𝕜 E), ((isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvalues rfl k) ^ 2 =
      ∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 := by
  have hrow (i : ι) : ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = ∑ k : Fin (Module.finrank 𝕜 E),
      (isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvalues rfl k *
        ‖⟪Φ i, (isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvectorBasis rfl k⟫_𝕜‖ ^ 2 := by
    have hlhs : ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = RCLike.re ⟪frameOp 𝕜 Φ (Φ i), Φ i⟫_𝕜 := by
      rw [re_inner_frameOp_self]; exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_inner_symm]
    rw [hlhs, re_inner_frameOp_eq_sum_eigenvalues]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_inner_symm (Φ i)]
  simp_rw [hrow]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Finset.mul_sum, ← eigenvalue_eq_sum_norm_inner_sq Φ k, sq]

private lemma isTight_iff_forall_eigenvalues_eq {A : ℝ} (hA : 0 < A) (Φ : ι → E) :
    IsTight 𝕜 A Φ ↔ ∀ k : Fin (Module.finrank 𝕜 E),
      (isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvalues rfl k = A := by
  rw [isTight_iff]; refine ⟨fun ⟨_, hT⟩ k ↦ ?_, fun hev ↦ ⟨hA, fun x ↦ ?_⟩⟩
  · rw [eigenvalue_eq_sum_norm_inner_sq Φ k, hT,
      ((isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvectorBasis rfl).orthonormal.norm_eq_one k,
      one_pow, mul_one]
  · rw [← re_inner_frameOp_self, re_inner_frameOp_eq_sum_eigenvalues]
    simp_rw [hev, ← Finset.mul_sum,
      ((isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvectorBasis rfl).sum_sq_norm_inner_right x]

/-- Any unit-norm `A`-tight frame in dimension `n ≥ 1` has `A = card ι / finrank 𝕜 E`. -/
theorem IsTight.bound_eq_card_div_finrank (hn : 1 ≤ Module.finrank 𝕜 E) {A : ℝ} {Φ : ι → E}
    (hT : IsTight 𝕜 A Φ) (hΦ : ∀ i, ‖Φ i‖ = 1) :
    A = (Fintype.card ι : ℝ) / Module.finrank 𝕜 E := by
  have hn_pos : (0 : ℝ) < Module.finrank 𝕜 E := Nat.cast_pos.mpr hn
  have hev := (isTight_iff_forall_eigenvalues_eq hT.pos Φ).mp hT
  have htr := sum_eigenvalues_frameOp (𝕜 := 𝕜) Φ; simp_rw [hev, hΦ, one_pow] at htr
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at htr
  exact eq_div_of_mul_eq hn_pos.ne' (by linarith)

private lemma variance_eigenvalues_frameOp (hn : 1 ≤ Module.finrank 𝕜 E) {Φ : ι → E}
    (hΦ : ∀ i, ‖Φ i‖ = 1) :
    ∑ k : Fin (Module.finrank 𝕜 E),
        ((isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvalues rfl k -
          (Fintype.card ι : ℝ) / Module.finrank 𝕜 E) ^ 2 =
      (∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2) -
        (Fintype.card ι : ℝ) ^ 2 / Module.finrank 𝕜 E := by
  have hn_pos : (0 : ℝ) < Module.finrank 𝕜 E := Nat.cast_pos.mpr hn
  let ev := (isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvalues rfl
  let c : ℝ := (Fintype.card ι : ℝ) / Module.finrank 𝕜 E
  have hsum1 : ∑ k : Fin (Module.finrank 𝕜 E), ev k = Fintype.card ι := by
    have h := sum_eigenvalues_frameOp (𝕜 := 𝕜) Φ
    simp_rw [hΦ, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h; exact h
  have hsum2 : ∑ k : Fin (Module.finrank 𝕜 E), (ev k) ^ 2 =
      ∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 := sum_sq_eigenvalues_frameOp (𝕜 := 𝕜) Φ
  have hterm (k : Fin (Module.finrank 𝕜 E)) :
      (ev k - c) ^ 2 = (ev k) ^ 2 - 2 * c * ev k + c ^ 2 := by ring
  change ∑ k : Fin (Module.finrank 𝕜 E), (ev k - c) ^ 2 = _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum1, hsum2]
  dsimp only [c]; field_simp [hn_pos.ne']; ring

omit [FiniteDimensional 𝕜 E] in
private lemma welch_gap_eq (hn : 1 ≤ Module.finrank 𝕜 E)
    (hnm : Module.finrank 𝕜 E < Fintype.card ι) (μ2 : ℝ) :
    ((Fintype.card ι : ℝ) + (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * μ2) -
        (Fintype.card ι : ℝ) ^ 2 / Module.finrank 𝕜 E =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
        (μ2 - ((Fintype.card ι : ℝ) - Module.finrank 𝕜 E) /
          ((Module.finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1))) := by
  have hn_pos : (0 : ℝ) < Module.finrank 𝕜 E := Nat.cast_pos.mpr hn
  have hm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    linarith [show (1 : ℝ) < Fintype.card ι by exact_mod_cast lt_of_le_of_lt hn hnm]
  field_simp [hn_pos.ne', hm1_pos.ne']; ring

/-- **Squared Welch bound**: `(m - n) / (n * (m - 1)) ≤ (maxCoherence 𝕜 Φ) ^ 2`. -/
theorem welch_bound_sq (hn : 1 ≤ Module.finrank 𝕜 E)
    (hnm : Module.finrank 𝕜 E < Fintype.card ι) {Φ : ι → E} (hΦ : ∀ i, ‖Φ i‖ = 1) :
    ((Fintype.card ι : ℝ) - Module.finrank 𝕜 E) /
        ((Module.finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1)) ≤ (maxCoherence 𝕜 Φ) ^ 2 := by
  have hm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    linarith [show (1 : ℝ) < Fintype.card ι by exact_mod_cast lt_of_le_of_lt hn hnm]
  have hm_pos : (0 : ℝ) < Fintype.card ι := by linarith
  have hvar : 0 ≤ (∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2) -
      (Fintype.card ι : ℝ) ^ 2 / Module.finrank 𝕜 E := by
    rw [← variance_eigenvalues_frameOp hn hΦ]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgap := sub_nonneg.mpr ((sub_nonneg.mp hvar).trans
    (sum_sq_norm_inner_bound_and_eq_iff (𝕜 := 𝕜) (by omega) hΦ).1)
  rw [welch_gap_eq (𝕜 := 𝕜) (ι := ι) (E := E) hn hnm] at hgap
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hgap (mul_pos hm_pos hm1_pos))

/-- **Welch bound**: `√((m - n) / (n * (m - 1))) ≤ maxCoherence 𝕜 Φ` for `1 ≤ n < m`. -/
theorem welch_bound (hn : 1 ≤ Module.finrank 𝕜 E) (hnm : Module.finrank 𝕜 E < Fintype.card ι)
    {Φ : ι → E} (hΦ : ∀ i, ‖Φ i‖ = 1) :
    √(((Fintype.card ι : ℝ) - Module.finrank 𝕜 E) /
        ((Module.finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1))) ≤ maxCoherence 𝕜 Φ := by
  rw [← Real.sqrt_sq (maxCoherence_nonneg 𝕜 Φ)]
  exact Real.sqrt_le_sqrt (welch_bound_sq hn hnm hΦ)

/-- **Strohmer–Heath squared Welch equality**: `(maxCoherence 𝕜 Φ) ^ 2` attains
`(m - n) / (n * (m - 1))` iff `Φ` is `(m / n)`-tight with constant coherence. -/
theorem maxCoherence_sq_eq_welch_iff (hn : 1 ≤ Module.finrank 𝕜 E)
    (hnm : Module.finrank 𝕜 E < Fintype.card ι) {Φ : ι → E} (hΦ : ∀ i, ‖Φ i‖ = 1) :
    (maxCoherence 𝕜 Φ) ^ 2 = ((Fintype.card ι : ℝ) - Module.finrank 𝕜 E) /
        ((Module.finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1)) ↔
      IsTight 𝕜 ((Fintype.card ι : ℝ) / Module.finrank 𝕜 E) Φ ∧
        InnerProductSpace.HasConstantCoherence 𝕜 Φ (maxCoherence 𝕜 Φ) := by
  have hn_pos : (0 : ℝ) < Module.finrank 𝕜 E := Nat.cast_pos.mpr hn
  have hm1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    linarith [show (1 : ℝ) < Fintype.card ι by exact_mod_cast lt_of_le_of_lt hn hnm]
  have hm_pos : (0 : ℝ) < Fintype.card ι := by linarith
  have hvar_eq := variance_eigenvalues_frameOp hn hΦ
  have hlb : (Fintype.card ι : ℝ) ^ 2 / Module.finrank 𝕜 E ≤
      ∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 := by
    have hnn : 0 ≤ ∑ k : Fin (Module.finrank 𝕜 E),
      ((isSymmetric_frameOp (𝕜 := 𝕜) Φ).eigenvalues rfl k -
        (Fintype.card ι : ℝ) / Module.finrank 𝕜 E) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  obtain ⟨hub, hcoh_iff⟩ := sum_sq_norm_inner_bound_and_eq_iff (𝕜 := 𝕜) (by omega) hΦ
  have htight_iff : IsTight 𝕜 ((Fintype.card ι : ℝ) / Module.finrank 𝕜 E) Φ ↔
      (∑ i : ι, ∑ j : ι, ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2) =
        (Fintype.card ι : ℝ) ^ 2 / Module.finrank 𝕜 E := by
    rw [isTight_iff_forall_eigenvalues_eq (div_pos hm_pos hn_pos) Φ, ← sub_eq_zero, ← hvar_eq,
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
    exact ⟨fun h k _ ↦ by rw [h k, sub_self, zero_pow two_ne_zero], fun h k ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k)))⟩
  have halg : (maxCoherence 𝕜 Φ) ^ 2 = ((Fintype.card ι : ℝ) - Module.finrank 𝕜 E) /
        ((Module.finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1)) ↔
      (Fintype.card ι : ℝ) +
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * (maxCoherence 𝕜 Φ) ^ 2 =
          (Fintype.card ι : ℝ) ^ 2 / Module.finrank 𝕜 E := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := _ + _),
      welch_gap_eq (𝕜 := 𝕜) (ι := ι) (E := E) hn hnm,
      mul_eq_zero_iff_left (mul_pos hm_pos hm1_pos).ne']
  rw [halg, htight_iff, ← hcoh_iff]
  exact ⟨fun heq ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

/-- **Strohmer–Heath Welch equality**: `maxCoherence 𝕜 Φ` attains `√((m - n) / (n * (m - 1)))`
iff `Φ` is `(m / n)`-tight with constant coherence. -/
theorem maxCoherence_eq_welch_iff (hn : 1 ≤ Module.finrank 𝕜 E)
    (hnm : Module.finrank 𝕜 E < Fintype.card ι) {Φ : ι → E} (hΦ : ∀ i, ‖Φ i‖ = 1) :
    maxCoherence 𝕜 Φ = √(((Fintype.card ι : ℝ) - Module.finrank 𝕜 E) /
        ((Module.finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1))) ↔
      IsTight 𝕜 ((Fintype.card ι : ℝ) / Module.finrank 𝕜 E) Φ ∧
        InnerProductSpace.HasConstantCoherence 𝕜 Φ (maxCoherence 𝕜 Φ) := by
  have hw_nonneg : 0 ≤ ((Fintype.card ι : ℝ) - Module.finrank 𝕜 E) /
      ((Module.finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
    have hm1 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
      linarith [show (1 : ℝ) ≤ Fintype.card ι by exact_mod_cast (lt_of_le_of_lt hn hnm).le]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hnm.le))
      (mul_nonneg (Nat.cast_nonneg _) hm1)
  rw [← maxCoherence_sq_eq_welch_iff hn hnm hΦ]
  exact ⟨fun h ↦ by rw [h, Real.sq_sqrt hw_nonneg],
    fun h ↦ by rw [← h, Real.sqrt_sq (maxCoherence_nonneg 𝕜 Φ)]⟩

/-- Existential constant-coherence form of `FiniteFrame.maxCoherence_sq_eq_welch_iff`. -/
theorem maxCoherence_sq_eq_welch_iff_exists (hn : 1 ≤ Module.finrank 𝕜 E)
    (hnm : Module.finrank 𝕜 E < Fintype.card ι) {Φ : ι → E} (hΦ : ∀ i, ‖Φ i‖ = 1) :
    (maxCoherence 𝕜 Φ) ^ 2 = ((Fintype.card ι : ℝ) - Module.finrank 𝕜 E) /
        ((Module.finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1)) ↔
      ∃ a, IsTight 𝕜 ((Fintype.card ι : ℝ) / Module.finrank 𝕜 E) Φ ∧
        InnerProductSpace.HasConstantCoherence 𝕜 Φ a := by
  rw [maxCoherence_sq_eq_welch_iff hn hnm hΦ]
  refine ⟨fun h ↦ ⟨maxCoherence 𝕜 Φ, h⟩, fun ⟨a, hT, ha⟩ ↦ ⟨hT, ?_⟩⟩
  rwa [maxCoherence_eq_of_hasConstantCoherence (lt_of_le_of_lt hn hnm) ha]

/-- Existential constant-coherence form of `FiniteFrame.maxCoherence_eq_welch_iff`. -/
theorem maxCoherence_eq_welch_iff_exists (hn : 1 ≤ Module.finrank 𝕜 E)
    (hnm : Module.finrank 𝕜 E < Fintype.card ι) {Φ : ι → E} (hΦ : ∀ i, ‖Φ i‖ = 1) :
    maxCoherence 𝕜 Φ = √(((Fintype.card ι : ℝ) - Module.finrank 𝕜 E) /
        ((Module.finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1))) ↔
      ∃ a, IsTight 𝕜 ((Fintype.card ι : ℝ) / Module.finrank 𝕜 E) Φ ∧
        InnerProductSpace.HasConstantCoherence 𝕜 Φ a := by
  rw [maxCoherence_eq_welch_iff hn hnm hΦ, ← maxCoherence_sq_eq_welch_iff hn hnm hΦ,
    maxCoherence_sq_eq_welch_iff_exists hn hnm hΦ]

omit [FiniteDimensional 𝕜 E] in
private lemma sqrt_welch_eq_inv_finrank (hn : 1 ≤ Module.finrank 𝕜 E)
    (hm : Fintype.card ι = Module.finrank 𝕜 E + 1) :
    √(((Fintype.card ι : ℝ) - Module.finrank 𝕜 E) /
        ((Module.finrank 𝕜 E : ℝ) * ((Fintype.card ι : ℝ) - 1))) =
      (Module.finrank 𝕜 E : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < Module.finrank 𝕜 E := Nat.cast_pos.mpr hn
  have hcard : (Fintype.card ι : ℝ) = (Module.finrank 𝕜 E : ℝ) + 1 := by exact_mod_cast hm
  rw [show ((Fintype.card ι : ℝ) - Module.finrank 𝕜 E) / ((Module.finrank 𝕜 E : ℝ) *
        ((Fintype.card ι : ℝ) - 1)) = ((Module.finrank 𝕜 E : ℝ)⁻¹) ^ 2 by
      rw [hcard, add_sub_cancel_left, add_sub_cancel_right]; field_simp [hn_pos.ne'],
    Real.sqrt_sq (inv_nonneg.mpr hn_pos.le)]

/-- Simplex Welch bound (`m = n + 1`): `(n : ℝ)⁻¹ ≤ FiniteFrame.maxCoherence 𝕜 Φ`. -/
theorem inv_finrank_le_maxCoherence (hn : 1 ≤ Module.finrank 𝕜 E)
    (hm : Fintype.card ι = Module.finrank 𝕜 E + 1) {Φ : ι → E} (hΦ : ∀ i, ‖Φ i‖ = 1) :
    (Module.finrank 𝕜 E : ℝ)⁻¹ ≤ maxCoherence 𝕜 Φ := by
  rw [← sqrt_welch_eq_inv_finrank (𝕜 := 𝕜) (ι := ι) (E := E) hn hm]
  exact welch_bound hn (by omega) hΦ

/-- Simplex Strohmer–Heath (`m = n + 1`): `maxCoherence 𝕜 Φ = (n : ℝ)⁻¹` iff `Φ` is
`((n + 1) / n)`-tight with constant coherence `(n : ℝ)⁻¹`. -/
theorem maxCoherence_eq_inv_finrank_iff (hn : 1 ≤ Module.finrank 𝕜 E)
    (hm : Fintype.card ι = Module.finrank 𝕜 E + 1) {Φ : ι → E} (hΦ : ∀ i, ‖Φ i‖ = 1) :
    maxCoherence 𝕜 Φ = (Module.finrank 𝕜 E : ℝ)⁻¹ ↔
      IsTight 𝕜 (((Module.finrank 𝕜 E : ℝ) + 1) / Module.finrank 𝕜 E) Φ ∧
        InnerProductSpace.HasConstantCoherence 𝕜 Φ (Module.finrank 𝕜 E : ℝ)⁻¹ := by
  have hcard : (Fintype.card ι : ℝ) = (Module.finrank 𝕜 E : ℝ) + 1 := by exact_mod_cast hm
  refine ⟨fun heq ↦ ?_, fun ⟨_, hcoh⟩ ↦ maxCoherence_eq_of_hasConstantCoherence (by omega) hcoh⟩
  have hw := (maxCoherence_eq_welch_iff hn (by omega) hΦ).mp
    (heq.trans (sqrt_welch_eq_inv_finrank (𝕜 := 𝕜) (ι := ι) (E := E) hn hm).symm)
  rwa [hcard, heq] at hw

end WelchAndStrohmerHeath

/-! ### Regular simplex ETF and icosahedral sharpness witness -/

section SimplexAndIcosahedral

private lemma inGeneralLinearPosition_of_card_lt_one_add_inv_maxCoherence {m ι : Type*}
    [Fintype m] [Fintype ι] (hι : 1 < Fintype.card ι) {Φ : ι → EuclideanSpace ℝ m}
    (hΦ : ∀ j, ‖Φ j‖ = 1) (hpos : 0 < maxCoherence ℝ Φ)
    (hcard : (Fintype.card m : ℝ) < 1 + 1 / maxCoherence ℝ Φ) :
    (Matrix.of fun i j ↦ Φ j i).InGeneralLinearPosition := by
  let A : Matrix m ι ℝ := Matrix.of fun i j ↦ Φ j i
  have hcol (j : ι) : A.colEuclidean j = Φ j := PiLp.ext (A.colEuclidean_apply j)
  have hnz (j : ι) : A.colEuclidean j ≠ 0 := hcol j ▸ norm_ne_zero_iff.mp (by simp [hΦ j])
  have hmut : A.mutualCoherence = maxCoherence ℝ Φ := le_antisymm
    ((A.mutualCoherence_le_iff (maxCoherence_nonneg ℝ Φ)).mpr fun i j hij ↦ by
      rw [hcol, hcol, hΦ i, hΦ j, mul_one, div_one, ← Real.norm_eq_abs]
      exact norm_inner_le_maxCoherence ℝ Φ hij)
    ((maxCoherence_le_iff ℝ hι Φ).mpr fun i j hij ↦ by
      have h := A.abs_inner_colEuclidean_le_mutualCoherence hij
      rwa [hcol, hcol, hΦ i, hΦ j, mul_one, mul_one, ← Real.norm_eq_abs] at h)
  exact Matrix.inGeneralLinearPosition_of_card_lt_one_add_inv_mutualCoherence hnz
    (hmut.symm ▸ hpos) (hmut.symm ▸ hcard)

private def onesVec (m : ℕ) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)

private lemma onesVec_ne_zero (n : ℕ) : onesVec (n + 1) ≠ 0 := fun h0 ↦ by
  simpa [onesVec] using congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0) h0

private noncomputable def zeroSumSubspace (n : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := (ℝ ∙ onesVec (n + 1))ᗮ

private lemma mem_zeroSumSubspace_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))} :
    v ∈ zeroSumSubspace n ↔ ∑ k : Fin (n + 1), v k = 0 := by
  rw [zeroSumSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [onesVec, PiLp.inner_apply]

private lemma finrank_zeroSumSubspace (n : ℕ) : Module.finrank ℝ (zeroSumSubspace n) = n := by
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ onesVec (n + 1))
  rw [finrank_span_singleton (onesVec_ne_zero n), finrank_euclideanSpace,
    Fintype.card_fin] at hadd
  change 1 + Module.finrank ℝ (zeroSumSubspace n) = n + 1 at hadd; omega

private noncomputable def zeroSumIso (n : ℕ) :
    zeroSumSubspace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (OrthonormalBasis.reindex (stdOrthonormalBasis ℝ (zeroSumSubspace n))
    (finCongr (finrank_zeroSumSubspace n))).repr

private noncomputable def simplexRawVec (n : ℕ) (j : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k ↦ (if k = j then (1 : ℝ) else 0) - ((n : ℝ) + 1)⁻¹

private lemma simplexRawVec_mem (n : ℕ) (j : Fin (n + 1)) :
    simplexRawVec n j ∈ zeroSumSubspace n := by
  rw [mem_zeroSumSubspace_iff]
  simp only [simplexRawVec, WithLp.ofLp_toLp, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_inv_cancel₀ (by positivity), sub_self]

private lemma inner_simplexRawVec_of_mem {n : ℕ} (j : Fin (n + 1))
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ∈ zeroSumSubspace n) :
    ⟪simplexRawVec n j, v⟫_ℝ = v j := by
  have hsum0 : ∑ r : Fin (n + 1), v r = 0 := mem_zeroSumSubspace_iff.mp hv
  rw [PiLp.inner_apply]
  have hterm (r : Fin (n + 1)) : ⟪(simplexRawVec n j).ofLp r, v.ofLp r⟫_ℝ =
      (if r = j then v.ofLp r else 0) - ((n : ℝ) + 1)⁻¹ * v.ofLp r := by
    simp only [RCLike.inner_apply, conj_trivial]
    change v.ofLp r * ((if r = j then (1 : ℝ) else 0) - ((n : ℝ) + 1)⁻¹) = _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0,
    mul_zero, sub_zero, Finset.sum_ite_eq' Finset.univ j fun r ↦ v.ofLp r,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j) h]

private noncomputable def simplexSubspaceVec (n : ℕ) (j : Fin (n + 1)) : zeroSumSubspace n :=
  √(((n : ℝ) + 1) / n) • ⟨simplexRawVec n j, simplexRawVec_mem n j⟩

/-- Regular simplex ETF of `n + 1` unit vectors in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`). -/
noncomputable def simplexETF (n : ℕ) (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  zeroSumIso n (simplexSubspaceVec n j)

private lemma inner_simplexETF_eq (n : ℕ) (j k : Fin (n + 1)) :
    ⟪simplexETF n j, simplexETF n k⟫_ℝ =
      (((n : ℝ) + 1) / n) * ((if j = k then (1 : ℝ) else 0) - ((n : ℝ) + 1)⁻¹) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [simplexETF, simplexETF, LinearIsometryEquiv.inner_map_map, simplexSubspaceVec,
    simplexSubspaceVec, real_inner_smul_left, real_inner_smul_right, Submodule.coe_inner,
    inner_simplexRawVec_of_mem j (simplexRawVec_mem n k), ← mul_assoc,
    Real.mul_self_sqrt (div_nonneg (by positivity) hn)]; rfl

/-- Every vector of `FiniteFrame.simplexETF n` has unit Euclidean norm. -/
@[simp]
theorem norm_simplexETF (n : ℕ) [NeZero n] (j : Fin (n + 1)) : ‖simplexETF n j‖ = 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_simplexETF_eq,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    show (((n : ℝ) + 1) / n) * (1 - ((n : ℝ) + 1)⁻¹) = 1 by field_simp [hn.ne', hn1]; ring,
    Real.sqrt_one]

/-- Distinct vectors of `FiniteFrame.simplexETF n` have inner product `-(n : ℝ)⁻¹`. -/
theorem inner_simplexETF_of_ne (n : ℕ) [NeZero n] {j k : Fin (n + 1)} (hjk : j ≠ k) :
    ⟪simplexETF n j, simplexETF n k⟫_ℝ = -(n : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [inner_simplexETF_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hjk, zero_sub]
  field_simp [hn.ne', hn1]

/-- `FiniteFrame.simplexETF n` has constant off-diagonal coherence `(n : ℝ)⁻¹`. -/
theorem hasConstantCoherence_simplexETF (n : ℕ) [NeZero n] :
    InnerProductSpace.HasConstantCoherence ℝ (simplexETF n) (n : ℝ)⁻¹ :=
  InnerProductSpace.hasConstantCoherence_iff.mpr ⟨by positivity, fun j k hjk ↦ by
    rw [inner_simplexETF_of_ne n hjk, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]⟩

/-- `FiniteFrame.simplexETF n` has mutual coherence `(n : ℝ)⁻¹`, attaining the Welch bound. -/
@[simp]
theorem maxCoherence_simplexETF (n : ℕ) [NeZero n] : maxCoherence ℝ (simplexETF n) = (n : ℝ)⁻¹ :=
  maxCoherence_eq_of_hasConstantCoherence
    (by have := NeZero.pos n; simp only [Fintype.card_fin]; omega)
    (hasConstantCoherence_simplexETF n)

/-- `FiniteFrame.simplexETF n` is an `(((n : ℝ) + 1) / n)`-tight frame. -/
theorem isTight_simplexETF (n : ℕ) [NeZero n] :
    IsTight ℝ (((n : ℝ) + 1) / n) (simplexETF n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [isTight_iff]; refine ⟨div_pos hn1 hn, fun y ↦ ?_⟩
  set x : zeroSumSubspace n := (zeroSumIso n).symm y
  have hy : y = zeroSumIso n x := ((zeroSumIso n).apply_symm_apply y).symm
  have hinner (j : Fin (n + 1)) : ⟪simplexETF n j, y⟫_ℝ = √(((n : ℝ) + 1) / n) * x.val j := by
    rw [hy, simplexETF, LinearIsometryEquiv.inner_map_map, simplexSubspaceVec,
      real_inner_smul_left, Submodule.coe_inner, inner_simplexRawVec_of_mem j x.property]
  simp_rw [hinner, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (div_nonneg hn1.le hn.le),
    ← Finset.mul_sum]
  rw [← show ‖x.val‖ ^ 2 = ∑ i : Fin (n + 1), (x.val i) ^ 2 by
        simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x.val,
    show ‖x.val‖ = ‖y‖ by rw [hy, LinearIsometryEquiv.norm_map]; rfl]

/-- `FiniteFrame.simplexETF n` is a finite frame on `EuclideanSpace ℝ (Fin n)`. -/
theorem isFrame_simplexETF (n : ℕ) [NeZero n] : IsFrame ℝ (simplexETF n) :=
  (isTight_simplexETF n).isFrame

/-- The synthesis matrix of `FiniteFrame.simplexETF n` is in General Linear Position. -/
theorem inGeneralLinearPosition_simplexETF (n : ℕ) [NeZero n] :
    (Matrix.of fun i j ↦ simplexETF n j i).InGeneralLinearPosition :=
  inGeneralLinearPosition_of_card_lt_one_add_inv_maxCoherence
    (by have := NeZero.pos n; simp only [Fintype.card_fin]; omega) (norm_simplexETF n)
    (by have := NeZero.pos n; rw [maxCoherence_simplexETF]; positivity)
    (by rw [maxCoherence_simplexETF, one_div, inv_inv, Fintype.card_fin]; linarith)

/-- Four-vector icosahedral equiangular unit-norm frame in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def icosahedralEquiangularFrame : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  let φ : ℝ := (1 + √5) / 2; let c : ℝ := (√(1 + φ ^ 2))⁻¹
  ![c • WithLp.toLp 2 ![0, 1, φ], c • WithLp.toLp 2 ![0, -1, φ],
    c • WithLp.toLp 2 ![1, φ, 0], c • WithLp.toLp 2 ![φ, 0, 1]]

/-- Definitional equation for `FiniteFrame.icosahedralEquiangularFrame`. -/
theorem icosahedralEquiangularFrame_def :
    icosahedralEquiangularFrame =
      let φ : ℝ := (1 + √5) / 2; let c : ℝ := (√(1 + φ ^ 2))⁻¹
      ![c • WithLp.toLp 2 ![0, 1, φ], c • WithLp.toLp 2 ![0, -1, φ],
        c • WithLp.toLp 2 ![1, φ, 0], c • WithLp.toLp 2 ![φ, 0, 1]] := by rfl

private noncomputable def icosaRaw : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 1, (1 + √5) / 2]
  | 1 => WithLp.toLp 2 ![0, -1, (1 + √5) / 2]
  | 2 => WithLp.toLp 2 ![1, (1 + √5) / 2, 0]
  | 3 => WithLp.toLp 2 ![(1 + √5) / 2, 0, 1]

private lemma icosahedralEquiangularFrame_eq_smul_icosaRaw (j : Fin 4) :
    icosahedralEquiangularFrame j = (√(1 + ((1 + √5) / 2) ^ 2))⁻¹ • icosaRaw j := by
  fin_cases j <;> rfl

private lemma golden_identities :
    2 < √5 ∧ √5 < 3 ∧ ((1 + √5) / 2) ^ 2 = (1 + √5) / 2 + 1 ∧
      1 + ((1 + √5) / 2) ^ 2 = √5 * ((1 + √5) / 2) := by
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : (2 : ℝ) < √5 := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : √5 < 3 := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)) ▸
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨h2, h3, by nlinarith [h5], by nlinarith [h5]⟩

/-- Every vector of `FiniteFrame.icosahedralEquiangularFrame` has Euclidean norm `1`. -/
@[simp]
theorem norm_icosahedralEquiangularFrame (j : Fin 4) : ‖icosahedralEquiangularFrame j‖ = 1 := by
  let φ : ℝ := (1 + √5) / 2
  have hpos : 0 < 1 + φ ^ 2 := by positivity
  rw [icosahedralEquiangularFrame_eq_smul_icosaRaw, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hraw : ‖icosaRaw j‖ = √(1 + φ ^ 2) := by
    fin_cases j <;>
    · rw [PiLp.norm_eq_of_L2]
      simp only [icosaRaw, Fin.isValue, Fin.sum_univ_three, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Real.norm_eq_abs, sq_abs]
      congr 1; dsimp only [φ]; ring
  rw [hraw, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']

/-- `FiniteFrame.icosahedralEquiangularFrame` has constant coherence `(√5)⁻¹`. -/
theorem hasConstantCoherence_icosahedralEquiangularFrame :
    InnerProductSpace.HasConstantCoherence ℝ icosahedralEquiangularFrame (√5)⁻¹ := by
  obtain ⟨hgt2, _, hφ_sq, hφ_prod⟩ := golden_identities
  let φ : ℝ := (1 + √5) / 2
  have hφ_pos : 0 < φ := by dsimp only [φ]; linarith
  have hs5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hratio : ((√(1 + φ ^ 2))⁻¹) ^ 2 * φ = (√5)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity), show 1 + φ ^ 2 = √5 * φ from hφ_prod]
    field_simp [hs5_pos.ne', hφ_pos.ne']
  have hraw_abs {j k : Fin 4} (hjk : j ≠ k) : |⟪icosaRaw j, icosaRaw k⟫_ℝ| = φ := by
    fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hjk
      | (rw [PiLp.inner_apply, abs_eq hφ_pos.le]
         simp only [icosaRaw, Fin.isValue, Fin.sum_univ_three, WithLp.ofLp_toLp,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
           Matrix.head_cons, RCLike.inner_apply, conj_trivial]
         first | (left; dsimp only [φ]; nlinarith [hφ_sq]) | (right; dsimp only [φ]; ring))
  rw [InnerProductSpace.hasConstantCoherence_iff]; refine ⟨by positivity, fun j k hjk ↦ ?_⟩
  rw [icosahedralEquiangularFrame_eq_smul_icosaRaw j,
    icosahedralEquiangularFrame_eq_smul_icosaRaw k, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), hraw_abs hjk]
  linarith [hratio]

/-- The mutual coherence of `FiniteFrame.icosahedralEquiangularFrame` is `(√5)⁻¹`. -/
@[simp]
theorem maxCoherence_icosahedralEquiangularFrame :
    maxCoherence ℝ icosahedralEquiangularFrame = (√5)⁻¹ :=
  maxCoherence_eq_of_hasConstantCoherence (by decide)
    hasConstantCoherence_icosahedralEquiangularFrame

/-- Mutual coherence `(√5)⁻¹` of `icosahedralEquiangularFrame` strictly exceeds `(3 : ℝ)⁻¹`. -/
theorem inv_three_lt_maxCoherence_icosahedralEquiangularFrame :
    (3 : ℝ)⁻¹ < maxCoherence ℝ icosahedralEquiangularFrame := by
  rw [maxCoherence_icosahedralEquiangularFrame]
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by norm_num)) golden_identities.2.1

/-- The mutual coherence of `FiniteFrame.icosahedralEquiangularFrame` is not `(3 : ℝ)⁻¹`. -/
theorem maxCoherence_icosahedralEquiangularFrame_ne_inv_three :
    maxCoherence ℝ icosahedralEquiangularFrame ≠ (3 : ℝ)⁻¹ :=
  inv_three_lt_maxCoherence_icosahedralEquiangularFrame.ne'

/-- The `3 × 4` synthesis matrix of `FiniteFrame.icosahedralEquiangularFrame` is in General
Linear Position. -/
theorem inGeneralLinearPosition_icosahedralEquiangularFrame :
    (Matrix.of fun i j ↦ icosahedralEquiangularFrame j i).InGeneralLinearPosition :=
  inGeneralLinearPosition_of_card_lt_one_add_inv_maxCoherence (by decide)
    norm_icosahedralEquiangularFrame
    (by rw [maxCoherence_icosahedralEquiangularFrame]; positivity)
    (by rw [maxCoherence_icosahedralEquiangularFrame, one_div, inv_inv, Fintype.card_fin,
          Nat.cast_ofNat]; linarith [golden_identities.1])

/-- `FiniteFrame.icosahedralEquiangularFrame` spans `EuclideanSpace ℝ (Fin 3)` and is a frame. -/
theorem isFrame_icosahedralEquiangularFrame : IsFrame ℝ icosahedralEquiangularFrame := by
  rw [isFrame_iff_span_range_eq_top]
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm
  let M : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j ↦ icosahedralEquiangularFrame j i
  let S : Finset (Fin 4) := {0, 1, 2}
  have hli_S := (Matrix.inGeneralLinearPosition_iff M).mp
    inGeneralLinearPosition_icosahedralEquiangularFrame S (by decide)
  let f : Fin 3 → S := fun r ↦ ⟨r.castSucc, by fin_cases r <;> decide⟩
  have hf : Function.Injective f := fun a b h ↦ Fin.castSucc_inj.mp (Subtype.ext_iff.mp h)
  have hli : LinearIndependent ℝ (fun r : Fin 3 ↦ icosahedralEquiangularFrame r.castSucc) := by
    rw [show (fun r : Fin 3 ↦ icosahedralEquiangularFrame r.castSucc) =
        e.toLinearMap ∘ ((fun j : S ↦ M.col j.val) ∘ f) from funext fun r ↦ PiLp.ext fun i ↦ rfl]
    exact (hli_S.comp f hf).map' e.toLinearMap e.ker
  have h3 : 3 = Module.finrank ℝ (Submodule.span ℝ
      (Set.range fun r : Fin 3 ↦ icosahedralEquiangularFrame r.castSucc)) := by
    simpa [Set.finrank] using linearIndependent_iff_card_eq_finrank_span.mp hli
  apply Submodule.eq_top_of_finrank_eq; refine le_antisymm (Submodule.finrank_le _) ?_
  rw [finrank_euclideanSpace, Fintype.card_fin]
  exact h3.le.trans (Submodule.finrank_mono
    (Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact ⟨_, rfl⟩)))

/-- Sharpness of tightness in Strohmer–Heath: `FiniteFrame.icosahedralEquiangularFrame` is not
`A`-tight for any `A : ℝ`. -/
theorem not_isTight_icosahedralEquiangularFrame (A : ℝ) :
    ¬ IsTight ℝ A icosahedralEquiangularFrame := fun hT ↦ by
  have hn : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp [finrank_euclideanSpace]
  rw [hT.bound_eq_card_div_finrank hn norm_icosahedralEquiangularFrame] at hT
  have hμ := (maxCoherence_eq_welch_iff_exists hn (by simp [finrank_euclideanSpace])
    norm_icosahedralEquiangularFrame).mpr
    ⟨(√5)⁻¹, hT, hasConstantCoherence_icosahedralEquiangularFrame⟩
  rw [sqrt_welch_eq_inv_finrank (𝕜 := ℝ) (ι := Fin 4) hn (by simp [finrank_euclideanSpace]),
    finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at hμ
  exact maxCoherence_icosahedralEquiangularFrame_ne_inv_three hμ

end SimplexAndIcosahedral

end FiniteFrame
