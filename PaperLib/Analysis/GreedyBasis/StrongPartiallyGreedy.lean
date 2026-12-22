module

public import PaperLib.Analysis.GreedyBasis.Characterizations
public import PaperLib.Analysis.GreedyBasis.EnlargedGreedy

/-!
# Strong Partially Greedy Bases, Partial Symmetry, and Reverse Conservativeness

Develops the best `m`-step partial-sum approximation error `partialSigmaError` (`σ̂_m(x)`), strong
partially greedy Markushevich bases, reverse and super-reverse conservative bases, partial symmetry
for largest coefficients (`PSLC`) together with its projection formulation, and the quantitative
and qualitative characterizations of Berasategui–Berná–Lassalle and Berná in normed spaces over
`𝕜 ∈ {ℝ, ℂ}`.

## Main declarations

- `GreedyBasis.MarkushevichBasis.partialSigmaError`,
  `GreedyBasis.MarkushevichBasis.partialSigmaError_nonneg`,
  `GreedyBasis.MarkushevichBasis.partialSigmaError_le_norm_sub_partialSum`,
  `GreedyBasis.MarkushevichBasis.partialSigmaError_le_betaError`,
  `GreedyBasis.MarkushevichBasis.partialSigmaError_le_norm`,
  `GreedyBasis.MarkushevichBasis.partialSigmaError_antitone`,
  `GreedyBasis.MarkushevichBasis.sigmaError_le_partialSigmaError`
- `GreedyBasis.MarkushevichBasis.IsStrongPartiallyGreedyWith`,
  `GreedyBasis.MarkushevichBasis.IsStrongPartiallyGreedy`,
  `GreedyBasis.MarkushevichBasis.IsStrongPartiallyGreedyWith.one_le`,
  `GreedyBasis.MarkushevichBasis.IsStrongPartiallyGreedyWith.isQuasiGreedyWith`,
  `GreedyBasis.MarkushevichBasis.IsStrongPartiallyGreedyWith.isPartiallyGreedyWith`,
  `GreedyBasis.MarkushevichBasis.IsGreedyWith.isStrongPartiallyGreedyWith`
- `GreedyBasis.MarkushevichBasis.IsReverseConservativeWith`,
  `GreedyBasis.MarkushevichBasis.IsReverseConservative`,
  `GreedyBasis.MarkushevichBasis.IsSuperReverseConservativeWith`,
  `GreedyBasis.MarkushevichBasis.IsSuperReverseConservative`,
  `MarkushevichBasis.isReverseConservative_iff_isSuperReverseConservative_of_isQuasiGreedy`
- `GreedyBasis.MarkushevichBasis.IsPartiallySymmetricForLargestCoeffsWith`,
  `GreedyBasis.MarkushevichBasis.IsPartiallySymmetricForLargestCoeffs`,
  `GreedyBasis.MarkushevichBasis.IsPartiallySymmetricForLargestCoeffsWith.one_le`,
  `GreedyBasis.MarkushevichBasis.isPartiallySymmetricForLargestCoeffsWith_iff_proj`
- In `GreedyBasis.MarkushevichBasis`:
  `IsStrongPartiallyGreedyWith.isQuasiGreedyWith_and_isPartiallySymmetricForLargestCoeffsWith`,
  `IsQuasiGreedyWith.isStrongPartiallyGreedyWith_of_isPartiallySymmetricForLargestCoeffsWith`,
  `isStrongPartiallyGreedyWith_one_iff`,
  `IsQuasiGreedyWith.isPartiallySymmetricForLargestCoeffsWith_of_isSuperConservativeWith`,
  `isStrongPartiallyGreedy_tfae`,
  `IsSchauder.isStrongPartiallyGreedy_iff_isPartiallyGreedy`
- `ZeroAtInftyContinuousMap.markushevichBasis_isStrongPartiallyGreedyWith_one`,
  `ZeroAtInftyContinuousMap.markushevichBasis_isPartiallySymmetricForLargestCoeffsWith_one`,
  `ZeroAtInftyContinuousMap.markushevichBasis_isSuperReverseConservativeWith_one`,
  `ZeroAtInftyContinuousMap.not_markushevichBasis_isStrongPartiallyGreedyWith_half`

## References

* Hung Viet Chu, *Performance of the Thresholding Greedy Algorithm with Larger Greedy Sums*,
  arXiv:2205.00268 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Set
open scoped Topology ZeroAtInfty

namespace GreedyBasis

namespace MarkushevichBasis

/-! ### Section 1: Best `m`-step partial-sum approximation error -/

section PartialSigmaError

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X] (b : MarkushevichBasis 𝕜 X)

/-- Best `m`-step partial-sum approximation error
`σ̂_m(x) = inf {‖x - S_k(x)‖ : 0 ≤ k ≤ m}`. -/
noncomputable def partialSigmaError (m : ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ k : ℕ, k ≤ m ∧ r = ‖x - b.partialSum k x‖}

theorem partialSigmaError_def (m : ℕ) (x : X) :
    b.partialSigmaError m x = sInf {r : ℝ | ∃ k : ℕ, k ≤ m ∧ r = ‖x - b.partialSum k x‖} :=
  (rfl)

@[simp, grind =]
theorem partialSigmaError_zero (x : X) : b.partialSigmaError 0 x = ‖x‖ := by
  rw [partialSigmaError_def, show {r : ℝ | ∃ k : ℕ, k ≤ 0 ∧ r = ‖x - b.partialSum k x‖} = {‖x‖} by
    ext r; simp]
  exact csInf_singleton ‖x‖

/-- `partialSigmaError m x` is nonnegative in any quasi-normed space. -/
theorem partialSigmaError_nonneg {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : 0 ≤ b.partialSigmaError m x :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _

/-- Upper bound `σ̂_m(x) ≤ ‖x - S_k(x)‖` for every `k ≤ m` in a quasi-normed space. -/
theorem partialSigmaError_le_norm_sub_partialSum {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) {k m : ℕ} (hkm : k ≤ m) (x : X) :
    b.partialSigmaError m x ≤ ‖x - b.partialSum k x‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩ ⟨k, hkm, rfl⟩

/-- `partialSigmaError m x` is bounded above by the `m`-th partial-sum error `betaError m x`. -/
theorem partialSigmaError_le_betaError {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : b.partialSigmaError m x ≤ b.betaError m x :=
  b.betaError_def m x ▸ b.partialSigmaError_le_norm_sub_partialSum hX le_rfl x

/-- `partialSigmaError m x` is bounded above by `‖x‖` (specializing `k = 0`). -/
theorem partialSigmaError_le_norm {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : b.partialSigmaError m x ≤ ‖x‖ := by
  simpa only [b.partialSum_zero, sub_zero] using
    b.partialSigmaError_le_norm_sub_partialSum hX (Nat.zero_le m) x

/-- The best `m`-step partial-sum error `partialSigmaError m x` is antitone in `m`. -/
theorem partialSigmaError_antitone {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (x : X) : Antitone (fun m ↦ b.partialSigmaError m x) :=
  fun m₁ _ hle ↦ csInf_le_csInf ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩
    ⟨‖x‖, 0, Nat.zero_le m₁, by simp⟩
    fun _ ⟨k, hk, hr⟩ ↦ ⟨k, hk.trans hle, hr⟩

/-- Best `m`-term approximation error `σ_m(x)` is dominated by `partialSigmaError m x`. -/
theorem sigmaError_le_partialSigmaError {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : b.sigmaError m x ≤ b.partialSigmaError m x := by
  rw [partialSigmaError_def]
  refine le_csInf ⟨‖x‖, 0, Nat.zero_le m, by simp⟩ fun _ ⟨k, hkm, hr⟩ ↦ ?_
  rw [hr, b.partialSum_def, ← b.proj_def]
  exact (b.sigmaError_antitone hX x hkm).trans
    ((b.sigmaError_le_distToSpan hX (Finset.card_range k) x).trans
      (b.distToSpan_le_norm_sub_proj hX (Finset.range k) x))

end PartialSigmaError

/-! ### Section 2: Strong partially greedy, reverse conservative, and PSLC predicates -/

section Predicates

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma eq_of_coord_eq (b : MarkushevichBasis 𝕜 X) {x y : X}
    (h : ∀ n : ℕ, b.coord n x = b.coord n y) : x = y :=
  sub_eq_zero.mp (b.total (x - y) fun n ↦ by rw [map_sub, h n, sub_self])

private lemma coord_ind (b : MarkushevichBasis 𝕜 X) (ε : ℕ → 𝕜) (A : Finset ℕ) (n : ℕ)
    [Decidable (n ∈ A)] : b.coord n (b.indicatorSum ε A) = if n ∈ A then ε n else 0 := by
  classical rw [b.indicatorSum_def, b.coord_sum]; convert rfl

private lemma coord_uind (b : MarkushevichBasis 𝕜 X) (A : Finset ℕ) (n : ℕ) [Decidable (n ∈ A)] :
    b.coord n (b.unsignedIndicatorSum A) = if n ∈ A then 1 else 0 :=
  b.indicatorSum_const_one A ▸ coord_ind b _ A n

private lemma coord_proj (b : MarkushevichBasis 𝕜 X) (A : Finset ℕ) (x : X) (n : ℕ)
    [Decidable (n ∈ A)] : b.coord n (b.proj A x) = if n ∈ A then b.coord n x else 0 := by
  classical rw [b.proj_def, b.coord_sum]; convert rfl

private lemma coord_pSum (b : MarkushevichBasis 𝕜 X) (m : ℕ) (x : X) (n : ℕ) :
    b.coord n (b.partialSum m x) = if n < m then b.coord n x else 0 := by
  classical simp only [b.partialSum_def, b.coord_sum, Finset.mem_range]

private lemma le_gammaError (b : MarkushevichBasis 𝕜 X) {m : ℕ} {x : X} {A : Finset ℕ}
    (hAc : A.card = m) (hAg : b.IsGreedySet x A) : ‖x - b.proj A x‖ ≤ b.gammaError m x :=
  b.gammaError_def m x ▸ le_csSup
    (b.bddAbove_gammaError_set (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X) m x)
    ⟨A, hAc, hAg, rfl⟩

/-- `b` is `C`-strong partially greedy (`γ_m(x) ≤ C * σ̂_m(x)` for all `m` and `x`). -/
def IsStrongPartiallyGreedyWith (b : MarkushevichBasis 𝕜 X) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (m : ℕ) (x : X), b.gammaError m x ≤ C * b.partialSigmaError m x

@[simp, grind =]
theorem isStrongPartiallyGreedyWith_iff (b : MarkushevichBasis 𝕜 X) (C : ℝ) :
    b.IsStrongPartiallyGreedyWith C ↔
      0 < C ∧ ∀ (m : ℕ) (x : X), b.gammaError m x ≤ C * b.partialSigmaError m x := Iff.rfl

/-- `b` is strong partially greedy if it is `C`-strong partially greedy for some `C > 0`. -/
def IsStrongPartiallyGreedy (b : MarkushevichBasis 𝕜 X) : Prop :=
  ∃ C : ℝ, b.IsStrongPartiallyGreedyWith C

@[simp, grind =]
theorem isStrongPartiallyGreedy_iff (b : MarkushevichBasis 𝕜 X) :
    b.IsStrongPartiallyGreedy ↔ ∃ C : ℝ, b.IsStrongPartiallyGreedyWith C := Iff.rfl

/-- Every `C`-strong partially greedy basis is `C`-quasi-greedy. -/
theorem IsStrongPartiallyGreedyWith.isQuasiGreedyWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsStrongPartiallyGreedyWith C) : b.IsQuasiGreedyWith C := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  exact (b.isQuasiGreedyWith_iff C).mpr
    ⟨h.1, fun m x ↦ (h.2 m x).trans
      (mul_le_mul_of_nonneg_left (b.partialSigmaError_le_norm hX m x) h.1.le)⟩

/-- Any strong partial greediness constant satisfies `1 ≤ C`. -/
theorem IsStrongPartiallyGreedyWith.one_le {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsStrongPartiallyGreedyWith C) : 1 ≤ C :=
  h.isQuasiGreedyWith.one_le (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X)

/-- Every `C`-strong partially greedy basis is `C`-partially greedy. -/
theorem IsStrongPartiallyGreedyWith.isPartiallyGreedyWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsStrongPartiallyGreedyWith C) : b.IsPartiallyGreedyWith C := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  exact (b.isPartiallyGreedyWith_iff C).mpr
    ⟨h.1, fun m x ↦ (h.2 m x).trans
      (mul_le_mul_of_nonneg_left (b.partialSigmaError_le_betaError hX m x) h.1.le)⟩

/-- Every `C`-greedy basis is `C`-strong partially greedy. -/
theorem IsGreedyWith.isStrongPartiallyGreedyWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsGreedyWith C) : b.IsStrongPartiallyGreedyWith C := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  obtain ⟨hC0, hCle⟩ := (b.isGreedyWith_iff C).mp h
  exact ⟨hC0, fun m x ↦ (hCle m x).trans
    (mul_le_mul_of_nonneg_left (b.sigmaError_le_partialSigmaError hX m x) hC0.le)⟩

/-- `b` is `C`-reverse conservative (`‖1_A‖ ≤ C * ‖1_B‖` whenever `|A| ≤ |B|` and `B < A`). -/
def IsReverseConservativeWith (b : MarkushevichBasis 𝕜 X) (C : ℝ) : Prop :=
  0 < C ∧ ∀ A B : Finset ℕ, A.card ≤ B.card → FinsetLt B A →
    ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖

@[simp, grind =]
theorem isReverseConservativeWith_iff (b : MarkushevichBasis 𝕜 X) (C : ℝ) :
    b.IsReverseConservativeWith C ↔
      0 < C ∧ ∀ A B : Finset ℕ, A.card ≤ B.card → FinsetLt B A →
        ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖ := Iff.rfl

/-- `b` is reverse conservative if it is `C`-reverse conservative for some `C > 0`. -/
def IsReverseConservative (b : MarkushevichBasis 𝕜 X) : Prop :=
  ∃ C : ℝ, b.IsReverseConservativeWith C

@[simp, grind =]
theorem isReverseConservative_iff (b : MarkushevichBasis 𝕜 X) :
    b.IsReverseConservative ↔ ∃ C : ℝ, b.IsReverseConservativeWith C := Iff.rfl

/-- Every `C`-democratic basis is `C`-reverse conservative. -/
theorem IsDemocraticWith.isReverseConservativeWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsDemocraticWith C) : b.IsReverseConservativeWith C := by
  obtain ⟨hC0, hle⟩ := (b.isDemocraticWith_iff C).mp h
  exact ⟨hC0, fun A B hAB _ ↦ hle A B hAB⟩

/-- `b` is `C`-super-reverse conservative (`‖1_{ε A}‖ ≤ C * ‖1_{δ B}‖` whenever `|A| ≤ |B|`,
`B < A`, and `ε, δ` are unit signs on `A, B`). -/
def IsSuperReverseConservativeWith (b : MarkushevichBasis 𝕜 X) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card ≤ B.card → FinsetLt B A →
    IsUnitSignOn ε A → IsUnitSignOn δ B → ‖b.indicatorSum ε A‖ ≤ C * ‖b.indicatorSum δ B‖

@[simp, grind =]
theorem isSuperReverseConservativeWith_iff (b : MarkushevichBasis 𝕜 X) (C : ℝ) :
    b.IsSuperReverseConservativeWith C ↔
      0 < C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜), A.card ≤ B.card → FinsetLt B A →
        IsUnitSignOn ε A → IsUnitSignOn δ B →
          ‖b.indicatorSum ε A‖ ≤ C * ‖b.indicatorSum δ B‖ := Iff.rfl

/-- `b` is super-reverse conservative if it is `C`-super-reverse conservative for some `C > 0`. -/
def IsSuperReverseConservative (b : MarkushevichBasis 𝕜 X) : Prop :=
  ∃ C : ℝ, b.IsSuperReverseConservativeWith C

@[simp, grind =]
theorem isSuperReverseConservative_iff (b : MarkushevichBasis 𝕜 X) :
    b.IsSuperReverseConservative ↔ ∃ C : ℝ, b.IsSuperReverseConservativeWith C := Iff.rfl

/-- Every `C`-super-reverse conservative basis is `C`-reverse conservative. -/
theorem IsSuperReverseConservativeWith.isReverseConservativeWith
    {b : MarkushevichBasis 𝕜 X} {C : ℝ} (h : b.IsSuperReverseConservativeWith C) :
    b.IsReverseConservativeWith C :=
  ⟨h.1, fun A B hAB hlt ↦ by
    simpa only [b.indicatorSum_const_one] using h.2 A B (fun _ ↦ 1) (fun _ ↦ 1) hAB hlt
      (isUnitSign_const_one.isUnitSignOn A) (isUnitSign_const_one.isUnitSignOn B)⟩

/-- Every `C`-super-democratic basis is `C`-super-reverse conservative. -/
theorem IsSuperDemocraticWith.isSuperReverseConservativeWith
    {b : MarkushevichBasis 𝕜 X} {C : ℝ} (h : b.IsSuperDemocraticWith C) :
    b.IsSuperReverseConservativeWith C := by
  obtain ⟨hC0, hle⟩ := (b.isSuperDemocraticWith_iff C).mp h
  exact ⟨hC0, fun A B ε δ hAB _ hε hδ ↦ hle A B ε δ hAB hε hδ⟩

private lemma norm_indicatorSum_le_four_mul_of_isQuasiGreedyWith
    {b : MarkushevichBasis 𝕜 X} {C_q : ℝ} (hq : b.IsQuasiGreedyWith C_q)
    (A : Finset ℕ) {ε δ : ℕ → 𝕜} (hε : IsUnitSignOn ε A) (hδ : IsUnitSignOn δ A) :
    ‖b.indicatorSum ε A‖ ≤ 4 * C_q * ‖b.indicatorSum δ A‖ := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hp : NormedSpace.IsPSubadditiveNorm X 1 :=
    (NormedSpace.isPSubadditiveNorm_iff X 1).mpr
      ⟨one_pos, le_rfl, norm_nonneg, fun x y ↦ by simpa only [Real.rpow_one] using norm_add_le x y⟩
  have hε' := (isUnitSignOn_iff ε A).mp hε
  have hδ' := (isUnitSignOn_iff δ A).mp hδ
  set M : ℝ := C_q * ‖b.indicatorSum δ A‖
  have hsub : ∀ F ⊆ A, ‖∑ n ∈ F, δ n • b n‖ ≤ M := fun F hFA ↦ by
    rw [show ∑ n ∈ F, δ n • b n = b.indicatorSum δ A - b.proj (A \ F) (b.indicatorSum δ A) by
      rw [b.proj_indicatorSum, Finset.inter_eq_left.mpr Finset.sdiff_subset]
      simp only [b.indicatorSum_def]; rw [← Finset.sum_sdiff hFA, add_sub_cancel_left]]
    exact hq.norm_sub_proj_le hX _ <| (b.isGreedySet_iff _ _).mpr fun n hn k _ ↦ by
      rw [coord_ind, coord_ind, ite_eq_left (Finset.mem_sdiff.mp hn).1,
        hδ' n (Finset.mem_sdiff.mp hn).1]
      split_ifs with hkA
      · rw [hδ' k hkA]
      · simp
  have hIcc : ∀ g : ℕ → ℝ, (∀ n ∈ A, 0 ≤ g n ∧ g n ≤ 1) →
      ‖∑ n ∈ A, (g n : 𝕜) • (δ n • b n)‖ ≤ M := fun g hg ↦ by
    simpa only [NormedSpace.pConvexityConst_one, one_mul] using
      hp.norm_sum_smul_le_of_mem_Icc hX.isQuasiNorm A (fun n ↦ δ n • b n) g hg hsub
  have hreal : ∀ f : ℕ → ℝ, (∀ n ∈ A, |f n| ≤ 1) →
      ‖∑ n ∈ A, (f n : 𝕜) • (δ n • b n)‖ ≤ 2 * M := fun f hf ↦ by
    have hsplit : ∑ n ∈ A, (f n : 𝕜) • (δ n • b n) =
        (∑ n ∈ A, ((max (f n) 0 : ℝ) : 𝕜) • (δ n • b n)) -
        (∑ n ∈ A, ((max (-f n) 0 : ℝ) : 𝕜) • (δ n • b n)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← sub_smul, ← RCLike.ofReal_sub]; congr 2
      rcases le_total 0 (f n) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [hsplit]
    have h1 := hIcc (fun n ↦ max (f n) 0) fun n hn ↦
      ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hf n hn)) zero_le_one⟩
    have h2 := hIcc (fun n ↦ max (-f n) 0) fun n hn ↦
      ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hf n hn)) zero_le_one⟩
    linarith [norm_sub_le (∑ n ∈ A, ((max (f n) 0 : ℝ) : 𝕜) • (δ n • b n))
      (∑ n ∈ A, ((max (-f n) 0 : ℝ) : 𝕜) • (δ n • b n))]
  let d : ℕ → 𝕜 := fun n ↦ ε n * (δ n)⁻¹
  have hd : ∀ n ∈ A, ‖d n‖ ≤ 1 := fun n hn ↦ by
    rw [norm_mul, norm_inv, hε' n hn, hδ' n hn, inv_one, mul_one]
  have hrew : b.indicatorSum ε A =
      (∑ n ∈ A, ((RCLike.re (d n) : ℝ) : 𝕜) • (δ n • b n)) +
      (RCLike.I : 𝕜) • (∑ n ∈ A, ((RCLike.im (d n) : ℝ) : 𝕜) • (δ n • b n)) := by
    rw [b.indicatorSum_def, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hdn : d n * δ n = ε n := by
      dsimp only [d]
      rw [mul_assoc, inv_mul_cancel₀ (norm_pos_iff.mp (by rw [hδ' n hn]; exact zero_lt_one)),
        mul_one]
    calc ε n • b n = (d n * δ n) • b n := by rw [hdn]
      _ = (((RCLike.re (d n) : 𝕜) + (RCLike.im (d n) : 𝕜) * RCLike.I) * δ n) • b n := by
          congr 2; exact (RCLike.re_add_im (d n)).symm
      _ = ((RCLike.re (d n) : ℝ) : 𝕜) • (δ n • b n) +
          (RCLike.I : 𝕜) • (((RCLike.im (d n) : ℝ) : 𝕜) • (δ n • b n)) := by
          simp only [smul_smul, ← add_smul]; congr 1; ring
  have hre := hreal (fun n ↦ RCLike.re (d n)) fun n hn ↦
    (RCLike.abs_re_le_norm _).trans (hd n hn)
  have him : ‖(RCLike.I : 𝕜) • (∑ n ∈ A, ((RCLike.im (d n) : ℝ) : 𝕜) • (δ n • b n))‖ ≤ 2 * M := by
    rw [norm_smul]
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
    exact ((mul_le_mul_of_nonneg_right hI (norm_nonneg _)).trans_eq (one_mul _)).trans
      (hreal (fun n ↦ RCLike.im (d n)) fun n hn ↦ (RCLike.abs_im_le_norm _).trans (hd n hn))
  rw [hrew]
  linarith [norm_add_le (∑ n ∈ A, ((RCLike.re (d n) : ℝ) : 𝕜) • (δ n • b n))
    ((RCLike.I : 𝕜) • (∑ n ∈ A, ((RCLike.im (d n) : ℝ) : 𝕜) • (δ n • b n)))]

/-- For a quasi-greedy basis of a normed space, reverse conservativeness is equivalent to
super-reverse conservativeness. -/
theorem isReverseConservative_iff_isSuperReverseConservative_of_isQuasiGreedy
    {b : MarkushevichBasis 𝕜 X} (hq : b.IsQuasiGreedy) :
    b.IsReverseConservative ↔ b.IsSuperReverseConservative := by
  refine ⟨fun ⟨C, hC0, hC⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ ⟨C, hC.isReverseConservativeWith⟩⟩
  obtain ⟨C_q, hCq⟩ := b.isQuasiGreedy_iff.mp hq
  have hCq0 : 0 < C_q := ((b.isQuasiGreedyWith_iff C_q).mp hCq).1
  refine ⟨16 * C_q ^ 2 * C, by positivity, fun A B ε δ hAB hlt hε hδ ↦ ?_⟩
  have h1 := b.indicatorSum_const_one A ▸
    norm_indicatorSum_le_four_mul_of_isQuasiGreedyWith hCq A hε
      (isUnitSign_const_one.isUnitSignOn A)
  have h2 := hC A B hAB hlt
  have h3 := b.indicatorSum_const_one B ▸
    norm_indicatorSum_le_four_mul_of_isQuasiGreedyWith hCq B
      (isUnitSign_const_one.isUnitSignOn B) hδ
  calc ‖b.indicatorSum ε A‖ ≤ 4 * C_q * ‖b.unsignedIndicatorSum A‖ := h1
    _ ≤ 4 * C_q * (C * ‖b.unsignedIndicatorSum B‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 4 * C_q * (C * (4 * C_q * ‖b.indicatorSum δ B‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC0.le) (by positivity)
    _ = 16 * C_q ^ 2 * C * ‖b.indicatorSum δ B‖ := by ring

/-- `b` is `C`-partially symmetric for largest coefficients (`C`-PSLC):
`‖x + 1_{ε A}‖ ≤ C * ‖x + 1_{δ B}‖` whenever `‖x‖_∞ ≤ 1`, `|A| ≤ |B|`, `A < supp(x)`,
`A < B`, `Disjoint ↑B (supp x)`, and `ε, δ` are unit signs on `A, B`. -/
def IsPartiallySymmetricForLargestCoeffsWith (b : MarkushevichBasis 𝕜 X) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : X) (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
    b.coordSupNorm x ≤ 1 → A.card ≤ B.card →
    (∀ a ∈ A, ∀ n ∈ b.support x, a < n) → FinsetLt A B →
    Disjoint (↑B : Set ℕ) (b.support x) →
    IsUnitSignOn ε A → IsUnitSignOn δ B →
    ‖x + b.indicatorSum ε A‖ ≤ C * ‖x + b.indicatorSum δ B‖

@[simp, grind =]
theorem isPartiallySymmetricForLargestCoeffsWith_iff (b : MarkushevichBasis 𝕜 X) (C : ℝ) :
    b.IsPartiallySymmetricForLargestCoeffsWith C ↔
      0 < C ∧ ∀ (x : X) (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
        b.coordSupNorm x ≤ 1 → A.card ≤ B.card →
        (∀ a ∈ A, ∀ n ∈ b.support x, a < n) → FinsetLt A B →
        Disjoint (↑B : Set ℕ) (b.support x) →
        IsUnitSignOn ε A → IsUnitSignOn δ B →
        ‖x + b.indicatorSum ε A‖ ≤ C * ‖x + b.indicatorSum δ B‖ := Iff.rfl

/-- `b` is partially symmetric for largest coefficients (`PSLC`) if it is `C`-PSLC for some
`C > 0`. -/
def IsPartiallySymmetricForLargestCoeffs (b : MarkushevichBasis 𝕜 X) : Prop :=
  ∃ C : ℝ, b.IsPartiallySymmetricForLargestCoeffsWith C

@[simp, grind =]
theorem isPartiallySymmetricForLargestCoeffs_iff (b : MarkushevichBasis 𝕜 X) :
    b.IsPartiallySymmetricForLargestCoeffs ↔
      ∃ C : ℝ, b.IsPartiallySymmetricForLargestCoeffsWith C := Iff.rfl

/-- Any `C`-PSLC constant of a semi-normalized Markushevich basis satisfies `1 ≤ C`. -/
theorem IsPartiallySymmetricForLargestCoeffsWith.one_le {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsPartiallySymmetricForLargestCoeffsWith C) : 1 ≤ C := by
  have hsup : b.coordSupNorm (b 0) ≤ 1 := b.coordSupNorm_le_iff.mpr fun n ↦ by
    rw [b.biorthogonal]; split_ifs <;> simp
  have hle := h.2 (b 0) ∅ ∅ (fun _ ↦ 1) (fun _ ↦ 1) hsup le_rfl (by simp) (by simp) (by simp)
    (isUnitSign_const_one.isUnitSignOn ∅) (isUnitSign_const_one.isUnitSignOn ∅)
  rw [b.indicatorSum_empty, add_zero] at hle
  have hpos := b.norm_basis_pos 0
  nlinarith

/-- Every `C`-PSLC basis is `C`-super-conservative (testing at `x = 0`). -/
theorem IsPartiallySymmetricForLargestCoeffsWith.isSuperConservativeWith
    {b : MarkushevichBasis 𝕜 X} {C : ℝ} (h : b.IsPartiallySymmetricForLargestCoeffsWith C) :
    b.IsSuperConservativeWith C :=
  (b.isSuperConservativeWith_iff C).mpr ⟨h.1, fun A B ε δ hAB hlt hε hδ ↦ by
    have h0 : b.support 0 = ∅ := by ext n; simp [b.mem_support]
    simpa only [zero_add] using h.2 0 A B ε δ
      (by rw [b.coordSupNorm_zero]; exact zero_le_one) hAB (by simp [h0]) hlt (by simp [h0]) hε hδ⟩

/-- Projection-form characterization of `C`-PSLC (`0 < C`): `b` is `C`-PSLC if and only if
`‖x‖ ≤ C * ‖x - P_A(x) + 1_{ε B}‖` whenever `‖x‖_∞ ≤ 1`, `|A| ≤ |B|`,
`A < supp(x - P_A(x))`, `A < B`, `Disjoint ↑B (supp(x - P_A(x)))`, and `ε` is a unit sign on
`B`. -/
theorem isPartiallySymmetricForLargestCoeffsWith_iff_proj
    (b : MarkushevichBasis 𝕜 X) {C : ℝ} (hC : 0 < C) :
    b.IsPartiallySymmetricForLargestCoeffsWith C ↔
      ∀ (x : X) (A B : Finset ℕ) (ε : ℕ → 𝕜),
        b.coordSupNorm x ≤ 1 → A.card ≤ B.card →
        (∀ a ∈ A, ∀ n ∈ b.support (x - b.proj A x), a < n) → FinsetLt A B →
        Disjoint (↑B : Set ℕ) (b.support (x - b.proj A x)) →
        IsUnitSignOn ε B →
        ‖x‖ ≤ C * ‖x - b.proj A x + b.indicatorSum ε B‖ := by
  constructor
  · intro h x A B ε hx hAB hAsupp hlt hdisj hε
    obtain ⟨η, hη, hconv⟩ := b.norm_add_proj_le_exists_unitSign (x - b.proj A x) x zero_le_one A
      fun n _ ↦ (b.norm_coord_le_coordSupNorm x n).trans hx
    rw [sub_add_cancel, RCLike.ofReal_one, one_smul] at hconv
    exact hconv.trans (h.2 (x - b.proj A x) A B η ε
      ((b.coordSupNorm_sub_proj_le A x).trans hx) hAB hAsupp hlt hdisj hη hε)
  · intro hproj
    refine ⟨hC, fun x A B ε δ hx hAB hAsupp hlt hdisj hε hδ ↦ ?_⟩
    have hAx : ∀ a ∈ A, b.coord a x = 0 := fun a ha ↦ by
      by_contra hne
      exact Nat.lt_irrefl a (hAsupp a ha a (b.mem_support.mpr hne))
    let y : X := x + b.indicatorSum ε A
    have hy_sup : b.coordSupNorm y ≤ 1 := b.coordSupNorm_le_iff.mpr fun n ↦ by
      classical
      rw [map_add, coord_ind]
      split_ifs with hn
      · rw [hAx n hn, zero_add, (isUnitSignOn_iff ε A).mp hε n hn]
      · rw [add_zero]; exact (b.norm_coord_le_coordSupNorm x n).trans hx
    have hy_sub : y - b.proj A y = x := by
      have hpAx : b.proj A x = 0 := by
        rw [b.proj_def]; exact Finset.sum_eq_zero fun a ha ↦ by rw [hAx a ha, zero_smul]
      rw [b.proj_add, hpAx, zero_add, b.proj_indicatorSum, Finset.inter_self, add_sub_cancel_right]
    have hstep := hproj y A B δ hy_sup hAB (by rwa [hy_sub]) hlt (by rwa [hy_sub]) hδ
    rwa [hy_sub] at hstep

end Predicates

/-! ### Section 3: Berasategui–Berná–Lassalle and Berná characterizations -/

section Characterizations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma isGreedySet_add_indicatorSum {b : MarkushevichBasis 𝕜 X} {x : X} {B : Finset ℕ}
    {δ : ℕ → 𝕜} (hx : b.coordSupNorm x ≤ 1) (hdisj : Disjoint (↑B : Set ℕ) (b.support x))
    (hδ : IsUnitSignOn δ B) :
    b.IsGreedySet (x + b.indicatorSum δ B) B ∧
      (x + b.indicatorSum δ B) - b.proj B (x + b.indicatorSum δ B) = x := by
  classical
  have hBx : ∀ n ∈ B, b.coord n x = 0 := fun n hn ↦ by
    by_contra hne; exact Set.disjoint_left.mp hdisj hn (b.mem_support.mpr hne)
  refine ⟨(b.isGreedySet_iff _ B).mpr fun n hn k hk ↦ ?_, ?_⟩
  · rw [map_add, map_add, coord_ind, coord_ind, ite_eq_left hn, ite_eq_right hk,
      hBx n hn, zero_add, add_zero, (isUnitSignOn_iff δ B).mp hδ n hn]
    exact (b.norm_coord_le_coordSupNorm x k).trans hx
  · have hpBx : b.proj B x = 0 := by
      rw [b.proj_def]; exact Finset.sum_eq_zero fun n hn ↦ by rw [hBx n hn, zero_smul]
    rw [b.proj_add, hpBx, zero_add, b.proj_indicatorSum, Finset.inter_self, add_sub_cancel_right]

/-- **Berasategui–Berná–Lassalle Characterization (forward direction)**:
every `C_p`-strong partially greedy basis of a normed space is `C_p`-quasi-greedy and
`C_p`-PSLC. -/
theorem IsStrongPartiallyGreedyWith.isQuasiGreedyWith_and_isPartiallySymmetricForLargestCoeffsWith
    {b : MarkushevichBasis 𝕜 X} {C_p : ℝ} (h : b.IsStrongPartiallyGreedyWith C_p) :
    b.IsQuasiGreedyWith C_p ∧ b.IsPartiallySymmetricForLargestCoeffsWith C_p := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  refine ⟨h.isQuasiGreedyWith, h.1, fun x A B ε δ hx hAB hAsupp hlt hdisj hε hδ ↦ ?_⟩
  have hBx : ∀ n ∈ B, b.coord n x = 0 := fun n hn ↦ by
    by_contra hne; exact Set.disjoint_left.mp hdisj hn (b.mem_support.mpr hne)
  by_cases hAne : A.Nonempty
  · let M : ℕ := A.max' hAne + 1
    let D : Finset ℕ := Finset.range M \ A
    let G : Finset ℕ := D ∪ B
    let m : ℕ := D.card + B.card
    let y : X := b.unsignedIndicatorSum D + b.indicatorSum ε A + x + b.indicatorSum δ B
    have hAM : A ⊆ Finset.range M := fun a ha ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' A a ha))
    have hMx : ∀ i < M, b.coord i x = 0 := fun i hi ↦ by
      by_contra hne
      have hgt := hAsupp (A.max' hAne) (Finset.max'_mem A hAne) i (b.mem_support.mpr hne)
      omega
    have hBM : ∀ c ∈ B, M ≤ c := fun c hc ↦
      (finsetLt_iff A B).mp hlt (A.max' hAne) (Finset.max'_mem A hAne) c hc
    have hDB : Disjoint D B := Finset.disjoint_left.mpr fun d hd hdB ↦
      Nat.not_le_of_lt (Finset.mem_range.mp (Finset.mem_sdiff.mp hd).1) (hBM d hdB)
    have hGc : G.card = m := Finset.card_union_of_disjoint hDB
    have hMm : M ≤ m := by
      have hDc : D.card = M - A.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAM, Finset.card_range]
      have hAcM : A.card ≤ M := (Finset.card_le_card hAM).trans_eq (Finset.card_range M)
      omega
    have hcy : ∀ n : ℕ, b.coord n y =
        (if n ∈ D then 1 else 0) + (if n ∈ A then ε n else 0) +
        b.coord n x + (if n ∈ B then δ n else 0) := fun n ↦ by
      simp only [y, map_add, coord_uind, coord_ind]
    have hGg : b.IsGreedySet y G := (b.isGreedySet_iff y G).mpr fun n hn k hk ↦ by
      have hny : ‖b.coord n y‖ = 1 := by
        rw [hcy n]
        rcases Finset.mem_union.mp hn with hnD | hnB
        · have hnM : n < M := Finset.mem_range.mp (Finset.mem_sdiff.mp hnD).1
          have hnA : n ∉ A := (Finset.mem_sdiff.mp hnD).2
          have hnB : n ∉ B := Finset.disjoint_left.mp hDB hnD
          simp [hnD, hnA, hnB, hMx n hnM]
        · have hnM : ¬ n < M := Nat.not_lt.mpr (hBM n hnB)
          have hnD : n ∉ D := fun hd ↦ hnM (Finset.mem_range.mp (Finset.mem_sdiff.mp hd).1)
          have hnA : n ∉ A := fun ha ↦ hnM (Finset.mem_range.mp (hAM ha))
          rw [ite_eq_right hnD, ite_eq_right hnA, hBx n hnB, ite_eq_left hnB]
          simpa using (isUnitSignOn_iff δ B).mp hδ n hnB
      rw [hny, hcy k, ite_eq_right (fun hd ↦ hk (Finset.mem_union_left B hd)),
        ite_eq_right (fun hb ↦ hk (Finset.mem_union_right D hb)), zero_add, add_zero]
      split_ifs with hkA
      · rw [hMx k (Finset.mem_range.mp (hAM hkA)), add_zero, (isUnitSignOn_iff ε A).mp hε k hkA]
      · rw [zero_add]; exact (b.norm_coord_le_coordSupNorm x k).trans hx
    have hyG : y - b.proj G y = x + b.indicatorSum ε A := eq_of_coord_eq b fun i ↦ by
      rw [map_sub, coord_proj, hcy i, map_add, coord_ind]
      by_cases hiG : i ∈ G
      · rw [ite_eq_left hiG, sub_self]
        rcases Finset.mem_union.mp hiG with hiD | hiB
        · rw [hMx i (Finset.mem_range.mp (Finset.mem_sdiff.mp hiD).1),
            ite_eq_right (Finset.mem_sdiff.mp hiD).2, add_zero]
        · have hiA : i ∉ A := fun ha ↦
            Nat.not_le_of_lt (Finset.mem_range.mp (hAM ha)) (hBM i hiB)
          rw [hBx i hiB, ite_eq_right hiA, add_zero]
      · have hiD : i ∉ D := fun hd ↦ hiG (Finset.mem_union_left B hd)
        have hiB : i ∉ B := fun hb ↦ hiG (Finset.mem_union_right D hb)
        rw [ite_eq_right hiG, sub_zero, ite_eq_right hiD, ite_eq_right hiB, zero_add, add_zero,
          add_comm]
    have hyM : y - b.partialSum M y = x + b.indicatorSum δ B := eq_of_coord_eq b fun i ↦ by
      rw [map_sub, coord_pSum, hcy i, map_add, coord_ind]
      by_cases hiM : i < M
      · have hiB : i ∉ B := fun hb ↦ Nat.not_le_of_lt hiM (hBM i hb)
        rw [ite_eq_left hiM, sub_self, hMx i hiM, ite_eq_right hiB, add_zero]
      · have hiD : i ∉ D := fun hd ↦ hiM (Finset.mem_range.mp (Finset.mem_sdiff.mp hd).1)
        have hiA : i ∉ A := fun ha ↦ hiM (Finset.mem_range.mp (hAM ha))
        rw [ite_eq_right hiM, sub_zero, ite_eq_right hiD, ite_eq_right hiA, zero_add, zero_add]
    calc ‖x + b.indicatorSum ε A‖
        = ‖y - b.proj G y‖ := by rw [hyG]
      _ ≤ b.gammaError m y := le_gammaError b hGc hGg
      _ ≤ C_p * b.partialSigmaError m y := h.2 m y
      _ ≤ C_p * ‖y - b.partialSum M y‖ :=
          mul_le_mul_of_nonneg_left (b.partialSigmaError_le_norm_sub_partialSum hX hMm y) h.1.le
      _ = C_p * ‖x + b.indicatorSum δ B‖ := by rw [hyM]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.indicatorSum_empty, add_zero]
    let y : X := x + b.indicatorSum δ B
    obtain ⟨hBg, hyB⟩ := isGreedySet_add_indicatorSum hx hdisj hδ
    calc ‖x‖ = ‖y - b.proj B y‖ := by rw [hyB]
      _ ≤ b.gammaError B.card y := le_gammaError b rfl hBg
      _ ≤ C_p * b.partialSigmaError B.card y := h.2 B.card y
      _ ≤ C_p * ‖y‖ :=
          mul_le_mul_of_nonneg_left (b.partialSigmaError_le_norm hX B.card y) h.1.le

/-- **Berasategui–Berná–Lassalle Characterization (converse direction)**:
if `b` is `C_l`-quasi-greedy and `C_pl`-PSLC in a normed space, then `b` is
`(C_l * C_pl)`-strong partially greedy. -/
theorem IsQuasiGreedyWith.isStrongPartiallyGreedyWith_of_isPartiallySymmetricForLargestCoeffsWith
    {b : MarkushevichBasis 𝕜 X} {C_l C_pl : ℝ}
    (hq : b.IsQuasiGreedyWith C_l) (hpslc : b.IsPartiallySymmetricForLargestCoeffsWith C_pl) :
    b.IsStrongPartiallyGreedyWith (C_l * C_pl) := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hCl0 : 0 < C_l := ((b.isQuasiGreedyWith_iff C_l).mp hq).1
  have hCl1 : 1 ≤ C_l := hq.one_le hX
  have hCpl1 : 1 ≤ C_pl := hpslc.one_le
  have hprod0 : 0 < C_l * C_pl := mul_pos hCl0 hpslc.1
  have hprod1 : 1 ≤ C_l * C_pl := one_le_mul_of_one_le_of_one_le hCl1 hCpl1
  have hproj := (b.isPartiallySymmetricForLargestCoeffsWith_iff_proj hpslc.1).mp hpslc
  refine ⟨hprod0, fun m x ↦ ?_⟩
  obtain ⟨A₀, hA₀c, hA₀g⟩ := b.exists_isGreedySet_card hX m x
  rw [b.gammaError_def]
  refine csSup_le ⟨‖x - b.proj A₀ x‖, A₀, hA₀c, hA₀g, rfl⟩ ?_
  rintro _ ⟨A, hAc, hAg, rfl⟩
  rw [← div_le_iff₀' hprod0, b.partialSigmaError_def]
  refine le_csInf ⟨‖x‖, 0, Nat.zero_le m, by simp⟩ ?_
  rintro _ ⟨k, hkm, rfl⟩; rw [div_le_iff₀' hprod0]
  by_cases hAne : A.Nonempty
  · set α : ℝ := A.inf' hAne (fun n ↦ ‖b.coord n x‖)
    have hα_nn : 0 ≤ α := (Finset.le_inf'_iff hAne _).mpr fun _ _ ↦ norm_nonneg _
    have hα_out : ∀ j ∉ A, ‖b.coord j x‖ ≤ α := fun j hjA ↦
      (Finset.le_inf'_iff hAne _).mpr fun n hnA ↦ (b.isGreedySet_iff x A).mp hAg n hnA j hjA
    by_cases hα0 : α = 0
    · have hw0 : x - b.proj A x = 0 := eq_of_coord_eq b fun i ↦ by
        rw [map_sub, coord_proj, map_zero]
        split_ifs with hiA
        · exact sub_self _
        · rw [sub_zero]; exact norm_le_zero_iff.mp (hα0 ▸ hα_out i hiA)
      rw [hw0, norm_zero]
      exact mul_nonneg hprod0.le (norm_nonneg _)
    · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
      let R : Finset ℕ := Finset.range k
      let B : Finset ℕ := R \ A
      let F : Finset ℕ := A \ R
      have hBF_card : B.card ≤ F.card := by
        have h1 := Finset.card_sdiff_add_card_inter R A
        have h2 := Finset.card_sdiff_add_card_inter A R
        rw [Finset.card_range] at h1
        rw [hAc, Finset.inter_comm] at h2
        dsimp only [B, F]; omega
      let w : X := x - b.proj A x
      let u : X := ((α : ℝ) : 𝕜)⁻¹ • w
      have hw_sup : b.coordSupNorm w ≤ α := b.coordSupNorm_le_iff.mpr fun i ↦ by
        rw [map_sub, coord_proj]
        split_ifs with hiA
        · rw [sub_self, norm_zero]; exact hα_nn
        · rw [sub_zero]; exact hα_out i hiA
      have hu_sup : b.coordSupNorm u ≤ 1 := by
        dsimp only [u]
        rw [b.coordSupNorm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hα_pos]
        exact (inv_mul_le_iff₀ hα_pos).mpr (by simpa only [mul_one] using hw_sup)
      have hcwB : ∀ i : ℕ, b.coord i (w - b.proj B w) =
          if i ∈ A ∨ i ∈ R then 0 else b.coord i x := fun i ↦ by
        rw [map_sub, coord_proj]
        have hcw : ∀ j, b.coord j w = if j ∈ A then 0 else b.coord j x := fun j ↦ by
          rw [map_sub, coord_proj]; split_ifs <;> simp
        rw [hcw i]
        by_cases hiA : i ∈ A <;> by_cases hiR : i ∈ R <;> simp [B, hiA, hiR]
      have hsupp_uB : ∀ n ∈ b.support (u - b.proj B u), n ∉ A ∧ k ≤ n := fun n hn ↦ by
        have hlin : u - b.proj B u = ((α : ℝ) : 𝕜)⁻¹ • (w - b.proj B w) := by
          dsimp only [u]; rw [b.proj_smul, ← smul_sub]
        rw [b.mem_support, hlin, map_smul, smul_eq_mul, hcwB n] at hn
        have hne : (if n ∈ A ∨ n ∈ R then 0 else b.coord n x) ≠ 0 := right_ne_zero_of_mul hn
        have hnot : ¬ (n ∈ A ∨ n ∈ R) := fun hor ↦ hne (ite_eq_left hor)
        push Not at hnot
        exact ⟨hnot.1, Nat.not_lt.mp (mt Finset.mem_range.mpr hnot.2)⟩
      let ε : ℕ → 𝕜 := fun n ↦ unitSign (b.coord n x)
      have hstep_u := hproj u B F ε hu_sup hBF_card
        (fun a ha n hn ↦ (Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1).trans_le
          (hsupp_uB n hn).2)
        ((finsetLt_iff B F).mpr fun a ha c hc ↦
          (Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1).trans_le
            (Nat.not_lt.mp (mt Finset.mem_range.mpr (Finset.mem_sdiff.mp hc).2)))
        (Set.disjoint_left.mpr fun c hc hc_supp ↦
          (hsupp_uB c hc_supp).1 (Finset.mem_sdiff.mp hc).1)
        ((isUnitSignOn_iff ε F).mpr fun n _ ↦ norm_unitSign _)
      have hα_ne : ((α : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hα_pos.ne'
      have hmul := mul_le_mul_of_nonneg_left hstep_u hα_pos.le
      have hlhs : α * ‖u‖ = ‖w‖ := by
        dsimp only [u]
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hα_pos,
          mul_inv_cancel_left₀ hα_pos.ne']
      have hrhs_vec : ((α : ℝ) : 𝕜) • (u - b.proj B u + b.indicatorSum ε F) =
          b.levelTruncation α (x - b.partialSum k x) F := by
        have hsc : ((α : ℝ) : 𝕜) • (u - b.proj B u + b.indicatorSum ε F) =
            (w - b.proj B w) + ((α : ℝ) : 𝕜) • b.indicatorSum ε F := by
          dsimp only [u]; rw [b.proj_smul, ← smul_sub, smul_add, smul_inv_smul₀ hα_ne]
        rw [hsc]
        refine eq_of_coord_eq b fun i ↦ ?_
        rw [map_add, hcwB i, map_smul, coord_ind, smul_eq_mul, b.coord_levelTruncation]
        have hcy : b.coord i (x - b.partialSum k x) = if i ∈ R then 0 else b.coord i x := by
          rw [map_sub, coord_pSum]; simp only [R, Finset.mem_range]; split_ifs <;> simp
        by_cases hiA : i ∈ A <;> by_cases hiR : i ∈ R
        · simp [F, hiA, hiR, hcy]
        · simp [F, hiA, hiR, hcy, ε]
        · simp [F, hiA, hiR, hcy]
        · simp [F, hiA, hiR, hcy]
      have hrhs : α * (C_pl * ‖u - b.proj B u + b.indicatorSum ε F‖) =
          C_pl * ‖b.levelTruncation α (x - b.partialSum k x) F‖ := by
        rw [← hrhs_vec, norm_smul, RCLike.norm_ofReal, abs_of_pos hα_pos]; ring
      rw [hlhs, hrhs] at hmul
      have htrunc : ‖b.levelTruncation α (x - b.partialSum k x) F‖ ≤
          C_l * ‖x - b.partialSum k x‖ :=
        hq.norm_levelTruncation_le_of_normed hα_nn (x - b.partialSum k x)
          (fun n hn ↦ by
            rw [map_sub, coord_pSum, ite_eq_right
              (mt Finset.mem_range.mpr (Finset.mem_sdiff.mp hn).2), sub_zero]
            exact Finset.inf'_le (fun j ↦ ‖b.coord j x‖) (Finset.mem_sdiff.mp hn).1)
          (fun j hj ↦ by
            rw [map_sub, coord_pSum]
            split_ifs with hj_lt
            · rw [sub_self, norm_zero]; exact hα_nn
            · rw [sub_zero]
              exact hα_out j fun hjA ↦
                hj (Finset.mem_sdiff.mpr ⟨hjA, mt Finset.mem_range.mp hj_lt⟩))
      exact (hmul.trans (mul_le_mul_of_nonneg_left htrunc hpslc.1.le)).trans_eq (by ring)
  · have hm0 : m = 0 := by rw [← hAc, Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.card_empty]
    have hk0 : k = 0 := Nat.le_zero.mp (hm0 ▸ hkm)
    rw [Finset.not_nonempty_iff_eq_empty.mp hAne, hk0, b.proj_empty, b.partialSum_zero, sub_zero]
    exact le_mul_of_one_le_left (norm_nonneg x) hprod1

/-- **Isometric (`C = 1`) Strong Partially Greedy Characterization**:
`b` is `1`-strong partially greedy if and only if `b` is `1`-PSLC. -/
theorem isStrongPartiallyGreedyWith_one_iff (b : MarkushevichBasis 𝕜 X) :
    b.IsStrongPartiallyGreedyWith 1 ↔ b.IsPartiallySymmetricForLargestCoeffsWith 1 := by
  refine ⟨fun h ↦ h.isQuasiGreedyWith_and_isPartiallySymmetricForLargestCoeffsWith.2,
    fun hpslc ↦ ?_⟩
  have hq : b.IsQuasiGreedyWith 1 :=
    b.isQuasiGreedyWith_one_of_norm_le_norm_add_basis fun x j hx _ hj ↦ by
      have hstep := hpslc.2 x ∅ {j} (fun _ ↦ 1) (fun _ ↦ 1) hx (by simp) (by simp) (by simp)
        (by simp [hj]) (isUnitSign_const_one.isUnitSignOn ∅)
        (isUnitSign_const_one.isUnitSignOn {j})
      simpa only [b.indicatorSum_empty, add_zero, one_mul, b.indicatorSum_def,
        Finset.sum_singleton, one_smul] using hstep
  simpa only [one_mul] using
    hq.isStrongPartiallyGreedyWith_of_isPartiallySymmetricForLargestCoeffsWith hpslc

/-- Quantitative PSLC bound from quasi-greediness and super-conservativeness in a normed space:
if `b` is `C_l`-quasi-greedy and `C_sc`-super-conservative, then `b` is
`(C_l + C_sc * (1 + C_l))`-PSLC. -/
theorem IsQuasiGreedyWith.isPartiallySymmetricForLargestCoeffsWith_of_isSuperConservativeWith
    {b : MarkushevichBasis 𝕜 X} {C_l C_sc : ℝ}
    (hq : b.IsQuasiGreedyWith C_l) (hsc : b.IsSuperConservativeWith C_sc) :
    b.IsPartiallySymmetricForLargestCoeffsWith (C_l + C_sc * (1 + C_l)) := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hCl0 : 0 < C_l := ((b.isQuasiGreedyWith_iff C_l).mp hq).1
  obtain ⟨hCsc0, hsc_le⟩ := (b.isSuperConservativeWith_iff C_sc).mp hsc
  refine ⟨by positivity, fun x A B ε δ hx hAB _ hlt hdisj hε hδ ↦ ?_⟩
  let y : X := x + b.indicatorSum δ B
  obtain ⟨hBg, hyB⟩ := isGreedySet_add_indicatorSum hx hdisj hδ
  have hx_le : ‖x‖ ≤ C_l * ‖y‖ := hyB ▸ hq.norm_sub_proj_le hX y hBg
  have hB_le : ‖b.indicatorSum δ B‖ ≤ (1 + C_l) * ‖y‖ := by
    have heq : b.indicatorSum δ B = y - x := eq_sub_of_add_eq' rfl
    rw [heq]
    linarith [norm_sub_le y x]
  have hA_le : ‖b.indicatorSum ε A‖ ≤ C_sc * ((1 + C_l) * ‖y‖) :=
    (hsc_le A B ε δ hAB hlt hε hδ).trans (mul_le_mul_of_nonneg_left hB_le hCsc0.le)
  calc ‖x + b.indicatorSum ε A‖ ≤ ‖x‖ + ‖b.indicatorSum ε A‖ := norm_add_le _ _
    _ ≤ C_l * ‖y‖ + C_sc * ((1 + C_l) * ‖y‖) := add_le_add hx_le hA_le
    _ = (C_l + C_sc * (1 + C_l)) * ‖y‖ := by ring

/-- **Berná and Berasategui–Berná–Lassalle Four-Way Characterization**:
for any semi-normalized Markushevich basis `b` of a normed space, strong partial greediness,
quasi-greediness with `PSLC`, quasi-greediness with super-conservativeness, and quasi-greediness
with conservativeness are all equivalent. -/
theorem isStrongPartiallyGreedy_tfae (b : MarkushevichBasis 𝕜 X) :
    List.TFAE
      [b.IsStrongPartiallyGreedy,
       b.IsQuasiGreedy ∧ b.IsPartiallySymmetricForLargestCoeffs,
       b.IsQuasiGreedy ∧ b.IsSuperConservative,
       b.IsQuasiGreedy ∧ b.IsConservative] := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  tfae_have 1 → 2 := fun ⟨C, hC⟩ ↦
    let h := hC.isQuasiGreedyWith_and_isPartiallySymmetricForLargestCoeffsWith
    ⟨b.isQuasiGreedy_iff.mpr ⟨C, h.1⟩, ⟨C, h.2⟩⟩
  tfae_have 2 → 3 := fun ⟨hq, C, hpslc⟩ ↦
    ⟨hq, b.isSuperConservative_iff.mpr ⟨C, hpslc.isSuperConservativeWith⟩⟩
  tfae_have 3 → 4 := by
    rintro ⟨hq, hsc⟩
    obtain ⟨C, hscc⟩ := b.isSuperConservative_iff.mp hsc
    exact ⟨hq, b.isConservative_iff.mpr ⟨C, hscc.isConservativeWith⟩⟩
  tfae_have 4 → 3 := fun ⟨hq, hc⟩ ↦
    ⟨hq, (b.isConservative_iff_isSuperConservative_of_isQuasiGreedy hX hq).mp hc⟩
  tfae_have 3 → 2 := by
    rintro ⟨hq, hsc⟩
    obtain ⟨C_l, hql⟩ := b.isQuasiGreedy_iff.mp hq
    obtain ⟨C_sc, hscc⟩ := b.isSuperConservative_iff.mp hsc
    exact ⟨hq, ⟨_, hql.isPartiallySymmetricForLargestCoeffsWith_of_isSuperConservativeWith hscc⟩⟩
  tfae_have 2 → 1 := by
    rintro ⟨hq, C_pl, hpslc⟩
    obtain ⟨C_l, hql⟩ := b.isQuasiGreedy_iff.mp hq
    exact ⟨_, hql.isStrongPartiallyGreedyWith_of_isPartiallySymmetricForLargestCoeffsWith hpslc⟩
  tfae_finish

/-- For any Schauder basis of a normed space, strong partial greediness is equivalent to partial
greediness. -/
theorem IsSchauder.isStrongPartiallyGreedy_iff_isPartiallyGreedy
    {b : MarkushevichBasis 𝕜 X} (hS : b.IsSchauder) :
    b.IsStrongPartiallyGreedy ↔ b.IsPartiallyGreedy :=
  ((b.isStrongPartiallyGreedy_tfae).out 1 3).trans
    (hS.isPartiallyGreedy_iff (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X)).symm

end Characterizations

end MarkushevichBasis

end GreedyBasis

/-! ### Section 4: Concrete witnesses on `C₀(ℕ, ℝ)` -/

namespace ZeroAtInftyContinuousMap

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical basis is `1`-strong partially greedy. -/
theorem markushevichBasis_isStrongPartiallyGreedyWith_one :
    markushevichBasis.IsStrongPartiallyGreedyWith 1 :=
  markushevichBasis_isGreedyWith_one.isStrongPartiallyGreedyWith

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical basis is `1`-PSLC. -/
theorem markushevichBasis_isPartiallySymmetricForLargestCoeffsWith_one :
    markushevichBasis.IsPartiallySymmetricForLargestCoeffsWith 1 :=
  (markushevichBasis.isStrongPartiallyGreedyWith_one_iff).mp
    markushevichBasis_isStrongPartiallyGreedyWith_one

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical basis is `1`-super-reverse conservative. -/
theorem markushevichBasis_isSuperReverseConservativeWith_one :
    markushevichBasis.IsSuperReverseConservativeWith 1 :=
  markushevichBasis_isSuperDemocraticWith_one.isSuperReverseConservativeWith

/-- Negative witness: `C₀(ℕ, ℝ)`'s canonical basis is not `(1 / 2)`-strong partially greedy. -/
theorem not_markushevichBasis_isStrongPartiallyGreedyWith_half :
    ¬ markushevichBasis.IsStrongPartiallyGreedyWith (1 / 2) :=
  fun h ↦ by linarith [h.one_le]

end ZeroAtInftyContinuousMap
