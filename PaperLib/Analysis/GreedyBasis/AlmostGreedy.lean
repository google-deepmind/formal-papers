module

public import PaperLib.Analysis.GreedyBasis.StrongPartiallyGreedy
public import PaperLib.Analysis.GreedyBasis.SequenceCompletion

/-!
# Almost Greedy Bases, Lattice Unconditionality, and Symmetry Characterizations

Develops intrinsic properties of semi-normalized Markushevich bases, the best `m`-term projection
error `projSigmaError` (`σ̃_m(x)`), lattice unconditionality and the Albiac–Wojtaszczyk same-sign
lemma, almost greedy and equal-democratic bases, symmetry for largest coefficients (`SLC`),
bounded-gap quasi-greediness, and the characterizations of Dilworth–Kalton–Kutzarova–Temlyakov,
Dilworth–Kalton–Odell–Schlumprecht–Zsak, and Albiac–Ansorena in normed spaces over `𝕜 ∈ {ℝ, ℂ}`,
with concrete witnesses on `C₀(ℕ, ℝ)` and `SchreierSpace 𝕜`.

## Main declarations

- In `GreedyBasis.MarkushevichBasis`:
  - `linearIndependent_basis`, `not_finiteDimensional_of_basis`, `coord_unique`
  - `projSigmaError`, `projSigmaError_eq_sInf_card_le`, `projSigmaError_antitone`,
    `projSigmaError_le_partialSigmaError`, `IsUnconditionalWith.projSigmaError_le_mul_sigmaError`
  - `IsLatticeUnconditionalWith`, `IsLatticeUnconditional`,
    `IsLatticeUnconditionalWith.norm_sum_le_mul_norm`,
    `IsUnconditionalWith.norm_sum_le_of_same_unitSign`,
    `IsUnconditionalWith.isLatticeUnconditionalWith_two_mul`,
    `IsUnconditionalWith.isLatticeUnconditionalWith_four_mul`
  - `IsAlmostGreedyWith`, `IsAlmostGreedy`, `IsEqualDemocraticWith`, `IsEqualDemocratic`,
    `isEqualDemocratic_iff_isDemocratic_of_isQuasiGreedy`,
    `IsSymmetricForLargestCoeffsWith`, `IsSymmetricForLargestCoeffs`,
    `isSymmetricForLargestCoeffsWith_iff_card_le`, `isSymmetricForLargestCoeffsWith_iff_proj`
  - `isQuasiGreedy_of_bounded_gap`, `isQuasiGreedy_of_gammaError_ceil_mul_le`,
    `IsGreedyWith.isUnconditionalWith_and_isSymmetricForLargestCoeffsWith`,
    `IsUnconditionalWith.isGreedyWith_of_isSymmetricForLargestCoeffsWith`, `isGreedyWith_one_iff`,
    `IsAlmostGreedyWith.isQuasiGreedyWith_and_isSymmetricForLargestCoeffsWith`,
    `IsQuasiGreedyWith.isAlmostGreedyWith_of_isSymmetricForLargestCoeffsWith`,
    `isAlmostGreedyWith_one_iff`, `isAlmostGreedy_tfae`
- Witnesses: `ZeroAtInftyContinuousMap.markushevichBasis_isAlmostGreedyWith_one`,
  `ZeroAtInftyContinuousMap.markushevichBasis_isSymmetricForLargestCoeffsWith_one`,
  `GreedyBasis.schreier_isAlmostGreedy`, `GreedyBasis.not_schreier_isAlmostGreedyWith_one`

## References

* Hung Viet Chu, *Performance of the Thresholding Greedy Algorithm with Larger Greedy Sums*,
  arXiv:2205.00268 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Set
open scoped Topology ZeroAtInfty

namespace GreedyBasis
namespace MarkushevichBasis

private lemma exists_ico_disjoint (F : Finset ℕ) (k N₀ : ℕ) :
    ∃ D : Finset ℕ, D.card = k ∧ Disjoint F D ∧ ∀ n ∈ D, N₀ ≤ n := by
  let N : ℕ := max N₀ (F.sup id + 1)
  exact ⟨Finset.Ico N (N + k), by simp,
    Finset.disjoint_left.mpr fun a ha hI ↦ Nat.not_le_of_lt
      ((Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)).trans_le (le_max_right _ _))
      (Finset.mem_Ico.mp hI).1,
    fun _ hn ↦ (le_max_left _ _).trans (Finset.mem_Ico.mp hn).1⟩

/-! ### Section 1: Intrinsic structural properties and projection error -/

section QuasiNormed

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X] (b : MarkushevichBasis 𝕜 X)

private lemma forall_of_span_range {P : X → Prop} (hclosed : IsClosed {x : X | P x})
    (hspan : ∀ (F : Finset ℕ) (c : ℕ → 𝕜), P (∑ n ∈ F, c n • b n)) (x : X) : P x := by
  refine closure_minimal (fun y hy ↦ ?_) hclosed (b.dense_span x)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy
  obtain ⟨f, rfl⟩ := hy; rw [Finsupp.sum]; exact hspan f.support f

/-- The basis vectors of any Markushevich basis are linearly independent over `𝕜`. -/
theorem linearIndependent_basis : LinearIndependent 𝕜 (b : ℕ → X) := by
  rw [linearIndependent_iff']; intro s g hsum i hi
  have heval := congrArg (b.coord i) hsum
  rwa [b.coord_sum, ite_eq_left hi, map_zero] at heval

include b in
/-- Any module admitting a Markushevich basis indexed by `ℕ` is infinite-dimensional over `𝕜`. -/
theorem not_finiteDimensional_of_basis : ¬ FiniteDimensional 𝕜 X := by
  intro hfd
  let N : ℕ := Module.finrank 𝕜 X + 1
  have hle :=
    (b.linearIndependent_basis.comp (Fin.val : Fin N → ℕ) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

/-- Uniqueness of biorthogonal functionals: any sequence `g : ℕ → (X →L[𝕜] 𝕜)` of continuous
linear functionals satisfying `g i (b j) = δ_{i,j}` for all `i, j : ℕ` coincides with `b.coord`. -/
theorem coord_unique {g : ℕ → (X →L[𝕜] 𝕜)}
    (hg : ∀ i j : ℕ, g i (b j) = if i = j then 1 else 0) : g = b.coord := by
  ext i x
  refine b.forall_of_span_range (isClosed_eq (g i).continuous (b.coord i).continuous)
    (fun F c ↦ ?_) x
  change g i (∑ n ∈ F, c n • b n) = b.coord i (∑ n ∈ F, c n • b n)
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, hg i j, b.biorthogonal i j]

/-- Best `m`-term projection approximation error
`σ̃_m(x) = inf {‖x - P_A(x)‖ : A ⊆ ℕ, |A| = m}`. -/
noncomputable def projSigmaError (m : ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ r = ‖x - b.proj A x‖}

theorem projSigmaError_def (m : ℕ) (x : X) :
    b.projSigmaError m x = sInf {r : ℝ | ∃ A : Finset ℕ, A.card = m ∧ r = ‖x - b.proj A x‖} :=
  (rfl)

@[simp, grind =] theorem projSigmaError_zero (x : X) : b.projSigmaError 0 x = ‖x‖ := by
  rw [projSigmaError_def, show {r : ℝ | ∃ A : Finset ℕ, A.card = 0 ∧ r = ‖x - b.proj A x‖} =
      {‖x‖} by ext r; simp]
  exact csInf_singleton ‖x‖

/-- `projSigmaError m x` is nonnegative in any quasi-normed space. -/
theorem projSigmaError_nonneg {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : 0 ≤ b.projSigmaError m x :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _

/-- Upper bound `σ̃_m(x) ≤ ‖x - P_A(x)‖` whenever `A.card = m` in a quasi-normed space. -/
theorem projSigmaError_le_norm_sub_proj {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {A : Finset ℕ} {m : ℕ} (hcard : A.card = m) (x : X) :
    b.projSigmaError m x ≤ ‖x - b.proj A x‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩ ⟨A, hcard, rfl⟩

/-- Best `m`-term approximation error `σ_m(x)` is dominated by `projSigmaError m x`. -/
theorem sigmaError_le_projSigmaError {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : b.sigmaError m x ≤ b.projSigmaError m x := by
  rw [projSigmaError_def]
  exact le_csInf ⟨‖x - b.proj (Finset.range m) x‖, Finset.range m, Finset.card_range m, rfl⟩
    fun _ ⟨A, hAc, hr⟩ ↦ hr ▸ (b.sigmaError_le_distToSpan hX hAc x).trans
      (b.distToSpan_le_norm_sub_proj hX A x)

/-- `projSigmaError m x` is bounded above by the `m`-th greedy error `gammaError m x`. -/
theorem projSigmaError_le_gammaError {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (m : ℕ) (x : X) : b.projSigmaError m x ≤ b.gammaError m x := by
  obtain ⟨A, hAc, hAg⟩ := b.exists_isGreedySet_card hX m x
  exact (b.projSigmaError_le_norm_sub_proj hX hAc x).trans
    (b.gammaError_def m x ▸ le_csSup (b.bddAbove_gammaError_set hX m x) ⟨A, hAc, hAg, rfl⟩)

end QuasiNormed

/-! ### Section 2: Normed-space projection error and lattice unconditionality -/

section NormedCore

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

private lemma le_gammaError (b : MarkushevichBasis 𝕜 X) {m : ℕ} {x : X} {A : Finset ℕ}
    (hAc : A.card = m) (hAg : b.IsGreedySet x A) : ‖x - b.proj A x‖ ≤ b.gammaError m x :=
  b.gammaError_def m x ▸ le_csSup
    (b.bddAbove_gammaError_set (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X) m x)
    ⟨A, hAc, hAg, rfl⟩

private lemma gammaError_le_of (b : MarkushevichBasis 𝕜 X) {m : ℕ} {x : X} {M : ℝ}
    (h : ∀ A : Finset ℕ, A.card = m → b.IsGreedySet x A → ‖x - b.proj A x‖ ≤ M) :
    b.gammaError m x ≤ M := by
  obtain ⟨A₀, hA₀c, hA₀g⟩ :=
    b.exists_isGreedySet_card (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X) m x
  rw [b.gammaError_def]
  exact csSup_le ⟨_, A₀, hA₀c, hA₀g, rfl⟩ fun _ ⟨A, hAc, hAg, hr⟩ ↦ hr ▸ h A hAc hAg

private lemma le_mul_sigmaError (b : MarkushevichBasis 𝕜 X) {C : ℝ} (hC : 0 < C) {m : ℕ} {x : X}
    {lhs : ℝ} (h : ∀ (B : Finset ℕ) (c : ℕ → 𝕜), B.card = m → lhs ≤ C * ‖x - ∑ n ∈ B, c n • b n‖) :
    lhs ≤ C * b.sigmaError m x := by
  rw [← div_le_iff₀' hC, b.sigmaError_def]
  exact le_csInf ⟨‖x‖, Finset.range m, fun _ ↦ 0, Finset.card_range m, by simp⟩
    fun _ ⟨B, c, hBc, hr⟩ ↦ hr ▸ (div_le_iff₀' hC).mpr (h B c hBc)

private lemma sigmaError_le (b : MarkushevichBasis 𝕜 X) {m : ℕ} {x : X} (A : Finset ℕ)
    (c : ℕ → 𝕜) (hAc : A.card = m) : b.sigmaError m x ≤ ‖x - ∑ n ∈ A, c n • b n‖ :=
  b.sigmaError_def m x ▸ csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨A, c, hAc, rfl⟩

/-- Upper bound `σ̃_m(x) ≤ ‖x - P_A(x)‖` for every finite set `A` with `A.card ≤ m` in a normed
space, obtained by padding `A` with `m - A.card` large indices where `coord n x` is small. -/
theorem projSigmaError_le_norm_sub_proj_of_card_le (b : MarkushevichBasis 𝕜 X)
    {A : Finset ℕ} {m : ℕ} (hAm : A.card ≤ m) (x : X) :
    b.projSigmaError m x ≤ ‖x - b.proj A x‖ := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  rcases eq_or_lt_of_le hAm with hEq | hlt
  · exact b.projSigmaError_le_norm_sub_proj hX hEq x
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set k : ℕ := m - A.card
    have hk_pos : 0 < k := Nat.sub_pos_of_lt hlt
    obtain ⟨c₁, c₂, hc₁, hbn, _⟩ := b.seminormalized
    have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
    have hδ : 0 < ε / ((k : ℝ) * c₂) := div_pos hε (mul_pos (Nat.cast_pos.mpr hk_pos) hc₂)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (b.tendsto_coord_zero hX x) _ hδ
    obtain ⟨E, hEc, hAE, hEN₀⟩ := exists_ico_disjoint A k N₀
    have hcard : (A ∪ E).card = m := by rw [Finset.card_union_of_disjoint hAE, hEc]; omega
    have hE_norm : ‖b.proj E x‖ ≤ ε := by
      rw [b.proj_def]
      have hsum_le : ∑ n ∈ E, ‖b.coord n x • b n‖ ≤ ∑ _n ∈ E, (ε / ((k : ℝ) * c₂)) * c₂ :=
        Finset.sum_le_sum fun n hn ↦ by
          have hlt_n := hN₀ n (hEN₀ n hn); rw [dist_zero_right] at hlt_n; rw [norm_smul]
          exact mul_le_mul hlt_n.le (hbn n).2 (norm_nonneg _) hδ.le
      exact (norm_sum_le E _).trans (hsum_le.trans_eq <| by
        rw [Finset.sum_const, hEc, nsmul_eq_mul]
        have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
        field_simp [hk_ne, hc₂.ne'])
    have hpU : b.proj (A ∪ E) x = b.proj A x + b.proj E x := by
      rw [b.proj_def, b.proj_def, b.proj_def, Finset.sum_union hAE]
    exact (b.projSigmaError_le_norm_sub_proj hX hcard x).trans
      ((by rw [hpU, sub_sub] : ‖x - b.proj (A ∪ E) x‖ = ‖(x - b.proj A x) - b.proj E x‖).trans_le
        ((norm_sub_le _ _).trans (add_le_add_right hE_norm _)))

/-- In any normed space, `projSigmaError m x` equals `inf {‖x - P_A(x)‖ : A.card ≤ m}`. -/
theorem projSigmaError_eq_sInf_card_le (b : MarkushevichBasis 𝕜 X) (m : ℕ) (x : X) :
    b.projSigmaError m x = sInf {r : ℝ | ∃ A : Finset ℕ, A.card ≤ m ∧ r = ‖x - b.proj A x‖} :=
  le_antisymm
    (le_csInf ⟨‖x‖, ∅, Nat.zero_le m, by simp⟩ fun _ ⟨A, hAm, hr⟩ ↦
      hr ▸ b.projSigmaError_le_norm_sub_proj_of_card_le hAm x)
    (b.projSigmaError_def m x ▸ csInf_le_csInf ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
      ⟨‖x - b.proj (Finset.range m) x‖, Finset.range m, Finset.card_range m, rfl⟩
      fun _ ⟨A, hAc, hr⟩ ↦ ⟨A, hAc.le, hr⟩)

/-- In any normed space, `m ↦ projSigmaError m x` is antitone. -/
theorem projSigmaError_antitone (b : MarkushevichBasis 𝕜 X) (x : X) :
    Antitone (fun m ↦ b.projSigmaError m x) := fun m₁ m₂ hle ↦ by
  change b.projSigmaError m₂ x ≤ b.projSigmaError m₁ x; rw [b.projSigmaError_def m₁ x]
  exact le_csInf ⟨‖x - b.proj (Finset.range m₁) x‖, Finset.range m₁, Finset.card_range m₁, rfl⟩
    fun _ ⟨A, hAc, hr⟩ ↦ hr ▸ b.projSigmaError_le_norm_sub_proj_of_card_le (hAc.le.trans hle) x

/-- In any normed space, `projSigmaError m x` is bounded above by `partialSigmaError m x`. -/
theorem projSigmaError_le_partialSigmaError (b : MarkushevichBasis 𝕜 X) (m : ℕ) (x : X) :
    b.projSigmaError m x ≤ b.partialSigmaError m x := by
  rw [b.partialSigmaError_def]
  refine le_csInf ⟨‖x‖, 0, Nat.zero_le m, by simp⟩ fun _ ⟨k, hkm, hr⟩ ↦ ?_
  rw [hr, b.partialSum_def, ← b.proj_def]
  exact b.projSigmaError_le_norm_sub_proj_of_card_le ((Finset.card_range k).trans_le hkm) x

/-- In any normed space, `projSigmaError m x ≤ ‖x‖`. -/
theorem projSigmaError_le_norm (b : MarkushevichBasis 𝕜 X) (m : ℕ) (x : X) :
    b.projSigmaError m x ≤ ‖x‖ :=
  (b.projSigmaError_le_partialSigmaError m x).trans
    (b.partialSigmaError_le_norm (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X) m x)

/-- For a `K_s`-unconditional basis of a normed space,
`projSigmaError m x ≤ (1 + K_s) * sigmaError m x`. -/
theorem IsUnconditionalWith.projSigmaError_le_mul_sigmaError {b : MarkushevichBasis 𝕜 X}
    {K_s : ℝ} (hu : b.IsUnconditionalWith K_s) (m : ℕ) (x : X) :
    b.projSigmaError m x ≤ (1 + K_s) * b.sigmaError m x := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  obtain ⟨hKs0, hKs⟩ := (b.isUnconditionalWith_iff K_s).mp hu
  refine le_mul_sigmaError b (by linarith) fun A c hAc ↦ ?_
  set z : X := ∑ n ∈ A, c n • b n
  have hid : x - b.proj A x = (x - z) - b.proj A (x - z) := eq_of_coord_eq b fun i ↦ by
    rw [map_sub, map_sub, coord_proj, coord_proj, map_sub, b.coord_sum]
    by_cases hi : i ∈ A <;> simp [hi]
  exact (b.projSigmaError_le_norm_sub_proj hX hAc x).trans
    ((hid ▸ norm_sub_le (x - z) (b.proj A (x - z))).trans
      ((add_le_add_right (hKs A (x - z)) _).trans_eq (by ring)))

/-- `b` is `K_u`-lattice unconditional if `0 < K_u` and
`‖∑ n < N, a_n • b_n‖ ≤ K_u * ‖∑ n < N, d_n • b_n‖` whenever `‖a_n‖ ≤ ‖d_n‖` for all `n < N`. -/
def IsLatticeUnconditionalWith (b : MarkushevichBasis 𝕜 X) (K_u : ℝ) : Prop :=
  0 < K_u ∧ ∀ (N : ℕ) (a d : ℕ → 𝕜), (∀ n < N, ‖a n‖ ≤ ‖d n‖) →
    ‖∑ n ∈ Finset.range N, a n • b n‖ ≤ K_u * ‖∑ n ∈ Finset.range N, d n • b n‖

@[simp, grind =] theorem isLatticeUnconditionalWith_iff (b : MarkushevichBasis 𝕜 X) (K_u : ℝ) :
    b.IsLatticeUnconditionalWith K_u ↔
      0 < K_u ∧ ∀ (N : ℕ) (a d : ℕ → 𝕜), (∀ n < N, ‖a n‖ ≤ ‖d n‖) →
        ‖∑ n ∈ Finset.range N, a n • b n‖ ≤ K_u * ‖∑ n ∈ Finset.range N, d n • b n‖ := Iff.rfl

/-- `b` is lattice unconditional if it is `K_u`-lattice unconditional for some `K_u > 0`. -/
def IsLatticeUnconditional (b : MarkushevichBasis 𝕜 X) : Prop :=
  ∃ K_u : ℝ, b.IsLatticeUnconditionalWith K_u

@[simp, grind =] theorem isLatticeUnconditional_iff (b : MarkushevichBasis 𝕜 X) :
    b.IsLatticeUnconditional ↔ ∃ K_u : ℝ, b.IsLatticeUnconditionalWith K_u := Iff.rfl

/-- Equivalence of `K_u`-lattice unconditionality on `Finset.range N` with arbitrary finite sets. -/
theorem isLatticeUnconditionalWith_iff_finset (b : MarkushevichBasis 𝕜 X) (K_u : ℝ) :
    b.IsLatticeUnconditionalWith K_u ↔
      0 < K_u ∧ ∀ (A : Finset ℕ) (a d : ℕ → 𝕜), (∀ n ∈ A, ‖a n‖ ≤ ‖d n‖) →
        ‖∑ n ∈ A, a n • b n‖ ≤ K_u * ‖∑ n ∈ A, d n • b n‖ := by
  classical
  refine ⟨fun ⟨hKu0, hrange⟩ ↦ ⟨hKu0, fun A a d hle ↦ ?_⟩,
    fun ⟨hKu0, hfin⟩ ↦ ⟨hKu0, fun N a d hle ↦
      hfin (Finset.range N) a d fun n hn ↦ hle n (Finset.mem_range.mp hn)⟩⟩
  let N : ℕ := A.sup id + 1
  have hsub : A ⊆ Finset.range N := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hsum : ∀ c : ℕ → 𝕜, ∑ n ∈ Finset.range N, (if n ∈ A then c n else 0) • b n =
      ∑ n ∈ A, c n • b n := fun c ↦ by
    simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  rw [← hsum a, ← hsum d]
  exact hrange N _ _ fun n _ ↦ by
    split_ifs with hn
    · exact hle n hn
    · exact le_rfl

/-- If `b` is `K_u`-lattice unconditional, then `‖∑ n ∈ A, c n • b n‖ ≤ K_u * ‖x‖` whenever
`‖c n‖ ≤ ‖coord n x‖` for all `n ∈ A`. -/
theorem IsLatticeUnconditionalWith.norm_sum_le_mul_norm {b : MarkushevichBasis 𝕜 X} {K_u : ℝ}
    (h : b.IsLatticeUnconditionalWith K_u) (x : X) (A : Finset ℕ) (c : ℕ → 𝕜)
    (hc : ∀ n ∈ A, ‖c n‖ ≤ ‖b.coord n x‖) :
    ‖∑ n ∈ A, c n • b n‖ ≤ K_u * ‖x‖ := by
  classical
  obtain ⟨_, hfin⟩ := (b.isLatticeUnconditionalWith_iff_finset K_u).mp h
  let u : ℕ → 𝕜 := fun n ↦ if b.coord n x = 0 then 0 else c n * (b.coord n x)⁻¹
  have hu_le : ∀ n ∈ A, ‖u n‖ ≤ 1 := fun n hn ↦ by
    dsimp only [u]; split_ifs with hz
    · rw [norm_zero]; exact zero_le_one
    · rw [norm_mul, norm_inv]
      exact (mul_inv_le_iff₀ (norm_pos_iff.mpr hz)).mpr (by simpa only [one_mul] using hc n hn)
  have hu_mul : ∀ n ∈ A, u n * b.coord n x = c n := fun n hn ↦ by
    dsimp only [u]; split_ifs with hz
    · rw [zero_mul]; exact (norm_le_zero_iff.mp ((hc n hn).trans_eq (by rw [hz, norm_zero]))).symm
    · rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
  let L : X →L[𝕜] X := ∑ n ∈ A, (b.coord n).smulRight (u n • b n)
  have hLx : L x = ∑ n ∈ A, c n • b n := by
    simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [smul_smul, mul_comm (b.coord n x), hu_mul n hn]
  rw [← hLx]
  refine b.forall_of_span_range
    (isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)) (fun F g ↦ ?_) x
  let S : Finset ℕ := A ∪ F
  let y : X := ∑ n ∈ F, g n • b n
  have hLy : L y = ∑ n ∈ S, (if n ∈ A then u n * b.coord n y else 0) • b n := by
    simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply]
    rw [Finset.sum_congr rfl fun n (_ : n ∈ A) ↦ by rw [smul_smul, mul_comm]]
    simp only [ite_smul, zero_smul, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr Finset.subset_union_left, S]
  have hy_eq : y = ∑ n ∈ S, b.coord n y • b n := by
    have h1 : ∀ n ∈ S, b.coord n y • b n = if n ∈ F then g n • b n else 0 := fun n _ ↦ by
      dsimp only [y]; rw [b.coord_sum]; split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr Finset.subset_union_right]
  change ‖L y‖ ≤ K_u * ‖y‖
  rw [hLy]; conv_rhs => rw [hy_eq]
  refine hfin S _ _ fun n _ ↦ ?_
  split_ifs with hnA
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hu_le n hnA) (norm_nonneg _)).trans_eq (one_mul _)
  · rw [norm_zero]; exact norm_nonneg _

/-- Every `K_u`-lattice unconditional basis is `K_u`-unconditional. -/
theorem IsLatticeUnconditionalWith.isUnconditionalWith {b : MarkushevichBasis 𝕜 X} {K_u : ℝ}
    (h : b.IsLatticeUnconditionalWith K_u) : b.IsUnconditionalWith K_u :=
  (b.isUnconditionalWith_iff K_u).mpr
    ⟨h.1, fun A x ↦ b.proj_def A x ▸ h.norm_sum_le_mul_norm x A _ fun _ _ ↦ le_rfl⟩

/-- Any lattice unconditionality constant satisfies `1 ≤ K_u`. -/
theorem IsLatticeUnconditionalWith.one_le {b : MarkushevichBasis 𝕜 X} {K_u : ℝ}
    (h : b.IsLatticeUnconditionalWith K_u) : 1 ≤ K_u :=
  h.isUnconditionalWith.isSchauderWith.one_le

/-- **Albiac–Wojtaszczyk same-sign lemma**: if `b` is `K_s`-unconditional in a normed space and
`a, d : ℕ → 𝕜` satisfy `‖a n‖ ≤ ‖d n‖` and `unitSign (a n) = unitSign (d n)` whenever
`a n * d n ≠ 0` on `A`, then `‖∑ n ∈ A, a n • b n‖ ≤ K_s * ‖∑ n ∈ A, d n • b n‖`. -/
theorem IsUnconditionalWith.norm_sum_le_of_same_unitSign {b : MarkushevichBasis 𝕜 X} {K_s : ℝ}
    (hu : b.IsUnconditionalWith K_s) (A : Finset ℕ) (a d : ℕ → 𝕜)
    (hle : ∀ n ∈ A, ‖a n‖ ≤ ‖d n‖)
    (hsign : ∀ n ∈ A, a n * d n ≠ 0 → unitSign (a n) = unitSign (d n)) :
    ‖∑ n ∈ A, a n • b n‖ ≤ K_s * ‖∑ n ∈ A, d n • b n‖ := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hp : NormedSpace.IsPSubadditiveNorm X 1 :=
    (NormedSpace.isPSubadditiveNorm_iff X 1).mpr
      ⟨one_pos, le_rfl, norm_nonneg, fun x y ↦ by simpa only [Real.rpow_one] using norm_add_le x y⟩
  obtain ⟨_, hKs⟩ := (b.isUnconditionalWith_iff K_s).mp hu
  set z : X := ∑ n ∈ A, d n • b n
  have hsub : ∀ F ⊆ A, ‖∑ n ∈ F, d n • b n‖ ≤ K_s * ‖z‖ := fun F hFA ↦ by
    have hpFz : b.proj F z = ∑ n ∈ F, d n • b n := b.proj_def F z ▸
      Finset.sum_congr rfl fun n hn ↦ by dsimp only [z]; rw [b.coord_sum, ite_eq_left (hFA hn)]
    exact hpFz ▸ hKs F z
  let t : ℕ → ℝ := fun n ↦ if d n = 0 then 0 else ‖a n‖ / ‖d n‖
  have ht : ∀ n ∈ A, 0 ≤ t n ∧ t n ≤ 1 := fun n hn ↦ by
    dsimp only [t]; split_ifs with hd0
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg (norm_nonneg _) (norm_nonneg _),
        (div_le_one (norm_pos_iff.mpr hd0)).mpr (hle n hn)⟩
  have hrew : ∑ n ∈ A, a n • b n = ∑ n ∈ A, (t n : 𝕜) • (d n • b n) :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [smul_smul]; congr 1; dsimp only [t]; split_ifs with hd0
      · rw [RCLike.ofReal_zero, zero_mul]
        exact norm_le_zero_iff.mp ((hle n hn).trans_eq (by rw [hd0, norm_zero]))
      · by_cases ha0 : a n = 0
        · simp [ha0]
        · have heq_s := hsign n hn (mul_ne_zero ha0 hd0)
          have hdn : ((‖d n‖ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd0)
          calc a n = ((‖a n‖ : ℝ) : 𝕜) * unitSign (d n) := by
                rw [← heq_s, norm_mul_unitSign]
            _ = ((‖a n‖ : ℝ) : 𝕜) * (((‖d n‖ : ℝ) : 𝕜)⁻¹ * d n) := by
                rw [← inv_mul_cancel_left₀ hdn (unitSign (d n)),
                  mul_comm ((‖d n‖ : ℝ) : 𝕜) (unitSign (d n)), unitSign_mul_norm]
            _ = ((‖a n‖ / ‖d n‖ : ℝ) : 𝕜) * d n := by
                rw [div_eq_mul_inv, RCLike.ofReal_mul, RCLike.ofReal_inv, mul_assoc]
  rw [hrew]
  simpa only [NormedSpace.pConvexityConst_one, one_mul] using
    hp.norm_sum_smul_le_of_mem_Icc hX.isQuasiNorm A (fun n ↦ d n • b n) t ht hsub

/-- Initial-segment specialization of `norm_sum_le_of_same_unitSign` on `Finset.range N`. -/
theorem IsUnconditionalWith.norm_sum_range_le_of_same_unitSign
    {b : MarkushevichBasis 𝕜 X} {K_s : ℝ} (hu : b.IsUnconditionalWith K_s) (N : ℕ) (a d : ℕ → 𝕜)
    (hle : ∀ n < N, ‖a n‖ ≤ ‖d n‖)
    (hsign : ∀ n < N, a n * d n ≠ 0 → unitSign (a n) = unitSign (d n)) :
    ‖∑ n ∈ Finset.range N, a n • b n‖ ≤ K_s * ‖∑ n ∈ Finset.range N, d n • b n‖ :=
  hu.norm_sum_le_of_same_unitSign (Finset.range N) a d
    (fun n hn ↦ hle n (Finset.mem_range.mp hn)) (fun n hn ↦ hsign n (Finset.mem_range.mp hn))

private lemma norm_sum_range_ofReal_mul_le_two_mul {b : MarkushevichBasis 𝕜 X} {K_s : ℝ}
    (hu : b.IsUnconditionalWith K_s) (N : ℕ) (f : ℕ → ℝ) (d : ℕ → 𝕜)
    (hf : ∀ n < N, |f n| ≤ 1) :
    ‖∑ n ∈ Finset.range N, ((f n : 𝕜) * d n) • b n‖ ≤
      2 * K_s * ‖∑ n ∈ Finset.range N, d n • b n‖ := by
  have hnn : ∀ g : ℕ → ℝ, (∀ n < N, 0 ≤ g n ∧ g n ≤ 1) →
      ‖∑ n ∈ Finset.range N, ((g n : 𝕜) * d n) • b n‖ ≤
        K_s * ‖∑ n ∈ Finset.range N, d n • b n‖ := fun g hg ↦
    hu.norm_sum_range_le_of_same_unitSign N _ d
      (fun n hn ↦ by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hg n hn).1]
        exact (mul_le_mul_of_nonneg_right (hg n hn).2 (norm_nonneg _)).trans_eq (one_mul _))
      (fun n hn hne ↦ unitSign_ofReal_mul (lt_of_le_of_ne (hg n hn).1
        (Ne.symm (RCLike.ofReal_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hne))))) _)
  rw [show ∑ n ∈ Finset.range N, ((f n : 𝕜) * d n) • b n =
      (∑ n ∈ Finset.range N, ((((max (f n) 0 : ℝ) : 𝕜) * d n) • b n)) -
      (∑ n ∈ Finset.range N, ((((max (-f n) 0 : ℝ) : 𝕜) * d n) • b n)) by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← sub_smul, ← sub_mul, ← RCLike.ofReal_sub]; congr 3
    rcases le_total 0 (f n) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]]
  exact (norm_sub_le _ _).trans ((add_le_add
    (hnn _ fun n hn ↦ ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hf n hn)) zero_le_one⟩)
    (hnn _ fun n hn ↦
      ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hf n hn)) zero_le_one⟩)).trans_eq (by ring))

/-- Over any `RCLike 𝕜` (`ℝ` or `ℂ`), every `K_s`-unconditional basis of a normed space is
`(4 * K_s)`-lattice unconditional. -/
theorem IsUnconditionalWith.isLatticeUnconditionalWith_four_mul
    {b : MarkushevichBasis 𝕜 X} {K_s : ℝ} (hu : b.IsUnconditionalWith K_s) :
    b.IsLatticeUnconditionalWith (4 * K_s) := by
  have hKs0 : 0 < K_s := ((b.isUnconditionalWith_iff K_s).mp hu).1
  refine ⟨by positivity, fun N a d hle ↦ ?_⟩
  let u : ℕ → 𝕜 := fun n ↦ if d n = 0 then 0 else a n * (d n)⁻¹
  have hu_le : ∀ n < N, ‖u n‖ ≤ 1 := fun n hn ↦ by
    dsimp only [u]; split_ifs with hd0
    · rw [norm_zero]; exact zero_le_one
    · rw [norm_mul, norm_inv]
      exact (mul_inv_le_iff₀ (norm_pos_iff.mpr hd0)).mpr (by simpa only [one_mul] using hle n hn)
  have hrew : ∑ n ∈ Finset.range N, a n • b n =
      (∑ n ∈ Finset.range N, (((RCLike.re (u n) : ℝ) : 𝕜) * d n) • b n) +
      (RCLike.I : 𝕜) • (∑ n ∈ Finset.range N, (((RCLike.im (u n) : ℝ) : 𝕜) * d n) • b n) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hun : u n * d n = a n := by
      dsimp only [u]; split_ifs with hd0
      · rw [zero_mul]; exact (norm_le_zero_iff.mp
          ((hle n (Finset.mem_range.mp hn)).trans_eq (by rw [hd0, norm_zero]))).symm
      · rw [mul_assoc, inv_mul_cancel₀ hd0, mul_one]
    conv_lhs => rw [← hun, ← RCLike.re_add_im (u n)]
    rw [smul_smul, ← add_smul]; congr 1; ring
  have hre := norm_sum_range_ofReal_mul_le_two_mul hu N (fun n ↦ RCLike.re (u n)) d fun n hn ↦
    (RCLike.abs_re_le_norm _).trans (hu_le n hn)
  have him_raw := norm_sum_range_ofReal_mul_le_two_mul hu N (fun n ↦ RCLike.im (u n)) d fun n hn ↦
    (RCLike.abs_im_le_norm _).trans (hu_le n hn)
  have him : ‖(RCLike.I : 𝕜) •
      ∑ n ∈ Finset.range N, (((RCLike.im (u n) : ℝ) : 𝕜) * d n) • b n‖ ≤
      2 * K_s * ‖∑ n ∈ Finset.range N, d n • b n‖ := by
    rw [norm_smul]
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
    exact ((mul_le_mul_of_nonneg_right hI (norm_nonneg _)).trans_eq (one_mul _)).trans him_raw
  rw [hrew]
  linarith [norm_add_le
    (∑ n ∈ Finset.range N, (((RCLike.re (u n) : ℝ) : 𝕜) * d n) • b n)
    ((RCLike.I : 𝕜) • ∑ n ∈ Finset.range N, (((RCLike.im (u n) : ℝ) : 𝕜) * d n) • b n)]

end NormedCore

/-- Over `ℝ`, every `K_s`-unconditional basis of a normed space is `(2 * K_s)`-lattice
unconditional. -/
theorem IsUnconditionalWith.isLatticeUnconditionalWith_two_mul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : MarkushevichBasis ℝ X} {K_s : ℝ} (hu : b.IsUnconditionalWith K_s) :
    b.IsLatticeUnconditionalWith (2 * K_s) := by
  have hKs0 : 0 < K_s := ((b.isUnconditionalWith_iff K_s).mp hu).1
  refine ⟨by positivity, fun N a d hle ↦ ?_⟩
  let f : ℕ → ℝ := fun n ↦ if d n = 0 then 0 else a n * (d n)⁻¹
  have hf : ∀ n < N, |f n| ≤ 1 := fun n hn ↦ by
    dsimp only [f]; split_ifs with hd0
    · rw [abs_zero]; exact zero_le_one
    · rw [abs_mul, abs_inv]
      exact (mul_inv_le_iff₀ (abs_pos.mpr hd0)).mpr
        (by simpa only [one_mul, Real.norm_eq_abs] using hle n hn)
  have hrew : ∑ n ∈ Finset.range N, a n • b n =
      ∑ n ∈ Finset.range N, ((f n : ℝ) * d n) • b n :=
    Finset.sum_congr rfl fun n hn ↦ by
      congr 1; dsimp only [f]; split_ifs with hd0
      · rw [zero_mul]
        exact norm_le_zero_iff.mp
          ((hle n (Finset.mem_range.mp hn)).trans_eq (by rw [hd0, norm_zero]))
      · rw [mul_assoc, inv_mul_cancel₀ hd0, mul_one]
  exact hrew ▸ norm_sum_range_ofReal_mul_le_two_mul hu N f d hf

/-! ### Section 3: Almost greedy, equal-democratic, SLC, and characterizations -/

section Characterizations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `b` is `C`-almost greedy (`γ_m(x) ≤ C * σ̃_m(x)` for all `m` and `x`). -/
def IsAlmostGreedyWith (b : MarkushevichBasis 𝕜 X) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (m : ℕ) (x : X), b.gammaError m x ≤ C * b.projSigmaError m x

@[simp, grind =] theorem isAlmostGreedyWith_iff (b : MarkushevichBasis 𝕜 X) (C : ℝ) :
    b.IsAlmostGreedyWith C ↔
      0 < C ∧ ∀ (m : ℕ) (x : X), b.gammaError m x ≤ C * b.projSigmaError m x := Iff.rfl

/-- `b` is almost greedy if it is `C`-almost greedy for some `C > 0`. -/
def IsAlmostGreedy (b : MarkushevichBasis 𝕜 X) : Prop := ∃ C : ℝ, b.IsAlmostGreedyWith C

@[simp, grind =] theorem isAlmostGreedy_iff (b : MarkushevichBasis 𝕜 X) :
    b.IsAlmostGreedy ↔ ∃ C : ℝ, b.IsAlmostGreedyWith C := Iff.rfl

/-- Every `C`-greedy basis of a normed space is `C`-almost greedy. -/
theorem IsGreedyWith.isAlmostGreedyWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsGreedyWith C) : b.IsAlmostGreedyWith C := by
  obtain ⟨hC0, hCle⟩ := (b.isGreedyWith_iff C).mp h
  exact ⟨hC0, fun m x ↦ (hCle m x).trans (mul_le_mul_of_nonneg_left
    (b.sigmaError_le_projSigmaError (NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X) m x) hC0.le)⟩

/-- Every `C`-almost greedy basis of a normed space is `C`-strong partially greedy. -/
theorem IsAlmostGreedyWith.isStrongPartiallyGreedyWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsAlmostGreedyWith C) : b.IsStrongPartiallyGreedyWith C :=
  (b.isStrongPartiallyGreedyWith_iff C).mpr ⟨h.1, fun m x ↦
    (h.2 m x).trans (mul_le_mul_of_nonneg_left (b.projSigmaError_le_partialSigmaError m x) h.1.le)⟩

/-- Every `C`-almost greedy basis of a normed space is `C`-quasi-greedy. -/
theorem IsAlmostGreedyWith.isQuasiGreedyWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsAlmostGreedyWith C) : b.IsQuasiGreedyWith C :=
  h.isStrongPartiallyGreedyWith.isQuasiGreedyWith

/-- Any almost greediness constant satisfies `1 ≤ C`. -/
theorem IsAlmostGreedyWith.one_le {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsAlmostGreedyWith C) : 1 ≤ C := h.isStrongPartiallyGreedyWith.one_le

/-- `b` is `C`-equal-democratic (`‖1_A‖ ≤ C * ‖1_B‖` whenever `A.card = B.card`). -/
def IsEqualDemocraticWith (b : MarkushevichBasis 𝕜 X) (C : ℝ) : Prop :=
  0 < C ∧ ∀ A B : Finset ℕ, A.card = B.card →
    ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖

@[simp, grind =] theorem isEqualDemocraticWith_iff (b : MarkushevichBasis 𝕜 X) (C : ℝ) :
    b.IsEqualDemocraticWith C ↔ 0 < C ∧ ∀ A B : Finset ℕ, A.card = B.card →
      ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖ := Iff.rfl

/-- `b` is equal-democratic if it is `C`-equal-democratic for some `C > 0`. -/
def IsEqualDemocratic (b : MarkushevichBasis 𝕜 X) : Prop := ∃ C : ℝ, b.IsEqualDemocraticWith C

@[simp, grind =] theorem isEqualDemocratic_iff (b : MarkushevichBasis 𝕜 X) :
    b.IsEqualDemocratic ↔ ∃ C : ℝ, b.IsEqualDemocraticWith C := Iff.rfl

/-- Every `C`-democratic basis is `C`-equal-democratic. -/
theorem IsDemocraticWith.isEqualDemocraticWith {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsDemocraticWith C) : b.IsEqualDemocraticWith C :=
  let ⟨hC0, hle⟩ := (b.isDemocraticWith_iff C).mp h; ⟨hC0, fun A B hAB ↦ hle A B hAB.le⟩

private lemma uind_greedy_sub (b : MarkushevichBasis 𝕜 X) {T S : Finset ℕ} (hST : S ⊆ T) :
    b.IsGreedySet (b.unsignedIndicatorSum T) S ∧
      b.unsignedIndicatorSum T - b.proj S (b.unsignedIndicatorSum T) =
        b.unsignedIndicatorSum (T \ S) := by
  classical
  refine ⟨(b.isGreedySet_iff _ S).mpr fun n hn k _ ↦ ?_, eq_of_coord_eq b fun i ↦ ?_⟩
  · rw [coord_uind, coord_uind, ite_eq_left (hST hn), norm_one]; split_ifs <;> simp
  · rw [map_sub, coord_proj, coord_uind, coord_uind]
    by_cases hiS : i ∈ S
    · simp [hiS, hST hiS]
    · simp [hiS]

/-- If `b` is `C_q`-quasi-greedy and `C_d`-equal-democratic, then `b` is
`(C_d * C_q)`-democratic. -/
theorem IsQuasiGreedyWith.isDemocraticWith_of_isEqualDemocraticWith
    {b : MarkushevichBasis 𝕜 X} {C_q C_d : ℝ}
    (hq : b.IsQuasiGreedyWith C_q) (hed : b.IsEqualDemocraticWith C_d) :
    b.IsDemocraticWith (C_d * C_q) := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hCq0 : 0 < C_q := ((b.isQuasiGreedyWith_iff C_q).mp hq).1
  refine (b.isDemocraticWith_iff _).mpr ⟨mul_pos hed.1 hCq0, fun A B hAB ↦ ?_⟩
  obtain ⟨D, hDB, hDc⟩ := Finset.exists_subset_card_eq hAB
  obtain ⟨hg, hsub⟩ := uind_greedy_sub b (Finset.sdiff_subset : B \ D ⊆ B)
  rw [Finset.sdiff_sdiff_eq_self hDB] at hsub
  exact ((hed.2 A D hDc.symm).trans (mul_le_mul_of_nonneg_left
    (hsub ▸ hq.norm_sub_proj_le hX _ hg) hed.1.le)).trans_eq (by ring)

/-- Under quasi-greediness, equal-democracy is equivalent to democracy. -/
theorem isEqualDemocratic_iff_isDemocratic_of_isQuasiGreedy
    {b : MarkushevichBasis 𝕜 X} (hq : b.IsQuasiGreedy) :
    b.IsEqualDemocratic ↔ b.IsDemocratic :=
  ⟨fun ⟨C_d, hed⟩ ↦ let ⟨C_q, hCq⟩ := b.isQuasiGreedy_iff.mp hq
    b.isDemocratic_iff.mpr ⟨C_d * C_q, hCq.isDemocraticWith_of_isEqualDemocraticWith hed⟩,
   fun hd ↦ let ⟨C, hdC⟩ := b.isDemocratic_iff.mp hd; ⟨C, hdC.isEqualDemocraticWith⟩⟩

/-- `b` is `C`-symmetric for largest coefficients (`C`-SLC):
`‖x + 1_{ε A}‖ ≤ C * ‖x + 1_{δ B}‖` whenever `‖x‖_∞ ≤ 1`, `A.card = B.card`, `A, B, supp(x)`
are pairwise disjoint, and `ε, δ` are unit signs on `A, B`. -/
def IsSymmetricForLargestCoeffsWith (b : MarkushevichBasis 𝕜 X) (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : X) (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
    b.coordSupNorm x ≤ 1 → A.card = B.card → Disjoint A B →
    Disjoint (↑A : Set ℕ) (b.support x) → Disjoint (↑B : Set ℕ) (b.support x) →
    IsUnitSignOn ε A → IsUnitSignOn δ B →
    ‖x + b.indicatorSum ε A‖ ≤ C * ‖x + b.indicatorSum δ B‖

@[simp, grind =] theorem isSymmetricForLargestCoeffsWith_iff (b : MarkushevichBasis 𝕜 X) (C : ℝ) :
    b.IsSymmetricForLargestCoeffsWith C ↔
      0 < C ∧ ∀ (x : X) (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
        b.coordSupNorm x ≤ 1 → A.card = B.card → Disjoint A B →
        Disjoint (↑A : Set ℕ) (b.support x) → Disjoint (↑B : Set ℕ) (b.support x) →
        IsUnitSignOn ε A → IsUnitSignOn δ B →
        ‖x + b.indicatorSum ε A‖ ≤ C * ‖x + b.indicatorSum δ B‖ := Iff.rfl

/-- `b` is symmetric for largest coefficients (`SLC`) if it is `C`-SLC for some `C > 0`. -/
def IsSymmetricForLargestCoeffs (b : MarkushevichBasis 𝕜 X) : Prop :=
  ∃ C : ℝ, b.IsSymmetricForLargestCoeffsWith C

@[simp, grind =] theorem isSymmetricForLargestCoeffs_iff (b : MarkushevichBasis 𝕜 X) :
    b.IsSymmetricForLargestCoeffs ↔ ∃ C : ℝ, b.IsSymmetricForLargestCoeffsWith C := Iff.rfl

/-- Any `C`-SLC constant of a semi-normalized Markushevich basis satisfies `1 ≤ C`. -/
theorem IsSymmetricForLargestCoeffsWith.one_le {b : MarkushevichBasis 𝕜 X} {C : ℝ}
    (h : b.IsSymmetricForLargestCoeffsWith C) : 1 ≤ C := by
  have hsup : b.coordSupNorm (b 0) ≤ 1 := b.coordSupNorm_le_iff.mpr fun n ↦ by
    rw [b.biorthogonal]; split_ifs <;> simp
  have hle := h.2 (b 0) ∅ ∅ (fun _ ↦ 1) (fun _ ↦ 1) hsup rfl (by simp) (by simp) (by simp)
    (isUnitSign_const_one.isUnitSignOn ∅) (isUnitSign_const_one.isUnitSignOn ∅)
  rw [b.indicatorSum_empty, add_zero] at hle; have := b.norm_basis_pos 0; nlinarith

/-- Constant-preserving equivalence of `C`-SLC (`|A| = |B|`) with the inequality `|A| ≤ |B|`
on pairwise disjoint `A, B, supp(x)`. -/
theorem isSymmetricForLargestCoeffsWith_iff_card_le (b : MarkushevichBasis 𝕜 X) (C : ℝ) :
    b.IsSymmetricForLargestCoeffsWith C ↔
      0 < C ∧ ∀ (x : X) (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
        b.coordSupNorm x ≤ 1 → A.card ≤ B.card → Disjoint A B →
        Disjoint (↑A : Set ℕ) (b.support x) → Disjoint (↑B : Set ℕ) (b.support x) →
        IsUnitSignOn ε A → IsUnitSignOn δ B →
        ‖x + b.indicatorSum ε A‖ ≤ C * ‖x + b.indicatorSum δ B‖ := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  refine ⟨fun ⟨hC, hslc⟩ ↦ ⟨hC, fun x A B ε δ hx hAB hAB_disj hAx hBx hε hδ ↦ ?_⟩,
    fun ⟨hC, hle⟩ ↦ ⟨hC, fun x A B ε δ hx hAB ↦ hle x A B ε δ hx hAB.le⟩⟩
  let F : Finset ℕ := A ∪ B
  have hFx : ∀ n ∈ F, b.coord n x = 0 := fun n hn ↦ by
    by_contra hne
    rcases Finset.mem_union.mp hn with hnA | hnB
    · exact Set.disjoint_left.mp hAx hnA (b.mem_support.mpr hne)
    · exact Set.disjoint_left.mp hBx hnB (b.mem_support.mpr hne)
  obtain ⟨u, S, hSF, _, hu_out, hu_tend, hsup_tend⟩ :=
    b.exists_tendsto_finiteSupport_disjoint hX F x hFx
  let t : ℕ → ℝ := fun r ↦ (1 + b.coordSupNorm (u r - x))⁻¹
  let v : ℕ → X := fun r ↦ (t r : 𝕜) • u r
  have hstep : ∀ r : ℕ, ‖v r + b.indicatorSum ε A‖ ≤ C * ‖v r + b.indicatorSum δ B‖ := fun r ↦ by
    have hden_pos : 0 < 1 + b.coordSupNorm (u r - x) :=
      add_pos_of_pos_of_nonneg one_pos (b.coordSupNorm_nonneg _)
    have hv_sup : b.coordSupNorm (v r) ≤ 1 := by
      have hu_le : b.coordSupNorm (u r) ≤ 1 + b.coordSupNorm (u r - x) :=
        (congrArg b.coordSupNorm (by abel : u r = x + (u r - x))).trans_le
          ((b.coordSupNorm_add_le x (u r - x)).trans (add_le_add_left hx _))
      dsimp only [v, t]
      rw [b.coordSupNorm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hden_pos)]
      exact (inv_mul_le_iff₀ hden_pos).mpr (by simpa only [mul_one] using hu_le)
    have hv_supp : b.support (v r) ⊆ (S r : Set ℕ) := fun n hn ↦ by
      rw [Finset.mem_coe]; by_contra hnS
      exact (b.mem_support.mp hn) (by simp [v, hu_out r n hnS])
    obtain ⟨D, hDc, hFD, _⟩ := exists_ico_disjoint (F ∪ S r) (B.card - A.card) 0
    have hAD : Disjoint A D :=
      hFD.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)
    have hBD : Disjoint B D :=
      hFD.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)
    have hSD : Disjoint (S r) D := hFD.mono_left Finset.subset_union_right
    obtain ⟨θ, hθ, hconv⟩ := b.norm_add_sum_le_exists_unitSign (v r + b.indicatorSum ε A)
      zero_le_one D (fun _ ↦ 0) (fun _ _ ↦ by simp)
    simp only [zero_smul, Finset.sum_const_zero, add_zero, RCLike.ofReal_one, one_smul] at hconv
    let ε' : ℕ → 𝕜 := fun n ↦ if n ∈ A then ε n else θ n
    have hε' : IsUnitSignOn ε' (A ∪ D) := (isUnitSignOn_iff _ _).mpr fun n hn ↦ by
      dsimp only [ε']; split_ifs with hnA
      · exact (isUnitSignOn_iff ε A).mp hε n hnA
      · rcases Finset.mem_union.mp hn with hnA' | hnD
        · exact False.elim (hnA hnA')
        · exact (isUnitSignOn_iff θ D).mp hθ n hnD
    have hind_u : b.indicatorSum ε' (A ∪ D) = b.indicatorSum ε A + b.indicatorSum θ D := by
      rw [b.indicatorSum_def, Finset.sum_union hAD, b.indicatorSum_def, b.indicatorSum_def]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun n hn ↦ by simp [ε', hn])
        (Finset.sum_congr rfl fun n hn ↦ by simp [ε', Finset.disjoint_right.mp hAD hn])
    have hAD_supp : Disjoint (↑(A ∪ D) : Set ℕ) (b.support (v r)) :=
      Disjoint.mono_right hv_supp <| Finset.disjoint_coe.mpr <|
        Finset.disjoint_union_left.mpr ⟨(hSF r).symm.mono_left Finset.subset_union_left, hSD.symm⟩
    have hB_supp : Disjoint (↑B : Set ℕ) (b.support (v r)) :=
      Disjoint.mono_right hv_supp <| Finset.disjoint_coe.mpr <|
        (hSF r).symm.mono_left Finset.subset_union_right
    calc ‖v r + b.indicatorSum ε A‖
        ≤ ‖v r + b.indicatorSum ε A + b.indicatorSum θ D‖ := hconv
      _ = ‖v r + b.indicatorSum ε' (A ∪ D)‖ := by rw [hind_u, add_assoc]
      _ ≤ C * ‖v r + b.indicatorSum δ B‖ :=
          hslc (v r) (A ∪ D) B ε' δ hv_sup
            (by rw [Finset.card_union_of_disjoint hAD, hDc]; omega)
            (Finset.disjoint_union_left.mpr ⟨hAB_disj, hBD.symm⟩) hAD_supp hB_supp hε' hδ
  have ht_tend : Tendsto t atTop (𝓝 1) := by
    simpa only [inv_one] using
      (show Tendsto (fun r ↦ 1 + b.coordSupNorm (u r - x)) atTop (𝓝 1) by
        simpa only [add_zero] using tendsto_const_nhds.add hsup_tend).inv₀ one_ne_zero
  have hv_tend : Tendsto v atTop (𝓝 x) := by
    simpa only [one_smul] using
      (by simpa only [Function.comp_def, RCLike.ofReal_one] using
        (RCLike.continuous_ofReal.tendsto 1).comp ht_tend :
        Tendsto (fun r ↦ (t r : 𝕜)) atTop (𝓝 (1 : 𝕜))).smul hu_tend
  exact le_of_tendsto_of_tendsto ((hv_tend.add_const (b.indicatorSum ε A)).norm)
    (((hv_tend.add_const (b.indicatorSum δ B)).norm).const_mul C) (Eventually.of_forall hstep)

/-- Every `C`-SLC basis is `(C ^ 2)`-super-democratic (chaining through a finite set `D` disjoint
from `A ∪ B` of cardinality `A.card`). -/
theorem IsSymmetricForLargestCoeffsWith.isSuperDemocraticWith_sq
    {b : MarkushevichBasis 𝕜 X} {C : ℝ} (h : b.IsSymmetricForLargestCoeffsWith C) :
    b.IsSuperDemocraticWith (C ^ 2) := by
  classical
  obtain ⟨hC0, hslc⟩ := (b.isSymmetricForLargestCoeffsWith_iff_card_le C).mp h
  refine (b.isSuperDemocraticWith_iff _).mpr ⟨sq_pos_of_pos hC0, fun A B ε δ hAB hε hδ ↦ ?_⟩
  have h0_sup : b.coordSupNorm 0 ≤ 1 := by rw [b.coordSupNorm_zero]; exact zero_le_one
  have h0_supp : b.support 0 = ∅ := by ext n; simp [b.mem_support]
  obtain ⟨D, hDc, hFD, _⟩ := exists_ico_disjoint (A ∪ B) A.card 0
  have h1 := hslc 0 A D ε (fun _ ↦ 1) h0_sup hDc.symm.le
    (hFD.mono_left Finset.subset_union_left) (by simp [h0_supp]) (by simp [h0_supp])
    hε (isUnitSign_const_one.isUnitSignOn D)
  have h2 := hslc 0 D B (fun _ ↦ 1) δ h0_sup (hDc.trans_le hAB)
    (hFD.mono_left Finset.subset_union_right).symm (by simp [h0_supp]) (by simp [h0_supp])
    (isUnitSign_const_one.isUnitSignOn D) hδ
  rw [zero_add, zero_add] at h1 h2
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hC0.le)).trans_eq (by ring)

/-- Projection-form characterization of `C`-SLC (`0 < C`): `b` is `C`-SLC if and only if
`‖x‖ ≤ C * ‖x - P_A(x) + 1_{ε B}‖` whenever `‖x‖_∞ ≤ 1`, `A.card ≤ B.card`, `Disjoint A B`,
`Disjoint ↑B (supp x)`, and `ε` is a unit sign on `B`. -/
theorem isSymmetricForLargestCoeffsWith_iff_proj (b : MarkushevichBasis 𝕜 X) {C : ℝ}
    (hC : 0 < C) :
    b.IsSymmetricForLargestCoeffsWith C ↔
      ∀ (x : X) (A B : Finset ℕ) (ε : ℕ → 𝕜),
        b.coordSupNorm x ≤ 1 → A.card ≤ B.card → Disjoint A B →
        Disjoint (↑B : Set ℕ) (b.support x) → IsUnitSignOn ε B →
        ‖x‖ ≤ C * ‖x - b.proj A x + b.indicatorSum ε B‖ := by
  constructor
  · intro h x A B ε hx hAB hAB_disj hBx hε
    obtain ⟨_, hslc⟩ := (b.isSymmetricForLargestCoeffsWith_iff_card_le C).mp h
    obtain ⟨η, hη, hconv⟩ := b.norm_add_proj_le_exists_unitSign (x - b.proj A x) x zero_le_one A
      fun n _ ↦ (b.norm_coord_le_coordSupNorm x n).trans hx
    rw [sub_add_cancel, RCLike.ofReal_one, one_smul] at hconv
    exact hconv.trans (hslc (x - b.proj A x) A B η ε
      ((b.coordSupNorm_sub_proj_le A x).trans hx) hAB hAB_disj
      (Set.disjoint_left.mpr fun a ha hs ↦ (b.mem_support.mp hs)
        (by rw [map_sub, coord_proj, ite_eq_left (Finset.mem_coe.mp ha), sub_self]))
      (Set.disjoint_left.mpr fun n hn hs ↦ by
        rw [b.mem_support, map_sub, coord_proj,
          ite_eq_right (Finset.disjoint_right.mp hAB_disj hn), sub_zero] at hs
        exact Set.disjoint_left.mp hBx hn (b.mem_support.mpr hs)) hη hε)
  · intro hproj
    refine ⟨hC, fun x A B ε δ hx hAB hAB_disj hAx hBx hε hδ ↦ ?_⟩
    have hAx0 : ∀ a ∈ A, b.coord a x = 0 := fun a ha ↦ by
      by_contra hne; exact Set.disjoint_left.mp hAx ha (b.mem_support.mpr hne)
    let y : X := x + b.indicatorSum ε A
    have hy_sup : b.coordSupNorm y ≤ 1 := b.coordSupNorm_le_iff.mpr fun n ↦ by
      classical rw [map_add, coord_ind]; split_ifs with hn
      · rw [hAx0 n hn, zero_add, (isUnitSignOn_iff ε A).mp hε n hn]
      · rw [add_zero]; exact (b.norm_coord_le_coordSupNorm x n).trans hx
    have hy_sub : y - b.proj A y = x := by
      have hpAx : b.proj A x = 0 :=
        b.proj_def A x ▸ Finset.sum_eq_zero fun a ha ↦ by rw [hAx0 a ha, zero_smul]
      rw [b.proj_add, hpAx, zero_add, b.proj_indicatorSum, Finset.inter_self, add_sub_cancel_right]
    simpa only [hy_sub] using hproj y A B δ hy_sup hAB.le hAB_disj
      (Set.disjoint_left.mpr fun n hn hs ↦ by
        rw [b.mem_support, map_add, coord_ind,
          ite_eq_right (Finset.disjoint_right.mp hAB_disj hn), add_zero] at hs
        exact Set.disjoint_left.mp hBx hn (b.mem_support.mpr hs)) hδ

/-- **Bounded-gap quasi-greediness**: if `φ : ℕ → ℕ` satisfies `φ 0 = 0`, `Tendsto φ atTop atTop`,
`φ (m + 1) - φ m ≤ d` for all `m`, and `γ_{φ m}(x) ≤ C * ‖x‖` for all `m` and `x`, then `b` is
quasi-greedy. -/
theorem isQuasiGreedy_of_bounded_gap (b : MarkushevichBasis 𝕜 X) {φ : ℕ → ℕ} {d : ℕ} {C : ℝ}
    (hφ0 : φ 0 = 0) (hφ_lim : Tendsto φ atTop atTop) (hgap : ∀ m : ℕ, φ (m + 1) - φ m ≤ d)
    (hC : 0 < C) (hγ : ∀ (m : ℕ) (x : X), b.gammaError (φ m) x ≤ C * ‖x‖) :
    b.IsQuasiGreedy := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  refine b.isQuasiGreedy_iff.mpr ⟨C + (d : ℝ) * c₂ ^ 2, (b.isQuasiGreedyWith_iff _).mpr
    ⟨by positivity, fun k x ↦ gammaError_le_of b fun A hAc hAg ↦ ?_⟩⟩
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hφ_lim (k + 1)
  have hM_pos : 0 < M := by
    by_contra h0; have := hM 0 (Nat.eq_zero_of_not_pos h0 ▸ le_rfl); omega
  let S : Finset ℕ := (Finset.range M).filter (fun j ↦ φ j ≤ k)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM_pos, by omega⟩
  let m : ℕ := S.max' ⟨0, h0S⟩
  have hφm_le : φ m ≤ k := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hk_lt : k < φ (m + 1) := by
    by_contra hnot; have hle := Nat.not_lt.mp hnot
    by_cases hm1 : m + 1 < M
    · have := Finset.le_max' S (m + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1, hle⟩)
      omega
    · have := hM (m + 1) (Nat.not_lt.mp hm1); omega
  obtain ⟨π, hπ, hπA⟩ := (b.isGreedySet_iff_exists_isGreedyOrdering hX x k A).mp ⟨hAc, hAg⟩
  let A₀ : Finset ℕ := (Finset.range (φ m)).image π
  have hA₀_sub : A₀ ⊆ A := hπA ▸ Finset.image_subset_image (Finset.range_subset_range.mpr hφm_le)
  obtain ⟨hA₀c, hA₀g⟩ := (b.isGreedySet_iff_exists_isGreedyOrdering hX x (φ m) A₀).mpr ⟨π, hπ, rfl⟩
  have hsdiff_card : (A \ A₀).card ≤ d := by
    have h1 := Finset.card_sdiff_add_card_inter A A₀
    rw [Finset.inter_eq_right.mpr hA₀_sub, hAc, hA₀c] at h1; have := hgap m; omega
  have htail_norm : ‖b.proj (A \ A₀) x‖ ≤ (d : ℝ) * c₂ ^ 2 * ‖x‖ := by
    rw [b.proj_def]
    have hsum_le : ∑ n ∈ A \ A₀, ‖b.coord n x • b n‖ ≤ ∑ _n ∈ A \ A₀, c₂ ^ 2 * ‖x‖ :=
      Finset.sum_le_sum fun n _ ↦ by
        rw [norm_smul]
        exact (mul_le_mul (hcn n x) (hbn n).2 (norm_nonneg _)
          (mul_nonneg hc₂.le (norm_nonneg x))).trans_eq (by ring)
    exact (norm_sum_le _ _).trans (hsum_le.trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsdiff_card)
        (by positivity)).trans_eq (by ring))
  rw [show b.proj A x = b.proj A₀ x + b.proj (A \ A₀) x by
    rw [b.proj_def, b.proj_def, b.proj_def, ← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hA₀_sub], ← sub_sub]
  exact (norm_sub_le _ _).trans
    ((add_le_add ((le_gammaError b hA₀c hA₀g).trans (hγ m x)) htail_norm).trans_eq (by ring))

/-- Multiplicative ceiling specialization of bounded-gap quasi-greediness: if `1 ≤ r`, `0 < C`,
and `γ_{⌈r * m⌉₊}(x) ≤ C * ‖x‖` for all `m` and `x`, then `b` is quasi-greedy. -/
theorem isQuasiGreedy_of_gammaError_ceil_mul_le (b : MarkushevichBasis 𝕜 X) {r C : ℝ}
    (hr : 1 ≤ r) (hC : 0 < C)
    (hγ : ∀ (m : ℕ) (x : X), b.gammaError ⌈r * (m : ℝ)⌉₊ x ≤ C * ‖x‖) :
    b.IsQuasiGreedy := by
  refine b.isQuasiGreedy_of_bounded_gap (d := ⌈r⌉₊) (by simp)
    (tendsto_atTop_mono (fun m ↦ (isEnlargement_ceilMul hr).le_apply m) tendsto_id)
    (fun m ↦ ?_) hC hγ
  have hle : ⌈r * ((m + 1 : ℕ) : ℝ)⌉₊ ≤ ⌈r * (m : ℝ)⌉₊ + ⌈r⌉₊ := Nat.ceil_le.mpr <| by
    push_cast
    exact (by ring : r * ((m : ℝ) + 1) = r * (m : ℝ) + r).trans_le
      (add_le_add (Nat.le_ceil _) (Nat.le_ceil _))
  omega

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
  · have hpBx : b.proj B x = 0 :=
      b.proj_def B x ▸ Finset.sum_eq_zero fun n hn ↦ by rw [hBx n hn, zero_smul]
    rw [b.proj_add, hpBx, zero_add, b.proj_indicatorSum, Finset.inter_self, add_sub_cancel_right]

private lemma slc_test_of_disjoint {b : MarkushevichBasis 𝕜 X} {x : X} {A B : Finset ℕ}
    {ε δ : ℕ → 𝕜} (hx : b.coordSupNorm x ≤ 1) (hAB_disj : Disjoint A B)
    (hAx : Disjoint (↑A : Set ℕ) (b.support x)) (hBx : Disjoint (↑B : Set ℕ) (b.support x))
    (hε : IsUnitSignOn ε A) (hδ : IsUnitSignOn δ B) :
    b.IsGreedySet (x + b.indicatorSum ε A + b.indicatorSum δ B) B ∧
      (x + b.indicatorSum ε A + b.indicatorSum δ B) -
        b.proj B (x + b.indicatorSum ε A + b.indicatorSum δ B) = x + b.indicatorSum ε A ∧
      (x + b.indicatorSum ε A + b.indicatorSum δ B) -
        b.proj A (x + b.indicatorSum ε A + b.indicatorSum δ B) = x + b.indicatorSum δ B := by
  classical
  have hAx0 : ∀ n ∈ A, b.coord n x = 0 := fun n hn ↦ by
    by_contra hne; exact Set.disjoint_left.mp hAx hn (b.mem_support.mpr hne)
  let w : X := x + b.indicatorSum ε A
  have hw_sup : b.coordSupNorm w ≤ 1 := b.coordSupNorm_le_iff.mpr fun n ↦ by
    rw [map_add, coord_ind]; split_ifs with hn
    · rw [hAx0 n hn, zero_add, (isUnitSignOn_iff ε A).mp hε n hn]
    · rw [add_zero]; exact (b.norm_coord_le_coordSupNorm x n).trans hx
  have hBw : Disjoint (↑B : Set ℕ) (b.support w) := Set.disjoint_left.mpr fun n hn hs ↦ by
    rw [b.mem_support, map_add, coord_ind,
      ite_eq_right (Finset.disjoint_right.mp hAB_disj hn), add_zero] at hs
    exact Set.disjoint_left.mp hBx hn (b.mem_support.mpr hs)
  obtain ⟨hgB, hsubB⟩ := isGreedySet_add_indicatorSum hw_sup hBw hδ
  refine ⟨hgB, hsubB, eq_of_coord_eq b fun i ↦ ?_⟩
  rw [map_sub, coord_proj, map_add, map_add, map_add, coord_ind, coord_ind]
  by_cases hiA : i ∈ A
  · simp [hiA, Finset.disjoint_left.mp hAB_disj hiA, hAx0 i hiA]
  · simp [hiA]

private lemma norm_sub_proj_le_of_slc {b : MarkushevichBasis 𝕜 X} {C_b : ℝ}
    (hslc : b.IsSymmetricForLargestCoeffsWith C_b) {x : X} {A B : Finset ℕ}
    (hABc : A.card = B.card) (hAg : b.IsGreedySet x A) (hAne : A.Nonempty)
    (hα_pos : 0 < A.inf' hAne (fun n ↦ ‖b.coord n x‖)) :
    ‖x - b.proj A x‖ ≤ C_b * ‖(x - b.proj (A ∪ B) x) +
      ((A.inf' hAne (fun n ↦ ‖b.coord n x‖) : ℝ) : 𝕜) •
        b.indicatorSum (fun n ↦ unitSign (b.coord n x)) (A \ B)‖ := by
  classical
  set α : ℝ := A.inf' hAne (fun n ↦ ‖b.coord n x‖)
  let w : X := x - b.proj A x
  let u : X := ((α : ℝ) : 𝕜)⁻¹ • w
  have hw_sup : b.coordSupNorm w ≤ α := b.coordSupNorm_le_iff.mpr fun i ↦ by
    rw [map_sub, coord_proj]; split_ifs with hiA
    · rw [sub_self, norm_zero]; exact hα_pos.le
    · rw [sub_zero]
      exact (Finset.le_inf'_iff hAne _).mpr fun n hnA ↦ (b.isGreedySet_iff x A).mp hAg n hnA i hiA
  have hu_sup : b.coordSupNorm u ≤ 1 := by
    dsimp only [u]; rw [b.coordSupNorm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hα_pos]
    exact (inv_mul_le_iff₀ hα_pos).mpr (by simpa only [mul_one] using hw_sup)
  have hcard_sdiff : (B \ A).card ≤ (A \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter B A
    have h2 := Finset.card_sdiff_add_card_inter A B; rw [Finset.inter_comm] at h2; omega
  have hsupp_u : Disjoint (↑(A \ B) : Set ℕ) (b.support u) :=
    Set.disjoint_left.mpr fun n hn hs ↦ (b.mem_support.mp hs) (by
      dsimp only [u, w]
      rw [map_smul, map_sub, coord_proj, ite_eq_left (Finset.mem_sdiff.mp hn).1, sub_self,
        smul_zero])
  let ε : ℕ → 𝕜 := fun n ↦ unitSign (b.coord n x)
  have hproj := (b.isSymmetricForLargestCoeffsWith_iff_proj hslc.1).mp hslc u (B \ A) (A \ B) ε
    hu_sup hcard_sdiff
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
    hsupp_u ((isUnitSignOn_iff _ _).mpr fun _ _ ↦ norm_unitSign _)
  have hmul := mul_le_mul_of_nonneg_left hproj hα_pos.le
  have hlhs : α * ‖u‖ = ‖w‖ := by
    dsimp only [u]
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hα_pos, mul_inv_cancel_left₀ hα_pos.ne']
  have hrhs_vec : ((α : ℝ) : 𝕜) • (u - b.proj (B \ A) u + b.indicatorSum ε (A \ B)) =
      (x - b.proj (A ∪ B) x) + ((α : ℝ) : 𝕜) • b.indicatorSum ε (A \ B) := by
    dsimp only [u]
    rw [b.proj_smul, ← smul_sub, smul_add, smul_inv_smul₀ (RCLike.ofReal_ne_zero.mpr hα_pos.ne')]
    refine congrArg (· + _) (eq_of_coord_eq b fun i ↦ ?_)
    dsimp only [w]; rw [map_sub, coord_proj, map_sub, coord_proj, map_sub, coord_proj]
    by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB]
  rwa [hlhs, show α * (C_b * ‖u - b.proj (B \ A) u + b.indicatorSum ε (A \ B)‖) =
    C_b * ‖(x - b.proj (A ∪ B) x) + ((α : ℝ) : 𝕜) • b.indicatorSum ε (A \ B)‖ by
      rw [← hrhs_vec, norm_smul, RCLike.norm_ofReal, abs_of_pos hα_pos]; ring] at hmul

/-- **Dilworth–Kalton–Odell–Schlumprecht–Zsak Characterization (forward direction)**:
every `C_g`-greedy basis of a normed space is `C_g`-unconditional and `C_g`-SLC. -/
theorem IsGreedyWith.isUnconditionalWith_and_isSymmetricForLargestCoeffsWith
    {b : MarkushevichBasis 𝕜 X} {C_g : ℝ} (hg : b.IsGreedyWith C_g) :
    b.IsUnconditionalWith C_g ∧ b.IsSymmetricForLargestCoeffsWith C_g := by
  classical
  obtain ⟨hCg0, hCg⟩ := (b.isGreedyWith_iff C_g).mp hg
  refine ⟨(b.isUnconditionalWith_iff C_g).mpr ⟨hCg0, fun A x ↦ ?_⟩,
    ⟨hCg0, fun x A B ε δ hx hAB hAB_disj hAx hBx hε hδ ↦ ?_⟩⟩
  · refine b.forall_of_span_range
      (by
        rw [show {z : X | ‖b.proj A z‖ ≤ C_g * ‖z‖} = {z : X | ‖b.projCLM A z‖ ≤ C_g * ‖z‖} by
          ext z; simp [b.projCLM_apply]]
        exact isClosed_le (b.projCLM A).continuous.norm (continuous_const.mul continuous_norm))
      (fun F c ↦ ?_) x
    let z : X := ∑ n ∈ F, c n • b n
    let M : ℝ := b.coordSupNorm z + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (b.coordSupNorm_nonneg z) one_pos
    let D : Finset ℕ := F \ A
    let y : X := b.proj A z + ((M : ℝ) : 𝕜) • b.unsignedIndicatorSum D
    have hDg : b.IsGreedySet y D := (b.isGreedySet_iff y D).mpr fun n hn k hk ↦ by
      rw [map_add, map_add, coord_proj, coord_proj, map_smul, map_smul, coord_uind, coord_uind,
        ite_eq_right (Finset.mem_sdiff.mp hn).2, ite_eq_left hn, ite_eq_right hk]
      simp only [smul_eq_mul, mul_one, mul_zero, zero_add, add_zero, RCLike.norm_ofReal,
        abs_of_pos hM_pos]
      split_ifs
      · exact (b.norm_coord_le_coordSupNorm z k).trans (by dsimp only [M]; linarith)
      · rw [norm_zero]; exact hM_pos.le
    have hyD : y - b.proj D y = b.proj A z := eq_of_coord_eq b fun i ↦ by
      dsimp only [y]; rw [map_sub, coord_proj, map_add, coord_proj, map_smul, coord_uind]
      by_cases hiD : i ∈ D
      · simp [hiD, (Finset.mem_sdiff.mp hiD).2]
      · simp [hiD]
    have hy_approx : y - ∑ n ∈ D, (((M : ℝ) : 𝕜) - c n) • b n = z := eq_of_coord_eq b fun i ↦ by
      dsimp only [y, z]
      rw [map_sub, map_add, coord_proj, map_smul, coord_uind, b.coord_sum, b.coord_sum]
      by_cases hiA : i ∈ A <;> by_cases hiF : i ∈ F <;> simp [D, hiA, hiF]
    change ‖b.proj A z‖ ≤ C_g * ‖z‖
    exact (hyD ▸ le_gammaError b rfl hDg).trans ((hCg D.card y).trans
      (mul_le_mul_of_nonneg_left (hy_approx ▸ sigmaError_le b D _ rfl) hCg0.le))
  · obtain ⟨hgB, hsubB, _⟩ := slc_test_of_disjoint hx hAB_disj hAx hBx hε hδ
    have hy_approx : (x + b.indicatorSum ε A + b.indicatorSum δ B) - ∑ n ∈ A, ε n • b n =
        x + b.indicatorSum δ B := by rw [← b.indicatorSum_def]; abel
    exact (hsubB ▸ le_gammaError b rfl hgB).trans ((hCg B.card _).trans
      (mul_le_mul_of_nonneg_left (hy_approx ▸ sigmaError_le b A ε hAB) hCg0.le))

/-- **Dilworth–Kalton–Odell–Schlumprecht–Zsak Characterization (converse direction)**:
if `b` is `K_s`-unconditional and `C_b`-SLC in a normed space, then `b` is `(K_s * C_b)`-greedy. -/
theorem IsUnconditionalWith.isGreedyWith_of_isSymmetricForLargestCoeffsWith
    {b : MarkushevichBasis 𝕜 X} {K_s C_b : ℝ}
    (hu : b.IsUnconditionalWith K_s) (hslc : b.IsSymmetricForLargestCoeffsWith C_b) :
    b.IsGreedyWith (K_s * C_b) := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hKs0 : 0 < K_s := ((b.isUnconditionalWith_iff K_s).mp hu).1
  have hprod0 : 0 < K_s * C_b := mul_pos hKs0 hslc.1
  refine (b.isGreedyWith_iff _).mpr ⟨hprod0, fun m x ↦ gammaError_le_of b fun A hAc hAg ↦
    le_mul_sigmaError b hprod0 fun B c hBc ↦ ?_⟩
  set z : X := x - ∑ n ∈ B, c n • b n
  by_cases hAne : A.Nonempty
  · set α : ℝ := A.inf' hAne (fun n ↦ ‖b.coord n x‖)
    have hα_nn : 0 ≤ α := (Finset.le_inf'_iff hAne _).mpr fun _ _ ↦ norm_nonneg _
    by_cases hα0 : α = 0
    · have hw0 : x - b.proj A x = 0 := eq_of_coord_eq b fun i ↦ by
        rw [map_sub, coord_proj, map_zero]; split_ifs with hiA
        · exact sub_self _
        · rw [sub_zero]; exact norm_le_zero_iff.mp (hα0 ▸ (Finset.le_inf'_iff hAne _).mpr
            fun n hnA ↦ (b.isGreedySet_iff x A).mp hAg n hnA i hiA)
      rw [hw0, norm_zero]; exact mul_nonneg hprod0.le (norm_nonneg z)
    · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
      have hslc_step := norm_sub_proj_le_of_slc hslc (hAc.trans hBc.symm) hAg hAne hα_pos
      let F : Finset ℕ := A ∪ B
      let v₀ : X := x - b.proj F x
      have hz_decomp : v₀ + b.proj F z = z := eq_of_coord_eq b fun i ↦ by
        dsimp only [v₀, z]; rw [map_add, map_sub, coord_proj, coord_proj, map_sub, b.coord_sum]
        by_cases hiF : i ∈ F
        · simp [hiF]
        · simp [hiF, show i ∉ B from fun h ↦ hiF (Finset.mem_union_right A h)]
      obtain ⟨p, S, hSF, hp_sum, _, hp_tend, _⟩ := b.exists_tendsto_finiteSupport_disjoint hX F v₀
        fun n hn ↦ by dsimp only [v₀]; rw [map_sub, coord_proj, ite_eq_left hn, sub_self]
      let ε : ℕ → 𝕜 := fun n ↦ unitSign (b.coord n x)
      have hcz : ∀ n ∈ A \ B, b.coord n z = b.coord n x := fun n hnAB ↦ by
        dsimp only [z]
        rw [map_sub, b.coord_sum, ite_eq_right (Finset.mem_sdiff.mp hnAB).2, sub_zero]
      have hstep : ∀ r : ℕ, ‖p r + ((α : ℝ) : 𝕜) • b.indicatorSum ε (A \ B)‖ ≤
          K_s * ‖p r + b.proj F z‖ := fun r ↦ by
        let U : Finset ℕ := S r ∪ F
        let a_r : ℕ → 𝕜 := fun n ↦ if n ∈ S r then b.coord n (p r)
          else if n ∈ A \ B then ((α : ℝ) : 𝕜) * unitSign (b.coord n x) else 0
        let d_r : ℕ → 𝕜 := fun n ↦ if n ∈ S r then b.coord n (p r) else b.coord n z
        have hsum_a : ∑ n ∈ U, a_r n • b n = p r + ((α : ℝ) : 𝕜) • b.indicatorSum ε (A \ B) := by
          rw [Finset.sum_union (hSF r), hp_sum r, b.indicatorSum_def, Finset.smul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n hn ↦ by simp [a_r, hn]) ?_
          have h1 : ∀ n ∈ F, a_r n • b n =
              if n ∈ A \ B then (((α : ℝ) : 𝕜) • (ε n • b n)) else 0 := fun n hn ↦ by
            simp only [a_r, Finset.disjoint_right.mp (hSF r) hn, ↓reduceIte, ε, smul_smul]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans Finset.subset_union_left)]
        have hsum_d : ∑ n ∈ U, d_r n • b n = p r + b.proj F z := by
          rw [Finset.sum_union (hSF r), hp_sum r, b.proj_def]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun n hn ↦ by simp [d_r, hn])
            (Finset.sum_congr rfl fun n hn ↦ by simp [d_r, Finset.disjoint_right.mp (hSF r) hn])
        rw [← hsum_a, ← hsum_d]
        refine hu.norm_sum_le_of_same_unitSign U a_r d_r (fun n _ ↦ ?_) (fun n _ hne ↦ ?_)
        · dsimp only [a_r, d_r]; split_ifs with hnS hnAB
          · exact le_rfl
          · rw [hcz n hnAB, norm_mul, RCLike.norm_ofReal, abs_of_pos hα_pos, norm_unitSign, mul_one]
            exact Finset.inf'_le (fun j ↦ ‖b.coord j x‖) (Finset.mem_sdiff.mp hnAB).1
          · rw [norm_zero]; exact norm_nonneg _
        · dsimp only [a_r, d_r] at hne ⊢; split_ifs with hnS hnAB
          · rfl
          · rw [hcz n hnAB, unitSign_ofReal_mul hα_pos, unitSign_def (unitSign (b.coord n x)),
              ite_eq_right (norm_ne_zero_iff.mp (by rw [norm_unitSign]; exact one_ne_zero)),
              norm_unitSign, RCLike.ofReal_one, inv_one, one_mul]
          · simp [hnS, hnAB] at hne
      have hsame_bound : ‖v₀ + ((α : ℝ) : 𝕜) • b.indicatorSum ε (A \ B)‖ ≤ K_s * ‖z‖ :=
        le_of_tendsto_of_tendsto
          ((hp_tend.add_const (((α : ℝ) : 𝕜) • b.indicatorSum ε (A \ B))).norm)
          (by simpa only [hz_decomp] using ((hp_tend.add_const (b.proj F z)).norm).const_mul K_s)
          (Eventually.of_forall hstep)
      exact (hslc_step.trans (mul_le_mul_of_nonneg_left hsame_bound hslc.1.le)).trans_eq (by ring)
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (hBc.trans (by rw [← hAc, hA0, Finset.card_empty]))
    rw [hA0, b.proj_empty, sub_zero, show z = x by simp [z, hB0]]
    exact le_mul_of_one_le_left (norm_nonneg x)
      (one_le_mul_of_one_le_of_one_le hu.isSchauderWith.one_le hslc.one_le)

/-- **Isometric (`C = 1`) Greedy Characterization**:
`b` is `1`-greedy if and only if `b` is `1`-unconditional and `1`-SLC. -/
theorem isGreedyWith_one_iff (b : MarkushevichBasis 𝕜 X) :
    b.IsGreedyWith 1 ↔ b.IsUnconditionalWith 1 ∧ b.IsSymmetricForLargestCoeffsWith 1 :=
  ⟨fun h ↦ h.isUnconditionalWith_and_isSymmetricForLargestCoeffsWith,
   fun ⟨hu, hslc⟩ ↦ by
     simpa only [one_mul] using hu.isGreedyWith_of_isSymmetricForLargestCoeffsWith hslc⟩

/-- **Albiac–Ansorena Characterization (forward direction)**:
every `C_a`-almost greedy basis of a normed space is `C_a`-quasi-greedy and `C_a`-SLC. -/
theorem IsAlmostGreedyWith.isQuasiGreedyWith_and_isSymmetricForLargestCoeffsWith
    {b : MarkushevichBasis 𝕜 X} {C_a : ℝ} (hag : b.IsAlmostGreedyWith C_a) :
    b.IsQuasiGreedyWith C_a ∧ b.IsSymmetricForLargestCoeffsWith C_a := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  refine ⟨hag.isQuasiGreedyWith, hag.1, fun x A B ε δ hx hAB hAB_disj hAx hBx hε hδ ↦ ?_⟩
  obtain ⟨hgB, hsubB, hsubA⟩ := slc_test_of_disjoint hx hAB_disj hAx hBx hε hδ
  exact (hsubB ▸ le_gammaError b rfl hgB).trans ((hag.2 B.card _).trans
    (mul_le_mul_of_nonneg_left (hsubA ▸ b.projSigmaError_le_norm_sub_proj hX hAB _) hag.1.le))

/-- **Albiac–Ansorena Characterization (converse direction)**:
if `b` is `C_l`-quasi-greedy and `C_b`-SLC in a normed space, then `b` is `(C_l * C_b)`-almost
greedy. -/
theorem IsQuasiGreedyWith.isAlmostGreedyWith_of_isSymmetricForLargestCoeffsWith
    {b : MarkushevichBasis 𝕜 X} {C_l C_b : ℝ}
    (hq : b.IsQuasiGreedyWith C_l) (hslc : b.IsSymmetricForLargestCoeffsWith C_b) :
    b.IsAlmostGreedyWith (C_l * C_b) := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hCl0 : 0 < C_l := ((b.isQuasiGreedyWith_iff C_l).mp hq).1
  have hprod0 : 0 < C_l * C_b := mul_pos hCl0 hslc.1
  refine ⟨hprod0, fun m x ↦ gammaError_le_of b fun A hAc hAg ↦ ?_⟩
  rw [← div_le_iff₀' hprod0, b.projSigmaError_def]
  refine le_csInf ⟨‖x - b.proj (Finset.range m) x‖, Finset.range m, Finset.card_range m, rfl⟩ ?_
  rintro _ ⟨B, hBc, rfl⟩; rw [div_le_iff₀' hprod0]
  by_cases hAne : A.Nonempty
  · set α : ℝ := A.inf' hAne (fun n ↦ ‖b.coord n x‖)
    have hα_nn : 0 ≤ α := (Finset.le_inf'_iff hAne _).mpr fun _ _ ↦ norm_nonneg _
    have hα_out : ∀ j ∉ A, ‖b.coord j x‖ ≤ α := fun j hjA ↦
      (Finset.le_inf'_iff hAne _).mpr fun n hnA ↦ (b.isGreedySet_iff x A).mp hAg n hnA j hjA
    by_cases hα0 : α = 0
    · have hw0 : x - b.proj A x = 0 := eq_of_coord_eq b fun i ↦ by
        rw [map_sub, coord_proj, map_zero]; split_ifs with hiA
        · exact sub_self _
        · rw [sub_zero]; exact norm_le_zero_iff.mp (hα0 ▸ hα_out i hiA)
      rw [hw0, norm_zero]; exact mul_nonneg hprod0.le (norm_nonneg _)
    · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
      have hslc_step := norm_sub_proj_le_of_slc hslc (hAc.trans hBc.symm) hAg hAne hα_pos
      rw [show (x - b.proj (A ∪ B) x) +
          ((α : ℝ) : 𝕜) • b.indicatorSum (fun n ↦ unitSign (b.coord n x)) (A \ B) =
          b.levelTruncation α (x - b.proj B x) (A \ B) from eq_of_coord_eq b fun i ↦ by
        rw [map_add, map_sub, coord_proj, map_smul, coord_ind, smul_eq_mul,
          b.coord_levelTruncation, map_sub, coord_proj]
        by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB]] at hslc_step
      exact (hslc_step.trans (mul_le_mul_of_nonneg_left
        (hq.norm_levelTruncation_le_of_normed hα_nn (x - b.proj B x)
          (fun n hn ↦ by
            rw [map_sub, coord_proj, ite_eq_right (Finset.mem_sdiff.mp hn).2, sub_zero]
            exact Finset.inf'_le (fun j ↦ ‖b.coord j x‖) (Finset.mem_sdiff.mp hn).1)
          (fun j hj ↦ by
            rw [map_sub, coord_proj]; split_ifs with hjB
            · rw [sub_self, norm_zero]; exact hα_nn
            · rw [sub_zero]; exact hα_out j fun hjA ↦ hj (Finset.mem_sdiff.mpr ⟨hjA, hjB⟩)))
        hslc.1.le)).trans_eq (by ring)
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (hBc.trans (by rw [← hAc, hA0, Finset.card_empty]))
    rw [hA0, hB0, b.proj_empty, sub_zero]
    exact le_mul_of_one_le_left (norm_nonneg x)
      (one_le_mul_of_one_le_of_one_le (hq.one_le hX) hslc.one_le)

/-- **Isometric (`C = 1`) Almost Greedy Characterization**:
`b` is `1`-almost greedy if and only if `b` is `1`-SLC. -/
theorem isAlmostGreedyWith_one_iff (b : MarkushevichBasis 𝕜 X) :
    b.IsAlmostGreedyWith 1 ↔ b.IsSymmetricForLargestCoeffsWith 1 := by
  refine ⟨fun h ↦ h.isQuasiGreedyWith_and_isSymmetricForLargestCoeffsWith.2, fun hslc ↦ ?_⟩
  obtain ⟨_, hslc_le⟩ := (b.isSymmetricForLargestCoeffsWith_iff_card_le 1).mp hslc
  have hq : b.IsQuasiGreedyWith 1 :=
    b.isQuasiGreedyWith_one_of_norm_le_norm_add_basis fun x j hx _ hj ↦ by
      simpa only [b.indicatorSum_empty, add_zero, one_mul, b.indicatorSum_def,
        Finset.sum_singleton, one_smul] using hslc_le x ∅ {j} (fun _ ↦ 1) (fun _ ↦ 1) hx
        (by simp) (by simp) (by simp) (by simp [hj])
        (isUnitSign_const_one.isUnitSignOn ∅) (isUnitSign_const_one.isUnitSignOn {j})
  simpa only [one_mul] using hq.isAlmostGreedyWith_of_isSymmetricForLargestCoeffsWith hslc

private lemma norm_proj_le_of_card_le_mul {b : MarkushevichBasis 𝕜 X} {L k : ℕ} {B_bnd : ℝ}
    (hB_nn : 0 ≤ B_bnd) (B : Finset ℕ) (w : X) (hcard : B.card ≤ L * k)
    (hchunk : ∀ S ⊆ B, S.card ≤ k → ‖b.proj S w‖ ≤ B_bnd) :
    ‖b.proj B w‖ ≤ (L : ℝ) * B_bnd := by
  classical
  induction L generalizing B with
  | zero =>
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (by simpa using hcard))
    simp [hB0]
  | succ L ih =>
    by_cases hBk : B.card ≤ k
    · exact (hchunk B Finset.Subset.rfl hBk).trans
        ((one_mul B_bnd).symm.trans_le (mul_le_mul_of_nonneg_right (by push_cast; linarith) hB_nn))
    · obtain ⟨S, hSB, hSc⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_le hBk)
      have hsdiff_card : (B \ S).card ≤ L * k := by
        have h1 := Finset.card_sdiff_add_card_inter B S
        rw [Finset.inter_eq_right.mpr hSB, hSc] at h1
        have : (L + 1) * k = L * k + k := by ring
        omega
      have hsplit : b.proj B w = b.proj S w + b.proj (B \ S) w := by
        rw [b.proj_def, b.proj_def, b.proj_def,
          ← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hSB]
      rw [hsplit]
      exact (norm_add_le _ _).trans ((add_le_add (hchunk S hSB hSc.le)
        (ih (B \ S) hsdiff_card fun T hTB ↦ hchunk T (hTB.trans Finset.sdiff_subset))).trans_eq
        (by push_cast; ring))

private lemma gammaError_ceil_mul_le_of_qg_sd {b : MarkushevichBasis 𝕜 X} {C_q C_sd r : ℝ}
    (hq : b.IsQuasiGreedyWith C_q) (hsd : b.IsSuperDemocraticWith C_sd) (hr : 1 < r) :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ (m : ℕ) (x : X),
      b.gammaError ⌈r * (m : ℝ)⌉₊ x ≤ C_r * b.sigmaError m x := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hp : NormedSpace.IsPSubadditiveNorm X 1 :=
    (NormedSpace.isPSubadditiveNorm_iff X 1).mpr
      ⟨one_pos, le_rfl, norm_nonneg, fun x y ↦ by simpa only [Real.rpow_one] using norm_add_le x y⟩
  have hCq0 : 0 < C_q := ((b.isQuasiGreedyWith_iff C_q).mp hq).1
  obtain ⟨hCsd0, hsd_le⟩ := (b.isSuperDemocraticWith_iff C_sd).mp hsd
  set Γ : ℝ := (1 + C_q ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) * C_q * etaP 1 C_q
  have hΓ0 : 0 < Γ := by have := etaP_pos one_pos hCq0; positivity
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  let L : ℕ := ⌈(r - 1)⁻¹⌉₊
  have hL_pos : 0 < L := Nat.ceil_pos.mpr (inv_pos.mpr hr1_pos)
  set C_r : ℝ := C_q + 2 * (L : ℝ) * C_sd * Γ
  have hCr0 : 0 < C_r := by positivity
  refine ⟨C_r, hCr0, fun m x ↦ gammaError_le_of b fun A hAc hAg ↦
    le_mul_sigmaError b hCr0 fun B c hBc ↦ ?_⟩
  set y : X := x - ∑ n ∈ B, c n • b n
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Nat.cast_zero, mul_zero, Nat.ceil_zero] at hAc
    rw [Finset.card_eq_zero.mp hAc, b.proj_empty, sub_zero,
      show y = x by simp [y, Finset.card_eq_zero.mp hBc]]
    exact (le_mul_of_one_le_left (norm_nonneg x) (hq.one_le hX)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg x))
  · set M : ℕ := ⌈r * (m : ℝ)⌉₊
    have hm_lt_M : m < M := Nat.cast_lt.mp <| by
      have hm_lt : (m : ℝ) < r * (m : ℝ) :=
        (one_mul (m : ℝ)).symm.trans_lt (mul_lt_mul_of_pos_right hr (Nat.cast_pos.mpr hm_pos))
      exact hm_lt.trans_le (Nat.le_ceil _)
    set k : ℕ := M - m
    have hk_pos : 0 < k := Nat.sub_pos_of_lt hm_lt_M
    have hm_le_Lk : m ≤ L * k := Nat.cast_le.mp <| by
      have h1 : (r - 1) * (m : ℝ) ≤ (k : ℝ) := by
        rw [show (k : ℝ) = (M : ℝ) - (m : ℝ) from Nat.cast_sub hm_lt_M.le]
        linarith [Nat.le_ceil (r * (m : ℝ))]
      calc (m : ℝ) ≤ (r - 1)⁻¹ * (k : ℝ) := (le_inv_mul_iff₀ hr1_pos).mpr h1
        _ ≤ (L : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg k)
        _ = ((L * k : ℕ) : ℝ) := by push_cast; rfl
    have hk_le_AB : k ≤ (A \ B).card := by
      have h1 := Finset.card_sdiff_add_card_inter A B
      have h2 : (A ∩ B).card ≤ m := (Finset.card_le_card Finset.inter_subset_right).trans_eq hBc
      omega
    have hAB_ne : (A \ B).Nonempty := Finset.card_pos.mp (hk_pos.trans_le hk_le_AB)
    set β : ℝ := (A \ B).inf' hAB_ne (fun n ↦ ‖b.coord n x‖)
    have hβ_nn : 0 ≤ β := (Finset.le_inf'_iff hAB_ne _).mpr fun _ _ ↦ norm_nonneg _
    have hβ_outA : ∀ j ∉ A, ‖b.coord j x‖ ≤ β := fun j hjA ↦
      (Finset.le_inf'_iff hAB_ne _).mpr fun n hn ↦
        (b.isGreedySet_iff x A).mp hAg n (Finset.mem_sdiff.mp hn).1 j hjA
    have hcy_offB : ∀ j ∉ B, b.coord j y = b.coord j x := fun j hjB ↦ by
      dsimp only [y]; rw [map_sub, b.coord_sum, ite_eq_right hjB, sub_zero]
    let G : Finset ℕ := (A \ B) ∪ B.filter (fun n ↦ β < ‖b.coord n y‖)
    have hk_le_G : k ≤ G.card := hk_le_AB.trans (Finset.card_le_card Finset.subset_union_left)
    have hG_ne : G.Nonempty := Finset.card_pos.mp (hk_pos.trans_le hk_le_G)
    have hG_ge : ∀ n ∈ G, β ≤ ‖b.coord n y‖ := fun n hn ↦ by
      rcases Finset.mem_union.mp hn with hnAB | hnB
      · rw [hcy_offB n (Finset.mem_sdiff.mp hnAB).2]
        exact Finset.inf'_le (fun i ↦ ‖b.coord i x‖) hnAB
      · exact (Finset.mem_filter.mp hnB).2.le
    have hG_out : ∀ j ∉ G, ‖b.coord j y‖ ≤ β := fun j hjG ↦ by
      by_cases hjB : j ∈ B
      · exact not_lt.mp fun hgt ↦ hjG (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjB, hgt⟩))
      · rw [hcy_offB j hjB]
        exact hβ_outA j fun hjA ↦ hjG (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hjA, hjB⟩))
    have hGg : b.IsGreedySet y G :=
      (b.isGreedySet_iff y G).mpr fun n hn j hj ↦ (hG_out j hj).trans (hG_ge n hn)
    set w : X := (x - b.proj A x) - (y - b.proj G y)
    have hw_eq_projB : w = b.proj B w := eq_of_coord_eq b fun i ↦ by
      rw [coord_proj]; split_ifs with hiB; · rfl
      · dsimp only [w]; rw [map_sub, map_sub, map_sub, coord_proj, coord_proj, hcy_offB i hiB]
        have hiff : i ∈ G ↔ i ∈ A := by simp [G, hiB]
        simp [hiff]
    have hw_coord : ∀ i ∈ B, ‖b.coord i w‖ ≤ 2 * β := fun i _ ↦ by
      have hbd : ∀ (u : X) (S : Finset ℕ), (∀ j ∉ S, ‖b.coord j u‖ ≤ β) →
          ‖b.coord i (u - b.proj S u)‖ ≤ β := fun u S hS ↦ by
        rw [map_sub, coord_proj]; split_ifs with hi
        · rw [sub_self, norm_zero]; exact hβ_nn
        · rw [sub_zero]; exact hS i hi
      dsimp only [w]; rw [map_sub]
      linarith [norm_sub_le (b.coord i (x - b.proj A x)) (b.coord i (y - b.proj G y)),
        hbd x A hβ_outA, hbd y G hG_out]
    have hw_norm : ‖w‖ ≤ 2 * (L : ℝ) * C_sd * Γ * ‖y‖ := by
      rw [hw_eq_projB]
      refine (norm_proj_le_of_card_le_mul (B_bnd := 2 * C_sd * Γ * ‖y‖) (by positivity) B w
        (hBc.trans_le hm_le_Lk) fun S hSB hSk ↦ ?_).trans_eq (by ring)
      obtain ⟨ε, hε, hconv⟩ := b.norm_add_proj_le_exists_unitSign 0 w (by positivity) S
        fun i hi ↦ hw_coord i (hSB hi)
      rw [zero_add, zero_add, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at hconv
      have hsd_step := hsd_le S G ε (fun n ↦ unitSign (b.coord n y)) (hSk.trans hk_le_G) hε
        ((isUnitSignOn_iff _ _).mpr fun _ _ ↦ norm_unitSign _)
      have hβ_inf : β ≤ G.inf' hG_ne (fun n ↦ ‖b.coord n y‖) :=
        (Finset.le_inf'_iff hG_ne _).mpr hG_ge
      have hU_eq : G.inf' hG_ne (fun n ↦ ‖b.coord n y‖) *
          ‖b.indicatorSum (fun n ↦ unitSign (b.coord n y)) G‖ = ‖b.restrictedTruncation y G‖ := by
        rw [b.restrictedTruncation_of_nonempty y hG_ne, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (hβ_nn.trans hβ_inf)]
      have hU_le : ‖b.restrictedTruncation y G‖ ≤ Γ * ‖y‖ :=
        hq.norm_restrictedTruncation_le_of_isPSubadditiveNorm hX hp y hGg
      calc ‖b.proj S w‖ ≤ (2 * β) * ‖b.indicatorSum ε S‖ := hconv
        _ ≤ (2 * G.inf' hG_ne (fun n ↦ ‖b.coord n y‖)) *
              (C_sd * ‖b.indicatorSum (fun n ↦ unitSign (b.coord n y)) G‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hβ_inf zero_le_two) hsd_step
              (norm_nonneg _) (mul_nonneg zero_le_two (hβ_nn.trans hβ_inf))
        _ = 2 * C_sd * ‖b.restrictedTruncation y G‖ := by rw [← hU_eq]; ring
        _ ≤ 2 * C_sd * Γ * ‖y‖ :=
            (mul_le_mul_of_nonneg_left hU_le (by positivity)).trans_eq (by ring)
    rw [show x - b.proj A x = (y - b.proj G y) + w by dsimp only [w]; abel]
    exact (norm_add_le _ _).trans
      ((add_le_add (hq.norm_sub_proj_le hX y hGg) hw_norm).trans_eq (by dsimp only [C_r]; ring))

private lemma isEqualDemocratic_of_gammaError_ceil_mul {b : MarkushevichBasis 𝕜 X} {r C : ℝ}
    (hr : 1 < r) (hC : 0 < C)
    (hγ : ∀ (m : ℕ) (x : X), b.gammaError ⌈r * (m : ℝ)⌉₊ x ≤ C * b.sigmaError m x) :
    b.IsQuasiGreedy ∧ b.IsEqualDemocratic := by
  classical
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hq : b.IsQuasiGreedy := b.isQuasiGreedy_of_gammaError_ceil_mul_le hr.le hC fun m x ↦
    (hγ m x).trans (mul_le_mul_of_nonneg_left (b.sigmaError_le_norm hX m x) hC.le)
  obtain ⟨C_q, hCq⟩ := b.isQuasiGreedy_iff.mp hq
  have hCq0 : 0 < C_q := ((b.isQuasiGreedyWith_iff C_q).mp hCq).1
  have hdisj_ratio : ∀ E F : Finset ℕ, Disjoint E F → r * (E.card : ℝ) ≤ (F.card : ℝ) →
      ‖b.unsignedIndicatorSum E‖ ≤ C_q * C * ‖b.unsignedIndicatorSum F‖ :=
    fun E F hEF hcard ↦ by
      obtain ⟨Λ, hΛF, hΛc⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.mpr hcard)
      let y : X := b.unsignedIndicatorSum (E ∪ F)
      obtain ⟨hΛg, hyΛ⟩ := uind_greedy_sub b (hΛF.trans Finset.subset_union_right)
      obtain ⟨hFΛg, hsubE⟩ :=
        uind_greedy_sub b (Finset.sdiff_subset_sdiff Finset.subset_union_right le_rfl :
          F \ Λ ⊆ (E ∪ F) \ Λ)
      have hsdiff_E : ((E ∪ F) \ Λ) \ (F \ Λ) = E := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
        refine ⟨fun ⟨⟨hiEF, hiΛ⟩, hnot⟩ ↦ hiEF.resolve_right fun hiF ↦ hnot ⟨hiF, hiΛ⟩,
          fun hiE ↦ ⟨⟨Or.inl hiE, fun hiΛ ↦ Finset.disjoint_left.mp hEF hiE (hΛF hiΛ)⟩,
            fun ⟨hiF, _⟩ ↦ Finset.disjoint_left.mp hEF hiE hiF⟩⟩
      rw [hsdiff_E, ← hyΛ] at hsubE
      have hy_approx : y - ∑ n ∈ E, (1 : 𝕜) • b n = b.unsignedIndicatorSum F := by
        simp only [y, b.unsignedIndicatorSum_def, Finset.sum_union hEF, one_smul,
          add_sub_cancel_left]
      exact (hsubE ▸ hCq.norm_sub_proj_le hX _ (hyΛ.symm ▸ hFΛg)).trans
        ((mul_le_mul_of_nonneg_left ((le_gammaError b hΛc hΛg).trans (hγ E.card y)) hCq0.le).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hy_approx ▸ sigmaError_le b E _ rfl) hC.le) hCq0.le).trans_eq (by ring)))
  have hgen_ratio : ∀ A B : Finset ℕ, (r ^ 2 + r) * (A.card : ℝ) ≤ (B.card : ℝ) →
      ‖b.unsignedIndicatorSum A‖ ≤ (C_q * C) ^ 2 * ‖b.unsignedIndicatorSum B‖ :=
    fun A B hcard ↦ by
      rcases Nat.eq_zero_or_pos A.card with hA0 | hA_pos
      · rw [Finset.card_eq_zero.mp hA0, b.unsignedIndicatorSum_empty, norm_zero]; positivity
      · obtain ⟨D, hDc, hFD, _⟩ := exists_ico_disjoint (A ∪ B) ⌈r * (A.card : ℝ)⌉₊ 0
        have hr0 : 0 < r := zero_lt_one.trans hr
        have hDB_card : r * (D.card : ℝ) ≤ (B.card : ℝ) := by
          have hD_lt := hDc ▸ Nat.ceil_lt_add_one (mul_nonneg hr0.le (Nat.cast_nonneg A.card))
          have h1_le : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_pos
          exact (mul_le_mul_of_nonneg_left (by linarith : (D.card : ℝ) ≤ (r + 1) * (A.card : ℝ))
            hr0.le).trans ((by ring : r * ((r + 1) * (A.card : ℝ)) =
              (r ^ 2 + r) * (A.card : ℝ)).trans_le hcard)
        exact ((hdisj_ratio A D (hFD.mono_left Finset.subset_union_left)
          (hDc ▸ Nat.le_ceil _)).trans (mul_le_mul_of_nonneg_left
            (hdisj_ratio D B (hFD.mono_left Finset.subset_union_right).symm hDB_card)
            (by positivity))).trans_eq (by ring)
  obtain ⟨c₁, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)
  have hr2_pos : 0 < r ^ 2 + r := by positivity
  let P : ℕ := ⌈2 * (r ^ 2 + r)⌉₊
  have hP_pos : 0 < P := Nat.ceil_pos.mpr (by positivity)
  set C_ed : ℝ := max ((P : ℝ) * (C_q * C) ^ 2) ((P : ℝ) * c₂ ^ 2)
  refine ⟨hq, ⟨C_ed, by positivity, fun A B hAB ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos A.card with hA0 | hA_pos
  · rw [Finset.card_eq_zero.mp hA0, b.unsignedIndicatorSum_empty, norm_zero]; positivity
  · by_cases hlt_P : A.card < P
    · obtain ⟨n₀, hn₀B⟩ := Finset.card_pos.mp (hAB ▸ hA_pos)
      have hB_low : 1 ≤ c₂ * ‖b.unsignedIndicatorSum B‖ := by
        simpa only [coord_uind, ite_eq_left hn₀B, norm_one] using hcn n₀ (b.unsignedIndicatorSum B)
      have hA_up : ‖b.unsignedIndicatorSum A‖ ≤ (P : ℝ) * c₂ := by
        rw [b.unsignedIndicatorSum_def]
        exact (norm_sum_le A _).trans ((Finset.sum_le_sum fun n _ ↦ (hbn n).2).trans
          (by simp only [sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt_P.le) hc₂.le))
      exact ((mul_one ((P : ℝ) * c₂)) ▸ hA_up).trans ((mul_le_mul_of_nonneg_left hB_low
        (by positivity)).trans ((by ring : (P : ℝ) * c₂ * (c₂ * ‖b.unsignedIndicatorSum B‖) =
          ((P : ℝ) * c₂ ^ 2) * ‖b.unsignedIndicatorSum B‖).trans_le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))
    · have hP_le : P ≤ B.card := hAB ▸ Nat.not_lt.mp hlt_P
      let s : ℕ := ⌊(B.card : ℝ) / (r ^ 2 + r)⌋₊
      have hs_pos : 1 ≤ s := by
        have h2 : 2 ≤ s := Nat.le_floor <| (le_div_iff₀ hr2_pos).mpr <|
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hP_le)
        omega
      have hA_le_Ps : A.card ≤ P * s := hAB.trans_le <| Nat.cast_le.mp <| by
        have hlt := Nat.lt_floor_add_one ((B.card : ℝ) / (r ^ 2 + r))
        have h1s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        have hdiv : (B.card : ℝ) / (r ^ 2 + r) ≤ 2 * (s : ℝ) := by dsimp only [s] at *; linarith
        have hB_le : (B.card : ℝ) ≤ (2 * (r ^ 2 + r)) * (s : ℝ) := by
          have := (div_le_iff₀ hr2_pos).mp hdiv; linarith
        exact hB_le.trans ((mul_le_mul_of_nonneg_right (Nat.le_ceil _)
          (Nat.cast_nonneg s)).trans_eq (by push_cast; rfl))
      have hpS : ∀ S ⊆ A, b.proj S (b.unsignedIndicatorSum A) = b.unsignedIndicatorSum S :=
        fun S hSA ↦ eq_of_coord_eq b fun i ↦ by
          rw [coord_proj, coord_uind, coord_uind]
          by_cases hiS : i ∈ S
          · simp [hiS, hSA hiS]
          · simp [hiS]
      rw [← hpS A Finset.Subset.rfl]
      refine ((norm_proj_le_of_card_le_mul
        (B_bnd := (C_q * C) ^ 2 * ‖b.unsignedIndicatorSum B‖) (by positivity) A
        (b.unsignedIndicatorSum A) hA_le_Ps fun S hSA hSs ↦ ?_).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      rw [hpS S hSA]
      exact hgen_ratio S B ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hSs) hr2_pos.le).trans
        ((mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hr2_pos.le))
          hr2_pos.le).trans_eq (mul_div_cancel₀ _ hr2_pos.ne')))

/-- **Dilworth–Kalton–Kutzarova–Temlyakov Five-Way Characterization**:
for any semi-normalized Markushevich basis `b` of a normed space, almost greediness,
quasi-greediness with super-democracy, quasi-greediness with equal-democracy, multiplicative
enlarged greedy bounds for all `r > 1`, and multiplicative enlarged greedy bounds for some `r > 1`
are all equivalent. -/
theorem isAlmostGreedy_tfae (b : MarkushevichBasis 𝕜 X) :
    List.TFAE
      [b.IsAlmostGreedy,
       b.IsQuasiGreedy ∧ b.IsSuperDemocratic,
       b.IsQuasiGreedy ∧ b.IsEqualDemocratic,
       ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 < C ∧
         ∀ (m : ℕ) (x : X), b.gammaError ⌈r * (m : ℝ)⌉₊ x ≤ C * b.sigmaError m x,
       ∃ r : ℝ, 1 < r ∧ ∃ C : ℝ, 0 < C ∧
         ∀ (m : ℕ) (x : X), b.gammaError ⌈r * (m : ℝ)⌉₊ x ≤ C * b.sigmaError m x] := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  tfae_have 1 → 2 := fun ⟨C, hag⟩ ↦
    let ⟨hq, hslc⟩ := hag.isQuasiGreedyWith_and_isSymmetricForLargestCoeffsWith
    ⟨b.isQuasiGreedy_iff.mpr ⟨C, hq⟩,
     b.isSuperDemocratic_iff.mpr ⟨C ^ 2, hslc.isSuperDemocraticWith_sq⟩⟩
  tfae_have 2 → 3 := fun ⟨hq, hsd⟩ ↦
    let ⟨C, hsdC⟩ := b.isSuperDemocratic_iff.mp hsd
    ⟨hq, ⟨C, hsdC.isDemocraticWith.isEqualDemocraticWith⟩⟩
  tfae_have 3 → 2 := fun ⟨hq, hed⟩ ↦
    ⟨hq, (b.isDemocratic_iff_isSuperDemocratic_of_isQuasiGreedy hX hq).mp
      ((isEqualDemocratic_iff_isDemocratic_of_isQuasiGreedy hq).mp hed)⟩
  tfae_have 2 → 1 := by
    rintro ⟨hq, hsd⟩
    obtain ⟨C_l, hql⟩ := b.isQuasiGreedy_iff.mp hq
    obtain ⟨C_sd, hsdc⟩ := b.isSuperDemocratic_iff.mp hsd
    have hCl0 : 0 < C_l := ((b.isQuasiGreedyWith_iff C_l).mp hql).1
    obtain ⟨hCsd0, hsd_le⟩ := (b.isSuperDemocraticWith_iff C_sd).mp hsdc
    have hslc : b.IsSymmetricForLargestCoeffsWith (C_l + C_sd * (1 + C_l)) := by
      refine ⟨by positivity, fun x A B ε δ hx hAB _ _ hBx hε hδ ↦ ?_⟩
      let y : X := x + b.indicatorSum δ B
      obtain ⟨hBg, hyB⟩ := isGreedySet_add_indicatorSum hx hBx hδ
      have hx_le : ‖x‖ ≤ C_l * ‖y‖ := hyB ▸ hql.norm_sub_proj_le hX y hBg
      have hB_le : ‖b.indicatorSum δ B‖ ≤ (1 + C_l) * ‖y‖ := by
        rw [show b.indicatorSum δ B = y - x from eq_sub_of_add_eq' rfl]
        linarith [norm_sub_le y x]
      have hA_le : ‖b.indicatorSum ε A‖ ≤ C_sd * ((1 + C_l) * ‖y‖) :=
        (hsd_le A B ε δ hAB.le hε hδ).trans (mul_le_mul_of_nonneg_left hB_le hCsd0.le)
      exact (norm_add_le _ _).trans ((add_le_add hx_le hA_le).trans_eq (by ring))
    exact ⟨_, hql.isAlmostGreedyWith_of_isSymmetricForLargestCoeffsWith hslc⟩
  tfae_have 2 → 4 := fun ⟨hq, hsd⟩ r hr ↦
    let ⟨_, hCq⟩ := b.isQuasiGreedy_iff.mp hq
    let ⟨_, hCsd⟩ := b.isSuperDemocratic_iff.mp hsd
    gammaError_ceil_mul_le_of_qg_sd hCq hCsd hr
  tfae_have 4 → 5 := fun h ↦ ⟨2, one_lt_two, h 2 one_lt_two⟩
  tfae_have 5 → 3 := fun ⟨_, hr, _, hC, hγ⟩ ↦ isEqualDemocratic_of_gammaError_ceil_mul hr hC hγ
  tfae_finish

end Characterizations
end MarkushevichBasis

/-! ### Section 4: Concrete witnesses on `SchreierSpace 𝕜` and `C₀(ℕ, ℝ)` -/

section SchreierWitnesses

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Positive witness: the canonical basis of `SchreierSpace 𝕜` is almost greedy. -/
theorem schreier_isAlmostGreedy :
    (NullSolidSeq.markushevichBasis 𝕜 schreierWeightFamily).IsAlmostGreedy := by
  let b := NullSolidSeq.markushevichBasis 𝕜 schreierWeightFamily
  have h := b.isAlmostGreedy_tfae.out 2 1
  exact h.mp ⟨b.isQuasiGreedy_iff.mpr ⟨1, schreier_isQuasiGreedyWith_one 𝕜⟩,
    b.isSuperDemocratic_iff.mpr ⟨2, schreier_isSuperDemocraticWith_two 𝕜⟩⟩

/-- Negative witness: although `1`-unconditional and `1`-quasi-greedy, the canonical basis of
`SchreierSpace 𝕜` is not `1`-almost greedy. -/
theorem not_schreier_isAlmostGreedyWith_one :
    ¬ (NullSolidSeq.markushevichBasis 𝕜 schreierWeightFamily).IsAlmostGreedyWith 1 := fun h ↦ by
  have hsd := (((NullSolidSeq.markushevichBasis 𝕜
    schreierWeightFamily).isAlmostGreedyWith_one_iff).mp h).isSuperDemocraticWith_sq
  rw [one_pow] at hsd
  exact not_schreier_isDemocraticWith_one 𝕜 hsd.isDemocraticWith

end SchreierWitnesses
end GreedyBasis

namespace ZeroAtInftyContinuousMap

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical basis is `1`-almost greedy. -/
theorem markushevichBasis_isAlmostGreedyWith_one :
    markushevichBasis.IsAlmostGreedyWith 1 :=
  markushevichBasis_isGreedyWith_one.isAlmostGreedyWith

/-- Positive witness: `C₀(ℕ, ℝ)`'s canonical basis is `1`-SLC. -/
theorem markushevichBasis_isSymmetricForLargestCoeffsWith_one :
    markushevichBasis.IsSymmetricForLargestCoeffsWith 1 :=
  (markushevichBasis.isAlmostGreedyWith_one_iff).mp markushevichBasis_isAlmostGreedyWith_one

end ZeroAtInftyContinuousMap
