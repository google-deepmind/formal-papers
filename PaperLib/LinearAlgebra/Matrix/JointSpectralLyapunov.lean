/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.JointSpectralBlock

/-!
# Piecewise-Quadratic JSR Lyapunov Norm and Convex-Hull Trajectory Convergence

For a nonempty bounded family `S` of finite real square matrices and any `β > 0` strictly
exceeding `Matrix.jointSpectralRadius S`, the scaled squared word-norm supremum series
`PaperLib.Matrix.jsrLyapunovFun S β x = ∑' k : ℕ, (β⁻¹) ^ (2 * k) * wordVecSupSq S k x`
converges and is uniformly equivalent to `‖x‖₂ ^ 2`. Its square root
`PaperLib.Matrix.jsrLyapunovNorm S β` is a vector norm on `ι → ℝ` contracting every `A ∈ S`—and
every `A ∈ convexHull ℝ S`—by `β`, so convex-hull switching trajectories decay at rate `β` and
converge to `0` when `Matrix.jointSpectralRadius S < 1`. All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.wordVecSupSq`: supremum of squared Euclidean norms of length-`k` matrix word
  actions from `S`, guarded to `0` when `S` is empty or unbounded.
* `PaperLib.Matrix.jsrLyapunovFun`: piecewise-quadratic Rota–Strang Lyapunov function
  `∑' k : ℕ, (β⁻¹) ^ (2 * k) * wordVecSupSq S k x`.
* `PaperLib.Matrix.jsrLyapunovNorm`: piecewise-quadratic JSR Lyapunov norm
  `Real.sqrt (jsrLyapunovFun S β x)`.

## Main results

* `PaperLib.Matrix.wordVecSupSq_nonneg`, `PaperLib.Matrix.wordVecSupSq_zero`,
  `PaperLib.Matrix.norm_sq_mulVec_le_wordVecSupSq`,
  `PaperLib.Matrix.wordVecSupSq_le_jointProductL2OpNormSup_sq`,
  `PaperLib.Matrix.wordVecSupSq_succ_mulVec_le`: elementary properties, operator-norm
  majorization, and word-extension inequality for `wordVecSupSq`.
* `PaperLib.Matrix.summable_jsrLyapunovFun`, `PaperLib.Matrix.jsrLyapunovFun_bounds`,
  `PaperLib.Matrix.jsrLyapunovNorm_bounds`, `PaperLib.Matrix.jsrLyapunovNorm_eq_zero_iff`,
  `PaperLib.Matrix.jsrLyapunovNorm_add_le`: geometric summability, uniform Euclidean equivalence,
  and vector-norm axioms for `jsrLyapunovNorm S β`.
* `PaperLib.Matrix.jsrLyapunovFun_mulVec_le_of_mem`,
  `PaperLib.Matrix.jsrLyapunovNorm_mulVec_le_of_mem`,
  `PaperLib.Matrix.jsrLyapunovNorm_mulVec_le`, `PaperLib.Matrix.jsrLyapunovFun_mulVec_le`:
  mode-wise and convex-hull contraction by `β` (resp. `β ^ 2`).
* `PaperLib.Matrix.jsrLyapunov_trajectory_decay`,
  `PaperLib.Matrix.tendsto_trajectory_zero_of_jointSpectralRadius_lt_one`: switching-trajectory
  geometric decay and convergence to `0` for `convexHull ℝ S`.

## Implementation notes

`PaperLib.Matrix.wordVecSupSq` is guarded to `0` via `sSup ∅ = 0` whenever `S` is empty or
unbounded, and `PaperLib.Matrix.jsrLyapunovFun` is defined via `tsum` (`∑'`), which evaluates to
`0` outside the convergent regime `jointSpectralRadius S < β`.

## References

* G.-C. Rota and G. Strang, *A note on the joint spectral radius*, Indag. Math. (Proc.) **63**
  (1960), 379–381, `doi:10.1016/s1385-7258(60)50046-1`.
* R. Jungers, *The Joint Spectral Radius: Theory and Applications*, Lecture Notes in Control and
  Information Sciences **385**, Springer, 2009, `doi:10.1007/978-3-540-95980-9`,
  ISBN 978-3-540-95979-3.
* Donghwan Lee, *Spectral Analysis of Heavy-Ball Q-value Iteration*, arXiv:2607.22627 (2026)
  (source licensed under CC BY 4.0).

## Tags

joint spectral radius, Lyapunov norm, Rota-Strang, convex hull, switched linear system
-/

public section

open Filter
open scoped Matrix Topology Matrix.Norms.Operator

namespace PaperLib.Matrix

open _root_.Matrix

section LyapunovDefs

section VecNorm

variable {ι : Type*} [Fintype ι]

private noncomputable def eucNorm (x : ι → ℝ) : ℝ := ‖(WithLp.equiv 2 (ι → ℝ)).symm x‖

private lemma eucNorm_def (x : ι → ℝ) : eucNorm x = ‖(WithLp.equiv 2 (ι → ℝ)).symm x‖ := rfl

private lemma eucNorm_nonneg (x : ι → ℝ) : 0 ≤ eucNorm x := norm_nonneg _

private lemma eucNorm_zero : eucNorm (0 : ι → ℝ) = 0 := by simp [eucNorm_def]

private lemma eucNorm_smul (c : ℝ) (x : ι → ℝ) : eucNorm (c • x) = |c| * eucNorm x := by
  rw [eucNorm_def, eucNorm_def]
  exact (norm_smul c ((WithLp.equiv 2 (ι → ℝ)).symm x)).trans (by rw [Real.norm_eq_abs])

private lemma eucNorm_add_le (x y : ι → ℝ) : eucNorm (x + y) ≤ eucNorm x + eucNorm y :=
  norm_add_le ((WithLp.equiv 2 (ι → ℝ)).symm x) ((WithLp.equiv 2 (ι → ℝ)).symm y)

private lemma eucNorm_eq_zero_iff (x : ι → ℝ) : eucNorm x = 0 ↔ x = 0 := by
  rw [eucNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ (WithLp.equiv 2 (ι → ℝ)).symm.injective (by simpa using h),
    fun h ↦ by simp [h]⟩

end VecNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eucNorm_mulVec_le (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    eucNorm (A *ᵥ x) ≤ l2OpNorm A * eucNorm x := by
  simpa [eucNorm_def] using l2OpNorm_mulVec_le A ((WithLp.equiv 2 (ι → ℝ)).symm x)

/-- Supremum of squared Euclidean norms `‖(M_0 * ⋯ * M_{k-1}) *ᵥ x‖₂ ^ 2` over length-`k`
matrix words from `S`, guarded to `0` when `S` is empty or unbounded. -/
noncomputable def wordVecSupSq (S : Set (Matrix ι ι ℝ)) (k : ℕ) (x : ι → ℝ) : ℝ :=
  sSup {y : ℝ | S.Nonempty ∧ Bornology.IsBounded S ∧
    ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧
      y = ‖(WithLp.equiv 2 (ι → ℝ)).symm ((List.ofFn f).prod *ᵥ x)‖ ^ 2}

/-- Definitional unfolding of `PaperLib.Matrix.wordVecSupSq`. -/
theorem wordVecSupSq_def (S : Set (Matrix ι ι ℝ)) (k : ℕ) (x : ι → ℝ) :
    wordVecSupSq S k x =
      sSup {y : ℝ | S.Nonempty ∧ Bornology.IsBounded S ∧
        ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧
          y = ‖(WithLp.equiv 2 (ι → ℝ)).symm ((List.ofFn f).prod *ᵥ x)‖ ^ 2} := by
  rfl

/-- Piecewise-quadratic JSR Lyapunov function
`∑' k : ℕ, (β⁻¹) ^ (2 * k) * wordVecSupSq S k x`. -/
noncomputable def jsrLyapunovFun (S : Set (Matrix ι ι ℝ)) (β : ℝ) (x : ι → ℝ) : ℝ :=
  ∑' k : ℕ, (β⁻¹) ^ (2 * k) * wordVecSupSq S k x

/-- Definitional unfolding of `PaperLib.Matrix.jsrLyapunovFun`. -/
theorem jsrLyapunovFun_def (S : Set (Matrix ι ι ℝ)) (β : ℝ) (x : ι → ℝ) :
    jsrLyapunovFun S β x = ∑' k : ℕ, (β⁻¹) ^ (2 * k) * wordVecSupSq S k x := by
  rfl

/-- Piecewise-quadratic JSR Lyapunov norm `Real.sqrt (jsrLyapunovFun S β x)`. -/
noncomputable def jsrLyapunovNorm (S : Set (Matrix ι ι ℝ)) (β : ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt (jsrLyapunovFun S β x)

/-- Definitional unfolding of `PaperLib.Matrix.jsrLyapunovNorm`. -/
theorem jsrLyapunovNorm_def (S : Set (Matrix ι ι ℝ)) (β : ℝ) (x : ι → ℝ) :
    jsrLyapunovNorm S β x = Real.sqrt (jsrLyapunovFun S β x) := by
  rfl

end LyapunovDefs

section WordVecSupSqAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma wordVecSupSq_word_le {S : Set (Matrix ι ι ℝ)} (hSne : S.Nonempty)
    (hS : Bornology.IsBounded S) {k : ℕ} {f : Fin k → Matrix ι ι ℝ} (hf : ∀ r, f r ∈ S)
    (x : ι → ℝ) :
    eucNorm ((List.ofFn f).prod *ᵥ x) ^ 2 ≤
      jointProductL2OpNormSup S k ^ 2 * eucNorm x ^ 2 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · by_cases hι : Nonempty ι
    · rw [List.ofFn_zero, List.prod_nil, one_mulVec,
        jointProductL2OpNormSup_zero hSne hS, one_pow, one_mul]
    · have hem : IsEmpty ι := not_nonempty_iff.mp hι
      have hx0 : x = 0 := Subsingleton.elim _ _
      simp [hx0, eucNorm_zero]
  · have h1 : eucNorm ((List.ofFn f).prod *ᵥ x) ≤ jointProductL2OpNormSup S k * eucNorm x :=
      (eucNorm_mulVec_le _ x).trans <| mul_le_mul_of_nonneg_right
        (l2OpNorm_list_prod_le_jointProductL2OpNormSup hS hk hf) (eucNorm_nonneg x)
    have hsq := sq_le_sq₀ (eucNorm_nonneg _)
      (mul_nonneg (jointProductL2OpNormSup_nonneg S k) (eucNorm_nonneg x)) |>.mpr h1
    simpa [mul_pow] using hsq

private lemma bddAbove_wordVecSupSq_set (S : Set (Matrix ι ι ℝ)) (k : ℕ) (x : ι → ℝ) :
    BddAbove {y : ℝ | S.Nonempty ∧ Bornology.IsBounded S ∧
      ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧
        y = ‖(WithLp.equiv 2 (ι → ℝ)).symm ((List.ofFn f).prod *ᵥ x)‖ ^ 2} := by
  by_cases hcond : S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨hSne, hS⟩ := hcond
    refine ⟨jointProductL2OpNormSup S k ^ 2 * eucNorm x ^ 2, ?_⟩
    rintro y ⟨_, _, f, hf, rfl⟩
    exact wordVecSupSq_word_le hSne hS hf x
  · have hem : {y : ℝ | S.Nonempty ∧ Bornology.IsBounded S ∧
        ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧
          y = ‖(WithLp.equiv 2 (ι → ℝ)).symm ((List.ofFn f).prod *ᵥ x)‖ ^ 2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2, _⟩ ↦ hcond ⟨h1, h2⟩
    rw [hem]
    exact bddAbove_empty

private lemma wordVecSupSq_eq_zero_of_not {S : Set (Matrix ι ι ℝ)}
    (h : ¬ (S.Nonempty ∧ Bornology.IsBounded S)) (k : ℕ) (x : ι → ℝ) :
    wordVecSupSq S k x = 0 := by
  have hem : {y : ℝ | S.Nonempty ∧ Bornology.IsBounded S ∧
      ∃ f : Fin k → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧
        y = ‖(WithLp.equiv 2 (ι → ℝ)).symm ((List.ofFn f).prod *ᵥ x)‖ ^ 2} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2, _⟩ ↦ h ⟨h1, h2⟩
  rw [wordVecSupSq_def, hem, Real.sSup_empty]

/-- Nonnegativity of `PaperLib.Matrix.wordVecSupSq`. -/
theorem wordVecSupSq_nonneg (S : Set (Matrix ι ι ℝ)) (k : ℕ) (x : ι → ℝ) :
    0 ≤ wordVecSupSq S k x := by
  rw [wordVecSupSq_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, hy⟩ ↦ hy ▸ sq_nonneg _

@[simp]
theorem wordVecSupSq_empty (k : ℕ) (x : ι → ℝ) :
    wordVecSupSq (∅ : Set (Matrix ι ι ℝ)) k x = 0 :=
  wordVecSupSq_eq_zero_of_not (by simp) k x

/-- For an unbounded set `S`, `PaperLib.Matrix.wordVecSupSq S k x` is guarded to `0`. -/
theorem wordVecSupSq_of_not_isBounded {S : Set (Matrix ι ι ℝ)}
    (hS : ¬ Bornology.IsBounded S) (k : ℕ) (x : ι → ℝ) :
    wordVecSupSq S k x = 0 :=
  wordVecSupSq_eq_zero_of_not (fun ⟨_, hSb⟩ ↦ hS hSb) k x

/-- At word length `0`, `wordVecSupSq S 0 x` equals `‖x‖₂ ^ 2` for nonempty bounded `S`. -/
theorem wordVecSupSq_zero {S : Set (Matrix ι ι ℝ)} (hSne : S.Nonempty)
    (hS : Bornology.IsBounded S) (x : ι → ℝ) :
    wordVecSupSq S 0 x = ‖(WithLp.equiv 2 (ι → ℝ)).symm x‖ ^ 2 := by
  have hset : {y : ℝ | S.Nonempty ∧ Bornology.IsBounded S ∧
      ∃ f : Fin 0 → Matrix ι ι ℝ, (∀ r, f r ∈ S) ∧
        y = ‖(WithLp.equiv 2 (ι → ℝ)).symm ((List.ofFn f).prod *ᵥ x)‖ ^ 2} =
      {‖(WithLp.equiv 2 (ι → ℝ)).symm x‖ ^ 2} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hSne, hS, true_and,
      List.ofFn_zero, List.prod_nil, one_mulVec]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨Fin.elim0, fun r ↦ r.elim0, hy⟩⟩
  rw [wordVecSupSq_def, hset, csSup_singleton]

@[simp]
theorem wordVecSupSq_zero_vec (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    wordVecSupSq S k 0 = 0 := by
  by_cases hcond : S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨⟨A₀, hA₀⟩, hS⟩ := hcond
    refine le_antisymm ?_ (wordVecSupSq_nonneg S k 0)
    rw [wordVecSupSq_def]
    refine csSup_le ⟨0, ⟨A₀, hA₀⟩, hS, fun _ ↦ A₀, fun _ ↦ hA₀, by simp⟩ ?_
    rintro _ ⟨_, _, _, _, rfl⟩
    simp
  · exact wordVecSupSq_eq_zero_of_not hcond k 0

/-- Any length-`k` matrix word product from `S` satisfies
`‖(List.ofFn f).prod *ᵥ x‖₂ ^ 2 ≤ wordVecSupSq S k x`. -/
theorem norm_sq_mulVec_le_wordVecSupSq {S : Set (Matrix ι ι ℝ)} (hSne : S.Nonempty)
    (hS : Bornology.IsBounded S) {k : ℕ} {f : Fin k → Matrix ι ι ℝ} (hf : ∀ r, f r ∈ S)
    (x : ι → ℝ) :
    ‖(WithLp.equiv 2 (ι → ℝ)).symm ((List.ofFn f).prod *ᵥ x)‖ ^ 2 ≤ wordVecSupSq S k x := by
  rw [wordVecSupSq_def]
  exact le_csSup (bddAbove_wordVecSupSq_set S k x) ⟨hSne, hS, f, hf, rfl⟩

/-- Quadratic homogeneity of `PaperLib.Matrix.wordVecSupSq` in the vector argument. -/
theorem wordVecSupSq_smul (S : Set (Matrix ι ι ℝ)) (k : ℕ) (c : ℝ) (x : ι → ℝ) :
    wordVecSupSq S k (c • x) = c ^ 2 * wordVecSupSq S k x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hcond : S.Nonempty ∧ Bornology.IsBounded S
    · obtain ⟨⟨A₀, hA₀⟩, hS⟩ := hcond
      have hle : ∀ (t : ℝ) (v : ι → ℝ),
          wordVecSupSq S k (t • v) ≤ t ^ 2 * wordVecSupSq S k v := fun t v ↦ by
        rw [wordVecSupSq_def]
        refine csSup_le ⟨_, ⟨A₀, hA₀⟩, hS, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
        rintro _ ⟨_, _, f, hf, rfl⟩
        change eucNorm ((List.ofFn f).prod *ᵥ (t • v)) ^ 2 ≤ _
        rw [mulVec_smul, eucNorm_smul, mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left
          (norm_sq_mulVec_le_wordVecSupSq ⟨A₀, hA₀⟩ hS hf v) (sq_nonneg t)
      have hrev := hle c⁻¹ (c • x)
      rw [inv_smul_smul₀ hc, inv_pow, ← div_eq_inv_mul,
        le_div_iff₀ (sq_pos_of_ne_zero hc), mul_comm] at hrev
      exact le_antisymm (hle c x) hrev
    · rw [wordVecSupSq_eq_zero_of_not hcond, wordVecSupSq_eq_zero_of_not hcond, mul_zero]

/-- Upper bound `wordVecSupSq S k x ≤ jointProductL2OpNormSup S k ^ 2 * ‖x‖₂ ^ 2`. -/
theorem wordVecSupSq_le_jointProductL2OpNormSup_sq (S : Set (Matrix ι ι ℝ)) (k : ℕ)
    (x : ι → ℝ) :
    wordVecSupSq S k x ≤
      jointProductL2OpNormSup S k ^ 2 * ‖(WithLp.equiv 2 (ι → ℝ)).symm x‖ ^ 2 := by
  by_cases hcond : S.Nonempty ∧ Bornology.IsBounded S
  · obtain ⟨hSne, hS⟩ := hcond
    obtain ⟨A₀, hA₀⟩ := hSne
    rw [wordVecSupSq_def]
    refine csSup_le ⟨_, ⟨A₀, hA₀⟩, hS, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
    rintro _ ⟨_, _, f, hf, rfl⟩
    exact wordVecSupSq_word_le ⟨A₀, hA₀⟩ hS hf x
  · rw [wordVecSupSq_eq_zero_of_not hcond]
    positivity

/-- One-step word-extension bound: for `A ∈ S`,
`wordVecSupSq S k (A *ᵥ x) ≤ wordVecSupSq S (k + 1) x`. -/
theorem wordVecSupSq_succ_mulVec_le {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S)
    {A : Matrix ι ι ℝ} (hA : A ∈ S) (k : ℕ) (x : ι → ℝ) :
    wordVecSupSq S k (A *ᵥ x) ≤ wordVecSupSq S (k + 1) x := by
  have hSne : S.Nonempty := ⟨A, hA⟩
  rw [wordVecSupSq_def]
  refine csSup_le ⟨_, hSne, hS, fun _ ↦ A, fun _ ↦ hA, rfl⟩ ?_
  rintro _ ⟨_, _, f, hf, rfl⟩
  let g : Fin (k + 1) → Matrix ι ι ℝ := Fin.snoc f A
  have hg : ∀ r : Fin (k + 1), g r ∈ S := Fin.lastCases (by simpa [g] using hA) fun i ↦ by
    simpa [g] using hf i
  have hprod : (List.ofFn g).prod = (List.ofFn f).prod * A := by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp [g]
  rw [mulVec_mulVec, ← hprod]
  exact norm_sq_mulVec_le_wordVecSupSq hSne hS hg x

end WordVecSupSqAPI

section LyapunovBoundsAndNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_jointProductL2OpNormSup_le_pow (S : Set (Matrix ι ι ℝ)) {δ : ℝ}
    (hδ_gt : jointSpectralRadius S < δ) (hδ_pos : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, jointProductL2OpNormSup S k ≤ C * δ ^ k := by
  have htend := tendsto_jointSpectralRadius_l2OpNorm S
  have hev : ∀ᶠ k in atTop,
      1 ≤ k ∧ jointProductL2OpNormSup S k ^ (k : ℝ)⁻¹ < δ :=
    (eventually_ge_atTop 1).and (htend.eventually (gt_mem_nhds hδ_gt))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let N₀ : ℕ := max 1 N
  have hN₀_pos : 0 < N₀ := by positivity
  let C : ℝ := max 1 ((Finset.range N₀).sup' ⟨0, Finset.mem_range.mpr hN₀_pos⟩
    (fun s ↦ jointProductL2OpNormSup S s / δ ^ s))
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC1, fun k ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; rw [pow_zero, mul_one]
    by_cases hι : Nonempty ι
    · by_cases hSne : S.Nonempty
      · by_cases hS : Bornology.IsBounded S
        · exact (jointProductL2OpNormSup_zero hSne hS).le.trans hC1
        · rw [jointProductL2OpNormSup_of_not_isBounded hS]; positivity
      · rw [Set.not_nonempty_iff_eq_empty.mp hSne, jointProductL2OpNormSup_empty]
        positivity
    · have : IsEmpty ι := not_nonempty_iff.mp hι
      rw [jointProductL2OpNormSup_of_isEmpty]; positivity
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases hkN : k < N₀
    · have hle_C : jointProductL2OpNormSup S k / δ ^ k ≤ C :=
        (Finset.le_sup' (fun s ↦ jointProductL2OpNormSup S s / δ ^ s)
          (Finset.mem_range.mpr hkN)).trans (le_max_right 1 _)
      exact (div_le_iff₀ (pow_pos hδ_pos k)).mp hle_C
    · push Not at hkN
      have hlt_δ := (hN k ((le_max_right 1 N).trans hkN)).2
      have hsup_le : jointProductL2OpNormSup S k ≤ δ ^ k := by
        rw [← Real.rpow_natCast δ k]
        exact (Real.rpow_inv_le_iff_of_pos (jointProductL2OpNormSup_nonneg S k)
          hδ_pos.le (Nat.cast_pos.mpr hk_pos)).mp hlt_δ.le
      exact hsup_le.trans (le_mul_of_one_le_left (pow_nonneg hδ_pos.le k) hC1)

/-- Nonnegativity of `PaperLib.Matrix.jsrLyapunovFun`. -/
theorem jsrLyapunovFun_nonneg (S : Set (Matrix ι ι ℝ)) (β : ℝ) (x : ι → ℝ) :
    0 ≤ jsrLyapunovFun S β x := by
  rw [jsrLyapunovFun_def]
  exact tsum_nonneg fun k ↦
    mul_nonneg (by rw [mul_comm, pow_mul]; exact sq_nonneg _) (wordVecSupSq_nonneg S k x)

@[simp]
theorem jsrLyapunovFun_empty (β : ℝ) (x : ι → ℝ) :
    jsrLyapunovFun (∅ : Set (Matrix ι ι ℝ)) β x = 0 := by
  simp [jsrLyapunovFun_def]

@[simp]
theorem jsrLyapunovFun_zero (S : Set (Matrix ι ι ℝ)) (β : ℝ) :
    jsrLyapunovFun S β 0 = 0 := by
  simp [jsrLyapunovFun_def]

/-- Quadratic homogeneity of `PaperLib.Matrix.jsrLyapunovFun` in the vector argument. -/
theorem jsrLyapunovFun_smul (S : Set (Matrix ι ι ℝ)) (β c : ℝ) (x : ι → ℝ) :
    jsrLyapunovFun S β (c • x) = c ^ 2 * jsrLyapunovFun S β x := by
  rw [jsrLyapunovFun_def, jsrLyapunovFun_def, ← tsum_mul_left]
  congr 1; funext k
  rw [wordVecSupSq_smul]; ring

/-- Nonnegativity of `PaperLib.Matrix.jsrLyapunovNorm`. -/
theorem jsrLyapunovNorm_nonneg (S : Set (Matrix ι ι ℝ)) (β : ℝ) (x : ι → ℝ) :
    0 ≤ jsrLyapunovNorm S β x :=
  Real.sqrt_nonneg _

@[simp]
theorem jsrLyapunovNorm_empty (β : ℝ) (x : ι → ℝ) :
    jsrLyapunovNorm (∅ : Set (Matrix ι ι ℝ)) β x = 0 := by
  simp [jsrLyapunovNorm_def]

@[simp]
theorem jsrLyapunovNorm_zero (S : Set (Matrix ι ι ℝ)) (β : ℝ) :
    jsrLyapunovNorm S β 0 = 0 := by
  simp [jsrLyapunovNorm_def]

/-- Squaring `PaperLib.Matrix.jsrLyapunovNorm` recovers `PaperLib.Matrix.jsrLyapunovFun`. -/
theorem jsrLyapunovNorm_sq (S : Set (Matrix ι ι ℝ)) (β : ℝ) (x : ι → ℝ) :
    jsrLyapunovNorm S β x ^ 2 = jsrLyapunovFun S β x :=
  Real.sq_sqrt (jsrLyapunovFun_nonneg S β x)

/-- Absolute homogeneity of `PaperLib.Matrix.jsrLyapunovNorm`. -/
theorem jsrLyapunovNorm_smul (S : Set (Matrix ι ι ℝ)) (β c : ℝ) (x : ι → ℝ) :
    jsrLyapunovNorm S β (c • x) = |c| * jsrLyapunovNorm S β x := by
  rw [jsrLyapunovNorm_def, jsrLyapunovFun_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← jsrLyapunovNorm_def]

private lemma exists_jsrLyapunovFun_geom_majorant (S : Set (Matrix ι ι ℝ)) {β : ℝ}
    (hβ_pos : 0 < β) (hβ : jointSpectralRadius S < β) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ (x : ι → ℝ) (k : ℕ),
      (β⁻¹) ^ (2 * k) * wordVecSupSq S k x ≤ (C₀ ^ 2 * eucNorm x ^ 2) * r ^ k := by
  let δ : ℝ := (jointSpectralRadius S + β) / 2
  have hjsr_nn : 0 ≤ jointSpectralRadius S := jointSpectralRadius_nonneg S
  have hδ_gt : jointSpectralRadius S < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < β := by dsimp [δ]; linarith
  have hδ_pos : 0 < δ := hjsr_nn.trans_lt hδ_gt
  obtain ⟨C₀, hC₀, hC⟩ := exists_jointProductL2OpNormSup_le_pow S hδ_gt hδ_pos
  let r : ℝ := (δ / β) ^ 2
  have hr_nn : 0 ≤ r := sq_nonneg _
  have hr_lt1 : r < 1 := by
    have h1 : δ / β < 1 := (div_lt_one hβ_pos).mpr hδ_lt
    have h0 : 0 ≤ δ / β := div_nonneg hδ_pos.le hβ_pos.le
    dsimp [r]; nlinarith
  refine ⟨C₀, hC₀, r, hr_nn, hr_lt1, fun x k ↦ ?_⟩
  have hsup : wordVecSupSq S k x ≤ jointProductL2OpNormSup S k ^ 2 * eucNorm x ^ 2 :=
    wordVecSupSq_le_jointProductL2OpNormSup_sq S k x
  have hCk : jointProductL2OpNormSup S k ^ 2 ≤ (C₀ * δ ^ k) ^ 2 :=
    sq_le_sq₀ (jointProductL2OpNormSup_nonneg S k) (by positivity) |>.mpr (hC k)
  have hpow_eq : (β⁻¹) ^ (2 * k) * (δ ^ k) ^ 2 = r ^ k := by
    have hbase : (β⁻¹) ^ 2 * δ ^ 2 = r := by dsimp [r]; ring
    rw [pow_mul, ← pow_mul δ k 2, mul_comm k 2, pow_mul, ← mul_pow, hbase]
  calc (β⁻¹) ^ (2 * k) * wordVecSupSq S k x
      ≤ (β⁻¹) ^ (2 * k) * ((C₀ * δ ^ k) ^ 2 * eucNorm x ^ 2) :=
        mul_le_mul_of_nonneg_left (hsup.trans (mul_le_mul_of_nonneg_right hCk (sq_nonneg _)))
          (by rw [mul_comm, pow_mul]; exact sq_nonneg _)
    _ = (C₀ ^ 2 * eucNorm x ^ 2) * ((β⁻¹) ^ (2 * k) * (δ ^ k) ^ 2) := by rw [mul_pow]; ring
    _ = (C₀ ^ 2 * eucNorm x ^ 2) * r ^ k := by rw [hpow_eq]

/-- Summability of the defining series of `PaperLib.Matrix.jsrLyapunovFun` whenever
`Matrix.jointSpectralRadius S < β` with `0 < β`. -/
theorem summable_jsrLyapunovFun {S : Set (Matrix ι ι ℝ)}
    {β : ℝ} (hβ_pos : 0 < β) (hβ : jointSpectralRadius S < β) (x : ι → ℝ) :
    Summable (fun k : ℕ ↦ (β⁻¹) ^ (2 * k) * wordVecSupSq S k x) := by
  obtain ⟨_, _, r, hr_nn, hr_lt1, hmaj⟩ := exists_jsrLyapunovFun_geom_majorant S hβ_pos hβ
  exact Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by rw [mul_comm, pow_mul]; exact sq_nonneg _)
      (wordVecSupSq_nonneg S k x))
    (fun k ↦ hmaj x k) ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _)

/-- Uniform quadratic equivalence between `PaperLib.Matrix.jsrLyapunovFun S β` and
`‖x‖₂ ^ 2`. -/
theorem jsrLyapunovFun_bounds {S : Set (Matrix ι ι ℝ)} (hSne : S.Nonempty)
    (hS : Bornology.IsBounded S) {β : ℝ} (hβ_pos : 0 < β) (hβ : jointSpectralRadius S < β) :
    ∃ C > 0, ∀ x : ι → ℝ,
      ‖(WithLp.equiv 2 (ι → ℝ)).symm x‖ ^ 2 ≤ jsrLyapunovFun S β x ∧
      jsrLyapunovFun S β x ≤ C * ‖(WithLp.equiv 2 (ι → ℝ)).symm x‖ ^ 2 := by
  obtain ⟨C₀, _, r, hr_nn, hr_lt1, hmaj⟩ := exists_jsrLyapunovFun_geom_majorant S hβ_pos hβ
  let C : ℝ := C₀ ^ 2 * (1 - r)⁻¹
  refine ⟨C, mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hr_lt1)), fun x ↦ ?_⟩
  have hsum := summable_jsrLyapunovFun hβ_pos hβ x
  refine ⟨?_, ?_⟩
  · have h0 := hsum.le_tsum 0 fun k _ ↦
      mul_nonneg (by rw [mul_comm, pow_mul]; exact sq_nonneg _) (wordVecSupSq_nonneg S k x)
    simpa [jsrLyapunovFun_def, wordVecSupSq_zero hSne hS] using h0
  · have hgeom := (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left (C₀ ^ 2 * eucNorm x ^ 2)
    have hle : jsrLyapunovFun S β x ≤ ∑' k : ℕ, (C₀ ^ 2 * eucNorm x ^ 2) * r ^ k := by
      rw [jsrLyapunovFun_def]; exact hsum.tsum_le_tsum (fun k ↦ hmaj x k) hgeom
    refine hle.trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1, eucNorm_def]; dsimp [C]; ring

/-- Uniform norm equivalence between `PaperLib.Matrix.jsrLyapunovNorm S β` and the Euclidean
norm. -/
theorem jsrLyapunovNorm_bounds {S : Set (Matrix ι ι ℝ)} (hSne : S.Nonempty)
    (hS : Bornology.IsBounded S) {β : ℝ} (hβ_pos : 0 < β) (hβ : jointSpectralRadius S < β) :
    ∃ C > 0, ∀ x : ι → ℝ,
      ‖(WithLp.equiv 2 (ι → ℝ)).symm x‖ ≤ jsrLyapunovNorm S β x ∧
      jsrLyapunovNorm S β x ≤ Real.sqrt C * ‖(WithLp.equiv 2 (ι → ℝ)).symm x‖ := by
  obtain ⟨C, hC_pos, hB⟩ := jsrLyapunovFun_bounds hSne hS hβ_pos hβ
  refine ⟨C, hC_pos, fun x ↦ ⟨?_, ?_⟩⟩
  · have h1 := Real.sqrt_le_sqrt (hB x).1
    rwa [Real.sqrt_sq (norm_nonneg _), ← jsrLyapunovNorm_def] at h1
  · have h2 := Real.sqrt_le_sqrt (hB x).2
    rwa [Real.sqrt_mul hC_pos.le, Real.sqrt_sq (norm_nonneg _), ← jsrLyapunovNorm_def] at h2

/-- Positive definiteness of `PaperLib.Matrix.jsrLyapunovNorm S β`. -/
theorem jsrLyapunovNorm_eq_zero_iff {S : Set (Matrix ι ι ℝ)} (hSne : S.Nonempty)
    (hS : Bornology.IsBounded S) {β : ℝ} (hβ_pos : 0 < β) (hβ : jointSpectralRadius S < β)
    (x : ι → ℝ) :
    jsrLyapunovNorm S β x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    obtain ⟨_, _, hB⟩ := jsrLyapunovNorm_bounds hSne hS hβ_pos hβ
    have hle : eucNorm x ≤ 0 := by simpa [eucNorm_def, hx] using (hB x).1
    exact (eucNorm_eq_zero_iff x).mp (le_antisymm hle (eucNorm_nonneg x))
  · intro hx
    rw [hx, jsrLyapunovNorm_zero]

private lemma finset_sqrt_sum_add_sq_le (s : Finset ℕ) (a b : ℕ → ℝ) :
    Real.sqrt (∑ k ∈ s, (a k + b k) ^ 2) ≤
      Real.sqrt (∑ k ∈ s, a k ^ 2) + Real.sqrt (∑ k ∈ s, b k ^ 2) := by
  have ha2 : 0 ≤ ∑ k ∈ s, a k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb2 : 0 ≤ ∑ k ∈ s, b k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcross : ∑ k ∈ s, a k * b k ≤
      Real.sqrt (∑ k ∈ s, a k ^ 2) * Real.sqrt (∑ k ∈ s, b k ^ 2) := by
    rw [← Real.sqrt_mul ha2]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s a b)
  have hsq : ∑ k ∈ s, (a k + b k) ^ 2 ≤
      (Real.sqrt (∑ k ∈ s, a k ^ 2) + Real.sqrt (∑ k ∈ s, b k ^ 2)) ^ 2 := by
    calc ∑ k ∈ s, (a k + b k) ^ 2
        = ∑ k ∈ s, (a k ^ 2 + 2 * (a k * b k) + b k ^ 2) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ k ∈ s, a k ^ 2) + 2 * (∑ k ∈ s, a k * b k) + (∑ k ∈ s, b k ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (∑ k ∈ s, a k ^ 2) +
            2 * (Real.sqrt (∑ k ∈ s, a k ^ 2) * Real.sqrt (∑ k ∈ s, b k ^ 2)) +
            (∑ k ∈ s, b k ^ 2) := by linarith
      _ = (Real.sqrt (∑ k ∈ s, a k ^ 2) + Real.sqrt (∑ k ∈ s, b k ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt ha2, Real.sq_sqrt hb2]; ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Triangle inequality for `PaperLib.Matrix.jsrLyapunovNorm S β` via finite partial sums and
the discrete Minkowski inequality. -/
theorem jsrLyapunovNorm_add_le {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S)
    {β : ℝ} (hβ_pos : 0 < β) (hβ : jointSpectralRadius S < β) (x y : ι → ℝ) :
    jsrLyapunovNorm S β (x + y) ≤ jsrLyapunovNorm S β x + jsrLyapunovNorm S β y := by
  by_cases hSne : S.Nonempty
  · -- Step 1: Prove subadditivity of `Real.sqrt (wordVecSupSq S k ·)` at each word length `k`.
    have hterm_sqrt : ∀ k : ℕ,
        Real.sqrt (wordVecSupSq S k (x + y)) ≤
          Real.sqrt (wordVecSupSq S k x) + Real.sqrt (wordVecSupSq S k y) := fun k ↦ by
      have ⟨A₀, hA₀⟩ := hSne
      have hsq : wordVecSupSq S k (x + y) ≤
          (Real.sqrt (wordVecSupSq S k x) + Real.sqrt (wordVecSupSq S k y)) ^ 2 := by
        rw [wordVecSupSq_def]
        refine csSup_le ⟨_, hSne, hS, fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩ ?_
        rintro _ ⟨_, _, f, hf, rfl⟩
        change eucNorm ((List.ofFn f).prod *ᵥ (x + y)) ^ 2 ≤ _
        have hlin : eucNorm ((List.ofFn f).prod *ᵥ (x + y)) ≤
            eucNorm ((List.ofFn f).prod *ᵥ x) + eucNorm ((List.ofFn f).prod *ᵥ y) := by
          rw [mulVec_add]; exact eucNorm_add_le _ _
        have hx : eucNorm ((List.ofFn f).prod *ᵥ x) ≤ Real.sqrt (wordVecSupSq S k x) :=
          Real.le_sqrt_of_sq_le (norm_sq_mulVec_le_wordVecSupSq hSne hS hf x)
        have hy : eucNorm ((List.ofFn f).prod *ᵥ y) ≤ Real.sqrt (wordVecSupSq S k y) :=
          Real.le_sqrt_of_sq_le (norm_sq_mulVec_le_wordVecSupSq hSne hS hf y)
        exact sq_le_sq₀ (eucNorm_nonneg _)
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) |>.mpr
            (hlin.trans (add_le_add hx hy))
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    -- Step 2: Apply finite discrete Minkowski on partial sums and pass to the `N → ∞` limit.
    let a : ℕ → ℝ := fun k ↦ (β⁻¹) ^ k * Real.sqrt (wordVecSupSq S k x)
    let b : ℕ → ℝ := fun k ↦ (β⁻¹) ^ k * Real.sqrt (wordVecSupSq S k y)
    let c : ℕ → ℝ := fun k ↦ (β⁻¹) ^ k * Real.sqrt (wordVecSupSq S k (x + y))
    have hsq_term : ∀ (k : ℕ) (v : ι → ℝ),
        ((β⁻¹) ^ k * Real.sqrt (wordVecSupSq S k v)) ^ 2 =
          (β⁻¹) ^ (2 * k) * wordVecSupSq S k v := fun k v ↦ by
      rw [mul_pow, ← pow_mul, mul_comm k 2, Real.sq_sqrt (wordVecSupSq_nonneg S k v)]
    have hfin : ∀ N : ℕ,
        Real.sqrt (∑ k ∈ Finset.range N, c k ^ 2) ≤
          Real.sqrt (∑ k ∈ Finset.range N, a k ^ 2) +
            Real.sqrt (∑ k ∈ Finset.range N, b k ^ 2) := fun N ↦ by
      have hle_sum : ∑ k ∈ Finset.range N, c k ^ 2 ≤ ∑ k ∈ Finset.range N, (a k + b k) ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hcle : c k ≤ a k + b k := by
          dsimp [a, b, c]; rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (hterm_sqrt k)
            (pow_nonneg (inv_nonneg.mpr hβ_pos.le) k)
        exact sq_le_sq₀ (by dsimp [c]; positivity) (by dsimp [a, b]; positivity) |>.mpr hcle
      exact (Real.sqrt_le_sqrt hle_sum).trans (finset_sqrt_sum_add_sq_le (Finset.range N) a b)
    have hsum_xy := (summable_jsrLyapunovFun hβ_pos hβ (x + y)).tendsto_sum_tsum_nat
    have hsum_x := (summable_jsrLyapunovFun hβ_pos hβ x).tendsto_sum_tsum_nat
    have hsum_y := (summable_jsrLyapunovFun hβ_pos hβ y).tendsto_sum_tsum_nat
    have hlim_lhs : Tendsto (fun N : ℕ ↦ Real.sqrt (∑ k ∈ Finset.range N, c k ^ 2))
        atTop (𝓝 (jsrLyapunovNorm S β (x + y))) := by
      simp_rw [c, hsq_term]
      exact (Real.continuous_sqrt.tendsto _).comp hsum_xy
    have hlim_rhs : Tendsto (fun N : ℕ ↦ Real.sqrt (∑ k ∈ Finset.range N, a k ^ 2) +
        Real.sqrt (∑ k ∈ Finset.range N, b k ^ 2))
        atTop (𝓝 (jsrLyapunovNorm S β x + jsrLyapunovNorm S β y)) := by
      simp_rw [a, b, hsq_term]
      exact ((Real.continuous_sqrt.tendsto _).comp hsum_x).add
        ((Real.continuous_sqrt.tendsto _).comp hsum_y)
    exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hfin
  · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
    simp [hS0]

end LyapunovBoundsAndNorm

section ContractionAndTrajectory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mode-wise quadratic contraction of `PaperLib.Matrix.jsrLyapunovFun S β` for `A ∈ S`. -/
theorem jsrLyapunovFun_mulVec_le_of_mem {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S)
    {β : ℝ} (hβ_pos : 0 < β) (hβ : jointSpectralRadius S < β)
    {A : Matrix ι ι ℝ} (hA : A ∈ S) (x : ι → ℝ) :
    jsrLyapunovFun S β (A *ᵥ x) ≤ β ^ 2 * jsrLyapunovFun S β x := by
  have hsum_x := summable_jsrLyapunovFun hβ_pos hβ x
  have hsum_Ax := summable_jsrLyapunovFun hβ_pos hβ (A *ᵥ x)
  have hsum_shift : Summable (fun k : ℕ ↦
      β ^ 2 * ((β⁻¹) ^ (2 * (k + 1)) * wordVecSupSq S (k + 1) x)) :=
    ((summable_nat_add_iff 1).mpr hsum_x).mul_left (β ^ 2)
  have hstep : jsrLyapunovFun S β (A *ᵥ x) ≤
      ∑' k : ℕ, β ^ 2 * ((β⁻¹) ^ (2 * (k + 1)) * wordVecSupSq S (k + 1) x) := by
    rw [jsrLyapunovFun_def]
    refine hsum_Ax.tsum_le_tsum (fun k ↦ ?_) hsum_shift
    have hb2 : β ^ 2 * (β⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hβ_pos.ne', one_pow]
    have hpow : (β⁻¹) ^ (2 * k) = β ^ 2 * (β⁻¹) ^ (2 * (k + 1)) := by
      rw [Nat.mul_add, mul_one, pow_add]
      calc (β⁻¹) ^ (2 * k) = (β ^ 2 * (β⁻¹) ^ 2) * (β⁻¹) ^ (2 * k) := by rw [hb2, one_mul]
        _ = β ^ 2 * ((β⁻¹) ^ (2 * k) * (β⁻¹) ^ 2) := by ring
    calc (β⁻¹) ^ (2 * k) * wordVecSupSq S k (A *ᵥ x)
        ≤ (β⁻¹) ^ (2 * k) * wordVecSupSq S (k + 1) x := mul_le_mul_of_nonneg_left
          (wordVecSupSq_succ_mulVec_le hS hA k x) (by rw [mul_comm, pow_mul]; exact sq_nonneg _)
      _ = β ^ 2 * ((β⁻¹) ^ (2 * (k + 1)) * wordVecSupSq S (k + 1) x) := by rw [hpow, mul_assoc]
  have htail : (∑' k : ℕ, (β⁻¹) ^ (2 * (k + 1)) * wordVecSupSq S (k + 1) x) ≤
      jsrLyapunovFun S β x := by
    rw [jsrLyapunovFun_def, hsum_x.tsum_eq_zero_add]
    exact le_add_of_nonneg_left (mul_nonneg (by simp) (wordVecSupSq_nonneg S 0 x))
  calc jsrLyapunovFun S β (A *ᵥ x)
      ≤ ∑' k : ℕ, β ^ 2 * ((β⁻¹) ^ (2 * (k + 1)) * wordVecSupSq S (k + 1) x) := hstep
    _ = β ^ 2 * ∑' k : ℕ, (β⁻¹) ^ (2 * (k + 1)) * wordVecSupSq S (k + 1) x := tsum_mul_left
    _ ≤ β ^ 2 * jsrLyapunovFun S β x := mul_le_mul_of_nonneg_left htail (sq_nonneg β)

/-- Mode-wise norm contraction `jsrLyapunovNorm S β (A *ᵥ x) ≤ β * jsrLyapunovNorm S β x` for
`A ∈ S`. -/
theorem jsrLyapunovNorm_mulVec_le_of_mem {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S)
    {β : ℝ} (hβ_pos : 0 < β) (hβ : jointSpectralRadius S < β)
    {A : Matrix ι ι ℝ} (hA : A ∈ S) (x : ι → ℝ) :
    jsrLyapunovNorm S β (A *ᵥ x) ≤ β * jsrLyapunovNorm S β x := by
  have h1 := Real.sqrt_le_sqrt (jsrLyapunovFun_mulVec_le_of_mem hS hβ_pos hβ hA x)
  rwa [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ_pos.le,
    ← jsrLyapunovNorm_def, ← jsrLyapunovNorm_def] at h1

/-- Convex-hull contraction: every `A ∈ convexHull ℝ S` satisfies
`jsrLyapunovNorm S β (A *ᵥ x) ≤ β * jsrLyapunovNorm S β x`. -/
theorem jsrLyapunovNorm_mulVec_le {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S)
    {β : ℝ} (hβ_pos : 0 < β) (hβ : jointSpectralRadius S < β)
    {A : Matrix ι ι ℝ} (hA : A ∈ convexHull ℝ S) (x : ι → ℝ) :
    jsrLyapunovNorm S β (A *ᵥ x) ≤ β * jsrLyapunovNorm S β x := by
  let K : Set (Matrix ι ι ℝ) :=
    {B : Matrix ι ι ℝ | ∀ v : ι → ℝ, jsrLyapunovNorm S β (B *ᵥ v) ≤ β * jsrLyapunovNorm S β v}
  have hconv : Convex ℝ K := fun B₁ hB₁ B₂ hB₂ a b ha hb hab v ↦ by
    rw [add_mulVec, smul_mulVec, smul_mulVec]
    calc jsrLyapunovNorm S β (a • (B₁ *ᵥ v) + b • (B₂ *ᵥ v))
        ≤ jsrLyapunovNorm S β (a • (B₁ *ᵥ v)) + jsrLyapunovNorm S β (b • (B₂ *ᵥ v)) :=
          jsrLyapunovNorm_add_le hS hβ_pos hβ _ _
      _ = a * jsrLyapunovNorm S β (B₁ *ᵥ v) + b * jsrLyapunovNorm S β (B₂ *ᵥ v) := by
          rw [jsrLyapunovNorm_smul, jsrLyapunovNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (β * jsrLyapunovNorm S β v) + b * (β * jsrLyapunovNorm S β v) :=
          add_le_add (mul_le_mul_of_nonneg_left (hB₁ v) ha)
            (mul_le_mul_of_nonneg_left (hB₂ v) hb)
      _ = β * jsrLyapunovNorm S β v := by rw [← add_mul, hab, one_mul]
  have hsub : S ⊆ K := fun _ hB v ↦ jsrLyapunovNorm_mulVec_le_of_mem hS hβ_pos hβ hB v
  exact convexHull_min hsub hconv hA x

/-- Convex-hull quadratic contraction: every `A ∈ convexHull ℝ S` satisfies
`jsrLyapunovFun S β (A *ᵥ x) ≤ β ^ 2 * jsrLyapunovFun S β x`. -/
theorem jsrLyapunovFun_mulVec_le {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S)
    {β : ℝ} (hβ_pos : 0 < β) (hβ : jointSpectralRadius S < β)
    {A : Matrix ι ι ℝ} (hA : A ∈ convexHull ℝ S) (x : ι → ℝ) :
    jsrLyapunovFun S β (A *ᵥ x) ≤ β ^ 2 * jsrLyapunovFun S β x := by
  have hnorm := jsrLyapunovNorm_mulVec_le hS hβ_pos hβ hA x
  have hsq := sq_le_sq₀ (jsrLyapunovNorm_nonneg _ _ _)
    (mul_nonneg hβ_pos.le (jsrLyapunovNorm_nonneg _ _ _)) |>.mpr hnorm
  simpa [mul_pow, jsrLyapunovNorm_sq] using hsq

/-- Geometric decay of `jsrLyapunovFun`, `jsrLyapunovNorm`, and Euclidean norm along any
switching trajectory `x (k + 1) = A k *ᵥ x k` with `A k ∈ convexHull ℝ S`. -/
theorem jsrLyapunov_trajectory_decay {S : Set (Matrix ι ι ℝ)} (hSne : S.Nonempty)
    (hS : Bornology.IsBounded S) {β : ℝ} (hβ_pos : 0 < β) (hβ : jointSpectralRadius S < β)
    {x : ℕ → ι → ℝ} {A : ℕ → Matrix ι ι ℝ} (hA : ∀ k, A k ∈ convexHull ℝ S)
    (hx : ∀ k, x (k + 1) = A k *ᵥ x k) :
    (∀ k, jsrLyapunovFun S β (x (k + 1)) ≤ β ^ 2 * jsrLyapunovFun S β (x k)) ∧
      (∀ k, jsrLyapunovNorm S β (x (k + 1)) ≤ β * jsrLyapunovNorm S β (x k)) ∧
      (∀ k, jsrLyapunovNorm S β (x k) ≤ β ^ k * jsrLyapunovNorm S β (x 0)) ∧
      ∃ C > 0, ∀ k,
        ‖(WithLp.equiv 2 (ι → ℝ)).symm (x k)‖ ≤ β ^ k * jsrLyapunovNorm S β (x 0) ∧
        ‖(WithLp.equiv 2 (ι → ℝ)).symm (x k)‖ ≤
          Real.sqrt C * β ^ k * ‖(WithLp.equiv 2 (ι → ℝ)).symm (x 0)‖ := by
  have hstep_fun : ∀ k, jsrLyapunovFun S β (x (k + 1)) ≤ β ^ 2 * jsrLyapunovFun S β (x k) :=
    fun k ↦ by rw [hx k]; exact jsrLyapunovFun_mulVec_le hS hβ_pos hβ (hA k) (x k)
  have hstep_norm : ∀ k, jsrLyapunovNorm S β (x (k + 1)) ≤ β * jsrLyapunovNorm S β (x k) :=
    fun k ↦ by rw [hx k]; exact jsrLyapunovNorm_mulVec_le hS hβ_pos hβ (hA k) (x k)
  have hpow_norm : ∀ k, jsrLyapunovNorm S β (x k) ≤ β ^ k * jsrLyapunovNorm S β (x 0) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      exact (hstep_norm k).trans
        ((mul_le_mul_of_nonneg_left ih hβ_pos.le).trans_eq (by rw [pow_succ', mul_assoc]))
  obtain ⟨C, hC_pos, hB⟩ := jsrLyapunovNorm_bounds hSne hS hβ_pos hβ
  refine ⟨hstep_fun, hstep_norm, hpow_norm, C, hC_pos, fun k ↦
    ⟨(hB (x k)).1.trans (hpow_norm k), ?_⟩⟩
  calc ‖(WithLp.equiv 2 (ι → ℝ)).symm (x k)‖
      ≤ β ^ k * jsrLyapunovNorm S β (x 0) := (hB (x k)).1.trans (hpow_norm k)
    _ ≤ β ^ k * (Real.sqrt C * ‖(WithLp.equiv 2 (ι → ℝ)).symm (x 0)‖) :=
        mul_le_mul_of_nonneg_left (hB (x 0)).2 (pow_nonneg hβ_pos.le k)
    _ = Real.sqrt C * β ^ k * ‖(WithLp.equiv 2 (ι → ℝ)).symm (x 0)‖ := by ring

/-- When `S` is bounded and `Matrix.jointSpectralRadius S < 1`, every convex-hull switching
trajectory `x (k + 1) = A k *ᵥ x k` converges to `0`. -/
theorem tendsto_trajectory_zero_of_jointSpectralRadius_lt_one {S : Set (Matrix ι ι ℝ)}
    (hS : Bornology.IsBounded S) (hJ : jointSpectralRadius S < 1)
    {x : ℕ → ι → ℝ} {A : ℕ → Matrix ι ι ℝ} (hA : ∀ k, A k ∈ convexHull ℝ S)
    (hx : ∀ k, x (k + 1) = A k *ᵥ x k) :
    Tendsto x atTop (𝓝 0) := by
  by_cases hSne : S.Nonempty
  · let β : ℝ := (jointSpectralRadius S + 1) / 2
    have hjsr_nn : 0 ≤ jointSpectralRadius S := jointSpectralRadius_nonneg S
    have hβ_gt : jointSpectralRadius S < β := by dsimp [β]; linarith
    have hβ_lt1 : β < 1 := by dsimp [β]; linarith
    have hβ_pos : 0 < β := hjsr_nn.trans_lt hβ_gt
    obtain ⟨_, _, _, C, _, hdecay⟩ :=
      jsrLyapunov_trajectory_decay hSne hS hβ_pos hβ_gt hA hx
    have hnorm_lim :
        Tendsto (fun k ↦ ‖(WithLp.equiv 2 (ι → ℝ)).symm (x k)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hdecay k).2) ?_
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ_lt1).const_mul
        (Real.sqrt C)).mul_const ‖(WithLp.equiv 2 (ι → ℝ)).symm (x 0)‖
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hnorm_lim)
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((WithLp.equiv 2 (ι → ℝ)).symm (x k)) i
  · exfalso
    have hA0 := hA 0
    rw [Set.not_nonempty_iff_eq_empty.mp hSne, convexHull_empty] at hA0
    exact hA0

end ContractionAndTrajectory

/-! ### Non-Degenerate Sanity Example -/

-- Concrete `Fin 2` non-commuting upper-triangular sanity check: `A₀ ≠ A₁`, Euclidean operator
-- norms `3 ≤ l2OpNorm A₀` and `5 ≤ l2OpNorm A₁`, `jointSpectralRadius {A₀, A₁} = 2 / 3`, and
-- `jsrLyapunovNorm {A₀, A₁} (3 / 4)` contracts every matrix in `convexHull ℝ {A₀, A₁}` by `3 / 4`
-- while driving all trajectories to `0`.
example :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 3; 0, 1 / 4]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 3 : ℝ), -5; 0, 2 / 3]
    let S : Set (Matrix (Fin 2) (Fin 2) ℝ) := {A₀, A₁}
    let β : ℝ := 3 / 4
    A₀ ≠ A₁ ∧ 3 ≤ l2OpNorm A₀ ∧ 5 ≤ l2OpNorm A₁ ∧
      jointSpectralRadius S = 2 / 3 ∧
      0 < jsrLyapunovNorm S β ![1, 1] ∧
      (∃ C > 0, ∀ x : Fin 2 → ℝ,
        ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm x‖ ≤ jsrLyapunovNorm S β x ∧
        jsrLyapunovNorm S β x ≤ Real.sqrt C * ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm x‖) ∧
      (∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
        A ∈ convexHull ℝ S →
        jsrLyapunovNorm S β (A *ᵥ x) ≤ β * jsrLyapunovNorm S β x) ∧
      (∀ (x : ℕ → Fin 2 → ℝ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ k, A k ∈ convexHull ℝ S) → (∀ k, x (k + 1) = A k *ᵥ x k) →
        Tendsto x atTop (𝓝 0)) := by
  intro A₀ A₁ S β
  obtain ⟨_, _, hne, hJSR⟩ := exists_blockTriangular_jsr_witness
  have hS_bdd : Bornology.IsBounded S := (Set.toFinite S).isBounded
  have hSne : S.Nonempty := ⟨A₀, Or.inl rfl⟩
  have hβ_pos : 0 < β := by norm_num [β]
  have hβ : jointSpectralRadius S < β := by rw [hJSR]; norm_num [β]
  have hJ1 : jointSpectralRadius S < 1 := by rw [hJSR]; norm_num
  have hnorm0 : 3 ≤ l2OpNorm A₀ := by simpa [A₀] using norm_entry_le_l2OpNorm A₀ 0 1
  have hnorm1 : 5 ≤ l2OpNorm A₁ := by simpa [A₁] using norm_entry_le_l2OpNorm A₁ 0 1
  obtain ⟨C, hC_pos, hB⟩ := jsrLyapunovNorm_bounds hSne hS_bdd hβ_pos hβ
  have hpos : 0 < jsrLyapunovNorm S β ![1, 1] := by
    have h1 : (1 : ℝ) ≤ ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (![1, 1] : Fin 2 → ℝ)‖ := by
      simpa using
        PiLp.norm_apply_le ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (![1, 1] : Fin 2 → ℝ)) 0
    exact (zero_lt_one.trans_le h1).trans_le (hB ![1, 1]).1
  exact ⟨hne, hnorm0, hnorm1, hJSR, hpos, ⟨C, hC_pos, hB⟩,
    fun A x hA ↦ jsrLyapunovNorm_mulVec_le hS_bdd hβ_pos hβ hA x,
    fun x A hA hx ↦ tendsto_trajectory_zero_of_jointSpectralRadius_lt_one hS_bdd hJ1 hA hx⟩

end PaperLib.Matrix
