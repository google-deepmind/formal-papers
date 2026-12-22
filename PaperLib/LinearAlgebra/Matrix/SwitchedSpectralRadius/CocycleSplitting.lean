module

public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Topology.Algebra.Semigroup

/-!
# Matrix Cocycles, Return Semigroups, and Recurrent Splitting

This module develops Ellis--Numakura idempotents in compact matrix semigroups, induced matrix
operator norms for arbitrary vector norms on $\mathbb{R}^\iota$, discrete-time matrix cocycles,
recurrent state-space splitting, and the weak Birkhoff recurrence exponential dichotomy:
1. `Matrix.exists_isIdempotentElem_in_compact_subsemigroup`: every nonempty compact multiplicative
   subsemigroup $H \subseteq M_\iota(\mathbb{R})$ contains an idempotent matrix $E^2 = E$.
2. `Seminorm.matrixOpNorm`: automatic continuity (`Seminorm.continuous_of_fintype`), norm
   equivalence (`Seminorm.exists_pos_mul_norm_le_and_le_mul_norm`), unit-ball compactness,
   submultiplicativity, continuity, and zero-limit equivalence.
3. `Dynamics.matrixCocycle` and `Dynamics.returnMatrixSemigroup`: on first-countable $\Omega$, for
   continuous $T, A$ with $\|A(n, u)\|_v \le 1$ and recurrent $w$, $H_w$ is a nonempty compact
   multiplicative subsemigroup and an idempotent $E \in H_w$ yields $\mathbb{R}^\iota = \ker E
   \oplus \mathrm{im}\,E$
   (`Dynamics.exists_idempotent_returnMatrixSemigroup_and_isCompl_of_isRecurrentPt`,
   `Dynamics.exists_isCompl_tendsto_zero_and_norm_eq_of_isRecurrentPt`).
4. `Dynamics.IsWeaklyBirkhoffRecurrentPt` and
   `Dynamics.exists_exp_decay_or_matrixOpNorm_eq_one_of_isWeaklyBirkhoffRecurrentPt`: exponential
   decay vs unit operator norm along the forward orbit of $w$, with concrete `Fin 2` witnesses.

## Main declarations

- `Matrix.exists_isIdempotentElem_in_compact_subsemigroup`: Ellis--Numakura idempotent lemma for
  compact matrix subsemigroups.
- `Seminorm.matrixOpNorm`, `Seminorm.continuous_of_fintype`,
  `Seminorm.exists_pos_mul_norm_le_and_le_mul_norm`, `Seminorm.isCompact_setOf_apply_le_one`,
  `Seminorm.isCompact_setOf_matrixOpNorm_le_one`, `Seminorm.apply_mulVec_le_matrixOpNorm`,
  `Seminorm.matrixOpNorm_le_iff`, `Seminorm.matrixOpNorm_mul_le`, `Seminorm.matrixOpNorm_one`,
  `Seminorm.continuous_matrixOpNorm`, `Seminorm.tendsto_zero_iff_matrixOpNorm_tendsto_zero`:
  induced matrix operator norm for an arbitrary vector norm on $\mathbb{R}^\iota$.
- `Dynamics.matrixCocycle`, `Dynamics.matrixCocycle_add`, `Dynamics.continuous_matrixCocycle`,
  `Dynamics.returnMatrixSemigroup`, `Dynamics.isClosed_returnMatrixSemigroup`,
  `Dynamics.isCompact_returnMatrixSemigroup_of_matrixOpNorm_le_one`,
  `Dynamics.nonempty_returnMatrixSemigroup_of_isRecurrentPt`,
  `Dynamics.mul_mem_returnMatrixSemigroup`,
  `Dynamics.exists_idempotent_returnMatrixSemigroup_and_isCompl_of_isRecurrentPt`,
  `Dynamics.exists_isCompl_tendsto_zero_and_norm_eq_of_isRecurrentPt`: matrix cocycle identities,
  return matrix semigroup structure, and recurrent state-space splitting.
- `Dynamics.IsWeaklyBirkhoffRecurrentPt`, `Dynamics.weaklyBirkhoffRecurrentSet`,
  `Dynamics.IsWeaklyBirkhoffRecurrentPt.map`, `Dynamics.IsWeaklyBirkhoffRecurrentPt.iterate`,
  `Dynamics.IsWeaklyBirkhoffRecurrentPt.isRecurrentPt`,
  `Dynamics.isWeaklyBirkhoffRecurrentPt_of_isPeriodicPt`,
  `Dynamics.exists_exp_decay_or_matrixOpNorm_eq_one_of_isWeaklyBirkhoffRecurrentPt`,
  `Dynamics.exists_fin2_nontrivial_cocycle_splitting_and_norm_eq_one`,
  `Dynamics.exists_fin2_nontrivial_cocycle_exp_decay`: weak Birkhoff recurrence, exponential
  dichotomy, and `Fin 2` witnesses.

## References

* Xiongping Dai, Yu Huang, Mingqing Xiao, *Stability Criteria via Common Non-strict Lyapunov
  Matrix for Discrete-time Linear Switched Systems*, arXiv:1108.0239 (2011) (source licensed
  under CC BY 3.0).
-/

public section

open Filter Function Set
open scoped Matrix Topology

/-! ### 1. Ellis--Numakura Idempotent Lemma for Compact Matrix Semigroups -/

namespace Matrix

/-- **Ellis--Numakura Theorem for Compact Matrix Semigroups**: every nonempty compact
multiplicative subsemigroup $H \subseteq M_\iota(\mathbb{R})$ contains an idempotent matrix
$E \in H$ satisfying $E^2 = E$. -/
theorem exists_isIdempotentElem_in_compact_subsemigroup {ι : Type*} [Fintype ι]
    {H : Set (Matrix ι ι ℝ)} (hH_ne : H.Nonempty) (hH_comp : IsCompact H)
    (hH_mul : ∀ M ∈ H, ∀ N ∈ H, M * N ∈ H) : ∃ E ∈ H, IsIdempotentElem E :=
  exists_idempotent_in_compact_subsemigroup
    (fun _ : Matrix ι ι ℝ ↦ continuous_id.mul continuous_const) H hH_ne hH_comp hH_mul

end Matrix

/-! ### 2. Induced Matrix Operator Norm for an Arbitrary Vector Norm -/

namespace Seminorm

private lemma seminorm_sum_le {ι α : Type*} (v : Seminorm ℝ (ι → ℝ)) (s : Finset α)
    (f : α → ι → ℝ) : v (∑ a ∈ s, f a) ≤ ∑ a ∈ s, v (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [map_add_le_add v (f a) (∑ x ∈ s, f x)]

private lemma apply_le_sum_single_mul_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Seminorm ℝ (ι → ℝ)) (x : ι → ℝ) :
    v x ≤ (∑ i : ι, v (Pi.single i 1)) * ‖x‖ := by
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  calc
    v x = v (∑ i : ι, x i • Pi.single i (1 : ℝ)) := congrArg v hx
    _ ≤ ∑ i : ι, v (x i • Pi.single i (1 : ℝ)) := seminorm_sum_le v Finset.univ _
    _ = ∑ i : ι, ‖x i‖ * v (Pi.single i (1 : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul v _ _
    _ ≤ ∑ i : ι, ‖x‖ * v (Pi.single i (1 : ℝ)) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (apply_nonneg v _)
    _ = (∑ i : ι, v (Pi.single i (1 : ℝ))) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]

section FiniteSeminorm

variable {ι : Type*} [Finite ι]

/-- Every real vector seminorm $v$ on the finite-dimensional coordinate space $\mathbb{R}^\iota$ is
automatically continuous. -/
theorem continuous_of_fintype (v : Seminorm ℝ (ι → ℝ)) : Continuous v := by
  cases nonempty_fintype ι
  classical
  let C : NNReal := ⟨∑ i : ι, v (Pi.single i 1), Finset.sum_nonneg fun i _ ↦ apply_nonneg v _⟩
  refine (LipschitzWith.of_dist_le_mul (K := C) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_sub_map_le_sub v x y).trans (apply_le_sum_single_mul_norm v (x - y))

end FiniteSeminorm

section FintypeSeminorm

variable {ι : Type*} [Fintype ι]

/-- The matrix operator seminorm induced by a vector seminorm $v$ on $\mathbb{R}^\iota$, defined as
$\sup \{v(M x) \mid v(x) \le 1\}$. -/
noncomputable def matrixOpNorm (v : Seminorm ℝ (ι → ℝ)) (M : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun x : ι → ℝ ↦ v (M *ᵥ x)) '' {x | v x ≤ 1})

/-- Definitional unfolding of `Seminorm.matrixOpNorm`. -/
lemma matrixOpNorm_def (v : Seminorm ℝ (ι → ℝ)) (M : Matrix ι ι ℝ) :
    v.matrixOpNorm M = sSup ((fun x : ι → ℝ ↦ v (M *ᵥ x)) '' {x | v x ≤ 1}) :=
  by rfl

/-- The induced matrix operator seminorm of the zero matrix is zero. -/
@[simp, grind =]
theorem matrixOpNorm_zero (v : Seminorm ℝ (ι → ℝ)) :
    v.matrixOpNorm (0 : Matrix ι ι ℝ) = 0 := by
  have himg : (fun x : ι → ℝ ↦ v ((0 : Matrix ι ι ℝ) *ᵥ x)) '' {x | v x ≤ 1} = {0} := by
    ext r
    simp only [mem_image, Set.mem_ofPred_eq, Matrix.zero_mulVec, map_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, by simp, hr.symm⟩⟩
  rw [matrixOpNorm_def, himg, csSup_singleton]

/-- Negating a matrix preserves `Seminorm.matrixOpNorm`. -/
@[simp, grind =]
theorem matrixOpNorm_neg (v : Seminorm ℝ (ι → ℝ)) (M : Matrix ι ι ℝ) :
    v.matrixOpNorm (-M) = v.matrixOpNorm M := by
  simp only [matrixOpNorm_def, Matrix.neg_mulVec, map_neg_eq_map]

/-- Every vector norm $v$ on $\mathbb{R}^\iota$ (`∀ x, v x = 0 → x = 0`) is two-sided equivalent to
the supremum norm `‖x‖` on `ι → ℝ`. -/
theorem exists_pos_mul_norm_le_and_le_mul_norm {v : Seminorm ℝ (ι → ℝ)}
    (hv0 : ∀ x, v x = 0 → x = 0) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : ι → ℝ, c₁ * ‖x‖ ≤ v x ∧ v x ≤ c₂ * ‖x‖ := by
  classical
  rcases isEmpty_or_nonempty ι with hempty | hne
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, map_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨i₀⟩ := hne
    let C₂ : ℝ := max (∑ i : ι, v (Pi.single i 1)) 1
    have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hv_upper : ∀ x : ι → ℝ, v x ≤ C₂ * ‖x‖ := fun x ↦
      (apply_le_sum_single_mul_norm v x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
    let e₀ : ι → ℝ := Pi.single i₀ 1
    have he₀_norm : ‖e₀‖ = 1 := by
      refine le_antisymm ?_ (by simpa [e₀] using norm_le_pi_norm e₀ i₀)
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j; rcases eq_or_ne j i₀ with rfl | hj <;> simp [e₀, *]
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn
      ⟨e₀, by simp [he₀_norm]⟩ v.continuous_of_fintype.continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have hn : ‖x₀‖ = 1 := by simpa using hx₀S
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hc₁_pos : 0 < v x₀ :=
      lt_of_le_of_ne (apply_nonneg v x₀) fun h0 ↦ hx₀_ne (hv0 x₀ h0.symm)
    refine ⟨v x₀, hc₁_pos, C₂, hC₂_pos, fun x ↦ ⟨?_, hv_upper x⟩⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmin : v x₀ ≤ v (‖x‖⁻¹ • x) :=
        hx₀_min (by simp [norm_smul, inv_mul_cancel₀ hnx_pos.ne'])
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le)] at hmin
      rw [mul_comm]; exact (le_inv_mul_iff₀ hnx_pos).mp hmin

end FintypeSeminorm

section FiniteNormConsequences

variable {ι : Type*} [Finite ι]

/-- For a vector norm $v$ on $\mathbb{R}^\iota$, a family converges to $0$ in $\mathbb{R}^\iota$ if
and only if its $v$-norms converge to $0$. -/
theorem tendsto_zero_iff_apply_tendsto_zero {v : Seminorm ℝ (ι → ℝ)}
    (hv0 : ∀ x, v x = 0 → x = 0) {α : Type*} {l : Filter α} {f : α → ι → ℝ} :
    Tendsto f l (𝓝 0) ↔ Tendsto (fun a ↦ v (f a)) l (𝓝 0) := by
  cases nonempty_fintype ι
  obtain ⟨c₁, hc₁, c₂, _, hbd⟩ := exists_pos_mul_norm_le_and_le_mul_norm hv0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ⟨fun h ↦ squeeze_zero (fun _ ↦ apply_nonneg v _) (fun a ↦ (hbd (f a)).2)
      (by simpa [mul_zero] using h.const_mul c₂),
    fun h ↦ squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun a ↦ (le_inv_mul_iff₀ hc₁).mpr (hbd (f a)).1)
      (by simpa [mul_zero] using h.const_mul c₁⁻¹)⟩

/-- For a vector norm $v$ on $\mathbb{R}^\iota$, the closed unit ball $\{x \mid v(x) \le 1\}$ is
compact. -/
theorem isCompact_setOf_apply_le_one {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0) :
    IsCompact {x : ι → ℝ | v x ≤ 1} := by
  cases nonempty_fintype ι
  obtain ⟨c₁, hc₁, _, _, hbd⟩ := exists_pos_mul_norm_le_and_le_mul_norm hv0
  have hcl : IsClosed {x : ι → ℝ | v x ≤ 1} := isClosed_Iic.preimage v.continuous_of_fintype
  have hsub : {x : ι → ℝ | v x ≤ 1} ⊆ Metric.closedBall 0 c₁⁻¹ := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : c₁ * ‖x‖ ≤ 1 := (hbd x).1.trans hx
    have h2 : ‖x‖ ≤ c₁⁻¹ * 1 := (le_inv_mul_iff₀ hc₁).mpr h1
    rwa [mul_one] at h2
  exact (isCompact_closedBall (0 : ι → ℝ) c₁⁻¹).of_isClosed_subset hcl hsub

end FiniteNormConsequences

private lemma tendsto_matrix_iff {ι α : Type*} {l : Filter α} {F : α → Matrix ι ι ℝ}
    {M : Matrix ι ι ℝ} :
    Tendsto F l (𝓝 M) ↔ ∀ i j : ι, Tendsto (fun a ↦ F a i j) l (𝓝 (M i j)) := by
  refine ⟨fun h i j ↦ ((continuous_id.matrix_elem i j).tendsto M).comp h, fun h ↦ ?_⟩
  let g : α → ι → ι → ℝ := fun a i j ↦ F a i j
  let M' : ι → ι → ℝ := fun i j ↦ M i j
  exact (continuous_id.matrixOf.tendsto M').comp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j)

section FintypeMatrixOpNorm

variable {ι : Type*} [Fintype ι]

private lemma bddAbove_image_unitBall {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (M : Matrix ι ι ℝ) :
    BddAbove ((fun x : ι → ℝ ↦ v (M *ᵥ x)) '' {x | v x ≤ 1}) :=
  ((isCompact_setOf_apply_le_one hv0).image
    (v.continuous_of_fintype.comp (continuous_const.matrix_mulVec continuous_id))).bddAbove

/-- For a vector norm $v$ on $\mathbb{R}^\iota$, `v.matrixOpNorm M` is nonnegative for every matrix
$M$. -/
theorem matrixOpNorm_nonneg {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (M : Matrix ι ι ℝ) : 0 ≤ v.matrixOpNorm M := by
  rw [matrixOpNorm_def]
  exact le_csSup (bddAbove_image_unitBall hv0 M) ⟨0, by simp, by simp⟩

/-- Submultiplicativity of `Seminorm.matrixOpNorm` on matrix-vector products:
$v(M x) \le \|M\|_v \, v(x)$. -/
theorem apply_mulVec_le_matrixOpNorm {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (M : Matrix ι ι ℝ) (x : ι → ℝ) : v (M *ᵥ x) ≤ v.matrixOpNorm M * v x := by
  by_cases hvx : v x = 0
  · simp [hv0 x hvx]
  · have hvx_pos : 0 < v x := lt_of_le_of_ne (apply_nonneg v x) (Ne.symm hvx)
    let y : ι → ℝ := (v x)⁻¹ • x
    have hy : v y ≤ 1 := by simp [y, map_smul_eq_mul, abs_of_pos hvx_pos, inv_mul_cancel₀ hvx]
    have hle : v (M *ᵥ y) ≤ v.matrixOpNorm M :=
      le_csSup (bddAbove_image_unitBall hv0 M) ⟨y, hy, rfl⟩
    rw [Matrix.mulVec_smul, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hvx_pos.le)] at hle
    rw [mul_comm]
    exact (inv_mul_le_iff₀ hvx_pos).mp hle

/-- Universal upper-bound characterization of `Seminorm.matrixOpNorm` for $r \ge 0$:
$\|M\|_v \le r$ if and only if $v(M x) \le r \, v(x)$ for all $x \in \mathbb{R}^\iota$. -/
theorem matrixOpNorm_le_iff {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    {M : Matrix ι ι ℝ} {r : ℝ} (hr : 0 ≤ r) :
    v.matrixOpNorm M ≤ r ↔ ∀ x : ι → ℝ, v (M *ᵥ x) ≤ r * v x := by
  refine ⟨fun h x ↦ (v.apply_mulVec_le_matrixOpNorm hv0 M x).trans
    (mul_le_mul_of_nonneg_right h (apply_nonneg v x)), fun h ↦ ?_⟩
  rw [matrixOpNorm_def]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (h x).trans (by simpa using mul_le_mul_of_nonneg_left hx hr)

/-- Triangle inequality for `Seminorm.matrixOpNorm`. -/
theorem matrixOpNorm_add_le {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (M N : Matrix ι ι ℝ) : v.matrixOpNorm (M + N) ≤ v.matrixOpNorm M + v.matrixOpNorm N := by
  rw [v.matrixOpNorm_le_iff hv0 (add_nonneg (v.matrixOpNorm_nonneg hv0 M)
    (v.matrixOpNorm_nonneg hv0 N))]
  intro x
  calc
    v ((M + N) *ᵥ x) = v (M *ᵥ x + N *ᵥ x) := by rw [Matrix.add_mulVec]
    _ ≤ v (M *ᵥ x) + v (N *ᵥ x) := map_add_le_add v _ _
    _ ≤ v.matrixOpNorm M * v x + v.matrixOpNorm N * v x :=
      add_le_add (v.apply_mulVec_le_matrixOpNorm hv0 M x) (v.apply_mulVec_le_matrixOpNorm hv0 N x)
    _ = (v.matrixOpNorm M + v.matrixOpNorm N) * v x := (add_mul _ _ _).symm

/-- Absolute homogeneity of `Seminorm.matrixOpNorm` under real scalar multiplication. -/
theorem matrixOpNorm_smul {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (c : ℝ) (M : Matrix ι ι ℝ) : v.matrixOpNorm (c • M) = |c| * v.matrixOpNorm M := by
  refine le_antisymm ?_ ?_
  · rw [v.matrixOpNorm_le_iff hv0 (mul_nonneg (abs_nonneg c) (v.matrixOpNorm_nonneg hv0 M))]
    intro x
    rw [Matrix.smul_mulVec, map_smul_eq_mul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (v.apply_mulVec_le_matrixOpNorm hv0 M x) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcinv : 0 < |c|⁻¹ := inv_pos.mpr (abs_pos.mpr hc)
      have h1 : v.matrixOpNorm M ≤ |c|⁻¹ * v.matrixOpNorm (c • M) := by
        rw [v.matrixOpNorm_le_iff hv0 (mul_nonneg hcinv.le (v.matrixOpNorm_nonneg hv0 _))]
        intro x
        have heq : M *ᵥ x = c⁻¹ • ((c • M) *ᵥ x) := by
          rw [Matrix.smul_mulVec, inv_smul_smul₀ hc]
        rw [heq, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_left (v.apply_mulVec_le_matrixOpNorm hv0 (c • M) x) hcinv.le
      exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp h1

/-- Submultiplicativity of `Seminorm.matrixOpNorm` under matrix multiplication:
$\|M N\|_v \le \|M\|_v \, \|N\|_v$. -/
theorem matrixOpNorm_mul_le {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (M N : Matrix ι ι ℝ) : v.matrixOpNorm (M * N) ≤ v.matrixOpNorm M * v.matrixOpNorm N := by
  rw [v.matrixOpNorm_le_iff hv0
    (mul_nonneg (v.matrixOpNorm_nonneg hv0 M) (v.matrixOpNorm_nonneg hv0 N))]
  intro x
  calc
    v ((M * N) *ᵥ x) = v (M *ᵥ (N *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
    _ ≤ v.matrixOpNorm M * v (N *ᵥ x) := v.apply_mulVec_le_matrixOpNorm hv0 M (N *ᵥ x)
    _ ≤ v.matrixOpNorm M * (v.matrixOpNorm N * v x) :=
      mul_le_mul_of_nonneg_left (v.apply_mulVec_le_matrixOpNorm hv0 N x)
        (v.matrixOpNorm_nonneg hv0 M)
    _ = (v.matrixOpNorm M * v.matrixOpNorm N) * v x := (mul_assoc _ _ _).symm

/-- For a nonempty index type $\iota$ and a vector norm $v$ on $\mathbb{R}^\iota$, the induced
operator norm of the identity matrix equals $1$. -/
@[simp, grind =]
theorem matrixOpNorm_one [DecidableEq ι] [Nonempty ι] {v : Seminorm ℝ (ι → ℝ)}
    (hv0 : ∀ x, v x = 0 → x = 0) : v.matrixOpNorm (1 : Matrix ι ι ℝ) = 1 := by
  refine le_antisymm ((v.matrixOpNorm_le_iff hv0 zero_le_one).mpr fun x ↦ by simp) ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : ι → ℝ := Pi.single i₀ 1
  have he_ne : e ≠ 0 := fun h0 ↦ by simpa [e] using congrFun h0 i₀
  have hve_pos : 0 < v e :=
    lt_of_le_of_ne (apply_nonneg v e) fun h0 ↦ he_ne (hv0 e h0.symm)
  have hle := v.apply_mulVec_le_matrixOpNorm hv0 (1 : Matrix ι ι ℝ) e
  rw [Matrix.one_mulVec] at hle
  exact (le_mul_iff_one_le_left hve_pos).mp hle

private lemma exists_entry_and_sum_bounds {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0) :
    ∃ K > 0, ∀ M : Matrix ι ι ℝ,
      v.matrixOpNorm M ≤ K * (∑ i : ι, ∑ j : ι, |M i j|) ∧
      ∀ i j : ι, |M i j| ≤ K * v.matrixOpNorm M := by
  classical
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := exists_pos_mul_norm_le_and_le_mul_norm hv0
  let K : ℝ := c₂ / c₁
  have hK_pos : 0 < K := div_pos hc₂ hc₁
  refine ⟨K, hK_pos, fun M ↦ ⟨?_, fun i j ↦ ?_⟩⟩
  · have hsum_nonneg : 0 ≤ ∑ a : ι, ∑ b : ι, |M a b| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [v.matrixOpNorm_le_iff hv0 (mul_nonneg hK_pos.le hsum_nonneg)]
    intro x
    have hMx_norm : ‖M *ᵥ x‖ ≤ (∑ a : ι, ∑ b : ι, |M a b|) * ‖x‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hsum_nonneg (norm_nonneg x))]
      intro a
      calc
        ‖(M *ᵥ x) a‖ = |∑ b : ι, M a b * x b| := by simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ b : ι, |M a b * x b| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b : ι, |M a b| * ‖x b‖ :=
          Finset.sum_congr rfl fun b _ ↦ by rw [abs_mul, Real.norm_eq_abs]
        _ ≤ ∑ b : ι, |M a b| * ‖x‖ :=
          Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm x b) (abs_nonneg _)
        _ = (∑ b : ι, |M a b|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ a' : ι, ∑ b : ι, |M a' b|) * ‖x‖ :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (M a' b))
              (Finset.mem_univ a))
            (norm_nonneg x)
    have hnx : ‖x‖ ≤ c₁⁻¹ * v x := (le_inv_mul_iff₀ hc₁).mpr (hbd x).1
    calc
      v (M *ᵥ x) ≤ c₂ * ‖M *ᵥ x‖ := (hbd (M *ᵥ x)).2
      _ ≤ c₂ * ((∑ a : ι, ∑ b : ι, |M a b|) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hMx_norm hc₂.le
      _ ≤ c₂ * ((∑ a : ι, ∑ b : ι, |M a b|) * (c₁⁻¹ * v x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnx hsum_nonneg) hc₂.le
      _ = K * (∑ a : ι, ∑ b : ι, |M a b|) * v x := by dsimp [K]; ring
  · let ej : ι → ℝ := Pi.single j 1
    have hej_norm : ‖ej‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      rcases eq_or_ne k j with rfl | hk <;> simp [ej, *]
    have hvej : v ej ≤ c₂ :=
      ((hbd ej).2.trans (mul_le_mul_of_nonneg_left hej_norm hc₂.le)).trans_eq (mul_one c₂)
    have h1 : |M i j| ≤ ‖M *ᵥ ej‖ := by
      have hMij : (M *ᵥ ej) i = M i j := by simp [ej]
      rw [← hMij, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (M *ᵥ ej) i
    calc
      |M i j| ≤ ‖M *ᵥ ej‖ := h1
      _ ≤ c₁⁻¹ * v (M *ᵥ ej) := (le_inv_mul_iff₀ hc₁).mpr (hbd (M *ᵥ ej)).1
      _ ≤ c₁⁻¹ * (v.matrixOpNorm M * v ej) :=
        mul_le_mul_of_nonneg_left (v.apply_mulVec_le_matrixOpNorm hv0 M ej)
          (inv_nonneg.mpr hc₁.le)
      _ ≤ c₁⁻¹ * (v.matrixOpNorm M * c₂) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hvej (v.matrixOpNorm_nonneg hv0 M))
          (inv_nonneg.mpr hc₁.le)
      _ = K * v.matrixOpNorm M := by dsimp [K]; ring

private lemma abs_matrixOpNorm_sub_le {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (M N : Matrix ι ι ℝ) : |v.matrixOpNorm M - v.matrixOpNorm N| ≤ v.matrixOpNorm (M - N) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := v.matrixOpNorm_add_le hv0 (M - N) N
    rw [sub_add_cancel] at h; linarith
  · have h := v.matrixOpNorm_add_le hv0 (N - M) M
    rw [sub_add_cancel, ← neg_sub, v.matrixOpNorm_neg] at h; linarith

/-- For a vector norm $v$ on $\mathbb{R}^\iota$, a family of matrices converges to $0$ in
$M_\iota(\mathbb{R})$ if and only if its induced operator norms converge to $0$. -/
theorem tendsto_zero_iff_matrixOpNorm_tendsto_zero {v : Seminorm ℝ (ι → ℝ)}
    (hv0 : ∀ x, v x = 0 → x = 0) {α : Type*} {l : Filter α} {F : α → Matrix ι ι ℝ} :
    Tendsto F l (𝓝 0) ↔ Tendsto (fun a ↦ v.matrixOpNorm (F a)) l (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := exists_entry_and_sum_bounds hv0
  rw [tendsto_matrix_iff]
  refine ⟨fun h ↦ ?_, fun h i j ↦ ?_⟩
  · have h0 : Tendsto (fun a ↦ ∑ i : ι, ∑ j : ι, |F a i j|)
        l (𝓝 (∑ _i : ι, ∑ _j : ι, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ by
        have hij : Tendsto (fun a ↦ F a i j) l (𝓝 (0 : ℝ)) := h i j
        simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp hij
    simp only [Finset.sum_const_zero] at h0
    have hsum : Tendsto (fun a ↦ K * ∑ i : ι, ∑ j : ι, |F a i j|) l (𝓝 0) := by
      simpa [mul_zero] using h0.const_mul K
    exact squeeze_zero (fun a ↦ v.matrixOpNorm_nonneg hv0 (F a)) (fun a ↦ (hK (F a)).1) hsum
  · change Tendsto (fun a ↦ F a i j) l (𝓝 (0 : ℝ))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
      (by simpa [mul_zero] using h.const_mul K)
    simpa only [Real.norm_eq_abs] using (hK (F a)).2 i j

/-- For a vector norm $v$ on $\mathbb{R}^\iota$, the induced matrix operator norm
`Seminorm.matrixOpNorm` is continuous on $M_\iota(\mathbb{R})$. -/
theorem continuous_matrixOpNorm {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0) :
    Continuous v.matrixOpNorm := by
  rw [continuous_iff_continuousAt]
  intro M₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsub_cont : Continuous fun M : Matrix ι ι ℝ ↦ M - M₀ := by fun_prop
  have hdiff : Tendsto (fun M : Matrix ι ι ℝ ↦ M - M₀) (𝓝 M₀) (𝓝 0) := by
    simpa [sub_self] using hsub_cont.tendsto M₀
  have hnorm_diff : Tendsto (fun M : Matrix ι ι ℝ ↦ v.matrixOpNorm (M - M₀)) (𝓝 M₀) (𝓝 0) :=
    (v.tendsto_zero_iff_matrixOpNorm_tendsto_zero hv0).mp hdiff
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hnorm_diff
  simpa only [Real.norm_eq_abs] using abs_matrixOpNorm_sub_le hv0 M M₀

/-- For a vector norm $v$ on $\mathbb{R}^\iota$, the closed unit operator-norm ball
$\{M \in M_\iota(\mathbb{R}) \mid \|M\|_v \le 1\}$ is compact. -/
theorem isCompact_setOf_matrixOpNorm_le_one {v : Seminorm ℝ (ι → ℝ)}
    (hv0 : ∀ x, v x = 0 → x = 0) :
    IsCompact {M : Matrix ι ι ℝ | v.matrixOpNorm M ≤ 1} := by
  obtain ⟨K, hK_pos, hK⟩ := exists_entry_and_sum_bounds hv0
  have hcl : IsClosed {M : Matrix ι ι ℝ | v.matrixOpNorm M ≤ 1} :=
    isClosed_Iic.preimage (v.continuous_matrixOpNorm hv0)
  have hsub : {M : Matrix ι ι ℝ | v.matrixOpNorm M ≤ 1} ⊆ (Set.Icc (-K) K).matrix := by
    intro M hM i j
    have hM' : v.matrixOpNorm M ≤ 1 := hM
    exact abs_le.mp (((hK M).2 i j).trans (mul_le_of_le_one_right hK_pos.le hM'))
  exact isCompact_Icc.matrix.of_isClosed_subset hcl hsub

end FintypeMatrixOpNorm

end Seminorm

/-! ### 3. Continuous Matrix Cocycle & Recurrent State-Space Splitting -/

namespace Dynamics

section MatrixCocycle

variable {Ω ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- Discrete-time left matrix cocycle generated by $A : \Omega \to M_\iota(R)$ over a base map
$T : \Omega \to \Omega$, defined recursively by $A(0, w) = I$ and
$A(n + 1, w) = A(T^{[n]}(w)) \cdot A(n, w)$. -/
def matrixCocycle (T : Ω → Ω) (A : Ω → Matrix ι ι R) : ℕ → Ω → Matrix ι ι R
  | 0, _ => 1
  | n + 1, w => A (T^[n] w) * matrixCocycle T A n w

/-- Definitional unfolding of `Dynamics.matrixCocycle`. -/
lemma matrixCocycle_def (T : Ω → Ω) (A : Ω → Matrix ι ι R) (n : ℕ) (w : Ω) :
    matrixCocycle T A n w =
      match n with | 0 => 1 | m + 1 => A (T^[m] w) * matrixCocycle T A m w := by
  cases n <;> rfl

/-- At time $0$, `Dynamics.matrixCocycle` evaluates to the identity matrix. -/
@[simp, grind =]
lemma matrixCocycle_zero (T : Ω → Ω) (A : Ω → Matrix ι ι R) (w : Ω) :
    matrixCocycle T A 0 w = 1 := by rfl

/-- One-step recursion for `Dynamics.matrixCocycle`:
$A(n + 1, w) = A(T^{[n]}(w)) \cdot A(n, w)$. -/
@[simp, grind =]
lemma matrixCocycle_succ (T : Ω → Ω) (A : Ω → Matrix ι ι R) (n : ℕ) (w : Ω) :
    matrixCocycle T A (n + 1) w = A (T^[n] w) * matrixCocycle T A n w := by rfl

/-- At time $1$, `Dynamics.matrixCocycle` evaluates to the generator $A(w)$. -/
theorem matrixCocycle_one (T : Ω → Ω) (A : Ω → Matrix ι ι R) (w : Ω) :
    matrixCocycle T A 1 w = A w := by simp

/-- Additive cocycle identity for `Dynamics.matrixCocycle`:
$A(m + n, w) = A(m, T^{[n]}(w)) \cdot A(n, w)$. -/
theorem matrixCocycle_add (T : Ω → Ω) (A : Ω → Matrix ι ι R) (m n : ℕ) (w : Ω) :
    matrixCocycle T A (m + n) w = matrixCocycle T A m (T^[n] w) * matrixCocycle T A n w := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, matrixCocycle_succ, ih, matrixCocycle_succ, Function.iterate_add_apply,
      mul_assoc]

/-- Each time-$n$ matrix cocycle map $w \mapsto A(n, w)$ is continuous whenever $T$ and $A$ are
continuous. -/
theorem continuous_matrixCocycle [TopologicalSpace Ω] [TopologicalSpace R]
    [IsTopologicalSemiring R] {T : Ω → Ω} {A : Ω → Matrix ι ι R} (hT : Continuous T)
    (hA : Continuous A) (n : ℕ) : Continuous (matrixCocycle T A n) := by
  induction n with
  | zero => exact continuous_const
  | succ k ih => exact (hA.comp (hT.iterate k)).matrix_mul ih

end MatrixCocycle

section MatrixBallHelpers

private lemma exists_strictMono_of_step {P : ℕ → ℕ → Prop}
    (hstep : ∀ k prev : ℕ, ∃ t > prev, P k t) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ k : ℕ, P k (p k) := by
  choose nxt hnxt_gt hnxt_P using hstep
  let p : ℕ → ℕ := fun k ↦ Nat.rec (nxt 0 0) (fun j acc ↦ nxt (j + 1) acc) k
  refine ⟨p, strictMono_nat_of_lt_succ fun j ↦ hnxt_gt (j + 1) (p j), fun k ↦ ?_⟩
  cases k with
  | zero => exact hnxt_P 0 0
  | succ j => exact hnxt_P (j + 1) (p j)

private def matrixBall {ι : Type*} (M : Matrix ι ι ℝ) (r : ℝ) : Set (Matrix ι ι ℝ) :=
  {N | ∀ a b : ι, |N a b - M a b| < r}

private lemma self_mem_matrixBall {ι : Type*} (M : Matrix ι ι ℝ) {r : ℝ} (hr : 0 < r) :
    M ∈ matrixBall M r :=
  fun _ _ ↦ by simpa using hr

private lemma isOpen_matrixBall {ι : Type*} [Finite ι] (M : Matrix ι ι ℝ) (r : ℝ) :
    IsOpen (matrixBall M r) := by
  cases nonempty_fintype ι
  have heq : matrixBall M r =
      ⋂ a ∈ (Finset.univ : Finset ι), ⋂ b ∈ (Finset.univ : Finset ι),
        {N : Matrix ι ι ℝ | |N a b - M a b| < r} := by
    ext N; simp [matrixBall]
  rw [heq]
  refine isOpen_biInter_finset fun a _ ↦ isOpen_biInter_finset fun b _ ↦ ?_
  exact isOpen_Iio.preimage (((continuous_id.matrix_elem a b).sub continuous_const).abs)

private lemma tendsto_of_forall_mem_matrixBall {ι : Type*} {F : ℕ → Matrix ι ι ℝ}
    {M : Matrix ι ι ℝ} (hF : ∀ k : ℕ, F k ∈ matrixBall M ((1 : ℝ) / ((k : ℝ) + 1))) :
    Tendsto F atTop (𝓝 M) := by
  let g : ℕ → ι → ι → ℝ := fun k a b ↦ F k a b
  let M' : ι → ι → ℝ := fun a b ↦ M a b
  have hg : Tendsto g atTop (𝓝 M') := by
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Real.norm_eq_abs] using (hF k a b).le
  exact (continuous_id.matrixOf.tendsto M').comp hg

private lemma antitone_apply_matrixCocycle_mulVec {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ} {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1)
    (w : Ω) (x : ι → ℝ) :
    Antitone fun n : ℕ ↦ v (matrixCocycle T A n w *ᵥ x) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hA_le : v.matrixOpNorm (A (T^[n] w)) ≤ 1 := by
    simpa [matrixCocycle_one] using hbdd 1 le_rfl (T^[n] w)
  calc
    v (matrixCocycle T A (n + 1) w *ᵥ x)
      = v (A (T^[n] w) *ᵥ (matrixCocycle T A n w *ᵥ x)) := by
        rw [matrixCocycle_succ, ← Matrix.mulVec_mulVec]
    _ ≤ v.matrixOpNorm (A (T^[n] w)) * v (matrixCocycle T A n w *ᵥ x) :=
        v.apply_mulVec_le_matrixOpNorm hv0 _ _
    _ ≤ 1 * v (matrixCocycle T A n w *ᵥ x) :=
        mul_le_mul_of_nonneg_right hA_le (apply_nonneg v _)
    _ = v (matrixCocycle T A n w *ᵥ x) := one_mul _

end MatrixBallHelpers

section ReturnMatrixSemigroup

variable {Ω ι : Type*} [TopologicalSpace Ω] [Fintype ι] [DecidableEq ι]

/-- The return matrix set $H_w \subseteq M_\iota(\mathbb{R})$ of a cocycle $(T, A)$ at $w \in
\Omega$, consisting of all limit matrices $M = \lim_{k \to \infty} A(m_k, w)$ along strictly
increasing return-time sequences $m_k \to \infty$ with $T^{[m_k]}(w) \to w$. -/
def returnMatrixSemigroup (T : Ω → Ω) (A : Ω → Matrix ι ι ℝ) (w : Ω) : Set (Matrix ι ι ℝ) :=
  {M | ∃ m : ℕ → ℕ, StrictMono m ∧
    Tendsto (fun k ↦ T^[m k] w) atTop (𝓝 w) ∧
    Tendsto (fun k ↦ matrixCocycle T A (m k) w) atTop (𝓝 M)}

/-- Definitional unfolding of `Dynamics.returnMatrixSemigroup`. -/
lemma returnMatrixSemigroup_def (T : Ω → Ω) (A : Ω → Matrix ι ι ℝ) (w : Ω) :
    returnMatrixSemigroup T A w =
      {M | ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (fun k ↦ T^[m k] w) atTop (𝓝 w) ∧
        Tendsto (fun k ↦ matrixCocycle T A (m k) w) atTop (𝓝 M)} := by rfl

/-- Membership characterization of `Dynamics.returnMatrixSemigroup`. -/
@[simp, grind =]
lemma mem_returnMatrixSemigroup_iff {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ} {w : Ω}
    {M : Matrix ι ι ℝ} :
    M ∈ returnMatrixSemigroup T A w ↔
      ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (fun k ↦ T^[m k] w) atTop (𝓝 w) ∧
        Tendsto (fun k ↦ matrixCocycle T A (m k) w) atTop (𝓝 M) := Iff.rfl

/-- Under the global norm contraction bound $\|A(n, u)\|_v \le 1$ ($n \ge 1$), every matrix in
`Dynamics.returnMatrixSemigroup` satisfies $\|M\|_v \le 1$. -/
theorem matrixOpNorm_le_one_of_mem_returnMatrixSemigroup {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ}
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1)
    {w : Ω} {M : Matrix ι ι ℝ} (hM : M ∈ returnMatrixSemigroup T A w) :
    v.matrixOpNorm M ≤ 1 := by
  rcases hM with ⟨m, hm_mono, _, hm_lim⟩
  refine le_of_tendsto (((v.continuous_matrixOpNorm hv0).tendsto M).comp hm_lim) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact hbdd (m k) (hk.trans (hm_mono.id_le k)) w

private lemma tendsto_of_forall_mem_antitoneBasis {U : ℕ → Set Ω} {w : Ω}
    (hU : (𝓝 w).HasAntitoneBasis U) {f : ℕ → Ω} (hf : ∀ k : ℕ, f k ∈ U k) :
    Tendsto f atTop (𝓝 w) := by
  rw [hU.toHasBasis.tendsto_right_iff]
  intro i _
  filter_upwards [eventually_ge_atTop i] with k hk
  exact hU.antitone hk (hf k)

section FirstCountable

variable [FirstCountableTopology Ω]

private lemma exists_open_antitone_nhds_basis (w : Ω) :
    ∃ U : ℕ → Set Ω, (𝓝 w).HasAntitoneBasis U ∧ ∀ k : ℕ, IsOpen (U k) ∧ w ∈ U k := by
  obtain ⟨B, hB⟩ := (𝓝 w).exists_antitone_basis
  choose O hOB hO_open hwO using fun k ↦ mem_nhds_iff.mp (hB.mem k)
  let U : ℕ → Set Ω := fun k ↦ ⋂ j ∈ Finset.range (k + 1), O j
  have hU_open : ∀ k : ℕ, IsOpen (U k) := fun k ↦ isOpen_biInter_finset fun j _ ↦ hO_open j
  have hwU : ∀ k : ℕ, w ∈ U k := fun k ↦ mem_iInter₂.mpr fun j _ ↦ hwO j
  have hU_anti : Antitone U := fun a b hab x hx ↦ mem_iInter₂.mpr fun j hj ↦
    (mem_iInter₂.mp hx) j
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)))
  have hU_sub : ∀ k : ℕ, U k ⊆ B k := fun k x hx ↦
    hOB k ((mem_iInter₂.mp hx) k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  refine ⟨U, ⟨⟨fun S ↦ ⟨fun hS ↦ ?_, fun ⟨k, _, hk⟩ ↦
    Filter.mem_of_superset ((hU_open k).mem_nhds (hwU k)) hk⟩⟩, hU_anti⟩,
    fun k ↦ ⟨hU_open k, hwU k⟩⟩
  rcases hB.toHasBasis.mem_iff.mp hS with ⟨k, -, hk⟩
  exact ⟨k, trivial, (hU_sub k).trans hk⟩

/-- On a first-countable space $\Omega$, the return matrix set `Dynamics.returnMatrixSemigroup` is
closed in $M_\iota(\mathbb{R})$. -/
theorem isClosed_returnMatrixSemigroup (T : Ω → Ω) (A : Ω → Matrix ι ι ℝ) (w : Ω) :
    IsClosed (returnMatrixSemigroup T A w) := by
  rw [← closure_subset_iff_isClosed]
  intro M hM
  obtain ⟨U, hU_basis, _⟩ := exists_open_antitone_nhds_basis w
  let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  obtain ⟨p, hp_mono, hp⟩ := exists_strictMono_of_step
    (P := fun k t ↦ T^[t] w ∈ U k ∧ matrixCocycle T A t w ∈ matrixBall M (ε k)) fun k prev ↦ by
      have hW_nhds : matrixBall M (ε k) ∈ 𝓝 M :=
        (isOpen_matrixBall M (ε k)).mem_nhds (self_mem_matrixBall M (by positivity))
      obtain ⟨N, hNW, m, hm_mono, hm_orb, hm_coc⟩ := mem_closure_iff_nhds.mp hM _ hW_nhds
      have hUk := hm_orb.eventually (hU_basis.mem k)
      have hWk := hm_coc.eventually ((isOpen_matrixBall M (ε k)).mem_nhds hNW)
      obtain ⟨j, hj_gt, hjU, hjW⟩ := ((eventually_gt_atTop prev).and (hUk.and hWk)).exists
      exact ⟨m j, lt_of_lt_of_le hj_gt (hm_mono.id_le j), hjU, hjW⟩
  exact ⟨p, hp_mono, tendsto_of_forall_mem_antitoneBasis hU_basis fun k ↦ (hp k).1,
    tendsto_of_forall_mem_matrixBall fun k ↦ (hp k).2⟩

/-- On a first-countable space $\Omega$, under the global contraction bound $\|A(n, u)\|_v \le 1$
($n \ge 1$), the return matrix set `Dynamics.returnMatrixSemigroup` is compact. -/
theorem isCompact_returnMatrixSemigroup_of_matrixOpNorm_le_one {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ}
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1) (w : Ω) :
    IsCompact (returnMatrixSemigroup T A w) :=
  (v.isCompact_setOf_matrixOpNorm_le_one hv0).of_isClosed_subset
    (isClosed_returnMatrixSemigroup T A w) fun _ hM ↦
      matrixOpNorm_le_one_of_mem_returnMatrixSemigroup hv0 hbdd hM

/-- On a first-countable space $\Omega$, under the global contraction bound $\|A(n, u)\|_v \le 1$
($n \ge 1$), the return matrix set `Dynamics.returnMatrixSemigroup` at any recurrent point $w$ is
nonempty. -/
theorem nonempty_returnMatrixSemigroup_of_isRecurrentPt {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ}
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1)
    {w : Ω} (hw : IsRecurrentPt T w) :
    (returnMatrixSemigroup T A w).Nonempty := by
  obtain ⟨U, hU_basis, _⟩ := exists_open_antitone_nhds_basis w
  obtain ⟨n, hn_mono, hn⟩ := exists_strictMono_of_step
    (P := fun k t ↦ 1 ≤ t ∧ T^[t] w ∈ U k) fun k prev ↦ by
      obtain ⟨t, ht_ge, ht_U⟩ :=
        isRecurrentPt_iff_forall_nhds.mp hw (U k) (hU_basis.mem k) (prev + 1)
      exact ⟨t, ht_ge, (Nat.le_add_left 1 prev).trans ht_ge, ht_U⟩
  have hn_orb := tendsto_of_forall_mem_antitoneBasis hU_basis fun k ↦ (hn k).2
  let toPi : Matrix ι ι ℝ → ι → ι → ℝ := fun M a b ↦ M a b
  have hcpt_pi : IsCompact (toPi '' {M : Matrix ι ι ℝ | v.matrixOpNorm M ≤ 1}) :=
    (v.isCompact_setOf_matrixOpNorm_le_one hv0).image
      (continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_id.matrix_elem a b)
  obtain ⟨g, -, φ, hφ_mono, hφ_lim⟩ := hcpt_pi.tendsto_subseq
    (x := fun k ↦ toPi (matrixCocycle T A (n k) w))
    fun k ↦ ⟨matrixCocycle T A (n k) w, hbdd (n k) (hn k).1 w, rfl⟩
  exact ⟨Matrix.of g, n ∘ φ, hn_mono.comp hφ_mono, hn_orb.comp hφ_mono.tendsto_atTop,
    (continuous_id.matrixOf.tendsto g).comp hφ_lim⟩

/-- On a first-countable space $\Omega$, if $T$ and $A$ are continuous, then
`Dynamics.returnMatrixSemigroup` is closed under matrix multiplication. -/
theorem mul_mem_returnMatrixSemigroup {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ}
    (hT : Continuous T) (hA : Continuous A) {w : Ω} {M N : Matrix ι ι ℝ}
    (hM : M ∈ returnMatrixSemigroup T A w) (hN : N ∈ returnMatrixSemigroup T A w) :
    M * N ∈ returnMatrixSemigroup T A w := by
  rcases hM with ⟨p, _, hp_orb, hp_coc⟩
  rcases hN with ⟨q, hq_mono, hq_orb, hq_coc⟩
  obtain ⟨U, hU_basis, hU_open⟩ := exists_open_antitone_nhds_basis w
  let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  obtain ⟨r, hr_mono, hr⟩ := exists_strictMono_of_step
    (P := fun k t ↦ T^[t] w ∈ U k ∧ matrixCocycle T A t w ∈ matrixBall (M * N) (ε k))
    fun k prev ↦ by
      have hMN_ball : matrixBall (M * N) (ε k) ∈ 𝓝 (M * N) :=
        (isOpen_matrixBall (M * N) (ε k)).mem_nhds (self_mem_matrixBall (M * N) (by positivity))
      obtain ⟨i, hi_orb, hi_prod⟩ := ((hp_orb.eventually (hU_basis.mem k)).and
        ((hp_coc.mul tendsto_const_nhds).eventually hMN_ball)).exists
      have hpre_orb := (hT.iterate (p i)).continuousAt ((hU_open k).1.mem_nhds hi_orb)
      have hprod_cont := (((continuous_matrixCocycle hT hA (p i)).tendsto w).comp hq_orb).mul hq_coc
      have hj_orb : ∀ᶠ j in atTop, T^[p i + q j] w ∈ U k := by
        filter_upwards [hq_orb.eventually hpre_orb] with j hj
        simpa only [mem_preimage, Function.iterate_add_apply] using hj
      have hj_coc : ∀ᶠ j in atTop, matrixCocycle T A (p i + q j) w ∈ matrixBall (M * N) (ε k) := by
        filter_upwards [hprod_cont.eventually
          ((isOpen_matrixBall (M * N) (ε k)).mem_nhds hi_prod)] with j hj
        rwa [matrixCocycle_add]
      obtain ⟨j, hj_gt, hjU, hjW⟩ := ((eventually_gt_atTop prev).and (hj_orb.and hj_coc)).exists
      exact ⟨p i + q j,
        lt_of_lt_of_le hj_gt ((hq_mono.id_le j).trans (Nat.le_add_left (q j) (p i))), hjU, hjW⟩
  exact ⟨r, hr_mono, tendsto_of_forall_mem_antitoneBasis hU_basis fun k ↦ (hr k).1,
    tendsto_of_forall_mem_matrixBall fun k ↦ (hr k).2⟩

/-- **Recurrent State-Space Splitting Theorem (Idempotent Form)**: on a first-countable space
$\Omega$, let $T : \Omega \to \Omega$ and $A : \Omega \to M_\iota(\mathbb{R})$ be continuous, let
$v$ be a vector norm on $\mathbb{R}^\iota$ such that $\|A(n, u)\|_v \le 1$ for all $n \ge 1$ and
$u \in \Omega$, and let $w \in \Omega$ be recurrent for $T$. Then there exists an idempotent matrix
$E \in \mathrm{returnMatrixSemigroup}\,T\,A\,w$ whose kernel $E_s = \ker E$ and image
$E_c = \mathrm{im}\,E$ satisfy:
1. $\mathbb{R}^\iota = E_s \oplus E_c$ (`IsCompl Es Ec`);
2. $x \in E_s$ iff $v(A(n, w) x) \to 0$ as $n \to \infty$ (equivalently $A(n, w) x \to 0$);
3. every $x \in E_c$ satisfies $v(A(n, w) x) = v(x)$ for all $n \in \mathbb{N}$ and admits a common
   return-time subsequence $m_k \to \infty$ with $T^{[m_k]}(w) \to w$ and
   $A(m_k, w) x \to x$. -/
theorem exists_idempotent_returnMatrixSemigroup_and_isCompl_of_isRecurrentPt
    {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ} (hT : Continuous T) (hA : Continuous A)
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1)
    {w : Ω} (hw : IsRecurrentPt T w) :
    ∃ E ∈ returnMatrixSemigroup T A w, IsIdempotentElem E ∧
      IsCompl (LinearMap.ker E.mulVecLin) (LinearMap.range E.mulVecLin) ∧
      (∀ x : ι → ℝ, x ∈ LinearMap.ker E.mulVecLin ↔
        Tendsto (fun n ↦ v (matrixCocycle T A n w *ᵥ x)) atTop (𝓝 0)) ∧
      (∀ x : ι → ℝ, x ∈ LinearMap.ker E.mulVecLin ↔
        Tendsto (fun n ↦ matrixCocycle T A n w *ᵥ x) atTop (𝓝 0)) ∧
      (∀ x ∈ LinearMap.range E.mulVecLin, ∀ n : ℕ,
        v (matrixCocycle T A n w *ᵥ x) = v x) ∧
      (∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (fun k ↦ T^[m k] w) atTop (𝓝 w) ∧
        ∀ x ∈ LinearMap.range E.mulVecLin,
          Tendsto (fun k ↦ matrixCocycle T A (m k) w *ᵥ x) atTop (𝓝 x)) := by
  obtain ⟨E, hEH, hE_idem⟩ :=
    Matrix.exists_isIdempotentElem_in_compact_subsemigroup
      (nonempty_returnMatrixSemigroup_of_isRecurrentPt hv0 hbdd hw)
      (isCompact_returnMatrixSemigroup_of_matrixOpNorm_le_one hv0 hbdd w)
      fun _ hM _ hN ↦ mul_mem_returnMatrixSemigroup hT hA hM hN
  have hEL_idem : IsIdempotentElem E.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, hE_idem.eq]
  have hcompl : IsCompl (LinearMap.ker E.mulVecLin) (LinearMap.range E.mulVecLin) :=
    (LinearMap.IsIdempotentElem.isCompl hEL_idem).symm
  rcases hEH with ⟨m, hm_mono, hm_orb, hm_coc⟩
  have hm_mulVec : ∀ x : ι → ℝ,
      Tendsto (fun k ↦ matrixCocycle T A (m k) w *ᵥ x) atTop (𝓝 (E *ᵥ x)) := fun x ↦
    ((continuous_id.matrix_mulVec continuous_const).tendsto E).comp hm_coc
  have hker_norm : ∀ x : ι → ℝ, x ∈ LinearMap.ker E.mulVecLin ↔
      Tendsto (fun n ↦ v (matrixCocycle T A n w *ᵥ x)) atTop (𝓝 0) := by
    intro x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun hEx ↦ ?_, fun hlim ↦ ?_⟩
    · have hsub_lim : Tendsto (fun k ↦ v (matrixCocycle T A (m k) w *ᵥ x)) atTop (𝓝 0) := by
        have hc := (v.continuous_of_fintype.tendsto (E *ᵥ x)).comp (hm_mulVec x)
        rw [hEx, map_zero] at hc
        exact hc
      have hanti := antitone_apply_matrixCocycle_mulVec hv0 hbdd w x
      rw [Metric.tendsto_atTop] at hsub_lim ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := hsub_lim ε hε
      refine ⟨m K, fun n hn ↦ ?_⟩
      have hK0 := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg v _)] at hK0 ⊢
      exact (hanti hn).trans_lt hK0
    · exact hv0 _ (tendsto_nhds_unique
        ((v.continuous_of_fintype.tendsto (E *ᵥ x)).comp (hm_mulVec x))
        (hlim.comp hm_mono.tendsto_atTop))
  have hker_vec : ∀ x : ι → ℝ, x ∈ LinearMap.ker E.mulVecLin ↔
      Tendsto (fun n ↦ matrixCocycle T A n w *ᵥ x) atTop (𝓝 0) := fun x ↦
    (hker_norm x).trans (v.tendsto_zero_iff_apply_tendsto_zero hv0).symm
  have hrange_eq : ∀ x ∈ LinearMap.range E.mulVecLin, E *ᵥ x = x := fun x hx ↦ by
    simpa only [Matrix.mulVecLin_apply] using
      (LinearMap.IsIdempotentElem.mem_range_iff hEL_idem).mp hx
  have hrange_norm : ∀ x ∈ LinearMap.range E.mulVecLin, ∀ n : ℕ,
      v (matrixCocycle T A n w *ᵥ x) = v x := by
    intro x hx n
    have hEx : E *ᵥ x = x := hrange_eq x hx
    have hanti := antitone_apply_matrixCocycle_mulVec hv0 hbdd w x
    refine le_antisymm (by simpa using hanti (Nat.zero_le n)) ?_
    have hlim_vx : Tendsto (fun k ↦ v (matrixCocycle T A (m k) w *ᵥ x)) atTop (𝓝 (v x)) := by
      have hc := (v.continuous_of_fintype.tendsto (E *ᵥ x)).comp (hm_mulVec x)
      rwa [hEx] at hc
    refine le_of_tendsto hlim_vx ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact hanti (hk.trans (hm_mono.id_le k))
  exact ⟨E, ⟨m, hm_mono, hm_orb, hm_coc⟩, hE_idem, hcompl, hker_norm, hker_vec, hrange_norm,
    ⟨m, hm_mono, hm_orb, fun x hx ↦ by have hc := hm_mulVec x; rwa [hrange_eq x hx] at hc⟩⟩

/-- **Recurrent State-Space Splitting Theorem (Submodule Form)**: under the hypotheses of
`Dynamics.exists_idempotent_returnMatrixSemigroup_and_isCompl_of_isRecurrentPt`, $\mathbb{R}^\iota$
splits as a direct sum $E_s \oplus E_c$ of the asymptotically contracting submodule $E_s$ and a
complementary submodule $E_c$ on which every cocycle iterate preserves $v$ and returns to the
identity along a return-time subsequence. -/
theorem exists_isCompl_tendsto_zero_and_norm_eq_of_isRecurrentPt
    {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ} (hT : Continuous T) (hA : Continuous A)
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1)
    {w : Ω} (hw : IsRecurrentPt T w) :
    ∃ Es Ec : Submodule ℝ (ι → ℝ),
      IsCompl Es Ec ∧
      (∀ x : ι → ℝ, x ∈ Es ↔
        Tendsto (fun n ↦ v (matrixCocycle T A n w *ᵥ x)) atTop (𝓝 0)) ∧
      (∀ x : ι → ℝ, x ∈ Es ↔
        Tendsto (fun n ↦ matrixCocycle T A n w *ᵥ x) atTop (𝓝 0)) ∧
      (∀ x ∈ Ec, ∀ n : ℕ, v (matrixCocycle T A n w *ᵥ x) = v x) ∧
      (∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (fun k ↦ T^[m k] w) atTop (𝓝 w) ∧
        ∀ x ∈ Ec, Tendsto (fun k ↦ matrixCocycle T A (m k) w *ᵥ x) atTop (𝓝 x)) := by
  obtain ⟨E, -, -, hcompl, hker_norm, hker_vec, hrange_norm, hm⟩ :=
    exists_idempotent_returnMatrixSemigroup_and_isCompl_of_isRecurrentPt hT hA hv0 hbdd hw
  exact ⟨LinearMap.ker E.mulVecLin, LinearMap.range E.mulVecLin, hcompl, hker_norm, hker_vec,
    hrange_norm, hm⟩

end FirstCountable

end ReturnMatrixSemigroup

/-! ### 4. Weakly Birkhoff Recurrent Points & Exponential Dichotomy -/

section WeakBirkhoffRecurrence

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- A point $w \in \Omega$ in a pseudo-metric space is **weakly Birkhoff recurrent** for
$T : \Omega \to \Omega$ if for every $\varepsilon > 0$ there exists an integer $N > 1$ such that for
every $j \ge 1$, the trajectory $\{T^{[i]}(w) \mid 0 \le i < j N\}$ visits the open ball
$B(w, \varepsilon)$ at least $j$ times. -/
def IsWeaklyBirkhoffRecurrentPt (T : Ω → Ω) (w : Ω) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N > 1, ∀ j ≥ 1,
    j ≤ (@Finset.filter ℕ (fun i ↦ T^[i] w ∈ Metric.ball w ε)
      (Classical.decPred _) (Finset.range (j * N))).card

/-- Definitional unfolding of `Dynamics.IsWeaklyBirkhoffRecurrentPt`. -/
lemma isWeaklyBirkhoffRecurrentPt_def (T : Ω → Ω) (w : Ω) :
    IsWeaklyBirkhoffRecurrentPt T w =
      (∀ ε > (0 : ℝ), ∃ N > 1, ∀ j ≥ 1,
        j ≤ (@Finset.filter ℕ (fun i ↦ T^[i] w ∈ Metric.ball w ε)
          (Classical.decPred _) (Finset.range (j * N))).card) :=
  by rfl

/-- Simp characterization of `Dynamics.IsWeaklyBirkhoffRecurrentPt`. -/
@[simp, grind =]
lemma isWeaklyBirkhoffRecurrentPt_iff {T : Ω → Ω} {w : Ω} :
    IsWeaklyBirkhoffRecurrentPt T w ↔
      ∀ ε > (0 : ℝ), ∃ N > 1, ∀ j ≥ 1,
        j ≤ (@Finset.filter ℕ (fun i ↦ T^[i] w ∈ Metric.ball w ε)
          (Classical.decPred _) (Finset.range (j * N))).card :=
  Iff.rfl

/-- The global locus of weakly Birkhoff recurrent points for $T : \Omega \to \Omega$. -/
def weaklyBirkhoffRecurrentSet (T : Ω → Ω) : Set Ω := {w | IsWeaklyBirkhoffRecurrentPt T w}

/-- Definitional unfolding of `Dynamics.weaklyBirkhoffRecurrentSet`. -/
lemma weaklyBirkhoffRecurrentSet_def (T : Ω → Ω) :
    weaklyBirkhoffRecurrentSet T = {w | IsWeaklyBirkhoffRecurrentPt T w} := by rfl

/-- Membership in `Dynamics.weaklyBirkhoffRecurrentSet` is equivalent to
`Dynamics.IsWeaklyBirkhoffRecurrentPt`. -/
@[simp, grind =]
lemma mem_weaklyBirkhoffRecurrentSet_iff {T : Ω → Ω} {w : Ω} :
    w ∈ weaklyBirkhoffRecurrentSet T ↔ IsWeaklyBirkhoffRecurrentPt T w := Iff.rfl

/-- Under a continuous map $T : \Omega \to \Omega$, the forward image $T(w)$ of a weakly Birkhoff
recurrent point $w$ is weakly Birkhoff recurrent. -/
theorem IsWeaklyBirkhoffRecurrentPt.map {T : Ω → Ω} (hT : Continuous T) {w : Ω}
    (hw : IsWeaklyBirkhoffRecurrentPt T w) : IsWeaklyBirkhoffRecurrentPt T (T w) := by
  classical
  rw [isWeaklyBirkhoffRecurrentPt_iff] at hw ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hT.continuousAt ε hε
  obtain ⟨N, hN, hcard⟩ := hw δ hδ_pos
  refine ⟨N, hN, fun j hj ↦ (hcard j hj).trans ?_⟩
  convert Finset.card_le_card (s := (Finset.range (j * N)).filter fun i ↦ T^[i] w ∈ Metric.ball w δ)
    (t := (Finset.range (j * N)).filter fun i ↦ T^[i] (T w) ∈ Metric.ball (T w) ε) ?_
  intro i hi
  simp only [Finset.mem_filter, Metric.mem_ball] at hi ⊢
  rw [← Function.iterate_succ_apply T i w, Function.iterate_succ_apply' T i w]
  exact ⟨hi.1, hδ hi.2⟩

/-- Under a continuous map $T : \Omega \to \Omega$, every forward iterate $T^{[k]}(w)$ of a weakly
Birkhoff recurrent point $w$ is weakly Birkhoff recurrent. -/
theorem IsWeaklyBirkhoffRecurrentPt.iterate {T : Ω → Ω} (hT : Continuous T) {w : Ω}
    (hw : IsWeaklyBirkhoffRecurrentPt T w) (k : ℕ) :
    IsWeaklyBirkhoffRecurrentPt T (T^[k] w) := by
  induction k with
  | zero => exact hw
  | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.map hT

/-- The locus `Dynamics.weaklyBirkhoffRecurrentSet` is forward invariant under any continuous map
$T$. -/
theorem mapsTo_weaklyBirkhoffRecurrentSet {T : Ω → Ω} (hT : Continuous T) :
    Set.MapsTo T (weaklyBirkhoffRecurrentSet T) (weaklyBirkhoffRecurrentSet T) :=
  fun _ hw ↦ IsWeaklyBirkhoffRecurrentPt.map hT hw

/-- Every weakly Birkhoff recurrent point is topologically recurrent (`Dynamics.IsRecurrentPt`). -/
theorem IsWeaklyBirkhoffRecurrentPt.isRecurrentPt {T : Ω → Ω} {w : Ω}
    (hw : IsWeaklyBirkhoffRecurrentPt T w) : IsRecurrentPt T w := by
  classical
  rw [isRecurrentPt_iff_forall_nhds]
  intro U hU M
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N, _, hcard⟩ := hw ε hε
  have hj : M + 1 ≤ ((Finset.range ((M + 1) * N)).filter
      fun i ↦ T^[i] w ∈ Metric.ball w ε).card := by
    convert hcard (M + 1) (Nat.le_add_left 1 M)
  by_contra! hnone
  have hsub : ((Finset.range ((M + 1) * N)).filter fun i ↦ T^[i] w ∈ Metric.ball w ε) ⊆
      Finset.range M := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    by_contra! hge
    exact hnone i hge (hball hi.2)
  have hle : ((Finset.range ((M + 1) * N)).filter fun i ↦ T^[i] w ∈ Metric.ball w ε).card ≤ M := by
    simpa using Finset.card_le_card hsub
  omega

/-- The weakly Birkhoff recurrent locus is contained in the recurrent locus:
$\mathrm{WBR}(T) \subseteq \mathrm{Rec}(T)$. -/
theorem weaklyBirkhoffRecurrentSet_subset_recurrentSet (T : Ω → Ω) :
    weaklyBirkhoffRecurrentSet T ⊆ recurrentSet T :=
  fun _ hw ↦ hw.isRecurrentPt

/-- Every uniformly recurrent point (`Dynamics.IsUniformlyRecurrentPt`) on a pseudo-metric space is
weakly Birkhoff recurrent. -/
theorem IsUniformlyRecurrentPt.isWeaklyBirkhoffRecurrentPt {T : Ω → Ω} {w : Ω}
    (hw : IsUniformlyRecurrentPt T w) : IsWeaklyBirkhoffRecurrentPt T w := by
  classical
  rw [isWeaklyBirkhoffRecurrentPt_iff]
  intro ε hε
  obtain ⟨F, hF⟩ := isUniformlyRecurrentPt_iff_finset.mp hw (Metric.ball w ε)
    (Metric.ball_mem_nhds w hε)
  let N : ℕ := max (F.sup id + 1) 2
  have hN_gt : 1 < N := lt_of_lt_of_le (by decide : 1 < 2) (le_max_right _ _)
  have hN_pos : 0 < N := by omega
  refine ⟨N, hN_gt, fun j _ ↦ ?_⟩
  choose shift hshiftF hshift_mem using fun r : ℕ ↦ hF (r * N)
  have hshift_lt : ∀ r : ℕ, shift r < N := fun r ↦
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hshiftF r))) (le_max_left _ _)
  let g : ℕ → ℕ := fun r ↦ shift r + r * N
  have hmaps : Set.MapsTo g (Finset.range j)
      ((Finset.range (j * N)).filter fun i ↦ T^[i] w ∈ Metric.ball w ε) := by
    intro r hr
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter] at hr ⊢
    refine ⟨?_, hshift_mem r⟩
    calc
      shift r + r * N < N + r * N := Nat.add_lt_add_right (hshift_lt r) (r * N)
      _ = (r + 1) * N := by ring
      _ ≤ j * N := Nat.mul_le_mul_right N hr
  have hinj : Set.InjOn g (Finset.range j) := by
    intro r₁ _ r₂ _ heq
    have hdiv : ∀ r : ℕ, g r / N = r := fun r ↦ by
      dsimp [g]
      rw [Nat.add_mul_div_right _ _ hN_pos, Nat.div_eq_of_lt (hshift_lt r), zero_add]
    rw [← hdiv r₁, ← hdiv r₂, heq]
  have hle := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_range] at hle
  convert hle

/-- The uniformly recurrent locus is contained in the weakly Birkhoff recurrent locus:
$\mathrm{UR}(T) \subseteq \mathrm{WBR}(T)$. -/
theorem uniformlyRecurrentSet_subset_weaklyBirkhoffRecurrentSet (T : Ω → Ω) :
    uniformlyRecurrentSet T ⊆ weaklyBirkhoffRecurrentSet T :=
  fun _ hw ↦ hw.isWeaklyBirkhoffRecurrentPt

/-- Every periodic point $w$ of positive period $p > 0$ for $T : \Omega \to \Omega$ is weakly
Birkhoff recurrent. -/
theorem isWeaklyBirkhoffRecurrentPt_of_isPeriodicPt {T : Ω → Ω} {p : ℕ} {w : Ω}
    (hp : 0 < p) (hw : Function.IsPeriodicPt T p w) :
    IsWeaklyBirkhoffRecurrentPt T w :=
  (isUniformlyRecurrentPt_of_isPeriodicPt hp hw).isWeaklyBirkhoffRecurrentPt

/-- The periodic locus `Function.periodicPts` $T$ is contained in
`Dynamics.weaklyBirkhoffRecurrentSet` $T$. -/
theorem periodicPts_subset_weaklyBirkhoffRecurrentSet (T : Ω → Ω) :
    Function.periodicPts T ⊆ weaklyBirkhoffRecurrentSet T :=
  fun _ ⟨_, hp, hw⟩ ↦ isWeaklyBirkhoffRecurrentPt_of_isPeriodicPt hp hw

end WeakBirkhoffRecurrence

section ExponentialDichotomy

private lemma matrixOpNorm_matrixCocycle_le_one_all {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ} {v : Seminorm ℝ (ι → ℝ)}
    (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1)
    (n : ℕ) (u : Ω) : v.matrixOpNorm (matrixCocycle T A n u) ≤ 1 := by
  cases n with
  | zero => simp [v.matrixOpNorm_one hv0]
  | succ k => exact hbdd (k + 1) (Nat.succ_pos k) u

private lemma matrixOpNorm_matrixCocycle_three_le {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ} {v : Seminorm ℝ (ι → ℝ)}
    (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1)
    (a b c : ℕ) (u : Ω) :
    v.matrixOpNorm (matrixCocycle T A (a + (b + c)) u) ≤
      v.matrixOpNorm (matrixCocycle T A b (T^[c] u)) *
        v.matrixOpNorm (matrixCocycle T A c u) := by
  rw [matrixCocycle_add, matrixCocycle_add]
  calc
    v.matrixOpNorm (matrixCocycle T A a (T^[b + c] u) *
        (matrixCocycle T A b (T^[c] u) * matrixCocycle T A c u))
      ≤ 1 * v.matrixOpNorm (matrixCocycle T A b (T^[c] u) * matrixCocycle T A c u) :=
        (v.matrixOpNorm_mul_le hv0 _ _).trans
          (mul_le_mul_of_nonneg_right (matrixOpNorm_matrixCocycle_le_one_all hv0 hbdd _ _)
            (v.matrixOpNorm_nonneg hv0 _))
    _ ≤ v.matrixOpNorm (matrixCocycle T A b (T^[c] u)) *
          v.matrixOpNorm (matrixCocycle T A c u) := by
        rw [one_mul]; exact v.matrixOpNorm_mul_le hv0 _ _

private lemma matrixOpNorm_matrixCocycle_le_pow_of_separated {Ω ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ}
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1)
    {m₀ : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (u₀ : Ω) :
    ∀ (c L : ℕ) (F : Finset ℕ), F.card = c → (∀ i ∈ F, i + m₀ ≤ L) →
      (∀ i ∈ F, v.matrixOpNorm (matrixCocycle T A m₀ (T^[i] u₀)) ≤ θ) →
      (∀ i₁ ∈ F, ∀ i₂ ∈ F, i₁ < i₂ → i₁ + m₀ ≤ i₂) →
      v.matrixOpNorm (matrixCocycle T A L u₀) ≤ θ ^ c
  | 0, L, _, _, _, _, _ => by
    simpa only [pow_zero] using matrixOpNorm_matrixCocycle_le_one_all hv0 hbdd L u₀
  | c + 1, L, F, hcard, hFL, hFθ, hsep => by
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    let b : ℕ := F.max' hF_ne
    have hbF : b ∈ F := F.max'_mem hF_ne
    let F' : Finset ℕ := F.erase b
    have hF'_card : F'.card = c := by rw [Finset.card_erase_of_mem hbF, hcard]; rfl
    have hF'b : ∀ i ∈ F', i + m₀ ≤ b := fun i hi ↦
      hsep i (Finset.mem_of_mem_erase hi) b hbF
        (lt_of_le_of_ne (F.le_max' i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi))
    have hih : v.matrixOpNorm (matrixCocycle T A b u₀) ≤ θ ^ c :=
      matrixOpNorm_matrixCocycle_le_pow_of_separated hv0 hbdd hθ0 u₀ c b F' hF'_card hF'b
        (fun i hi ↦ hFθ i (Finset.mem_of_mem_erase hi))
        (fun i₁ hi₁ i₂ hi₂ ↦ hsep i₁ (Finset.mem_of_mem_erase hi₁) i₂ (Finset.mem_of_mem_erase hi₂))
    have hL_eq : L = (L - (b + m₀)) + (m₀ + b) := by have := hFL b hbF; omega
    calc
      v.matrixOpNorm (matrixCocycle T A L u₀)
        ≤ v.matrixOpNorm (matrixCocycle T A m₀ (T^[b] u₀)) *
            v.matrixOpNorm (matrixCocycle T A b u₀) := by
          conv_lhs => rw [hL_eq]
          exact matrixOpNorm_matrixCocycle_three_le hv0 hbdd _ _ _ u₀
      _ ≤ θ * θ ^ c := mul_le_mul (hFθ b hbF) hih (v.matrixOpNorm_nonneg hv0 _) hθ0
      _ = θ ^ (c + 1) := by ring

variable {Ω ι : Type*} [PseudoMetricSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Weak Birkhoff Recurrence Exponential Dichotomy Theorem**: let $\Omega$ be a pseudo-metric
space, let $T : \Omega \to \Omega$ and $A : \Omega \to M_\iota(\mathbb{R})$ be continuous ($\iota$
nonempty finite), let $v$ be a vector norm on $\mathbb{R}^\iota$ such that $\|A(n, u)\|_v \le 1$
for all $n \ge 1$ and $u \in \Omega$, and let $w \in \Omega$ be weakly Birkhoff recurrent for $T$.
Then either:
1. `matrixCocycle` $T$ $A$ decays exponentially at $w$: there exist $C > 0$ and
   $\gamma \in (0, 1)$ such that $\|A(n, w)\|_v \le C \gamma^n$ for all $n \ge 1$; or
2. $\|A(n, T^{[i]}(w))\|_v = 1$ for all $i \in \mathbb{N}$ and all $n \ge 1$. -/
theorem exists_exp_decay_or_matrixOpNorm_eq_one_of_isWeaklyBirkhoffRecurrentPt
    {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ} (hT : Continuous T) (hA : Continuous A)
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1)
    {w : Ω} (hw : IsWeaklyBirkhoffRecurrentPt T w) :
    (∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ n ≥ 1, v.matrixOpNorm (matrixCocycle T A n w) ≤ C * γ ^ n) ∨
    (∀ (i : ℕ), ∀ n ≥ 1, v.matrixOpNorm (matrixCocycle T A n (T^[i] w)) = 1) := by
  classical
  by_cases hall : ∀ (i : ℕ), ∀ n ≥ 1, v.matrixOpNorm (matrixCocycle T A n (T^[i] w)) = 1
  · exact Or.inr hall
  · refine Or.inl ?_
    push Not at hall
    rcases hall with ⟨i₀, m₀, hm₀, hne_one⟩
    let u₀ : Ω := T^[i₀] w
    have hu₀ : IsWeaklyBirkhoffRecurrentPt T u₀ := hw.iterate hT i₀
    have hlt_one : v.matrixOpNorm (matrixCocycle T A m₀ u₀) < 1 :=
      lt_of_le_of_ne (hbdd m₀ hm₀ u₀) hne_one
    let r₀ : ℝ := max (v.matrixOpNorm (matrixCocycle T A m₀ u₀)) (1 / 2)
    have hr₀_lt : r₀ < 1 := max_lt hlt_one (by norm_num)
    let θ : ℝ := (r₀ + 1) / 2
    have hθ0 : 0 < θ := by
      have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      dsimp [θ]; linarith
    have hθ1 : θ < 1 := by dsimp [θ]; linarith
    have hlt_θ : v.matrixOpNorm (matrixCocycle T A m₀ u₀) < θ := by
      have hle : v.matrixOpNorm (matrixCocycle T A m₀ u₀) ≤ r₀ := le_max_left _ _
      dsimp [θ]; linarith
    have hcont_g : Continuous fun y : Ω ↦ v.matrixOpNorm (matrixCocycle T A m₀ y) :=
      (v.continuous_matrixOpNorm hv0).comp (continuous_matrixCocycle hT hA m₀)
    obtain ⟨ε, hε_pos, hε_ball⟩ :=
      Metric.continuousAt_iff.mp hcont_g.continuousAt (θ - v.matrixOpNorm (matrixCocycle T A m₀ u₀))
        (sub_pos.mpr hlt_θ)
    have hball_le : ∀ y ∈ Metric.ball u₀ ε, v.matrixOpNorm (matrixCocycle T A m₀ y) ≤ θ := by
      intro y hy
      have hd := hε_ball hy
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    obtain ⟨N, hN_gt, hN_card⟩ := hu₀ ε hε_pos
    let M : ℕ := m₀ * N
    have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hblock_decay : ∀ k ≥ 1,
        v.matrixOpNorm (matrixCocycle T A ((k + 1) * M) u₀) ≤ θ ^ k := by
      intro k hk
      let S : Finset ℕ :=
        (Finset.range ((k * m₀) * N)).filter fun i ↦ T^[i] u₀ ∈ Metric.ball u₀ ε
      have hS_card : (Finset.range m₀).card * k ≤ S.card := by
        rw [Finset.card_range, Nat.mul_comm]
        convert hN_card (k * m₀) (Nat.mul_pos hk hm₀)
      obtain ⟨r, -, hF_card⟩ :=
        Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
          (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i hm₀))
          (Finset.nonempty_range_iff.mpr (by omega)) hS_card
      let F : Finset ℕ := S.filter fun i ↦ i % m₀ = r
      have hFL : ∀ i ∈ F, i + m₀ ≤ (k + 1) * M := by
        intro i hi
        have hrng : i ∈ Finset.range ((k * m₀) * N) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        have hi_lt : i < k * M := by
          rw [Finset.mem_range] at hrng; simpa [M, Nat.mul_assoc] using hrng
        have hm₀M : m₀ ≤ M := Nat.le_mul_of_pos_right m₀ (by omega)
        have hsum : i + m₀ ≤ k * M + M := by omega
        exact hsum.trans_eq (by ring)
      have hFθ : ∀ i ∈ F, v.matrixOpNorm (matrixCocycle T A m₀ (T^[i] u₀)) ≤ θ := fun i hi ↦
        hball_le _ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hsep : ∀ i₁ ∈ F, ∀ i₂ ∈ F, i₁ < i₂ → i₁ + m₀ ≤ i₂ := by
        intro i₁ hi₁ i₂ hi₂ hlt
        have hm₁ : i₁ % m₀ = r := (Finset.mem_filter.mp hi₁).2
        have hm₂ : i₂ % m₀ = r := (Finset.mem_filter.mp hi₂).2
        have h1 := Nat.div_add_mod i₁ m₀
        have h2 := Nat.div_add_mod i₂ m₀
        have hdiv : i₁ / m₀ < i₂ / m₀ := by
          by_contra! hle
          have := Nat.mul_le_mul_left m₀ hle
          omega
        have hmul : m₀ * (i₁ / m₀ + 1) ≤ m₀ * (i₂ / m₀) := Nat.mul_le_mul_left m₀ hdiv
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      exact (matrixOpNorm_matrixCocycle_le_pow_of_separated hv0 hbdd hθ0.le u₀ F.card
        ((k + 1) * M) F rfl hFL hFθ hsep).trans (pow_le_pow_of_le_one hθ0.le hθ1.le hF_card)
    let γ : ℝ := θ ^ ((1 : ℝ) / (M : ℝ))
    have hγ0 : 0 < γ := Real.rpow_pos_of_pos hθ0 _
    have hγ1 : γ < 1 := Real.rpow_lt_one hθ0.le hθ1 (one_div_pos.mpr hM_real_pos)
    have hγM : γ ^ M = θ := by
      dsimp [γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0.le,
        one_div_mul_cancel hM_real_pos.ne', Real.rpow_one]
    let B : ℕ := i₀ + 2 * M
    let C : ℝ := (γ ^ B)⁻¹
    have hγB_pos : 0 < γ ^ B := pow_pos hγ0 B
    refine ⟨C, inv_pos.mpr hγB_pos, γ, ⟨hγ0, hγ1⟩, fun n hn ↦ ?_⟩
    by_cases hsmall : n < B
    · have hpow : γ ^ B * 1 ≤ γ ^ n := by
        simpa using pow_le_pow_of_le_one hγ0.le hγ1.le hsmall.le
      exact (hbdd n hn w).trans ((le_inv_mul_iff₀ hγB_pos).mpr hpow)
    · push Not at hsmall
      have hdiv_ge : 2 ≤ (n - i₀) / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
      let k : ℕ := (n - i₀) / M - 1
      have hk1 : 1 ≤ k := by omega
      have hk_succ : k + 1 = (n - i₀) / M := by omega
      have hmul_le : (k + 1) * M + i₀ ≤ n := by
        have := Nat.div_mul_le_self (n - i₀) M
        rw [hk_succ]; omega
      have hn_decomp : n = (n - ((k + 1) * M + i₀)) + ((k + 1) * M + i₀) := by omega
      have hnorm_le_θk : v.matrixOpNorm (matrixCocycle T A n w) ≤ θ ^ k := by
        calc
          v.matrixOpNorm (matrixCocycle T A n w)
            ≤ v.matrixOpNorm (matrixCocycle T A ((k + 1) * M) u₀) *
                v.matrixOpNorm (matrixCocycle T A i₀ w) := by
              conv_lhs => rw [hn_decomp]
              exact matrixOpNorm_matrixCocycle_three_le hv0 hbdd _ _ _ w
          _ ≤ θ ^ k * 1 := mul_le_mul (hblock_decay k hk1)
              (matrixOpNorm_matrixCocycle_le_one_all hv0 hbdd _ _)
              (v.matrixOpNorm_nonneg hv0 _) (pow_nonneg hθ0.le k)
          _ = θ ^ k := mul_one _
      have hn_upper : n ≤ M * k + B := by
        have hdm := Nat.div_add_mod (n - i₀) M
        have hmod_lt := Nat.mod_lt (n - i₀) hM_pos
        rw [← hk_succ, Nat.mul_add, Nat.mul_one] at hdm
        dsimp [B]; omega
      refine hnorm_le_θk.trans ?_
      rw [← hγM, ← pow_mul]
      refine (le_inv_mul_iff₀ hγB_pos).mpr ?_
      rw [mul_comm, ← pow_add]
      exact pow_le_pow_of_le_one hγ0.le hγ1.le hn_upper

end ExponentialDichotomy

/-! ### 5. Concrete `Fin 2` Non-Vacuity Witnesses -/

section Fin2Witnesses

private def unitIntervalFlip : Set.Icc (-1 : ℝ) 1 → Set.Icc (-1 : ℝ) 1 :=
  fun u ↦ ⟨-(u : ℝ), ⟨by linarith [u.property.2], by linarith [u.property.1]⟩⟩

private lemma continuous_unitIntervalFlip : Continuous unitIntervalFlip :=
  continuous_subtypeVal.neg.subtype_mk _

private def unitIntervalOne : Set.Icc (-1 : ℝ) 1 :=
  ⟨1, ⟨by norm_num, le_rfl⟩⟩

private lemma unitIntervalFlip_one_ne : unitIntervalFlip unitIntervalOne ≠ unitIntervalOne := by
  intro h
  have hval : (-1 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at hval

private lemma isWeaklyBirkhoffRecurrentPt_unitIntervalOne :
    IsWeaklyBirkhoffRecurrentPt unitIntervalFlip unitIntervalOne := by
  refine isWeaklyBirkhoffRecurrentPt_of_isPeriodicPt (by decide : 0 < 2) ?_
  change unitIntervalFlip (unitIntervalFlip unitIntervalOne) = unitIntervalOne
  ext
  simp [unitIntervalFlip, unitIntervalOne]

private lemma normSeminorm_eq_zero_imp {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hx : normSeminorm ℝ (ι → ℝ) x = 0) : x = 0 :=
  norm_eq_zero.mp hx

private lemma matrixOpNorm_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) (hd : ∀ i : ι, |d i| ≤ r) :
    (normSeminorm ℝ (ι → ℝ)).matrixOpNorm (Matrix.diagonal d) ≤ r := by
  rw [(normSeminorm ℝ (ι → ℝ)).matrixOpNorm_le_iff normSeminorm_eq_zero_imp hr]
  intro x
  simp only [coe_normSeminorm]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hr (norm_nonneg x))]
  intro i
  simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hd i) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) (abs_nonneg _) hr

private lemma prod_abs_le_one {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, |f a| ≤ 1) :
    |∏ a ∈ s, f a| ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (by linarith)

private lemma matrixCocycle_diagonal {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Ω → Ω) (d : Ω → ι → ℝ) (n : ℕ) (u : Ω) :
    matrixCocycle T (fun y ↦ Matrix.diagonal (d y)) n u =
      Matrix.diagonal fun i ↦ ∏ k ∈ Finset.range n, d (T^[k] u) i := by
  induction n with
  | zero =>
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  | succ m ih =>
    rw [matrixCocycle_succ, ih, Matrix.diagonal_mul_diagonal]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Finset.prod_range_succ, mul_comm]
    · simp [hij]

private lemma horb_unitIntervalFlip_abs (k : ℕ) :
    |(unitIntervalFlip^[k] unitIntervalOne : ℝ)| = 1 := by
  induction k with
  | zero => simp [unitIntervalOne]
  | succ m ih => rw [Function.iterate_succ_apply']; simpa [unitIntervalFlip] using ih

private lemma norm_single_fin2_one (i : Fin 2) : ‖(Pi.single i (1 : ℝ) : Fin 2 → ℝ)‖ = 1 := by
  refine le_antisymm ?_ (by simpa using norm_le_pi_norm (Pi.single i (1 : ℝ) : Fin 2 → ℝ) i)
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- Concrete non-vacuity witness on $\mathbb{R}^2$ (`Fin 2 → ℝ`) over a non-fixed period-$2$ orbit
in $[-1, 1]$ with a non-constant generator $A(w) \ne A(T(w))$, realizing a genuinely nontrivial
recurrent splitting $E_s \oplus E_c$ ($E_s \ne \bot$ and $E_c \ne \bot$) together with the unit-norm
branch $\|A(n, T^{[i]}(w))\|_v = 1$ of the exponential dichotomy. -/
theorem exists_fin2_nontrivial_cocycle_splitting_and_norm_eq_one :
    ∃ (Ω : Type) (_ : MetricSpace Ω) (_ : Nontrivial Ω)
      (T : Ω → Ω) (A : Ω → Matrix (Fin 2) (Fin 2) ℝ) (w : Ω),
      Continuous T ∧ Continuous A ∧ T w ≠ w ∧ A (T w) ≠ A w ∧
      IsWeaklyBirkhoffRecurrentPt T w ∧
      (∀ n ≥ 1, ∀ u : Ω,
        (normSeminorm ℝ (Fin 2 → ℝ)).matrixOpNorm (matrixCocycle T A n u) ≤ 1) ∧
      (∃ Es Ec : Submodule ℝ (Fin 2 → ℝ),
        IsCompl Es Ec ∧ Es ≠ ⊥ ∧ Ec ≠ ⊥ ∧
        (∀ x : Fin 2 → ℝ, x ∈ Es ↔
          Tendsto (fun n ↦ matrixCocycle T A n w *ᵥ x) atTop (𝓝 0)) ∧
        (∀ x ∈ Ec, ∀ n : ℕ, ‖matrixCocycle T A n w *ᵥ x‖ = ‖x‖)) ∧
      (∀ (i : ℕ), ∀ n ≥ 1,
        (normSeminorm ℝ (Fin 2 → ℝ)).matrixOpNorm (matrixCocycle T A n (T^[i] w)) = 1) := by
  let Ω := Set.Icc (-1 : ℝ) 1
  let d : Ω → Fin 2 → ℝ := fun u i ↦ if i = 0 then (1 / 2 : ℝ) else (u : ℝ)
  let A : Ω → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ Matrix.diagonal (d u)
  have hcont_A : Continuous A :=
    (continuous_pi fun i ↦ continuous_const.if_const _ continuous_subtypeVal).matrix_diagonal
  have hATw_ne : A (unitIntervalFlip unitIntervalOne) ≠ A unitIntervalOne := fun h ↦ by
    have h11 : (-1 : ℝ) = 1 := congrFun (congrFun h 1) 1; norm_num at h11
  have hbdd : ∀ n ≥ 1, ∀ u : Ω,
      (normSeminorm ℝ (Fin 2 → ℝ)).matrixOpNorm (matrixCocycle unitIntervalFlip A n u) ≤ 1 := by
    intro n _ u; rw [matrixCocycle_diagonal]
    refine matrixOpNorm_diagonal_le _ zero_le_one fun i ↦ prod_abs_le_one _ _ fun k _ ↦ ?_
    by_cases hi : i = 0
    · simp only [d, hi, ↓reduceIte]; norm_num
    · simpa only [d, hi, ↓reduceIte] using abs_le.mpr (unitIntervalFlip^[k] u).property
  obtain ⟨Es, Ec, hcompl, _, hEs_vec, hEc_norm, _⟩ :=
    exists_isCompl_tendsto_zero_and_norm_eq_of_isRecurrentPt continuous_unitIntervalFlip hcont_A
      normSeminorm_eq_zero_imp hbdd isWeaklyBirkhoffRecurrentPt_unitIntervalOne.isRecurrentPt
  let e0 : Fin 2 → ℝ := Pi.single 0 1
  let e1 : Fin 2 → ℝ := Pi.single 1 1
  have he0_Es : e0 ∈ Es := by
    rw [hEs_vec]
    have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine (by simpa using hp.smul_const e0 :
      Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) • e0) atTop (𝓝 0)).congr fun n ↦ ?_
    ext j; rw [matrixCocycle_diagonal]; rcases eq_or_ne j 0 with rfl | hj <;> simp [d, e0, *]
  have hEs_ne_bot : Es ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at he0_Es; simpa [e0] using congrFun he0_Es 0
  have hnorm_eq_one : ∀ (i : ℕ), ∀ n ≥ 1,
      (normSeminorm ℝ (Fin 2 → ℝ)).matrixOpNorm
        (matrixCocycle unitIntervalFlip A n (unitIntervalFlip^[i] unitIntervalOne)) = 1 := by
    intro i n hn
    refine le_antisymm (hbdd n hn _) ?_
    have hprod_abs : |∏ k ∈ Finset.range n, d (unitIntervalFlip^[k]
        (unitIntervalFlip^[i] unitIntervalOne)) 1| = 1 := by
      rw [Finset.abs_prod]; refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [← Function.iterate_add_apply]; simpa [d] using horb_unitIntervalFlip_abs (k + i)
    have hvec_ge : 1 ≤ ‖matrixCocycle unitIntervalFlip A n
        (unitIntervalFlip^[i] unitIntervalOne) *ᵥ e1‖ := by
      rw [matrixCocycle_diagonal]
      simpa only [Matrix.mulVec_diagonal, e1, Pi.single_eq_same, mul_one, Real.norm_eq_abs,
        hprod_abs] using norm_le_pi_norm (Matrix.diagonal (fun j ↦ ∏ k ∈ Finset.range n,
          d (unitIntervalFlip^[k] (unitIntervalFlip^[i] unitIntervalOne)) j) *ᵥ e1) 1
    have hap := (normSeminorm ℝ (Fin 2 → ℝ)).apply_mulVec_le_matrixOpNorm
      normSeminorm_eq_zero_imp
      (matrixCocycle unitIntervalFlip A n (unitIntervalFlip^[i] unitIntervalOne)) e1
    rw [coe_normSeminorm, norm_single_fin2_one 1, mul_one] at hap
    exact hvec_ge.trans hap
  have hEc_ne_bot : Ec ≠ ⊥ := fun hbot ↦ by
    have hEs_top : Es = ⊤ := by simpa [hbot] using hcompl.sup_eq_top
    have hlim1 : Tendsto (fun n : ℕ ↦
        |(matrixCocycle unitIntervalFlip A n unitIntervalOne *ᵥ e1) 1|) atTop (𝓝 0) := by
      simpa using ((tendsto_pi_nhds.mp ((hEs_vec e1).mp (by simp [hEs_top]))) 1).abs
    have hconst : (fun n : ℕ ↦
        |(matrixCocycle unitIntervalFlip A n unitIntervalOne *ᵥ e1) 1|) = fun _ ↦ (1 : ℝ) := by
      ext n; rw [matrixCocycle_diagonal]
      simp only [Matrix.mulVec_diagonal, e1, Pi.single_eq_same, mul_one, Finset.abs_prod]
      exact Finset.prod_eq_one fun k _ ↦ by simpa [d] using horb_unitIntervalFlip_abs k
    rw [hconst] at hlim1
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim1
    norm_num at h10
  refine ⟨Ω, inferInstance, ⟨unitIntervalOne, unitIntervalFlip unitIntervalOne,
      unitIntervalFlip_one_ne.symm⟩, unitIntervalFlip, A, unitIntervalOne,
    continuous_unitIntervalFlip, hcont_A, unitIntervalFlip_one_ne, hATw_ne,
    isWeaklyBirkhoffRecurrentPt_unitIntervalOne, hbdd,
    ⟨Es, Ec, hcompl, hEs_ne_bot, hEc_ne_bot, hEs_vec,
      fun x hx n ↦ by simpa [coe_normSeminorm] using hEc_norm x hx n⟩,
    hnorm_eq_one⟩

/-- Concrete non-vacuity witness on $\mathbb{R}^2$ (`Fin 2 → ℝ`) over a non-fixed period-$2$ orbit
in $[-1, 1]$ with a non-constant generator $A(w) \ne A(T(w))$, realizing the strict exponential
decay branch $\|A(n, w)\|_v \le C \gamma^n$ ($\gamma \in (0, 1)$) of
`Dynamics.exists_exp_decay_or_matrixOpNorm_eq_one_of_isWeaklyBirkhoffRecurrentPt`. -/
theorem exists_fin2_nontrivial_cocycle_exp_decay :
    ∃ (Ω : Type) (_ : MetricSpace Ω) (_ : Nontrivial Ω)
      (T : Ω → Ω) (A : Ω → Matrix (Fin 2) (Fin 2) ℝ) (w : Ω),
      Continuous T ∧ Continuous A ∧ T w ≠ w ∧ A (T w) ≠ A w ∧
      IsWeaklyBirkhoffRecurrentPt T w ∧
      (∀ n ≥ 1, ∀ u : Ω,
        (normSeminorm ℝ (Fin 2 → ℝ)).matrixOpNorm (matrixCocycle T A n u) ≤ 1) ∧
      (∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ n ≥ 1,
        (normSeminorm ℝ (Fin 2 → ℝ)).matrixOpNorm (matrixCocycle T A n w) ≤ C * γ ^ n) := by
  let Ω := Set.Icc (-1 : ℝ) 1
  let d : Ω → Fin 2 → ℝ := fun u i ↦ if i = 0 then (1 / 2 : ℝ) * (u : ℝ) else (1 / 3 : ℝ)
  let A : Ω → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ Matrix.diagonal (d u)
  have hcont_A : Continuous A :=
    (continuous_pi fun i ↦
      (continuous_const.mul continuous_subtypeVal).if_const _ continuous_const).matrix_diagonal
  have hATw_ne : A (unitIntervalFlip unitIntervalOne) ≠ A unitIntervalOne := fun h ↦ by
    have h00 : (-1 / 2 : ℝ) = 1 / 2 := by
      simpa only [A, d, Matrix.diagonal_apply_eq, ↓reduceIte, unitIntervalFlip, unitIntervalOne,
        mul_neg, mul_one, neg_div] using congrFun (congrFun h 0) 0
    norm_num at h00
  have hbdd : ∀ n ≥ 1, ∀ u : Ω,
      (normSeminorm ℝ (Fin 2 → ℝ)).matrixOpNorm (matrixCocycle unitIntervalFlip A n u) ≤ 1 := by
    intro n _ u; rw [matrixCocycle_diagonal]
    refine matrixOpNorm_diagonal_le _ zero_le_one fun i ↦ prod_abs_le_one _ _ fun k _ ↦ ?_
    by_cases hi : i = 0
    · have hu := abs_le.mpr (unitIntervalFlip^[k] u).property
      simp only [d, hi, ↓reduceIte, abs_mul]; norm_num; linarith
    · simp only [d, hi, ↓reduceIte]; norm_num
  have hlt1 : (normSeminorm ℝ (Fin 2 → ℝ)).matrixOpNorm
      (matrixCocycle unitIntervalFlip A 1 unitIntervalOne) < 1 := by
    have hle : (normSeminorm ℝ (Fin 2 → ℝ)).matrixOpNorm
        (matrixCocycle unitIntervalFlip A 1 unitIntervalOne) ≤ 1 / 2 := by
      rw [matrixCocycle_one]
      refine matrixOpNorm_diagonal_le _ (by positivity) fun i ↦ ?_
      by_cases hi : i = 0 <;> simp only [d, hi, ↓reduceIte, unitIntervalOne] <;> norm_num
    linarith
  rcases exists_exp_decay_or_matrixOpNorm_eq_one_of_isWeaklyBirkhoffRecurrentPt
      continuous_unitIntervalFlip hcont_A normSeminorm_eq_zero_imp hbdd
      isWeaklyBirkhoffRecurrentPt_unitIntervalOne with hexp | hall
  · exact ⟨Ω, inferInstance,
      ⟨unitIntervalOne, unitIntervalFlip unitIntervalOne, unitIntervalFlip_one_ne.symm⟩,
      unitIntervalFlip, A, unitIntervalOne, continuous_unitIntervalFlip, hcont_A,
      unitIntervalFlip_one_ne, hATw_ne, isWeaklyBirkhoffRecurrentPt_unitIntervalOne, hbdd, hexp⟩
  · exfalso; have h1 := hall 0 1 le_rfl; simp only [Function.iterate_zero_apply] at h1; linarith

end Fin2Witnesses

end Dynamics
