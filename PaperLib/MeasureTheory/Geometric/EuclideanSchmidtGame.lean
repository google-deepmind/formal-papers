module

public import PaperLib.MeasureTheory.Geometric.MetricSchmidtGame
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.AhlforsRegular
import PaperLib.MeasureTheory.Geometric.MetricSchmidtDim
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Schmidt's $(\alpha, \gamma)$-Game on Closed Subsets of $\mathbb{R}^d$
Euclidean specialization of `PaperLib.MeasureTheory.Geometric.MetricSchmidtGame` and
`PaperLib.MeasureTheory.Geometric.MetricSchmidtDim` to $K \subseteq \mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), together with Euclidean ball characterizations, the $N$-ary disjoint
ball-tree Mass Distribution Theorem, full Hausdorff dimension on closed sets with nonempty interior,
and the sharp upper threshold $\alpha > 1/2$ on $\mathbb{R}^d$.

## Main declarations
- `ClosedBall`, `ClosedBall.toSet`, `ClosedBall.diam_toSet_eq_two_mul_radius`,
  `ClosedBall.toSet_subset_toSet_iff`, `IsPosBall`, `IsLegalMove`.
- `AliceStrategy`, `BobStrategy`, `playAlice`, `prefixAlice`, `playBob`, `prefixBob`,
  `playStrategies`, `IsLegalBobPrefix`, `IsLegalAlicePrefix`, `IsLegalPlay`,
  `IsLegalAliceStrategy`, `IsLegalBobStrategy`, `isLegalPlay_playStrategies`.
- `existsUnique_mem_iInter_of_isLegalPlay`, `IsLegalPlay.limitPoint`,
  `IsLegalPlay.limitPoint_mem_of_isClosed`.
- `IsWinningAliceStrategy`, `IsSchmidtWinningOn`, `IsAlphaWinningOn`, `IsWinningOn`,
  monotonicity, `isAlphaWinningOn_univ`, `not_isAlphaWinningOn_empty`, and nontrivial witnesses.
- `ofReal_le_dimH_of_ballTree`, `ofReal_le_dimH_of_ballTree_separated`: reusable $N$-ary
  ball-tree Mass Distribution Theorem yielding Hausdorff dimension lower bounds via Frostman
  pushforward of the uniform product measure on $\mathbb{N} \to \mathrm{Fin}\,N$.
- Schmidt (1966) structural properties:
  - Full Hausdorff dimension: `IsAlphaWinningOn.dimH_inter_eq`, `IsAlphaWinningOn.dimH_eq`,
    `IsWinningOn.dimH_inter_eq`, `IsWinningOn.dimH_eq`.
  - Monotonicity in $\alpha$: `IsSchmidtWinningOn.of_le_alpha_mul`, `IsAlphaWinningOn.mono_alpha`.
  - Countable intersection: `IsAlphaWinningOn.iInter_nat`, `IsAlphaWinningOn.iInter`,
    `IsAlphaWinningOn.sInter`, `IsAlphaWinningOn.inter`.
  - Upper threshold $\alpha > 1/2$ on $\mathbb{R}^d$: `not_isAlphaWinningOn_univ_of_one_half_lt`. -/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace EuclideanSchmidtGame

/-! ### Closed Euclidean balls and legal moves -/

/-- A closed Euclidean ball in $\mathbb{R}^d$ specified by its center and signed radius,
without `Prop` fields. -/
abbrev ClosedBall (d : ℕ) := MetricSchmidtGame.ClosedBall (EuclideanSpace ℝ (Fin d))

/-- `ClosedBall d` is nontrivial, witnessed by balls of radius `0` and `1` centered at `0`. -/
theorem instNontrivialClosedBall (d : ℕ) : Nontrivial (ClosedBall d) :=
  MetricSchmidtGame.instNontrivialClosedBall (EuclideanSpace ℝ (Fin d))

namespace ClosedBall
variable {d : ℕ} (B : ClosedBall d)

/-- The underlying closed metric ball `Metric.closedBall B.center B.radius` in $\mathbb{R}^d$. -/
noncomputable abbrev toSet : Set (EuclideanSpace ℝ (Fin d)) :=
  MetricSchmidtGame.ClosedBall.toSet B

theorem toSet_def : B.toSet = Metric.closedBall B.center B.radius := rfl

theorem mem_toSet_iff {B : ClosedBall d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ B.toSet ↔ dist x B.center ≤ B.radius :=
  MetricSchmidtGame.ClosedBall.mem_toSet_iff

/-- Every `ClosedBall` represents a closed subset of $\mathbb{R}^d$. -/
theorem isClosed_toSet : IsClosed B.toSet :=
  MetricSchmidtGame.ClosedBall.isClosed_toSet B

/-- Every `ClosedBall` represents a compact subset of $\mathbb{R}^d$. -/
theorem isCompact_toSet : IsCompact B.toSet :=
  MetricSchmidtGame.ClosedBall.isCompact_toSet B

theorem nonempty_toSet_iff : B.toSet.Nonempty ↔ 0 ≤ B.radius :=
  MetricSchmidtGame.ClosedBall.nonempty_toSet_iff B

/-- The center of a nonnegative-radius ball belongs to its underlying set. -/
theorem center_mem_toSet {B : ClosedBall d} (hB : 0 ≤ B.radius) : B.center ∈ B.toSet :=
  MetricSchmidtGame.ClosedBall.center_mem_toSet hB

/-- For $d > 0$ and $r \ge 0$, the diameter of a closed Euclidean ball of radius $r$ is $2r$. -/
theorem diam_toSet_eq_two_mul_radius (hd : 0 < d) {B : ClosedBall d} (hB : 0 ≤ B.radius) :
    Metric.diam B.toSet = 2 * B.radius := by
  have : NeZero d := ⟨hd.ne'⟩
  exact Metric.diam_closedBall_eq B.center hB

/-- Triangle-inequality sufficient condition for inclusion of closed Euclidean balls. -/
theorem toSet_subset_toSet_of_dist_add_le {P Q : ClosedBall d}
    (h : dist P.center Q.center + P.radius ≤ Q.radius) : P.toSet ⊆ Q.toSet :=
  MetricSchmidtGame.ClosedBall.toSet_subset_toSet_of_dist_add_le h

/-- Exact inclusion characterization of closed Euclidean balls in $\mathbb{R}^d$ for $d > 0$ and
$P.\mathrm{radius} \ge 0$: $\overline{B}(c_1, r_1) \subseteq \overline{B}(c_2, r_2)$ iff
$\mathrm{dist}(c_1, c_2) + r_1 \le r_2$. -/
theorem toSet_subset_toSet_iff (hd : 0 < d) {P Q : ClosedBall d} (hP : 0 ≤ P.radius) :
    P.toSet ⊆ Q.toSet ↔ dist P.center Q.center + P.radius ≤ Q.radius := by
  refine ⟨fun hsub ↦ ?_, toSet_subset_toSet_of_dist_add_le⟩
  by_cases hceq : P.center = Q.center
  · let u : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d ↦ if i.val = 0 then (1 : ℝ) else 0)
    have hu_norm : ‖u‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Finset.sum_eq_single ⟨0, hd⟩]
      · simp [u]
      · intro b _ hb; have hne : b.val ≠ 0 := fun h0 ↦ hb (Fin.ext h0); simp [u, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hyQ := mem_toSet_iff.mp (hsub (by
      rw [mem_toSet_iff, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hP,
        hu_norm, mul_one] : P.center + P.radius • u ∈ P.toSet))
    rw [← hceq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hP, hu_norm,
      mul_one] at hyQ
    rwa [hceq, dist_self, zero_add]
  · let v : EuclideanSpace ℝ (Fin d) := P.center - Q.center
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hceq)
    let y : EuclideanSpace ℝ (Fin d) := P.center + (P.radius / ‖v‖) • v
    have hyQ := mem_toSet_iff.mp (hsub (by
      rw [mem_toSet_iff, dist_eq_norm, show y - P.center = (P.radius / ‖v‖) • v by simp [y],
        norm_smul, Real.norm_of_nonneg (div_nonneg hP hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']))
    have hsub_Q : y - Q.center = (1 + P.radius / ‖v‖) • v := by
      dsimp only [y, v]; rw [add_smul, one_smul]; abel
    rw [dist_eq_norm, hsub_Q, norm_smul,
      Real.norm_of_nonneg (add_nonneg zero_le_one (div_nonneg hP hv_pos.le)), add_mul, one_mul,
      div_mul_cancel₀ _ hv_pos.ne'] at hyQ
    rwa [dist_eq_norm]

end ClosedBall

/-- Predicate asserting that a closed ball has strictly positive radius. -/
@[expose] def IsPosBall {d : ℕ} (B : ClosedBall d) : Prop := MetricSchmidtGame.IsPosBall B

theorem isPosBall_def {d : ℕ} (B : ClosedBall d) : IsPosBall B = (0 < B.radius) := rfl

theorem isPosBall_iff {d : ℕ} (B : ClosedBall d) : IsPosBall B ↔ 0 < B.radius := .rfl

/-- Strict positivity of the radius extracted from `IsPosBall`. -/
theorem IsPosBall.radius_pos {d : ℕ} {B : ClosedBall d} (h : IsPosBall B) : 0 < B.radius :=
  MetricSchmidtGame.IsPosBall.radius_pos h

/-- Nonnegativity of the radius extracted from `IsPosBall`. -/
theorem IsPosBall.radius_nonneg {d : ℕ} {B : ClosedBall d} (h : IsPosBall B) : 0 ≤ B.radius :=
  MetricSchmidtGame.IsPosBall.radius_nonneg h

/-- Nonemptiness of the underlying set of a positive-radius ball. -/
theorem IsPosBall.nonempty_toSet {d : ℕ} {B : ClosedBall d} (h : IsPosBall B) : B.toSet.Nonempty :=
  MetricSchmidtGame.IsPosBall.nonempty_toSet h

/-- Witness that positive-radius closed balls exist in every dimension `d`. -/
theorem exists_isPosBall (d : ℕ) : ∃ B : ClosedBall d, IsPosBall B :=
  MetricSchmidtGame.exists_isPosBall (EuclideanSpace ℝ (Fin d))

/-- Witness that non-positive-radius closed balls exist in every dimension `d`. -/
theorem exists_not_isPosBall (d : ℕ) : ∃ B : ClosedBall d, ¬ IsPosBall B :=
  MetricSchmidtGame.exists_not_isPosBall (EuclideanSpace ℝ (Fin d))

/-- One legal shrinking move on `K` with ratio `ρ`: `Q` has positive radius, center in `K`,
`Q.toSet ⊆ P.toSet`, and `Q.radius = ρ * P.radius`. -/
@[expose] def IsLegalMove {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (P Q : ClosedBall d) : Prop :=
  IsPosBall Q ∧ Q.center ∈ K ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius

theorem isLegalMove_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (P Q : ClosedBall d) : IsLegalMove K ρ P Q =
      (IsPosBall Q ∧ Q.center ∈ K ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius) := rfl

theorem isLegalMove_iff {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (P Q : ClosedBall d) : IsLegalMove K ρ P Q ↔
      IsPosBall Q ∧ Q.center ∈ K ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius := .rfl

/-! ### Full-history strategies, joint plays, and legality predicates -/

/-- Full-history strategy for Alice in $\mathbb{R}^d$: at round `n`, given Bob's moves
`B 0, ..., B n`, returns `A n`. -/
abbrev AliceStrategy (d : ℕ) := MetricSchmidtGame.AliceStrategy (EuclideanSpace ℝ (Fin d))

/-- Full-history strategy for Bob in $\mathbb{R}^d$: at round `n`, given Alice's moves
`A 0, ..., A (n - 1)`, returns `B n`. -/
abbrev BobStrategy (d : ℕ) := MetricSchmidtGame.BobStrategy (EuclideanSpace ℝ (Fin d))

section StrategyOps
variable {d : ℕ} (τ : AliceStrategy d) (σ : BobStrategy d)

/-- Sequence of Alice's responses under `τ` against Bob's sequence `B`. -/
@[expose] def playAlice (B : ℕ → ClosedBall d) (n : ℕ) : ClosedBall d :=
  MetricSchmidtGame.playAlice τ B n

theorem playAlice_def (B : ℕ → ClosedBall d) :
    playAlice τ B = fun n ↦ τ n (fun i : Fin (n + 1) ↦ B i.val) := rfl

theorem playAlice_apply (B : ℕ → ClosedBall d) (n : ℕ) :
    playAlice τ B n = τ n (fun i : Fin (n + 1) ↦ B i.val) := rfl

/-- Finite prefix of Alice's responses under `τ` to Bob's length-`(n + 1)` prefix `B`. -/
@[expose] def prefixAlice {n : ℕ} (B : Fin (n + 1) → ClosedBall d) (k : Fin n) : ClosedBall d :=
  MetricSchmidtGame.prefixAlice τ B k

theorem prefixAlice_def {n : ℕ} (B : Fin (n + 1) → ClosedBall d) : prefixAlice τ B =
    fun k : Fin n ↦ τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩) := rfl

theorem prefixAlice_apply {n : ℕ} (B : Fin (n + 1) → ClosedBall d) (k : Fin n) :
    prefixAlice τ B k = τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩) := rfl

/-- Sequence of Bob's moves under `σ` against Alice's sequence `A`. -/
@[expose] def playBob (A : ℕ → ClosedBall d) (n : ℕ) : ClosedBall d :=
  MetricSchmidtGame.playBob σ A n

theorem playBob_def (A : ℕ → ClosedBall d) :
    playBob σ A = fun n ↦ σ n (fun i : Fin n ↦ A i.val) := rfl

theorem playBob_apply (A : ℕ → ClosedBall d) (n : ℕ) :
    playBob σ A n = σ n (fun i : Fin n ↦ A i.val) := rfl

/-- Finite prefix of Bob's moves under `σ` in response to Alice's length-`n` prefix `A`. -/
@[expose] def prefixBob {n : ℕ} (A : Fin n → ClosedBall d) (k : Fin n) : ClosedBall d :=
  MetricSchmidtGame.prefixBob σ A k

theorem prefixBob_def {n : ℕ} (A : Fin n → ClosedBall d) :
    prefixBob σ A = fun k : Fin n ↦ σ k.val (fun i : Fin k.val ↦ A ⟨i.val, by omega⟩) := rfl

theorem prefixBob_apply {n : ℕ} (A : Fin n → ClosedBall d) (k : Fin n) :
    prefixBob σ A k = σ k.val (fun i : Fin k.val ↦ A ⟨i.val, by omega⟩) := rfl
end StrategyOps

section JointPlay
variable {d : ℕ} (σ : BobStrategy d) (τ : AliceStrategy d)

/-- Joint infinite play `n ↦ (B n, A n)` produced by Bob's strategy `σ` against Alice's `τ`. -/
@[expose] def playStrategies (n : ℕ) : ClosedBall d × ClosedBall d :=
  MetricSchmidtGame.playStrategies σ τ n

/-- Bob's move at round `n` in `playStrategies σ τ` equals `playBob σ` applied to Alice's moves. -/
theorem playStrategies_fst_eq_playBob (n : ℕ) :
    (playStrategies σ τ n).1 = playBob σ (fun k ↦ (playStrategies σ τ k).2) n :=
  MetricSchmidtGame.playStrategies_fst_eq_playBob σ τ n

/-- Alice's move at round `n` in `playStrategies σ τ` equals `playAlice τ` on Bob's moves. -/
theorem playStrategies_snd_eq_playAlice (n : ℕ) :
    (playStrategies σ τ n).2 = playAlice τ (fun k ↦ (playStrategies σ τ k).1) n :=
  MetricSchmidtGame.playStrategies_snd_eq_playAlice σ τ n

/-- Equation characterizing `playStrategies` via `playBob` and `playAlice`. -/
theorem playStrategies_def (n : ℕ) : playStrategies σ τ n =
    (playBob σ (fun k ↦ (playStrategies σ τ k).2) n,
     playAlice τ (fun k ↦ (playStrategies σ τ k).1) n) :=
  MetricSchmidtGame.playStrategies_def σ τ n

/-- Bob's initial move in `playStrategies σ τ` is `σ 0 Fin.elim0`. -/
theorem playStrategies_zero_fst : (playStrategies σ τ 0).1 = σ 0 Fin.elim0 :=
  MetricSchmidtGame.playStrategies_zero_fst σ τ
end JointPlay

section LegalityDefs
variable {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (α γ : ℝ)

/-- Legality of a finite prefix `(B 0, A 0, ..., A (n - 1), B n)` ending with Bob's move `B n`. -/
@[expose] def IsLegalBobPrefix (n : ℕ) (B : Fin (n + 1) → ClosedBall d)
    (A : Fin n → ClosedBall d) : Prop :=
  IsPosBall (B 0) ∧ (B 0).center ∈ K ∧ (∀ k, IsLegalMove K α (B k.castSucc) (A k)) ∧
    (∀ k, IsLegalMove K γ (A k) (B k.succ))

theorem isLegalBobPrefix_def (n : ℕ) (B : Fin (n + 1) → ClosedBall d) (A : Fin n → ClosedBall d) :
    IsLegalBobPrefix K α γ n B A = (IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
      (∀ k, IsLegalMove K α (B k.castSucc) (A k)) ∧
      (∀ k, IsLegalMove K γ (A k) (B k.succ))) := rfl

theorem isLegalBobPrefix_iff (n : ℕ) (B : Fin (n + 1) → ClosedBall d) (A : Fin n → ClosedBall d) :
    IsLegalBobPrefix K α γ n B A ↔ IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
      (∀ k, IsLegalMove K α (B k.castSucc) (A k)) ∧
      (∀ k, IsLegalMove K γ (A k) (B k.succ)) := .rfl

/-- Legality of a finite prefix `(B 0, A 0, ..., B (n - 1), A (n - 1))` ending with Alice. -/
@[expose] def IsLegalAlicePrefix (n : ℕ) (B A : Fin n → ClosedBall d) : Prop :=
  (∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩) ∧ (B ⟨0, h0⟩).center ∈ K) ∧
    (∀ k, IsLegalMove K α (B k) (A k)) ∧
    (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove K γ (A k) (B ⟨k.val + 1, hk⟩))

theorem isLegalAlicePrefix_def (n : ℕ) (B A : Fin n → ClosedBall d) :
    IsLegalAlicePrefix K α γ n B A =
      ((∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩) ∧ (B ⟨0, h0⟩).center ∈ K) ∧
        (∀ k, IsLegalMove K α (B k) (A k)) ∧
        (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove K γ (A k) (B ⟨k.val + 1, hk⟩))) := rfl

theorem isLegalAlicePrefix_iff (n : ℕ) (B A : Fin n → ClosedBall d) :
    IsLegalAlicePrefix K α γ n B A ↔
      (∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩) ∧ (B ⟨0, h0⟩).center ∈ K) ∧
        (∀ k, IsLegalMove K α (B k) (A k)) ∧
        (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove K γ (A k) (B ⟨k.val + 1, hk⟩)) := .rfl

/-- Legality of an infinite play `(B, A)` in Schmidt's `(α, γ)`-game on `K`. -/
@[expose] def IsLegalPlay (B A : ℕ → ClosedBall d) : Prop :=
  IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
    (∀ n, IsLegalMove K α (B n) (A n)) ∧ (∀ n, IsLegalMove K γ (A n) (B (n + 1)))

theorem isLegalPlay_def (B A : ℕ → ClosedBall d) : IsLegalPlay K α γ B A =
    (IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
      (∀ n, IsLegalMove K α (B n) (A n)) ∧ (∀ n, IsLegalMove K γ (A n) (B (n + 1)))) := rfl

theorem isLegalPlay_iff (B A : ℕ → ClosedBall d) : IsLegalPlay K α γ B A ↔
    IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
      (∀ n, IsLegalMove K α (B n) (A n)) ∧ (∀ n, IsLegalMove K γ (A n) (B (n + 1))) := .rfl

/-- Alice strategy `τ` is legal for `(K, α, γ)` if it answers every legal Bob prefix legally. -/
@[expose] def IsLegalAliceStrategy (τ : AliceStrategy d) : Prop :=
  ∀ n B, IsLegalBobPrefix K α γ n B (prefixAlice τ B) →
    IsLegalMove K α (B (Fin.last n)) (τ n B)

theorem isLegalAliceStrategy_def (τ : AliceStrategy d) : IsLegalAliceStrategy K α γ τ =
    (∀ n B, IsLegalBobPrefix K α γ n B (prefixAlice τ B) →
      IsLegalMove K α (B (Fin.last n)) (τ n B)) := rfl

theorem isLegalAliceStrategy_iff (τ : AliceStrategy d) :
    IsLegalAliceStrategy K α γ τ ↔ ∀ n B, IsLegalBobPrefix K α γ n B (prefixAlice τ B) →
      IsLegalMove K α (B (Fin.last n)) (τ n B) := .rfl

/-- Bob strategy `σ` is legal for `(K, α, γ)` if its start is a positive ball centered in `K`
and every subsequent move is a legal `γ`-move on `K`. -/
@[expose] def IsLegalBobStrategy (σ : BobStrategy d) : Prop :=
  IsPosBall (σ 0 Fin.elim0) ∧ (σ 0 Fin.elim0).center ∈ K ∧ ∀ n A,
    IsLegalAlicePrefix K α γ (n + 1) (prefixBob σ A) A →
      IsLegalMove K γ (A (Fin.last n)) (σ (n + 1) A)

theorem isLegalBobStrategy_def (σ : BobStrategy d) : IsLegalBobStrategy K α γ σ =
    (IsPosBall (σ 0 Fin.elim0) ∧ (σ 0 Fin.elim0).center ∈ K ∧ ∀ n A,
      IsLegalAlicePrefix K α γ (n + 1) (prefixBob σ A) A →
        IsLegalMove K γ (A (Fin.last n)) (σ (n + 1) A)) := rfl

theorem isLegalBobStrategy_iff (σ : BobStrategy d) :
    IsLegalBobStrategy K α γ σ ↔ IsPosBall (σ 0 Fin.elim0) ∧ (σ 0 Fin.elim0).center ∈ K ∧
      ∀ n A, IsLegalAlicePrefix K α γ (n + 1) (prefixBob σ A) A →
        IsLegalMove K γ (A (Fin.last n)) (σ (n + 1) A) := .rfl
end LegalityDefs

/-- The joint play of a legal Bob strategy `σ` and a legal Alice strategy `τ` is a legal play. -/
theorem isLegalPlay_playStrategies {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ}
    {σ : BobStrategy d} {τ : AliceStrategy d}
    (hσ : IsLegalBobStrategy K α γ σ) (hτ : IsLegalAliceStrategy K α γ τ) :
    IsLegalPlay K α γ (fun n ↦ (playStrategies σ τ n).1) (fun n ↦ (playStrategies σ τ n).2) :=
  MetricSchmidtGame.isLegalPlayOn_playStrategies hσ hτ

/-! ### Properties of legal plays and Cantor intersection -/

section LegalPlayProps
variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ} {B A : ℕ → ClosedBall d}

/-- Every Bob ball in a legal play has positive radius. -/
theorem IsLegalPlay.isPosBall_bob (h : IsLegalPlay K α γ B A) : ∀ n, IsPosBall (B n) :=
  MetricSchmidtGame.IsLegalPlayOn.isPosBall_bob h

/-- Every Alice ball in a legal play has positive radius. -/
theorem IsLegalPlay.isPosBall_alice (h : IsLegalPlay K α γ B A) (n : ℕ) : IsPosBall (A n) :=
  MetricSchmidtGame.IsLegalPlayOn.isPosBall_alice h n

/-- Every Bob ball in a legal play is centered in `K`. -/
theorem IsLegalPlay.center_bob_mem (h : IsLegalPlay K α γ B A) : ∀ n, (B n).center ∈ K :=
  MetricSchmidtGame.IsLegalPlayOn.center_bob_mem h

/-- Every Alice ball in a legal play is centered in `K`. -/
theorem IsLegalPlay.center_alice_mem (h : IsLegalPlay K α γ B A) (n : ℕ) : (A n).center ∈ K :=
  MetricSchmidtGame.IsLegalPlayOn.center_alice_mem h n

/-- Any legal play forces `0 < α`. -/
theorem IsLegalPlay.alpha_pos (h : IsLegalPlay K α γ B A) : 0 < α :=
  MetricSchmidtGame.IsLegalPlayOn.alpha_pos h

/-- Any legal play forces `0 < γ`. -/
theorem IsLegalPlay.gamma_pos (h : IsLegalPlay K α γ B A) : 0 < γ :=
  MetricSchmidtGame.IsLegalPlayOn.beta_pos h

/-- Exact geometric formula for the radius of Bob's `n`-th ball in a legal play. -/
theorem IsLegalPlay.radius_bob (h : IsLegalPlay K α γ B A) (n : ℕ) :
    (B n).radius = (α * γ) ^ n * (B 0).radius :=
  MetricSchmidtGame.IsLegalPlayOn.radius_bob h n

/-- Exact geometric formula for the radius of Alice's `n`-th ball in a legal play. -/
theorem IsLegalPlay.radius_alice (h : IsLegalPlay K α γ B A) (n : ℕ) :
    (A n).radius = α * (α * γ) ^ n * (B 0).radius :=
  MetricSchmidtGame.IsLegalPlayOn.radius_alice h n

/-- Bob's balls form a decreasing nested sequence. -/
theorem IsLegalPlay.antitone_bob (h : IsLegalPlay K α γ B A) : Antitone (fun n ↦ (B n).toSet) :=
  MetricSchmidtGame.IsLegalPlayOn.antitone_bob h

/-- Alice's balls form a decreasing nested sequence. -/
theorem IsLegalPlay.antitone_alice (h : IsLegalPlay K α γ B A) : Antitone (fun n ↦ (A n).toSet) :=
  MetricSchmidtGame.IsLegalPlayOn.antitone_alice h

/-- Alice's and Bob's balls share the exact same countable intersection. -/
theorem IsLegalPlay.iInter_alice_eq_iInter_bob (h : IsLegalPlay K α γ B A) :
    (⋂ n, (A n).toSet) = ⋂ n, (B n).toSet :=
  MetricSchmidtGame.IsLegalPlayOn.iInter_alice_eq_iInter_bob h

/-- By Cantor's intersection theorem, the intersection of a legal play is nonempty. -/
theorem IsLegalPlay.nonempty_iInter (h : IsLegalPlay K α γ B A) : (⋂ n, (B n).toSet).Nonempty :=
  MetricSchmidtGame.IsLegalPlayOn.nonempty_iInter_of_properSpace h
end LegalPlayProps

/-- When `α * γ < 1`, every legal play determines a unique point in `⋂ n, (B n).toSet`. -/
theorem existsUnique_mem_iInter_of_isLegalPlay {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {α γ : ℝ} {B A : ℕ → ClosedBall d} (hαγ : α * γ < 1) (hplay : IsLegalPlay K α γ B A) :
    ∃! x : EuclideanSpace ℝ (Fin d), x ∈ ⋂ n, (B n).toSet :=
  MetricSchmidtGame.existsUnique_mem_iInter_of_isLegalPlayOn hαγ hplay

section LimitPoint
variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ} {B A : ℕ → ClosedBall d}
  (hplay : IsLegalPlay K α γ B A) (hαγ : α * γ < 1)

/-- The unique limit point of a legal play when `α * γ < 1`. -/
@[expose] noncomputable def IsLegalPlay.limitPoint : EuclideanSpace ℝ (Fin d) :=
  MetricSchmidtGame.IsLegalPlayOn.limitPoint hplay hαγ

theorem IsLegalPlay.limitPoint_def :
    hplay.limitPoint hαγ = (existsUnique_mem_iInter_of_isLegalPlay hαγ hplay).choose := rfl

/-- The limit point belongs to `⋂ n, (B n).toSet`. -/
theorem IsLegalPlay.limitPoint_mem_iInter_bob : hplay.limitPoint hαγ ∈ ⋂ n, (B n).toSet :=
  MetricSchmidtGame.IsLegalPlayOn.limitPoint_mem_iInter_bob hplay hαγ

/-- The limit point belongs to every Bob ball `B n`. -/
theorem IsLegalPlay.limitPoint_mem_bob (n : ℕ) : hplay.limitPoint hαγ ∈ (B n).toSet :=
  MetricSchmidtGame.IsLegalPlayOn.limitPoint_mem_bob hplay hαγ n

/-- The limit point belongs to every Alice ball `A n`. -/
theorem IsLegalPlay.limitPoint_mem_alice (n : ℕ) : hplay.limitPoint hαγ ∈ (A n).toSet :=
  MetricSchmidtGame.IsLegalPlayOn.limitPoint_mem_alice hplay hαγ n

/-- Uniqueness of the limit point: any element of `⋂ n, (B n).toSet` equals `limitPoint`. -/
theorem IsLegalPlay.limitPoint_unique {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ⋂ n, (B n).toSet) : x = hplay.limitPoint hαγ :=
  MetricSchmidtGame.IsLegalPlayOn.limitPoint_unique hplay hαγ hx

/-- The intersection of Bob's balls equals `{limitPoint}`. -/
theorem IsLegalPlay.iInter_bob_eq_singleton : (⋂ n, (B n).toSet) = {hplay.limitPoint hαγ} :=
  MetricSchmidtGame.IsLegalPlayOn.iInter_bob_eq_singleton hplay hαγ

/-- The intersection of Alice's balls equals `{limitPoint}`. -/
theorem IsLegalPlay.iInter_alice_eq_singleton : (⋂ n, (A n).toSet) = {hplay.limitPoint hαγ} :=
  MetricSchmidtGame.IsLegalPlayOn.iInter_alice_eq_singleton hplay hαγ

/-- When `K` is closed, the limit point of every legal play on `K` lies in `K`. -/
theorem IsLegalPlay.limitPoint_mem_of_isClosed (hK : IsClosed K) : hplay.limitPoint hαγ ∈ K :=
  MetricSchmidtGame.IsLegalPlayOn.limitPoint_mem_of_isClosed hplay hαγ hK
end LimitPoint

/-! ### Winning predicates, basic closure properties, and witnesses -/

section WinningDefs
variable {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))

/-- Alice strategy `τ` is winning for `(K, α, γ, E)` if it is legal on `K` and forces every legal
play's intersection into `E`. -/
@[expose] def IsWinningAliceStrategy (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (τ : AliceStrategy d) : Prop :=
  IsLegalAliceStrategy K α γ τ ∧
    ∀ B, IsLegalPlay K α γ B (playAlice τ B) → (⋂ n, (B n).toSet) ⊆ E

theorem isWinningAliceStrategy_def (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (τ : AliceStrategy d) : IsWinningAliceStrategy K α γ E τ = (IsLegalAliceStrategy K α γ τ ∧
      ∀ B, IsLegalPlay K α γ B (playAlice τ B) → (⋂ n, (B n).toSet) ⊆ E) := rfl

theorem isWinningAliceStrategy_iff (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d)))
    (τ : AliceStrategy d) : IsWinningAliceStrategy K α γ E τ ↔ IsLegalAliceStrategy K α γ τ ∧
      ∀ B, IsLegalPlay K α γ B (playAlice τ B) → (⋂ n, (B n).toSet) ⊆ E := .rfl

/-- `E` is `(α, γ)`-winning on `K` if Alice has a winning strategy for `(K, α, γ, E)`. -/
@[expose] def IsSchmidtWinningOn (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ τ : AliceStrategy d, IsWinningAliceStrategy K α γ E τ

theorem isSchmidtWinningOn_def (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsSchmidtWinningOn K α γ E = ∃ τ : AliceStrategy d, IsWinningAliceStrategy K α γ E τ := rfl

theorem isSchmidtWinningOn_iff (α γ : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsSchmidtWinningOn K α γ E ↔ ∃ τ : AliceStrategy d, IsWinningAliceStrategy K α γ E τ := .rfl

/-- `E` is `α`-winning on `K` if it is `(α, γ)`-winning on `K` for every `γ ∈ (0, 1)`. -/
@[expose] def IsAlphaWinningOn (α : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → IsSchmidtWinningOn K α γ E

theorem isAlphaWinningOn_def (α : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsAlphaWinningOn K α E = ∀ γ : ℝ, 0 < γ → γ < 1 → IsSchmidtWinningOn K α γ E := rfl

theorem isAlphaWinningOn_iff (α : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsAlphaWinningOn K α E ↔ ∀ γ : ℝ, 0 < γ → γ < 1 → IsSchmidtWinningOn K α γ E := .rfl

/-- `E` is winning on `K` if it is `α`-winning on `K` for some `α ∈ (0, 1)`. -/
@[expose] def IsWinningOn (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinningOn K α E

theorem isWinningOn_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsWinningOn K E = ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinningOn K α E := rfl

theorem isWinningOn_iff (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsWinningOn K E ↔ ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinningOn K α E := .rfl
end WinningDefs

section BasicWinningProps
variable {d : ℕ} {K E F : Set (EuclideanSpace ℝ (Fin d))} {α γ : ℝ}

/-- `(α, γ)`-winning on `K` is upward-closed under set inclusion. -/
theorem IsSchmidtWinningOn.mono_set (hE : IsSchmidtWinningOn K α γ E) (hEF : E ⊆ F) :
    IsSchmidtWinningOn K α γ F :=
  MetricSchmidtGame.IsSchmidtWinningOn.mono_set hE hEF

/-- `α`-winning on `K` is upward-closed under set inclusion. -/
theorem IsAlphaWinningOn.mono_set (hE : IsAlphaWinningOn K α E) (hEF : E ⊆ F) :
    IsAlphaWinningOn K α F :=
  MetricSchmidtGame.IsAlphaWinningOn.mono_set hE hEF

/-- Winning on `K` is upward-closed under set inclusion. -/
theorem IsWinningOn.mono_set (hE : IsWinningOn K E) (hEF : E ⊆ F) : IsWinningOn K F :=
  MetricSchmidtGame.IsWinningOn.mono_set hE hEF

/-- The whole space `Set.univ` is `(α, γ)`-winning on any `K` for `0 < α ≤ 1`. -/
theorem isSchmidtWinningOn_univ (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsSchmidtWinningOn K α γ Set.univ :=
  MetricSchmidtGame.isSchmidtWinningOn_univ hα0 hα1

/-- The whole space `Set.univ` is `α`-winning on any `K` for `0 < α ≤ 1`. -/
theorem isAlphaWinningOn_univ (hα0 : 0 < α) (hα1 : α ≤ 1) : IsAlphaWinningOn K α Set.univ :=
  MetricSchmidtGame.isAlphaWinningOn_univ hα0 hα1

/-- The whole space `Set.univ` is winning on any `K`. -/
theorem isWinningOn_univ : IsWinningOn K Set.univ :=
  MetricSchmidtGame.isWinningOn_univ

/-- On any nonempty set `K`, the empty set is never `(α, γ)`-winning when `0 < γ ≤ 1`. -/
theorem not_isSchmidtWinningOn_empty (hK : K.Nonempty) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ¬ IsSchmidtWinningOn K α γ ∅ :=
  MetricSchmidtGame.not_isSchmidtWinningOn_empty hK hγ0 hγ1

/-- On any nonempty set `K`, the empty set is never `α`-winning. -/
theorem not_isAlphaWinningOn_empty (hK : K.Nonempty) : ¬ IsAlphaWinningOn K α ∅ :=
  MetricSchmidtGame.not_isAlphaWinningOn_empty hK

/-- On any nonempty set `K`, the empty set is never winning. -/
theorem not_isWinningOn_empty (hK : K.Nonempty) : ¬ IsWinningOn K ∅ :=
  MetricSchmidtGame.not_isWinningOn_empty hK

/-- Positive witness: on `Set.univ ⊆ ℝ^d`, there exists a winning set. -/
theorem exists_isWinningOn_univ (d : ℕ) :
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), IsWinningOn Set.univ E :=
  MetricSchmidtGame.exists_isWinningOn_univ (EuclideanSpace ℝ (Fin d))

/-- Negative witness: on `Set.univ ⊆ ℝ^d`, there exists a non-winning set. -/
theorem exists_not_isWinningOn_univ (d : ℕ) :
    ∃ E : Set (EuclideanSpace ℝ (Fin d)), ¬ IsWinningOn Set.univ E :=
  MetricSchmidtGame.exists_not_isWinningOn_univ (EuclideanSpace ℝ (Fin d))
end BasicWinningProps

/-! ### Reusable $N$-ary disjoint ball-tree Mass Distribution Theorem -/

section BallTreeMassDistribution

/-- **Reusable $N$-ary Disjoint Ball-Tree Mass Distribution Theorem**: given a nested $N$-ary tree
(`N ≥ 2`) of closed balls in $\mathbb{R}^d$ with radii $r^k r_0$ ($0 < r < 1$, $r_0 > 0$) whose
sibling balls at every node are pairwise disjoint, if every infinite branch intersection lies in
`E`, then $\log N / \log(r^{-1}) \le \dim_{\mathrm{H}} E$. -/
theorem ofReal_le_dimH_of_ballTree {d N : ℕ} (hN : 2 ≤ N)
    {r r₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hr₀ : 0 < r₀)
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall d) (hrad : ∀ k w, (B k w).radius = r ^ k * r₀)
    (hnest : ∀ k w j, (B (k + 1) (Fin.snoc w j)).toSet ⊆ (B k w).toSet)
    (hdisj : ∀ k w (j₁ j₂ : Fin N), j₁ ≠ j₂ →
      Disjoint (B (k + 1) (Fin.snoc w j₁)).toSet (B (k + 1) (Fin.snoc w j₂)).toSet)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hlim : ∀ ω : ℕ → Fin N, (⋂ k : ℕ, (B k (fun i : Fin k ↦ ω i.val)).toSet) ⊆ E) :
    ENNReal.ofReal (Real.log N / Real.log r⁻¹) ≤ dimH E :=
  MetricSchmidtGame.ofReal_le_dimH_of_ballTree
    (MeasureTheory.isAhlforsRegularUpTo_volume_euclideanSpace d)
    hN hr0 hr1 hr₀ ENNReal.ofReal_lt_top B hrad hnest hdisj hlim

/-- Separation-distance corollary of `ofReal_le_dimH_of_ballTree`: if sibling centers at level
`k + 1` are separated by at least `c * r ^ k * r₀` with `2 * r < c`, then sibling balls are
pairwise disjoint and $\log N / \log(r^{-1}) \le \dim_{\mathrm{H}} E$. -/
theorem ofReal_le_dimH_of_ballTree_separated {d N : ℕ} (hN : 2 ≤ N)
    {r c r₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 2 * r < c) (hr₀ : 0 < r₀)
    (B : ∀ k : ℕ, (Fin k → Fin N) → ClosedBall d) (hrad : ∀ k w, (B k w).radius = r ^ k * r₀)
    (hnest : ∀ k w j, (B (k + 1) (Fin.snoc w j)).toSet ⊆ (B k w).toSet)
    (hsep : ∀ k w (j₁ j₂ : Fin N), j₁ ≠ j₂ →
      c * r ^ k * r₀ ≤ dist (B (k + 1) (Fin.snoc w j₁)).center
        (B (k + 1) (Fin.snoc w j₂)).center)
    {E : Set (EuclideanSpace ℝ (Fin d))}
    (hlim : ∀ ω : ℕ → Fin N, (⋂ k : ℕ, (B k (fun i : Fin k ↦ ω i.val)).toSet) ⊆ E) :
    ENNReal.ofReal (Real.log N / Real.log r⁻¹) ≤ dimH E := by
  refine ofReal_le_dimH_of_ballTree hN hr0 hr1 hr₀ B hrad hnest (fun k w j₁ j₂ hne ↦ ?_) hlim
  rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [ClosedBall.mem_toSet_iff, hrad] at hx₁ hx₂
  have hdist := hsep k w j₁ j₂ hne
  have htri := dist_triangle (B (k + 1) (Fin.snoc w j₁)).center x
    (B (k + 1) (Fin.snoc w j₂)).center
  rw [dist_comm (B (k + 1) (Fin.snoc w j₁)).center x] at htri
  have hRk_pos : 0 < r ^ k * r₀ := mul_pos (pow_pos hr0 k) hr₀
  have hstrict : 2 * (r ^ (k + 1) * r₀) < c * r ^ k * r₀ := by rw [pow_succ]; nlinarith
  linarith

end BallTreeMassDistribution

/-! ### Part (i): Full Hausdorff dimension of $\alpha$-winning sets -/

section FullHausdorffDimension
private noncomputable def gridSubBall {d : ℕ} (A : ClosedBall d) (m : ℕ)
    (p : Fin d → Fin m) : ClosedBall d :=
  let L : ℝ := A.radius / Real.sqrt d; let h : ℝ := L / m
  ⟨WithLp.toLp 2 (fun i : Fin d ↦ A.center i - L + (2 * (p i : ℝ) + 1) * h),
    (1 / (2 * (m : ℝ) * Real.sqrt d)) * A.radius⟩

private lemma coord_dist_le_dist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dist (x i) (y i) ≤ dist x y := by
  rw [EuclideanSpace.dist_eq]
  calc dist (x i) (y i) = Real.sqrt (dist (x i) (y i) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (∑ j : Fin d, dist (x j) (y j) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ dist (x j) (y j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma gridSubBall_subset {d : ℕ} (hd : 0 < d) {A : ClosedBall d} (hA : IsPosBall A)
    {m : ℕ} (hm : 2 ≤ m) (p : Fin d → Fin m) : (gridSubBall A m p).toSet ⊆ A.toSet := by
  intro y hy; rw [ClosedBall.mem_toSet_iff] at hy ⊢
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hm)
  set L : ℝ := A.radius / Real.sqrt d; set h : ℝ := L / m
  have hh_pos : 0 < h := div_pos (div_pos hA.radius_pos hsq_pos) hm_pos
  have hrad_eq : (gridSubBall A m p).radius = h / 2 := by
    dsimp only [gridSubBall, h, L]; field_simp [hm_pos.ne', hsq_pos.ne']
  have hcoord : ∀ i : Fin d, dist (y i) (A.center i) ^ 2 ≤ L ^ 2 := fun i ↦ by
    have hci : |(gridSubBall A m p).center i - A.center i| ≤ L - h := by
      have heq : (gridSubBall A m p).center i - A.center i = (2 * (p i : ℝ) + 1 - m) * h := by
        change (A.center i - L + (2 * (p i : ℝ) + 1) * h) - A.center i = _
        have hmL : (m : ℝ) * h = L := mul_div_cancel₀ L hm_pos.ne'; linarith
      have hp_lo : (0 : ℝ) ≤ p i := Nat.cast_nonneg _
      have hp_hi : (p i : ℝ) + 1 ≤ m := by exact_mod_cast (p i).isLt
      have hLh : L - h = ((m : ℝ) - 1) * h := by dsimp only [h]; field_simp [hm_pos.ne']
      rw [heq, hLh, abs_le]; constructor <;> nlinarith
    have hyi : |y i - (gridSubBall A m p).center i| ≤ h / 2 := by
      rw [← Real.dist_eq]; exact (coord_dist_le_dist y _ i).trans (hy.trans_eq hrad_eq)
    have habs : |y i - A.center i| ≤ L := by
      have htri := abs_add_le (y i - (gridSubBall A m p).center i)
        ((gridSubBall A m p).center i - A.center i)
      rw [sub_add_sub_cancel] at htri; linarith
    rw [Real.dist_eq, sq_abs]
    exact sq_le_sq' (by linarith [(abs_le.mp habs).1]) (abs_le.mp habs).2
  rw [EuclideanSpace.dist_eq]
  refine (Real.sqrt_le_sqrt (by
    calc ∑ i : Fin d, dist (y i) (A.center i) ^ 2
        ≤ ∑ _i : Fin d, L ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (d : ℝ) * L ^ 2 := by simp
      _ = A.radius ^ 2 := by
          dsimp only [L]; rw [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne'])).trans_eq
    (Real.sqrt_sq hA.radius_nonneg)

private lemma gridSubBall_disjoint {d : ℕ} (hd : 0 < d) {A : ClosedBall d} (hA : IsPosBall A)
    {m : ℕ} (hm : 2 ≤ m) {p q : Fin d → Fin m} (hpq : p ≠ q) :
    Disjoint (gridSubBall A m p).toSet (gridSubBall A m q).toSet := by
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hm)
  set L : ℝ := A.radius / Real.sqrt d; set h : ℝ := L / m
  have hh_pos : 0 < h := div_pos (div_pos hA.radius_pos hsq_pos) hm_pos
  have hrad_eq : (1 / (2 * (m : ℝ) * Real.sqrt d)) * A.radius = h / 2 := by
    dsimp only [h, L]; field_simp [hm_pos.ne', hsq_pos.ne']
  obtain ⟨i, hi⟩ : ∃ i : Fin d, p i ≠ q i := by
    by_contra hne; push Not at hne; exact hpq (funext hne)
  have hval_diff : (1 : ℝ) ≤ |(p i : ℝ) - (q i : ℝ)| := by
    rcases lt_or_gt_of_ne (fun hv ↦ hi (Fin.ext hv)) with hlt | hgt
    · have : ((p i).val : ℝ) + 1 ≤ (q i).val := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((q i).val : ℝ) + 1 ≤ (p i).val := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hdist_centers : 2 * h ≤ dist (gridSubBall A m p).center (gridSubBall A m q).center := by
    have hcoord_eq : (gridSubBall A m p).center i - (gridSubBall A m q).center i =
        2 * ((p i : ℝ) - (q i : ℝ)) * h := by
      change (A.center i - L + (2 * (p i : ℝ) + 1) * h) -
        (A.center i - L + (2 * (q i : ℝ) + 1) * h) = _; ring
    have hle := coord_dist_le_dist (gridSubBall A m p).center (gridSubBall A m q).center i
    rw [Real.dist_eq, hcoord_eq, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hh_pos] at hle
    nlinarith
  rw [Set.disjoint_left]; intro y hyp hyq; rw [ClosedBall.mem_toSet_iff] at hyp hyq
  change dist y (gridSubBall A m p).center ≤ (1 / (2 * (m : ℝ) * Real.sqrt d)) * A.radius at hyp
  change dist y (gridSubBall A m q).center ≤ (1 / (2 * (m : ℝ) * Real.sqrt d)) * A.radius at hyq
  have htri := dist_triangle (gridSubBall A m p).center y (gridSubBall A m q).center
  rw [dist_comm (gridSubBall A m p).center y] at htri; linarith

private noncomputable def gameBallTreeHist {d : ℕ} (B₀ : ClosedBall d) (m : ℕ)
    (e : Fin (m ^ d) ≃ (Fin d → Fin m)) (τ : AliceStrategy d) :
    ∀ k : ℕ, (Fin k → Fin (m ^ d)) → (Fin (k + 1) → ClosedBall d)
  | 0, _ => fun _ ↦ B₀
  | k + 1, w =>
    let hPrev := gameBallTreeHist B₀ m e τ k (fun i ↦ w i.castSucc)
    Fin.snoc (α := fun _ ↦ ClosedBall d) hPrev (gridSubBall (τ k hPrev) m (e (w (Fin.last k))))

private lemma gameBallTreeHist_snoc {d : ℕ} (B₀ : ClosedBall d) (m : ℕ)
    (e : Fin (m ^ d) ≃ (Fin d → Fin m)) (τ : AliceStrategy d) (k : ℕ)
    (w : Fin k → Fin (m ^ d)) (j : Fin (m ^ d)) :
    gameBallTreeHist B₀ m e τ (k + 1) (Fin.snoc w j) =
      Fin.snoc (α := fun _ ↦ ClosedBall d) (gameBallTreeHist B₀ m e τ k w)
        (gridSubBall (τ k (gameBallTreeHist B₀ m e τ k w)) m (e j)) := by
  dsimp only [gameBallTreeHist]
  rw [show (fun i : Fin k ↦ Fin.snoc (α := fun _ ↦ Fin (m ^ d)) w j i.castSucc) = w from
    funext fun i ↦ by simp, Fin.snoc_last]

private lemma gameBallTreeHist_prefix_agree {d : ℕ} (B₀ : ClosedBall d) (m : ℕ)
    (e : Fin (m ^ d) ≃ (Fin d → Fin m)) (τ : AliceStrategy d) (ω : ℕ → Fin (m ^ d)) :
    ∀ (k : ℕ) (i : Fin (k + 1)),
      gameBallTreeHist B₀ m e τ k (fun r : Fin k ↦ ω r.val) i =
        gameBallTreeHist B₀ m e τ i.val (fun r : Fin i.val ↦ ω r.val) (Fin.last i.val)
  | 0, i => by obtain rfl : i = 0 := Fin.eq_zero i; rfl
  | k + 1, i => by
    cases i using Fin.lastCases with
    | last => rfl
    | cast j =>
      have hsnoc : (fun r : Fin (k + 1) ↦ ω r.val) =
          Fin.snoc (α := fun _ ↦ Fin (m ^ d)) (fun r : Fin k ↦ ω r.val) (ω k) := by
        ext r; cases r using Fin.lastCases with | last => simp | cast s => simp
      rw [hsnoc, gameBallTreeHist_snoc, Fin.snoc_castSucc]
      exact gameBallTreeHist_prefix_agree B₀ m e τ ω k j

private lemma gameBallTreeHist_invariants {d : ℕ} (hd : 0 < d)
    {K : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {B₀ : ClosedBall d}
    (hB₀_pos : IsPosBall B₀) (hB₀_sub : B₀.toSet ⊆ K)
    {m : ℕ} (hm : 2 ≤ m) (e : Fin (m ^ d) ≃ (Fin d → Fin m)) {τ : AliceStrategy d}
    (hτ_leg : IsLegalAliceStrategy K α (1 / (2 * (m : ℝ) * Real.sqrt d)) τ) :
    ∀ (k : ℕ) (w : Fin k → Fin (m ^ d)),
      IsLegalBobPrefix K α (1 / (2 * (m : ℝ) * Real.sqrt d)) k
          (gameBallTreeHist B₀ m e τ k w) (prefixAlice τ (gameBallTreeHist B₀ m e τ k w)) ∧
        (gameBallTreeHist B₀ m e τ k w (Fin.last k)).toSet ⊆ B₀.toSet ∧
        (gameBallTreeHist B₀ m e τ k w (Fin.last k)).radius =
          (α * (1 / (2 * (m : ℝ) * Real.sqrt d))) ^ k * B₀.radius := by
  set γ : ℝ := 1 / (2 * (m : ℝ) * Real.sqrt d)
  have hγ0 : 0 < γ := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hm); positivity
  intro k; induction k with
  | zero =>
    intro w
    exact ⟨⟨hB₀_pos, hB₀_sub (B₀.center_mem_toSet hB₀_pos.radius_nonneg),
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩, Set.Subset.rfl, by simp [gameBallTreeHist]⟩
  | succ k ih =>
    intro w
    obtain ⟨hpre_k, hsub_k, hrad_k⟩ := ih (fun i ↦ w i.castSucc)
    let hPrev := gameBallTreeHist B₀ m e τ k (fun i ↦ w i.castSucc)
    have hA_leg := hτ_leg k hPrev hpre_k
    let Bnext := gridSubBall (τ k hPrev) m (e (w (Fin.last k)))
    have hBnext_sub_A := gridSubBall_subset hd hA_leg.1 hm (e (w (Fin.last k)))
    have hBnext_sub_B0 : Bnext.toSet ⊆ B₀.toSet := hBnext_sub_A.trans (hA_leg.2.2.1.trans hsub_k)
    have hBnext_pos : IsPosBall Bnext := mul_pos hγ0 hA_leg.1.radius_pos
    have hBnext_leg : IsLegalMove K γ (τ k hPrev) Bnext :=
      ⟨hBnext_pos, hB₀_sub (hBnext_sub_B0 (Bnext.center_mem_toSet hBnext_pos.radius_nonneg)),
        hBnext_sub_A, rfl⟩
    let hCur : Fin (k + 2) → ClosedBall d := Fin.snoc (α := fun _ ↦ ClosedBall d) hPrev Bnext
    have hCur_cast : ∀ i : Fin (k + 1), hCur i.castSucc = hPrev i := fun i ↦ by simp [hCur]
    have hCur_zero : hCur 0 = hPrev 0 := by simpa only [Fin.castSucc_zero] using hCur_cast 0
    have hpref_cast : ∀ j : Fin k, prefixAlice τ hCur j.castSucc = prefixAlice τ hPrev j :=
      fun j ↦ by
        rw [prefixAlice_apply, prefixAlice_apply]; congr 1; funext r
        exact hCur_cast ⟨r.val, by have := j.isLt; have := r.isLt; omega⟩
    have hpref_last : prefixAlice τ hCur (Fin.last k) = τ k hPrev := by
      rw [prefixAlice_apply]; congr 1; funext r; exact hCur_cast r
    change IsLegalBobPrefix K α γ (k + 1) hCur (prefixAlice τ hCur) ∧
      (hCur (Fin.last (k + 1))).toSet ⊆ B₀.toSet ∧
      (hCur (Fin.last (k + 1))).radius = (α * γ) ^ (k + 1) * B₀.radius
    refine ⟨⟨hCur_zero ▸ hpre_k.1, hCur_zero ▸ hpre_k.2.1, fun j ↦ ?_, fun j ↦ ?_⟩, ?_, ?_⟩
    · cases j using Fin.lastCases with
      | last => rw [hpref_last, hCur_cast (Fin.last k)]; exact hA_leg
      | cast r => rw [hpref_cast r, hCur_cast r.castSucc]; exact hpre_k.2.2.1 r
    · cases j using Fin.lastCases with
      | last =>
        rw [hpref_last, Fin.succ_last]; dsimp only [hCur]; rw [Fin.snoc_last]; exact hBnext_leg
      | cast r =>
        rw [hpref_cast r, show hCur r.castSucc.succ = hPrev r.succ by
          rw [show r.castSucc.succ = r.succ.castSucc by ext; simp]; exact hCur_cast r.succ]
        exact hpre_k.2.2.2 r
    · dsimp only [hCur]; rw [Fin.snoc_last]; exact hBnext_sub_B0
    · dsimp only [hCur]; rw [Fin.snoc_last]; change γ * (τ k hPrev).radius = _
      rw [hA_leg.2.2.2, hrad_k, pow_succ]; ring

private lemma tendsto_dim_ratio_grid (d : ℕ) (hd : 0 < d) {α : ℝ} (hα0 : 0 < α) :
    Tendsto (fun m : ℕ ↦
      Real.log ((m ^ d : ℕ) : ℝ) / Real.log (α * (1 / (2 * (m : ℝ) * Real.sqrt d)))⁻¹)
      atTop (𝓝 (d : ℝ)) := by
  set c : ℝ := 2 * Real.sqrt d / α
  have hc_pos : 0 < c := div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))) hα0
  have hden : Tendsto (fun m : ℕ ↦ 1 + Real.log c / Real.log (m : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hlim : Tendsto (fun m : ℕ ↦ (d : ℝ) / (1 + Real.log c / Real.log (m : ℝ)))
      atTop (𝓝 ((d : ℝ) / (1 + 0))) := tendsto_const_nhds.div hden (by norm_num)
  rw [add_zero, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hm
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm_gt1
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm_gt1).ne'
  have hinv_eq : (α * (1 / (2 * (m : ℝ) * Real.sqrt d)))⁻¹ = c * (m : ℝ) := by
    dsimp only [c]; field_simp [hα0.ne', hm_pos.ne']
  rw [Nat.cast_pow, Real.log_pow, hinv_eq, Real.log_mul hc_pos.ne' hm_pos.ne']
  field_simp [hlogm_ne]; ring

/-- **Full Hausdorff dimension on intersections**: if $K \subseteq \mathbb{R}^d$ is closed with
nonempty interior, $\alpha \in (0, 1)$, and $E$ is $\alpha$-winning on $K$, then
$\dim_{\mathrm{H}}(E \cap K) = d$. -/
theorem IsAlphaWinningOn.dimH_inter_eq {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hK : IsClosed K) (hint : (interior K).Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hE : IsAlphaWinningOn K α E) : dimH (E ∩ K) = d := by
  have hle : dimH (E ∩ K) ≤ d :=
    (dimH_mono (Set.subset_univ _)).trans_eq
      (by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin])
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact le_antisymm hle (by simp)
  refine le_antisymm hle ?_
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨R₀, hR₀, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let r₀ : ℝ := R₀ / 2; have hr₀_pos : 0 < r₀ := half_pos hR₀
  let B₀ : ClosedBall d := ⟨x₀, r₀⟩
  have hB₀_sub : B₀.toSet ⊆ K :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans (hball_sub.trans interior_subset)
  have hbound : ∀ m : ℕ, 2 ≤ m →
      ENNReal.ofReal (Real.log ((m ^ d : ℕ) : ℝ) /
        Real.log (α * (1 / (2 * (m : ℝ) * Real.sqrt d)))⁻¹) ≤ dimH (E ∩ K) := fun m hm ↦ by
    have hsq_ge1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
    have hsq_pos : 0 < Real.sqrt d := zero_lt_one.trans_le hsq_ge1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hm)
    let γ : ℝ := 1 / (2 * (m : ℝ) * Real.sqrt d); have hγ0 : 0 < γ := by positivity
    have hγ1 : γ < 1 := by
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      dsimp only [γ]; rw [div_lt_one (by positivity)]; nlinarith
    obtain ⟨τ, hτ_leg, hτ_win⟩ := hE γ hγ0 hγ1
    let e : Fin (m ^ d) ≃ (Fin d → Fin m) := (Fintype.equivFinOfCardEq (by simp)).symm
    let B : ∀ k : ℕ, (Fin k → Fin (m ^ d)) → ClosedBall d :=
      fun k w ↦ gameBallTreeHist B₀ m e τ k w (Fin.last k)
    have hinv := gameBallTreeHist_invariants hd (B₀ := B₀) hr₀_pos hB₀_sub hm e hτ_leg
    have hαγ1 : α * γ < 1 := (mul_lt_of_lt_one_left hγ0 hα1).trans hγ1
    refine ofReal_le_dimH_of_ballTree (le_trans hm (Nat.le_self_pow hd.ne' m)) (mul_pos hα0 hγ0)
      hαγ1 hr₀_pos B (fun k w ↦ (hinv k w).2.2) (fun k w j ↦ ?_) (fun k w j₁ j₂ hne ↦ ?_)
      (fun ω ↦ ?_)
    · dsimp only [B]; rw [gameBallTreeHist_snoc, Fin.snoc_last]
      have hA_leg := hτ_leg k _ (hinv k w).1
      exact (gridSubBall_subset hd hA_leg.1 hm (e j)).trans hA_leg.2.2.1
    · dsimp only [B]
      rw [gameBallTreeHist_snoc, gameBallTreeHist_snoc, Fin.snoc_last, Fin.snoc_last]
      exact gridSubBall_disjoint hd (hτ_leg k _ (hinv k w).1).1 hm (e.injective.ne hne)
    · let Bseq : ℕ → ClosedBall d := fun k ↦ B k (fun i : Fin k ↦ ω i.val)
      have hhist_seq : ∀ k, gameBallTreeHist B₀ m e τ k (fun i : Fin k ↦ ω i.val) =
          fun i : Fin (k + 1) ↦ Bseq i.val := fun k ↦
        funext fun i ↦ gameBallTreeHist_prefix_agree B₀ m e τ ω k i
      have hplay : IsLegalPlay K α γ Bseq (playAlice τ Bseq) :=
        ⟨(hinv 0 Fin.elim0).1.1, (hinv 0 Fin.elim0).1.2.1,
          fun k ↦ by
            have hk := (hinv (k + 1) (fun i : Fin (k + 1) ↦ ω i.val)).1.2.2.1 (Fin.last k)
            rw [hhist_seq (k + 1)] at hk; exact hk,
          fun k ↦ by
            have hk := (hinv (k + 1) (fun i : Fin (k + 1) ↦ ω i.val)).1.2.2.2 (Fin.last k)
            rw [hhist_seq (k + 1)] at hk; exact hk⟩
      intro x hx
      exact ⟨hτ_win Bseq hplay hx,
        (IsLegalPlay.limitPoint_unique hplay hαγ1 hx) ▸
          IsLegalPlay.limitPoint_mem_of_isClosed hplay hαγ1 hK⟩
  simpa [ENNReal.ofReal_natCast] using le_of_tendsto
    (ENNReal.tendsto_ofReal (tendsto_dim_ratio_grid d hd hα0))
    (Filter.eventually_atTop.mpr ⟨2, hbound⟩)

/-- **Full Hausdorff dimension**: if $K \subseteq \mathbb{R}^d$ is closed with nonempty interior,
$\alpha \in (0, 1)$, and $E$ is $\alpha$-winning on $K$, then $\dim_{\mathrm{H}} E = d$. -/
theorem IsAlphaWinningOn.dimH_eq {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hK : IsClosed K) (hint : (interior K).Nonempty) (hα0 : 0 < α) (hα1 : α < 1)
    (hE : IsAlphaWinningOn K α E) : dimH E = d :=
  le_antisymm ((dimH_mono (Set.subset_univ _)).trans_eq
      (by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]))
    ((IsAlphaWinningOn.dimH_inter_eq hK hint hα0 hα1 hE) ▸ dimH_mono Set.inter_subset_left)

/-- If $K \subseteq \mathbb{R}^d$ is closed with nonempty interior and $E$ is winning on $K$,
then $\dim_{\mathrm{H}}(E \cap K) = d$. -/
theorem IsWinningOn.dimH_inter_eq {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) (hint : (interior K).Nonempty) (hE : IsWinningOn K E) :
    dimH (E ∩ K) = d := let ⟨_, hα0, hα1, h⟩ := hE; IsAlphaWinningOn.dimH_inter_eq hK hint hα0 hα1 h

/-- If $K \subseteq \mathbb{R}^d$ is closed with nonempty interior and $E$ is winning on $K$,
then $\dim_{\mathrm{H}} E = d$. -/
theorem IsWinningOn.dimH_eq {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) (hint : (interior K).Nonempty) (hE : IsWinningOn K E) : dimH E = d :=
  let ⟨_, hα0, hα1, h⟩ := hE; IsAlphaWinningOn.dimH_eq hK hint hα0 hα1 h
end FullHausdorffDimension

/-! ### Part (ii): Monotonicity in $\alpha$ -/

section MonotonicityAlpha
/-- If $0 < \alpha' \le \alpha$ and $E$ is $(\alpha, (\alpha'/\alpha)\gamma')$-winning on $K$,
then $E$ is $(\alpha', \gamma')$-winning on $K$. -/
theorem IsSchmidtWinningOn.of_le_alpha_mul {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))}
    {α' α γ' : ℝ} (hα'0 : 0 < α') (hle : α' ≤ α)
    (h : IsSchmidtWinningOn K α ((α' / α) * γ') E) : IsSchmidtWinningOn K α' γ' E :=
  MetricSchmidtGame.IsSchmidtWinningOn.of_le_alpha_mul hα'0 hle h

/-- **Monotonicity in $\alpha$**: if $0 < \alpha' \le \alpha$ and $E$ is $\alpha$-winning on $K$,
then $E$ is $\alpha'$-winning on $K$. -/
theorem IsAlphaWinningOn.mono_alpha {d : ℕ} {K E : Set (EuclideanSpace ℝ (Fin d))}
    {α' α : ℝ} (hα'0 : 0 < α') (hle : α' ≤ α) (h : IsAlphaWinningOn K α E) :
    IsAlphaWinningOn K α' E :=
  MetricSchmidtGame.IsAlphaWinningOn.mono_alpha hα'0 hle h
end MonotonicityAlpha

/-! ### Part (iii): Countable intersection of $\alpha$-winning sets -/

section CountableIntersection
/-- **Countable intersection (`ℕ`-indexed)**: for $0 < \alpha \le 1$, the countable
intersection of a sequence of $\alpha$-winning subsets of $\mathbb{R}^d$ on $K$ is
$\alpha$-winning on $K$. -/
theorem IsAlphaWinningOn.iInter_nat {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hE : ∀ n : ℕ, IsAlphaWinningOn K α (E n)) : IsAlphaWinningOn K α (⋂ n, E n) :=
  MetricSchmidtGame.IsAlphaWinningOn.iInter_nat hα0 hα1 hE

/-- **Countable intersection**: for $0 < \alpha \le 1$ and any countable index type `ι`,
the intersection `⋂ i, E i` of $\alpha$-winning sets on $K$ is $\alpha$-winning on $K$. -/
theorem IsAlphaWinningOn.iInter {d : ℕ} {ι : Sort*} [Countable ι]
    {K : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {E : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hE : ∀ i, IsAlphaWinningOn K α (E i)) :
    IsAlphaWinningOn K α (⋂ i, E i) :=
  MetricSchmidtGame.IsAlphaWinningOn.iInter hα0 hα1 hE

/-- For $0 < \alpha \le 1$, the intersection `⋂₀ S` of a countable family `S` of $\alpha$-winning
sets on $K$ is $\alpha$-winning on $K$. -/
theorem IsAlphaWinningOn.sInter {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {S : Set (Set (EuclideanSpace ℝ (Fin d)))} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hSc : S.Countable) (hS : ∀ E ∈ S, IsAlphaWinningOn K α E) :
    IsAlphaWinningOn K α (⋂₀ S) :=
  MetricSchmidtGame.IsAlphaWinningOn.sInter hα0 hα1 hSc hS

/-- For $0 < \alpha \le 1$, the binary intersection of two $\alpha$-winning sets on $K$ is
$\alpha$-winning on $K$. -/
theorem IsAlphaWinningOn.inter {d : ℕ} {K E F : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hE : IsAlphaWinningOn K α E) (hF : IsAlphaWinningOn K α F) :
    IsAlphaWinningOn K α (E ∩ F) :=
  MetricSchmidtGame.IsAlphaWinningOn.inter hα0 hα1 hE hF
end CountableIntersection

/-! ### Part (iv): Upper threshold $\alpha > 1/2$ on $\mathbb{R}^d$ -/

section UpperThreshold
/-- **Upper threshold $\alpha > 1/2$**: on $\mathbb{R}^d$, no proper subset $E \neq \mathbb{R}^d$
is $\alpha$-winning for $\alpha > 1/2$. -/
theorem not_isAlphaWinningOn_univ_of_one_half_lt {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (hα : 1 / 2 < α) (hE : E ≠ Set.univ) :
    ¬ IsAlphaWinningOn (Set.univ : Set (EuclideanSpace ℝ (Fin d))) α E := by
  obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ (Fin d), y ∉ E := by
    by_contra h; push Not at h; exact hE (Set.eq_univ_of_forall h)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hy (Subsingleton.elim x y ▸ hx)]
    exact not_isAlphaWinningOn_empty Set.univ_nonempty
  intro hwin_all
  let γ : ℝ := (2 * α - 1) / (2 * α)
  obtain ⟨τ, hτ_leg, hτ_win⟩ := hwin_all γ (div_pos (by linarith) (by linarith))
    (by dsimp only [γ]; rw [div_lt_one (by linarith)]; linarith)
  let σ : BobStrategy d := fun n ↦ match n with
    | 0 => fun _ ↦ ⟨y, 1⟩
    | m + 1 => fun A ↦ ⟨y, γ * (A (Fin.last m)).radius⟩
  have hσ_center : ∀ (n : ℕ) (A : Fin n → ClosedBall d), (σ n A).center = y :=
    fun n _ ↦ by cases n <;> rfl
  have hσ_leg : IsLegalBobStrategy Set.univ α γ σ := by
    refine ⟨one_pos, Set.mem_univ _, fun m A hpre ↦ ?_⟩
    have hAm := hpre.2.1 (Fin.last m)
    have hBm_pos : IsPosBall (prefixBob σ A (Fin.last m)) := by
      cases m with
      | zero => exact (hpre.1 (Nat.succ_pos 0)).1
      | succ r => exact (hpre.2.2 (Fin.last r).castSucc (Nat.lt_succ_self _)).1
    have hdist_A := (ClosedBall.toSet_subset_toSet_iff hd hAm.1.radius_nonneg).mp hAm.2.2.1
    rw [show (prefixBob σ A (Fin.last m)).center = y from hσ_center m _, hAm.2.2.2] at hdist_A
    refine ⟨mul_pos (div_pos (by linarith) (by linarith)) hAm.1.radius_pos, Set.mem_univ _,
      ClosedBall.toSet_subset_toSet_of_dist_add_le ?_, rfl⟩
    dsimp only [σ]; rw [dist_comm, hAm.2.2.2]
    have hγα : γ * α = α - 1 / 2 := by
      dsimp only [γ]; have hαne : α ≠ 0 := (by linarith); field_simp [hαne]
    have hR_pos := hBm_pos.radius_pos
    have : γ * (α * (prefixBob σ A (Fin.last m)).radius) =
        (α - 1 / 2) * (prefixBob σ A (Fin.last m)).radius := by rw [← mul_assoc, hγα]
    nlinarith
  have hplay := isLegalPlay_playStrategies hσ_leg hτ_leg
  have hAeq : (fun n ↦ (playStrategies σ τ n).2) =
      playAlice τ (fun n ↦ (playStrategies σ τ n).1) :=
    funext fun n ↦ playStrategies_snd_eq_playAlice σ τ n
  refine hy (hτ_win _ (hAeq ▸ hplay) (Set.mem_iInter.mpr fun n ↦ ?_))
  have hc : (playStrategies σ τ n).1.center = y := by
    rw [playStrategies_fst_eq_playBob, playBob_apply]; exact hσ_center n _
  rw [← hc]; exact ClosedBall.center_mem_toSet (IsLegalPlay.isPosBall_bob hplay n).radius_nonneg
end UpperThreshold

end EuclideanSchmidtGame
