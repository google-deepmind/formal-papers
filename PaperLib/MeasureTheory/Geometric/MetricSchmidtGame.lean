module

public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Schmidt's $(\alpha, \beta)$-Game on Complete Metric Spaces
Formalization of W. M. Schmidt's $(\alpha, \beta)$-game on arbitrary complete metric spaces
$(X, d)$ and on arbitrary subsets $K \subseteq X$, including full-history strategies, Cantor
intersection limit points, density, monotonicity in $\alpha$, and countable intersection stability.
For Hausdorff dimension bounds on Ahlfors $s$-regular spaces, see
`PaperLib.MeasureTheory.Geometric.MetricSchmidtDim`.
## Main declarations
- `MetricSchmidtGame.ClosedBall`, `MetricSchmidtGame.ClosedBall.toSet`,
`MetricSchmidtGame.IsPosBall`, `MetricSchmidtGame.IsLegalMove`, `MetricSchmidtGame.IsLegalMoveOn`.
- `MetricSchmidtGame.AliceStrategy`, `MetricSchmidtGame.BobStrategy`,
  `MetricSchmidtGame.playAlice`, `MetricSchmidtGame.prefixAlice`,
  `MetricSchmidtGame.playBob`, `MetricSchmidtGame.prefixBob`,
  `MetricSchmidtGame.playStrategies`, `MetricSchmidtGame.IsLegalBobPrefix`,
  `MetricSchmidtGame.IsLegalAlicePrefix`, `MetricSchmidtGame.IsLegalPlay`,
  `MetricSchmidtGame.IsLegalAliceStrategy`, `MetricSchmidtGame.IsLegalBobStrategy`,
  `MetricSchmidtGame.isLegalPlay_playStrategies`, and their `On`-variants on $K \subseteq X$.
- `MetricSchmidtGame.existsUnique_mem_iInter_of_isLegalPlay`,
  `MetricSchmidtGame.IsLegalPlay.limitPoint`,
  `MetricSchmidtGame.existsUnique_mem_iInter_of_isLegalPlayOn`,
  `MetricSchmidtGame.IsLegalPlayOn.limitPoint`.
- `MetricSchmidtGame.IsWinningAliceStrategy`, `MetricSchmidtGame.IsSchmidtWinning`,
  `MetricSchmidtGame.IsAlphaWinning`, `MetricSchmidtGame.IsWinning`,
  `MetricSchmidtGame.IsWinningAliceStrategyOn`, `MetricSchmidtGame.IsSchmidtWinningOn`,
  `MetricSchmidtGame.IsAlphaWinningOn`, `MetricSchmidtGame.IsWinningOn`, monotonicity in set and
  $\alpha$, `MetricSchmidtGame.IsWinning.dense`, `MetricSchmidtGame.IsAlphaWinning.iInter_nat`,
  `MetricSchmidtGame.IsAlphaWinning.iInter`, `MetricSchmidtGame.IsAlphaWinning.sInter`,
  `MetricSchmidtGame.IsAlphaWinning.inter`, and `IsAlphaWinningOn` intersection stability.
## References

* David Lambert, David Simmons, Jiajie Zheng, *McMullen's game for equicontinuously-twisted
  badly approximable points in continued fractions and beta expansions*, arXiv:2512.04236 (2025)
  (source licensed under CC BY 4.0). -/

public section

open Filter Metric Set
open scoped Topology

namespace MetricSchmidtGame

/-! ### Closed balls and legal moves -/

/-- A closed metric ball in `X` specified by its center and signed radius, without `Prop`
fields. -/
@[ext] structure ClosedBall (X : Type*) where
  /-- The center of the ball in `X`. -/
  center : X
  /-- The signed radius of the ball. -/
  radius : ℝ

/-- `ClosedBall X` is nontrivial whenever `X` is nonempty, witnessed by radii `0` and `1`. -/
instance instNontrivialClosedBall (X : Type*) [Nonempty X] : Nontrivial (ClosedBall X) :=
  let ⟨x₀⟩ := ‹Nonempty X›
  ⟨⟨⟨x₀, 0⟩, ⟨x₀, 1⟩, fun h ↦ by have := congrArg ClosedBall.radius h; norm_num at this⟩⟩

namespace ClosedBall
variable {X : Type*} [MetricSpace X] (B : ClosedBall X)

/-- The underlying closed metric ball `Metric.closedBall B.center B.radius` in `X`. -/
@[expose] def toSet : Set X := Metric.closedBall B.center B.radius

theorem toSet_def : B.toSet = Metric.closedBall B.center B.radius := rfl

@[simp, grind =] theorem mem_toSet_iff {B : ClosedBall X} {x : X} :
    x ∈ B.toSet ↔ dist x B.center ≤ B.radius := Metric.mem_closedBall

/-- Every `ClosedBall` represents a closed subset of `X`. -/
theorem isClosed_toSet : IsClosed B.toSet := Metric.isClosed_closedBall

/-- On a proper metric space, every `ClosedBall` represents a compact subset of `X`. -/
theorem isCompact_toSet [ProperSpace X] : IsCompact B.toSet :=
  isCompact_closedBall B.center B.radius

@[simp, grind =] theorem nonempty_toSet_iff : B.toSet.Nonempty ↔ 0 ≤ B.radius :=
  Metric.nonempty_closedBall

/-- The center of a nonnegative-radius ball belongs to its underlying set. -/
theorem center_mem_toSet {B : ClosedBall X} (hB : 0 ≤ B.radius) : B.center ∈ B.toSet :=
  Metric.mem_closedBall_self hB

/-- Triangle-inequality sufficient condition for inclusion of closed metric balls. -/
theorem toSet_subset_toSet_of_dist_add_le {P Q : ClosedBall X}
    (h : dist P.center Q.center + P.radius ≤ Q.radius) : P.toSet ⊆ Q.toSet :=
  Metric.closedBall_subset_closedBall' (by linarith)

end ClosedBall

/-- Predicate asserting that a closed ball has strictly positive radius. -/
@[expose] def IsPosBall {X : Type*} (B : ClosedBall X) : Prop := 0 < B.radius

theorem isPosBall_def {X : Type*} (B : ClosedBall X) : IsPosBall B = (0 < B.radius) := rfl

@[simp, grind =] theorem isPosBall_iff {X : Type*} (B : ClosedBall X) :
    IsPosBall B ↔ 0 < B.radius := .rfl

/-- Strict positivity of the radius extracted from `IsPosBall`. -/
theorem IsPosBall.radius_pos {X : Type*} {B : ClosedBall X} (h : IsPosBall B) : 0 < B.radius := h

/-- Nonnegativity of the radius extracted from `IsPosBall`. -/
theorem IsPosBall.radius_nonneg {X : Type*} {B : ClosedBall X} (h : IsPosBall B) :
    0 ≤ B.radius := h.le

/-- Nonemptiness of the underlying set of a positive-radius ball. -/
theorem IsPosBall.nonempty_toSet {X : Type*} [MetricSpace X] {B : ClosedBall X}
    (h : IsPosBall B) : B.toSet.Nonempty :=
  B.nonempty_toSet_iff.mpr h.radius_nonneg

/-- Witness that positive-radius closed balls exist on any nonempty space. -/
theorem exists_isPosBall (X : Type*) [Nonempty X] : ∃ B : ClosedBall X, IsPosBall B :=
  let ⟨x₀⟩ := ‹Nonempty X›; ⟨⟨x₀, 1⟩, by rw [isPosBall_iff]; norm_num⟩

/-- Witness that non-positive-radius closed balls exist on any nonempty space. -/
theorem exists_not_isPosBall (X : Type*) [Nonempty X] : ∃ B : ClosedBall X, ¬ IsPosBall B :=
  let ⟨x₀⟩ := ‹Nonempty X›; ⟨⟨x₀, 0⟩, by rw [isPosBall_iff]; norm_num⟩

/-- One legal shrinking move in Schmidt's game with ratio `ρ`: `Q` has positive radius,
`Q.toSet ⊆ P.toSet`, and `Q.radius = ρ * P.radius`. -/
@[expose] def IsLegalMove {X : Type*} [MetricSpace X] (ρ : ℝ) (P Q : ClosedBall X) : Prop :=
  IsPosBall Q ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius

theorem isLegalMove_def {X : Type*} [MetricSpace X] (ρ : ℝ) (P Q : ClosedBall X) :
    IsLegalMove ρ P Q = (IsPosBall Q ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius) := rfl

@[simp, grind =] theorem isLegalMove_iff {X : Type*} [MetricSpace X] (ρ : ℝ)
    (P Q : ClosedBall X) :
    IsLegalMove ρ P Q ↔ IsPosBall Q ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius := .rfl

private lemma isLegalMove_concentric {X : Type*} [MetricSpace X] {ρ : ℝ} {P : ClosedBall X}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hP : IsPosBall P) :
    IsLegalMove ρ P ⟨P.center, ρ * P.radius⟩ :=
  ⟨mul_pos hρ0 hP.radius_pos,
    Metric.closedBall_subset_closedBall (mul_le_of_le_one_left hP.radius_nonneg hρ1), rfl⟩

/-- One legal shrinking move on `K ⊆ X` with ratio `ρ`: `Q` has positive radius, `Q.center ∈ K`,
`Q.toSet ⊆ P.toSet`, and `Q.radius = ρ * P.radius`. -/
@[expose] def IsLegalMoveOn {X : Type*} [MetricSpace X] (K : Set X) (ρ : ℝ)
    (P Q : ClosedBall X) : Prop :=
  IsPosBall Q ∧ Q.center ∈ K ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius

theorem isLegalMoveOn_def {X : Type*} [MetricSpace X] (K : Set X) (ρ : ℝ)
    (P Q : ClosedBall X) : IsLegalMoveOn K ρ P Q =
      (IsPosBall Q ∧ Q.center ∈ K ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius) := rfl

@[simp, grind =] theorem isLegalMoveOn_iff {X : Type*} [MetricSpace X] (K : Set X) (ρ : ℝ)
    (P Q : ClosedBall X) : IsLegalMoveOn K ρ P Q ↔
      IsPosBall Q ∧ Q.center ∈ K ∧ Q.toSet ⊆ P.toSet ∧ Q.radius = ρ * P.radius := .rfl

/-- On `Set.univ`, `IsLegalMoveOn` is equivalent to `IsLegalMove`. -/
theorem isLegalMoveOn_univ_iff {X : Type*} [MetricSpace X] (ρ : ℝ) (P Q : ClosedBall X) :
    IsLegalMoveOn Set.univ ρ P Q ↔ IsLegalMove ρ P Q := by
  simp only [isLegalMoveOn_iff, isLegalMove_iff, Set.mem_univ, true_and]

/-- Forgetting center membership in `K` turns `IsLegalMoveOn` into `IsLegalMove`. -/
theorem IsLegalMoveOn.isLegalMove {X : Type*} [MetricSpace X] {K : Set X} {ρ : ℝ}
    {P Q : ClosedBall X} (h : IsLegalMoveOn K ρ P Q) : IsLegalMove ρ P Q :=
  ⟨h.1, h.2.2⟩

private lemma isLegalMoveOn_concentric {X : Type*} [MetricSpace X] {K : Set X} {ρ : ℝ}
    {P : ClosedBall X} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hP : IsPosBall P) (hcK : P.center ∈ K) :
    IsLegalMoveOn K ρ P ⟨P.center, ρ * P.radius⟩ :=
  ⟨mul_pos hρ0 hP.radius_pos, hcK,
    Metric.closedBall_subset_closedBall (mul_le_of_le_one_left hP.radius_nonneg hρ1), rfl⟩

/-! ### Full-history strategies, joint plays, and legality predicates -/

/-- Full-history strategy for Alice on `X`: at round `n`, given Bob's moves `B 0, ..., B n`,
returns `A n`. -/
abbrev AliceStrategy (X : Type*) := ∀ n : ℕ, (Fin (n + 1) → ClosedBall X) → ClosedBall X

/-- Full-history strategy for Bob on `X`: at round `n`, given Alice's moves `A 0, ..., A (n - 1)`,
returns `B n`. -/
abbrev BobStrategy (X : Type*) := ∀ n : ℕ, (Fin n → ClosedBall X) → ClosedBall X

section StrategyOps
variable {X : Type*} (τ : AliceStrategy X) (σ : BobStrategy X)

/-- Sequence of Alice's responses under `τ` against Bob's sequence `B`. -/
@[expose] def playAlice (B : ℕ → ClosedBall X) (n : ℕ) : ClosedBall X :=
  τ n (fun i : Fin (n + 1) ↦ B i.val)

theorem playAlice_def (B : ℕ → ClosedBall X) :
    playAlice τ B = fun n ↦ τ n (fun i : Fin (n + 1) ↦ B i.val) := rfl

@[simp, grind =] theorem playAlice_apply (B : ℕ → ClosedBall X) (n : ℕ) :
    playAlice τ B n = τ n (fun i : Fin (n + 1) ↦ B i.val) := rfl

/-- Finite prefix of Alice's responses under `τ` to Bob's length-`(n + 1)` prefix `B`. -/
@[expose] def prefixAlice {n : ℕ} (B : Fin (n + 1) → ClosedBall X) (k : Fin n) : ClosedBall X :=
  τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩)

theorem prefixAlice_def {n : ℕ} (B : Fin (n + 1) → ClosedBall X) : prefixAlice τ B =
    fun k : Fin n ↦ τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩) := rfl

@[simp, grind =] theorem prefixAlice_apply {n : ℕ} (B : Fin (n + 1) → ClosedBall X) (k : Fin n) :
    prefixAlice τ B k = τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩) := rfl

/-- Sequence of Bob's moves under `σ` against Alice's sequence `A`. -/
@[expose] def playBob (A : ℕ → ClosedBall X) (n : ℕ) : ClosedBall X :=
  σ n (fun i : Fin n ↦ A i.val)

theorem playBob_def (A : ℕ → ClosedBall X) :
    playBob σ A = fun n ↦ σ n (fun i : Fin n ↦ A i.val) := rfl

@[simp, grind =] theorem playBob_apply (A : ℕ → ClosedBall X) (n : ℕ) :
    playBob σ A n = σ n (fun i : Fin n ↦ A i.val) := rfl

/-- Finite prefix of Bob's moves under `σ` in response to Alice's length-`n` prefix `A`. -/
@[expose] def prefixBob {n : ℕ} (A : Fin n → ClosedBall X) (k : Fin n) : ClosedBall X :=
  σ k.val (fun i : Fin k.val ↦ A ⟨i.val, by omega⟩)

theorem prefixBob_def {n : ℕ} (A : Fin n → ClosedBall X) :
    prefixBob σ A = fun k : Fin n ↦ σ k.val (fun i : Fin k.val ↦ A ⟨i.val, by omega⟩) := rfl

@[simp, grind =] theorem prefixBob_apply {n : ℕ} (A : Fin n → ClosedBall X) (k : Fin n) :
    prefixBob σ A k = σ k.val (fun i : Fin k.val ↦ A ⟨i.val, by omega⟩) := rfl
end StrategyOps

section JointPlay
variable {X : Type*} (σ : BobStrategy X) (τ : AliceStrategy X)

/-- Joint infinite play `n ↦ (B n, A n)` produced by Bob's strategy `σ` against Alice's `τ`. -/
@[expose] def playStrategies (n : ℕ) : ClosedBall X × ClosedBall X :=
  (Nat.rec (motive := fun m ↦ Fin m → ClosedBall X × ClosedBall X) (fun i ↦ Fin.elim0 i)
    (fun m ih i ↦ if h : i.val < m then ih ⟨i.val, h⟩
      else let bn := σ m fun j : Fin m ↦ (ih j).2
        (bn, τ m fun j : Fin (m + 1) ↦ if hj : j.val < m then (ih ⟨j.val, hj⟩).1 else bn))
    (n + 1)) (Fin.last n)

private def playStrategiesRec : (m : ℕ) → Fin m → ClosedBall X × ClosedBall X :=
  Nat.rec (motive := fun m ↦ Fin m → ClosedBall X × ClosedBall X) (fun i ↦ Fin.elim0 i)
    fun m ih i ↦ if h : i.val < m then ih ⟨i.val, h⟩
      else let bn := σ m fun j : Fin m ↦ (ih j).2
        (bn, τ m fun j : Fin (m + 1) ↦ if hj : j.val < m then (ih ⟨j.val, hj⟩).1 else bn)

private lemma playStrategiesRec_of_le {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (k : ℕ) (hk : k < m₁) :
    playStrategiesRec σ τ m₂ ⟨k, lt_of_lt_of_le hk hle⟩ = playStrategiesRec σ τ m₁ ⟨k, hk⟩ := by
  induction m₂, hle using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    change (if h : k < m then playStrategiesRec σ τ m ⟨k, h⟩ else _) = _
    simp only [lt_of_lt_of_le hk hm, ↓reduceDIte]; exact ih

private lemma playStrategies_last (n : ℕ) :
    playStrategies σ τ n = (σ n fun j : Fin n ↦ (playStrategiesRec σ τ n j).2,
      τ n fun j : Fin (n + 1) ↦ if hj : j.val < n then (playStrategiesRec σ τ n ⟨j.val, hj⟩).1
        else σ n fun k : Fin n ↦ (playStrategiesRec σ τ n k).2) := by
  change (if h : n < n then _ else _) = _; simp only [lt_self_iff_false, ↓reduceDIte]; rfl

/-- Bob's move at round `n` in `playStrategies σ τ` equals `playBob σ` on Alice's moves. -/
theorem playStrategies_fst_eq_playBob (n : ℕ) :
    (playStrategies σ τ n).1 = playBob σ (fun k ↦ (playStrategies σ τ k).2) n := by
  rw [playStrategies_last, playBob_apply]; dsimp only; congr 1; funext j
  exact congrArg Prod.snd
    (playStrategiesRec_of_le σ τ (Nat.succ_le_of_lt j.isLt) j.val (Nat.lt_succ_self _))

/-- Alice's move at round `n` in `playStrategies σ τ` equals `playAlice τ` on Bob's moves. -/
theorem playStrategies_snd_eq_playAlice (n : ℕ) :
    (playStrategies σ τ n).2 = playAlice τ (fun k ↦ (playStrategies σ τ k).1) n := by
  have hfst := congrArg Prod.fst (playStrategies_last σ τ n)
  rw [playStrategies_last, playAlice_apply]; dsimp only; congr 1; funext j
  by_cases hj : j.val < n
  · simp only [hj, ↓reduceDIte]
    exact congrArg Prod.fst
      (playStrategiesRec_of_le σ τ (Nat.succ_le_of_lt hj) j.val (Nat.lt_succ_self _))
  · simp only [hj, ↓reduceDIte]; rw [show j.val = n by omega, hfst]

/-- Equation characterizing `playStrategies` via `playBob` and `playAlice`. -/
theorem playStrategies_def (n : ℕ) : playStrategies σ τ n =
    (playBob σ (fun k ↦ (playStrategies σ τ k).2) n,
     playAlice τ (fun k ↦ (playStrategies σ τ k).1) n) :=
  Prod.ext (playStrategies_fst_eq_playBob σ τ n) (playStrategies_snd_eq_playAlice σ τ n)

/-- Bob's initial move in `playStrategies σ τ` is `σ 0 Fin.elim0`. -/
@[simp, grind =] theorem playStrategies_zero_fst : (playStrategies σ τ 0).1 = σ 0 Fin.elim0 := by
  rw [playStrategies_fst_eq_playBob, playBob_apply]; congr 1; funext j; exact Fin.elim0 j
end JointPlay

section LegalityDefs
variable {X : Type*} [MetricSpace X] (α β : ℝ)

/-- Legality of a finite prefix `(B 0, A 0, ..., A (n - 1), B n)` ending with Bob's move `B n`. -/
@[expose] def IsLegalBobPrefix (n : ℕ) (B : Fin (n + 1) → ClosedBall X)
    (A : Fin n → ClosedBall X) : Prop :=
  IsPosBall (B 0) ∧ (∀ k : Fin n, IsLegalMove α (B k.castSucc) (A k)) ∧
    (∀ k : Fin n, IsLegalMove β (A k) (B k.succ))

theorem isLegalBobPrefix_def (n : ℕ) (B : Fin (n + 1) → ClosedBall X) (A : Fin n → ClosedBall X) :
    IsLegalBobPrefix α β n B A = (IsPosBall (B 0) ∧
      (∀ k, IsLegalMove α (B k.castSucc) (A k)) ∧ (∀ k, IsLegalMove β (A k) (B k.succ))) := rfl

@[simp, grind =] theorem isLegalBobPrefix_iff (n : ℕ) (B : Fin (n + 1) → ClosedBall X)
    (A : Fin n → ClosedBall X) : IsLegalBobPrefix α β n B A ↔ IsPosBall (B 0) ∧
      (∀ k, IsLegalMove α (B k.castSucc) (A k)) ∧ (∀ k, IsLegalMove β (A k) (B k.succ)) := .rfl

/-- Legality of a finite prefix `(B 0, A 0, ..., B (n - 1), A (n - 1))` ending with Alice. -/
@[expose] def IsLegalAlicePrefix (n : ℕ) (B A : Fin n → ClosedBall X) : Prop :=
  (∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩)) ∧
    (∀ k : Fin n, IsLegalMove α (B k) (A k)) ∧
    (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove β (A k) (B ⟨k.val + 1, hk⟩))

theorem isLegalAlicePrefix_def (n : ℕ) (B A : Fin n → ClosedBall X) :
    IsLegalAlicePrefix α β n B A = ((∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩)) ∧
      (∀ k, IsLegalMove α (B k) (A k)) ∧
      (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove β (A k) (B ⟨k.val + 1, hk⟩))) := rfl

@[simp, grind =] theorem isLegalAlicePrefix_iff (n : ℕ) (B A : Fin n → ClosedBall X) :
    IsLegalAlicePrefix α β n B A ↔ (∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩)) ∧
      (∀ k, IsLegalMove α (B k) (A k)) ∧
      (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove β (A k) (B ⟨k.val + 1, hk⟩)) := .rfl

/-- Legality of an infinite play `(B, A)` in Schmidt's `(α, β)`-game on `X`. -/
@[expose] def IsLegalPlay (B A : ℕ → ClosedBall X) : Prop :=
  IsPosBall (B 0) ∧ (∀ n, IsLegalMove α (B n) (A n)) ∧ (∀ n, IsLegalMove β (A n) (B (n + 1)))

theorem isLegalPlay_def (B A : ℕ → ClosedBall X) :
    IsLegalPlay α β B A = (IsPosBall (B 0) ∧ (∀ n, IsLegalMove α (B n) (A n)) ∧
      (∀ n, IsLegalMove β (A n) (B (n + 1)))) := rfl

@[simp, grind =] theorem isLegalPlay_iff (B A : ℕ → ClosedBall X) :
    IsLegalPlay α β B A ↔ IsPosBall (B 0) ∧ (∀ n, IsLegalMove α (B n) (A n)) ∧
      (∀ n, IsLegalMove β (A n) (B (n + 1))) := .rfl

/-- Alice strategy `τ` is legal for `(α, β)` if it answers every legal Bob prefix legally. -/
@[expose] def IsLegalAliceStrategy (τ : AliceStrategy X) : Prop :=
  ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall X),
    IsLegalBobPrefix α β n B (prefixAlice τ B) → IsLegalMove α (B (Fin.last n)) (τ n B)

theorem isLegalAliceStrategy_def (τ : AliceStrategy X) : IsLegalAliceStrategy α β τ =
    (∀ n B, IsLegalBobPrefix α β n B (prefixAlice τ B) →
      IsLegalMove α (B (Fin.last n)) (τ n B)) := rfl

@[simp, grind =] theorem isLegalAliceStrategy_iff (τ : AliceStrategy X) :
    IsLegalAliceStrategy α β τ ↔ ∀ n B, IsLegalBobPrefix α β n B (prefixAlice τ B) →
      IsLegalMove α (B (Fin.last n)) (τ n B) := .rfl

/-- Bob strategy `σ` is legal for `(α, β)` if its start is a positive ball and every subsequent
move is a legal `β`-move. -/
@[expose] def IsLegalBobStrategy (σ : BobStrategy X) : Prop :=
  IsPosBall (σ 0 Fin.elim0) ∧
    ∀ (n : ℕ) (A : Fin (n + 1) → ClosedBall X),
      IsLegalAlicePrefix α β (n + 1) (prefixBob σ A) A →
        IsLegalMove β (A (Fin.last n)) (σ (n + 1) A)

theorem isLegalBobStrategy_def (σ : BobStrategy X) : IsLegalBobStrategy α β σ =
    (IsPosBall (σ 0 Fin.elim0) ∧ ∀ n A, IsLegalAlicePrefix α β (n + 1) (prefixBob σ A) A →
      IsLegalMove β (A (Fin.last n)) (σ (n + 1) A)) := rfl

@[simp, grind =] theorem isLegalBobStrategy_iff (σ : BobStrategy X) :
    IsLegalBobStrategy α β σ ↔ IsPosBall (σ 0 Fin.elim0) ∧ ∀ n A,
      IsLegalAlicePrefix α β (n + 1) (prefixBob σ A) A →
        IsLegalMove β (A (Fin.last n)) (σ (n + 1) A) := .rfl

end LegalityDefs

section LegalityOnDefs
variable {X : Type*} [MetricSpace X] (K : Set X) (α β : ℝ)

/-- Legality of a finite prefix `(B 0, A 0, ..., A (n - 1), B n)` on `K ⊆ X` ending with Bob's
move `B n`. -/
@[expose] def IsLegalBobPrefixOn (n : ℕ) (B : Fin (n + 1) → ClosedBall X)
    (A : Fin n → ClosedBall X) : Prop :=
  IsPosBall (B 0) ∧ (B 0).center ∈ K ∧ (∀ k : Fin n, IsLegalMoveOn K α (B k.castSucc) (A k)) ∧
    (∀ k : Fin n, IsLegalMoveOn K β (A k) (B k.succ))

theorem isLegalBobPrefixOn_def (n : ℕ) (B : Fin (n + 1) → ClosedBall X)
    (A : Fin n → ClosedBall X) : IsLegalBobPrefixOn K α β n B A =
      (IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
        (∀ k, IsLegalMoveOn K α (B k.castSucc) (A k)) ∧
        (∀ k, IsLegalMoveOn K β (A k) (B k.succ))) := rfl

@[simp, grind =] theorem isLegalBobPrefixOn_iff (n : ℕ) (B : Fin (n + 1) → ClosedBall X)
    (A : Fin n → ClosedBall X) : IsLegalBobPrefixOn K α β n B A ↔
      IsPosBall (B 0) ∧ (B 0).center ∈ K ∧ (∀ k, IsLegalMoveOn K α (B k.castSucc) (A k)) ∧
        (∀ k, IsLegalMoveOn K β (A k) (B k.succ)) := .rfl

/-- Legality of a finite prefix `(B 0, A 0, ..., B (n - 1), A (n - 1))` on `K ⊆ X` ending with
Alice. -/
@[expose] def IsLegalAlicePrefixOn (n : ℕ) (B A : Fin n → ClosedBall X) : Prop :=
  (∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩) ∧ (B ⟨0, h0⟩).center ∈ K) ∧
    (∀ k : Fin n, IsLegalMoveOn K α (B k) (A k)) ∧
    (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMoveOn K β (A k) (B ⟨k.val + 1, hk⟩))

theorem isLegalAlicePrefixOn_def (n : ℕ) (B A : Fin n → ClosedBall X) :
    IsLegalAlicePrefixOn K α β n B A =
      ((∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩) ∧ (B ⟨0, h0⟩).center ∈ K) ∧
        (∀ k, IsLegalMoveOn K α (B k) (A k)) ∧
        (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMoveOn K β (A k) (B ⟨k.val + 1, hk⟩))) := rfl

@[simp, grind =] theorem isLegalAlicePrefixOn_iff (n : ℕ) (B A : Fin n → ClosedBall X) :
    IsLegalAlicePrefixOn K α β n B A ↔
      (∀ h0 : 0 < n, IsPosBall (B ⟨0, h0⟩) ∧ (B ⟨0, h0⟩).center ∈ K) ∧
        (∀ k, IsLegalMoveOn K α (B k) (A k)) ∧
        (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMoveOn K β (A k) (B ⟨k.val + 1, hk⟩)) := .rfl

/-- Legality of an infinite play `(B, A)` in Schmidt's `(α, β)`-game on `K ⊆ X`. -/
@[expose] def IsLegalPlayOn (B A : ℕ → ClosedBall X) : Prop :=
  IsPosBall (B 0) ∧ (B 0).center ∈ K ∧ (∀ n, IsLegalMoveOn K α (B n) (A n)) ∧
    (∀ n, IsLegalMoveOn K β (A n) (B (n + 1)))

theorem isLegalPlayOn_def (B A : ℕ → ClosedBall X) :
    IsLegalPlayOn K α β B A = (IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
      (∀ n, IsLegalMoveOn K α (B n) (A n)) ∧ (∀ n, IsLegalMoveOn K β (A n) (B (n + 1)))) := rfl

@[simp, grind =] theorem isLegalPlayOn_iff (B A : ℕ → ClosedBall X) :
    IsLegalPlayOn K α β B A ↔ IsPosBall (B 0) ∧ (B 0).center ∈ K ∧
      (∀ n, IsLegalMoveOn K α (B n) (A n)) ∧ (∀ n, IsLegalMoveOn K β (A n) (B (n + 1))) := .rfl

/-- Alice strategy `τ` is legal for `(K, α, β)` if it answers every legal Bob prefix legally. -/
@[expose] def IsLegalAliceStrategyOn (τ : AliceStrategy X) : Prop :=
  ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall X),
    IsLegalBobPrefixOn K α β n B (prefixAlice τ B) → IsLegalMoveOn K α (B (Fin.last n)) (τ n B)

theorem isLegalAliceStrategyOn_def (τ : AliceStrategy X) : IsLegalAliceStrategyOn K α β τ =
    (∀ n B, IsLegalBobPrefixOn K α β n B (prefixAlice τ B) →
      IsLegalMoveOn K α (B (Fin.last n)) (τ n B)) := rfl

@[simp, grind =] theorem isLegalAliceStrategyOn_iff (τ : AliceStrategy X) :
    IsLegalAliceStrategyOn K α β τ ↔ ∀ n B, IsLegalBobPrefixOn K α β n B (prefixAlice τ B) →
      IsLegalMoveOn K α (B (Fin.last n)) (τ n B) := .rfl

/-- Bob strategy `σ` is legal for `(K, α, β)` if its start is a positive ball centered in `K`
and every subsequent move is a legal `β`-move on `K`. -/
@[expose] def IsLegalBobStrategyOn (σ : BobStrategy X) : Prop :=
  IsPosBall (σ 0 Fin.elim0) ∧ (σ 0 Fin.elim0).center ∈ K ∧
    ∀ (n : ℕ) (A : Fin (n + 1) → ClosedBall X),
      IsLegalAlicePrefixOn K α β (n + 1) (prefixBob σ A) A →
        IsLegalMoveOn K β (A (Fin.last n)) (σ (n + 1) A)

theorem isLegalBobStrategyOn_def (σ : BobStrategy X) : IsLegalBobStrategyOn K α β σ =
    (IsPosBall (σ 0 Fin.elim0) ∧ (σ 0 Fin.elim0).center ∈ K ∧ ∀ n A,
      IsLegalAlicePrefixOn K α β (n + 1) (prefixBob σ A) A →
        IsLegalMoveOn K β (A (Fin.last n)) (σ (n + 1) A)) := rfl

@[simp, grind =] theorem isLegalBobStrategyOn_iff (σ : BobStrategy X) :
    IsLegalBobStrategyOn K α β σ ↔ IsPosBall (σ 0 Fin.elim0) ∧ (σ 0 Fin.elim0).center ∈ K ∧
      ∀ n A, IsLegalAlicePrefixOn K α β (n + 1) (prefixBob σ A) A →
        IsLegalMoveOn K β (A (Fin.last n)) (σ (n + 1) A) := .rfl

variable {K α β}

/-- Forgetting center membership in `K` turns `IsLegalPlayOn` into `IsLegalPlay`. -/
theorem IsLegalPlayOn.isLegalPlay {B A : ℕ → ClosedBall X} (h : IsLegalPlayOn K α β B A) :
    IsLegalPlay α β B A :=
  ⟨h.1, fun n ↦ (h.2.2.1 n).isLegalMove, fun n ↦ (h.2.2.2 n).isLegalMove⟩

/-- On `Set.univ`, `IsLegalBobPrefixOn` is equivalent to `IsLegalBobPrefix`. -/
theorem isLegalBobPrefixOn_univ_iff {n : ℕ} {B : Fin (n + 1) → ClosedBall X}
    {A : Fin n → ClosedBall X} :
    IsLegalBobPrefixOn Set.univ α β n B A ↔ IsLegalBobPrefix α β n B A := by
  simp only [isLegalBobPrefixOn_iff, isLegalBobPrefix_iff, isLegalMoveOn_univ_iff, Set.mem_univ,
    true_and]

/-- On `Set.univ`, `IsLegalAlicePrefixOn` is equivalent to `IsLegalAlicePrefix`. -/
theorem isLegalAlicePrefixOn_univ_iff {n : ℕ} {B A : Fin n → ClosedBall X} :
    IsLegalAlicePrefixOn Set.univ α β n B A ↔ IsLegalAlicePrefix α β n B A := by
  simp only [isLegalAlicePrefixOn_iff, isLegalAlicePrefix_iff, isLegalMoveOn_univ_iff,
    Set.mem_univ, and_true]

/-- On `Set.univ`, `IsLegalPlayOn` is equivalent to `IsLegalPlay`. -/
theorem isLegalPlayOn_univ_iff {B A : ℕ → ClosedBall X} :
    IsLegalPlayOn Set.univ α β B A ↔ IsLegalPlay α β B A := by
  simp only [isLegalPlayOn_iff, isLegalPlay_iff, isLegalMoveOn_univ_iff, Set.mem_univ, true_and]

/-- On `Set.univ`, `IsLegalAliceStrategyOn` is equivalent to `IsLegalAliceStrategy`. -/
theorem isLegalAliceStrategyOn_univ_iff {τ : AliceStrategy X} :
    IsLegalAliceStrategyOn Set.univ α β τ ↔ IsLegalAliceStrategy α β τ := by
  simp only [isLegalAliceStrategyOn_iff, isLegalAliceStrategy_iff, isLegalBobPrefixOn_univ_iff,
    isLegalMoveOn_univ_iff]

/-- On `Set.univ`, `IsLegalBobStrategyOn` is equivalent to `IsLegalBobStrategy`. -/
theorem isLegalBobStrategyOn_univ_iff {σ : BobStrategy X} :
    IsLegalBobStrategyOn Set.univ α β σ ↔ IsLegalBobStrategy α β σ := by
  simp only [isLegalBobStrategyOn_iff, isLegalBobStrategy_iff, isLegalAlicePrefixOn_univ_iff,
    isLegalMoveOn_univ_iff, Set.mem_univ, true_and]

end LegalityOnDefs

/-- The joint play of a legal Bob strategy `σ` and a legal Alice strategy `τ` on `K` is a legal
play on `K`. -/
theorem isLegalPlayOn_playStrategies {X : Type*} [MetricSpace X] {K : Set X} {α β : ℝ}
    {σ : BobStrategy X} {τ : AliceStrategy X}
    (hσ : IsLegalBobStrategyOn K α β σ) (hτ : IsLegalAliceStrategyOn K α β τ) :
    IsLegalPlayOn K α β (fun n ↦ (playStrategies σ τ n).1) (fun n ↦ (playStrategies σ τ n).2) := by
  set B := fun n ↦ (playStrategies σ τ n).1; set A := fun n ↦ (playStrategies σ τ n).2
  have hB0_pos : IsPosBall (B 0) := by dsimp [B]; rw [playStrategies_zero_fst]; exact hσ.1
  have hB0_mem : (B 0).center ∈ K := by dsimp [B]; rw [playStrategies_zero_fst]; exact hσ.2.1
  have hstep : ∀ n : ℕ, (∀ k ≤ n, IsLegalMoveOn K α (B k) (A k)) ∧
      (∀ k < n, IsLegalMoveOn K β (A k) (B (k + 1))) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      simpa [A, B, playStrategies_snd_eq_playAlice] using hτ 0 (fun i ↦ B i.val)
        ⟨by simpa only [Fin.val_zero] using hB0_pos, by simpa only [Fin.val_zero] using hB0_mem,
          fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
    | succ n ih =>
      have hprefB : prefixBob σ (fun i : Fin (n + 1) ↦ A i.val) = fun i ↦ B i.val :=
        funext fun i ↦ by
          simpa [B, A, prefixBob_apply, playBob_apply] using
            (playStrategies_fst_eq_playBob σ τ i.val).symm
      have hBn1 : IsLegalMoveOn K β (A n) (B (n + 1)) := by
        simpa [B, A, playStrategies_fst_eq_playBob] using hσ.2.2 n (fun i ↦ A i.val)
          (hprefB ▸ ⟨fun _ ↦ ⟨hB0_pos, hB0_mem⟩, fun k ↦ ih.1 k.val (Nat.lt_succ_iff.mp k.isLt),
            fun k hk ↦ ih.2 k.val (Nat.lt_of_succ_lt_succ hk)⟩)
      have hB_lt : ∀ k < n + 1, IsLegalMoveOn K β (A k) (B (k + 1)) := fun k hk ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (ih.2 k) (fun h ↦ h ▸ hBn1)
      have hprefA : prefixAlice τ (fun i : Fin (n + 2) ↦ B i.val) = fun i ↦ A i.val :=
        funext fun i ↦ by
          simpa [A, B, prefixAlice_apply, playAlice_apply] using
            (playStrategies_snd_eq_playAlice σ τ i.val).symm
      have hAn1 : IsLegalMoveOn K α (B (n + 1)) (A (n + 1)) := by
        simpa [A, B, playStrategies_snd_eq_playAlice] using hτ (n + 1) (fun i ↦ B i.val)
          (hprefA ▸ ⟨by simpa only [Fin.val_zero] using hB0_pos,
            by simpa only [Fin.val_zero] using hB0_mem,
            fun k ↦ ih.1 k.val (Nat.lt_succ_iff.mp k.isLt), fun k ↦ hB_lt k.val k.isLt⟩)
      exact ⟨fun k hk ↦ (Nat.eq_or_lt_of_le hk).elim (fun h ↦ h ▸ hAn1)
        (fun h ↦ ih.1 k (Nat.lt_succ_iff.mp h)), hB_lt⟩
  exact ⟨hB0_pos, hB0_mem, fun n ↦ (hstep n).1 n le_rfl,
    fun n ↦ (hstep (n + 1)).2 n (Nat.lt_succ_self n)⟩

/-- The joint play of a legal Bob strategy `σ` and a legal Alice strategy `τ` is a legal play. -/
theorem isLegalPlay_playStrategies {X : Type*} [MetricSpace X] {α β : ℝ}
    {σ : BobStrategy X} {τ : AliceStrategy X}
    (hσ : IsLegalBobStrategy α β σ) (hτ : IsLegalAliceStrategy α β τ) :
    IsLegalPlay α β (fun n ↦ (playStrategies σ τ n).1) (fun n ↦ (playStrategies σ τ n).2) :=
  (isLegalPlayOn_playStrategies (isLegalBobStrategyOn_univ_iff.mpr hσ)
    (isLegalAliceStrategyOn_univ_iff.mpr hτ)).isLegalPlay

/-! ### Properties of legal plays and Cantor intersection in complete metric spaces -/

section LegalPlayProps
variable {X : Type*} [MetricSpace X] {α β : ℝ} {B A : ℕ → ClosedBall X}

/-- Every Bob ball in a legal play has positive radius. -/
theorem IsLegalPlay.isPosBall_bob (h : IsLegalPlay α β B A) : ∀ n, IsPosBall (B n)
  | 0 => h.1 | n + 1 => (h.2.2 n).1

/-- Every Alice ball in a legal play has positive radius. -/
theorem IsLegalPlay.isPosBall_alice (h : IsLegalPlay α β B A) (n : ℕ) : IsPosBall (A n) :=
  (h.2.1 n).1

/-- Any legal play forces `0 < α`. -/
theorem IsLegalPlay.alpha_pos (h : IsLegalPlay α β B A) : 0 < α :=
  pos_of_mul_pos_left ((h.2.1 0).2.2 ▸ (h.2.1 0).1) h.1.radius_nonneg

/-- Any legal play forces `0 < β`. -/
theorem IsLegalPlay.beta_pos (h : IsLegalPlay α β B A) : 0 < β :=
  pos_of_mul_pos_left ((h.2.2 0).2.2 ▸ (h.2.2 0).1) (h.2.1 0).1.radius_nonneg

/-- Exact geometric formula for the radius of Bob's `n`-th ball in a legal play. -/
theorem IsLegalPlay.radius_bob (h : IsLegalPlay α β B A) :
    ∀ n, (B n).radius = (α * β) ^ n * (B 0).radius
  | 0 => by simp
  | n + 1 => by rw [(h.2.2 n).2.2, (h.2.1 n).2.2, h.radius_bob n, pow_succ]; ring

/-- Exact geometric formula for the radius of Alice's `n`-th ball in a legal play. -/
theorem IsLegalPlay.radius_alice (h : IsLegalPlay α β B A) (n : ℕ) :
    (A n).radius = α * (α * β) ^ n * (B 0).radius := by rw [(h.2.1 n).2.2, h.radius_bob n]; ring

/-- Bob's balls form a decreasing nested sequence. -/
theorem IsLegalPlay.antitone_bob (h : IsLegalPlay α β B A) : Antitone (fun n ↦ (B n).toSet) :=
  antitone_nat_of_succ_le fun n ↦ (h.2.2 n).2.1.trans (h.2.1 n).2.1

/-- Alice's balls form a decreasing nested sequence. -/
theorem IsLegalPlay.antitone_alice (h : IsLegalPlay α β B A) : Antitone (fun n ↦ (A n).toSet) :=
  antitone_nat_of_succ_le fun n ↦ (h.2.1 (n + 1)).2.1.trans (h.2.2 n).2.1

/-- Alice's and Bob's balls share the exact same countable intersection. -/
theorem IsLegalPlay.iInter_alice_eq_iInter_bob (h : IsLegalPlay α β B A) :
    (⋂ n, (A n).toSet) = ⋂ n, (B n).toSet :=
  Set.Subset.antisymm (Set.iInter_mono fun n ↦ (h.2.1 n).2.1) (Set.subset_iInter fun n ↦
    (Set.iInter_subset (fun k ↦ (B k).toSet) (n + 1)).trans (h.2.2 n).2.1)

/-- In a complete metric space, whenever `α * β < 1`, the intersection of a legal play is
nonempty. -/
theorem IsLegalPlay.nonempty_iInter [CompleteSpace X] (hαβ : α * β < 1)
    (h : IsLegalPlay α β B A) : (⋂ n, (B n).toSet).Nonempty := by
  have htend : Tendsto (fun n : ℕ ↦ 2 * ((α * β) ^ n * (B 0).radius)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg h.alpha_pos.le h.beta_pos.le) hαβ).mul_const (B 0).radius).const_mul 2
  have hcauchy : CauchySeq (fun n ↦ (B n).center) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hp_mem : (B p).center ∈ (B N).toSet :=
      h.antitone_bob hp (ClosedBall.center_mem_toSet (h.isPosBall_bob p).radius_nonneg)
    have hq_mem : (B q).center ∈ (B N).toSet :=
      h.antitone_bob hq (ClosedBall.center_mem_toSet (h.isPosBall_bob q).radius_nonneg)
    rw [ClosedBall.mem_toSet_iff, h.radius_bob N] at hp_mem hq_mem
    have htri := dist_triangle (B p).center (B N).center (B q).center
    rw [dist_comm (B N).center (B q).center] at htri; linarith
  obtain ⟨x, hx⟩ := CompleteSpace.complete hcauchy
  refine ⟨x, Set.mem_iInter.mpr fun n ↦ (B n).isClosed_toSet.mem_of_tendsto hx ?_⟩
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  exact h.antitone_bob hm (ClosedBall.center_mem_toSet (h.isPosBall_bob m).radius_nonneg)

/-- On a proper metric space, the intersection of a legal play is nonempty even without
`α * β < 1`. -/
theorem IsLegalPlay.nonempty_iInter_of_properSpace [ProperSpace X] (h : IsLegalPlay α β B A) :
    (⋂ n, (B n).toSet).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n ↦ (B n).toSet)
    (fun n ↦ (h.2.2 n).2.1.trans (h.2.1 n).2.1)
    (fun n ↦ (h.isPosBall_bob n).nonempty_toSet)
    (B 0).isCompact_toSet (fun n ↦ (B n).isClosed_toSet)
end LegalPlayProps

/-- When `α * β < 1` on a complete metric space, every legal play determines a unique point in
`⋂ n, (B n).toSet`. -/
theorem existsUnique_mem_iInter_of_isLegalPlay {X : Type*} [MetricSpace X] [CompleteSpace X]
    {α β : ℝ} {B A : ℕ → ClosedBall X} (hαβ : α * β < 1) (hplay : IsLegalPlay α β B A) :
    ∃! x : X, x ∈ ⋂ n, (B n).toSet := by
  obtain ⟨x, hx⟩ := hplay.nonempty_iInter hαβ; refine ⟨x, hx, fun y hy ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ 2 * ((α * β) ^ n * (B 0).radius)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hplay.alpha_pos.le hplay.beta_pos.le) hαβ).mul_const (B 0).radius).const_mul 2
  have hdist : ∀ n, dist y x ≤ 2 * ((α * β) ^ n * (B 0).radius) := fun n ↦ by
    have hxn := ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hx n)
    have hyn := ClosedBall.mem_toSet_iff.mp (Set.mem_iInter.mp hy n)
    have htri := dist_triangle y (B n).center x
    rw [dist_comm (B n).center x] at htri; rw [← hplay.radius_bob n]; linarith
  exact dist_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdist) dist_nonneg)

section LimitPoint
variable {X : Type*} [MetricSpace X] [CompleteSpace X] {α β : ℝ} {B A : ℕ → ClosedBall X}
  (hplay : IsLegalPlay α β B A) (hαβ : α * β < 1)

/-- The unique limit point of a legal play when `α * β < 1`. -/
@[expose] noncomputable def IsLegalPlay.limitPoint : X :=
  (existsUnique_mem_iInter_of_isLegalPlay hαβ hplay).choose

theorem IsLegalPlay.limitPoint_def :
    hplay.limitPoint hαβ = (existsUnique_mem_iInter_of_isLegalPlay hαβ hplay).choose := rfl

/-- The limit point belongs to `⋂ n, (B n).toSet`. -/
theorem IsLegalPlay.limitPoint_mem_iInter_bob : hplay.limitPoint hαβ ∈ ⋂ n, (B n).toSet :=
  (existsUnique_mem_iInter_of_isLegalPlay hαβ hplay).choose_spec.1

/-- The limit point belongs to every Bob ball `B n`. -/
theorem IsLegalPlay.limitPoint_mem_bob (n : ℕ) : hplay.limitPoint hαβ ∈ (B n).toSet :=
  Set.mem_iInter.mp (hplay.limitPoint_mem_iInter_bob hαβ) n

/-- The limit point belongs to every Alice ball `A n`. -/
theorem IsLegalPlay.limitPoint_mem_alice (n : ℕ) : hplay.limitPoint hαβ ∈ (A n).toSet :=
  Set.mem_iInter.mp (hplay.iInter_alice_eq_iInter_bob ▸ hplay.limitPoint_mem_iInter_bob hαβ) n

/-- Uniqueness of the limit point: any element of `⋂ n, (B n).toSet` equals `limitPoint`. -/
theorem IsLegalPlay.limitPoint_unique {x : X} (hx : x ∈ ⋂ n, (B n).toSet) :
    x = hplay.limitPoint hαβ :=
  (existsUnique_mem_iInter_of_isLegalPlay hαβ hplay).choose_spec.2 x hx

/-- The intersection of Bob's balls equals `{limitPoint}`. -/
theorem IsLegalPlay.iInter_bob_eq_singleton : (⋂ n, (B n).toSet) = {hplay.limitPoint hαβ} := by
  ext x; exact ⟨hplay.limitPoint_unique hαβ, fun hx ↦ hx ▸ hplay.limitPoint_mem_iInter_bob hαβ⟩

/-- The intersection of Alice's balls equals `{limitPoint}`. -/
theorem IsLegalPlay.iInter_alice_eq_singleton : (⋂ n, (A n).toSet) = {hplay.limitPoint hαβ} := by
  rw [hplay.iInter_alice_eq_iInter_bob, hplay.iInter_bob_eq_singleton hαβ]
end LimitPoint

section LegalPlayOnProps
variable {X : Type*} [MetricSpace X] {K : Set X} {α β : ℝ} {B A : ℕ → ClosedBall X}

/-- Every Bob ball in a legal play on `K` has positive radius. -/
theorem IsLegalPlayOn.isPosBall_bob (h : IsLegalPlayOn K α β B A) : ∀ n, IsPosBall (B n) :=
  h.isLegalPlay.isPosBall_bob

/-- Every Alice ball in a legal play on `K` has positive radius. -/
theorem IsLegalPlayOn.isPosBall_alice (h : IsLegalPlayOn K α β B A) (n : ℕ) : IsPosBall (A n) :=
  h.isLegalPlay.isPosBall_alice n

/-- Every Bob ball in a legal play on `K` is centered in `K`. -/
theorem IsLegalPlayOn.center_bob_mem (h : IsLegalPlayOn K α β B A) : ∀ n, (B n).center ∈ K
  | 0 => h.2.1 | n + 1 => (h.2.2.2 n).2.1

/-- Every Alice ball in a legal play on `K` is centered in `K`. -/
theorem IsLegalPlayOn.center_alice_mem (h : IsLegalPlayOn K α β B A) (n : ℕ) :
    (A n).center ∈ K := (h.2.2.1 n).2.1

/-- Any legal play on `K` forces `0 < α`. -/
theorem IsLegalPlayOn.alpha_pos (h : IsLegalPlayOn K α β B A) : 0 < α := h.isLegalPlay.alpha_pos

/-- Any legal play on `K` forces `0 < β`. -/
theorem IsLegalPlayOn.beta_pos (h : IsLegalPlayOn K α β B A) : 0 < β := h.isLegalPlay.beta_pos

/-- Exact geometric formula for the radius of Bob's `n`-th ball in a legal play on `K`. -/
theorem IsLegalPlayOn.radius_bob (h : IsLegalPlayOn K α β B A) (n : ℕ) :
    (B n).radius = (α * β) ^ n * (B 0).radius := h.isLegalPlay.radius_bob n

/-- Exact geometric formula for the radius of Alice's `n`-th ball in a legal play on `K`. -/
theorem IsLegalPlayOn.radius_alice (h : IsLegalPlayOn K α β B A) (n : ℕ) :
    (A n).radius = α * (α * β) ^ n * (B 0).radius := h.isLegalPlay.radius_alice n

/-- Bob's balls in a legal play on `K` form a decreasing nested sequence. -/
theorem IsLegalPlayOn.antitone_bob (h : IsLegalPlayOn K α β B A) :
    Antitone (fun n ↦ (B n).toSet) := h.isLegalPlay.antitone_bob

/-- Alice's balls in a legal play on `K` form a decreasing nested sequence. -/
theorem IsLegalPlayOn.antitone_alice (h : IsLegalPlayOn K α β B A) :
    Antitone (fun n ↦ (A n).toSet) := h.isLegalPlay.antitone_alice

/-- Alice's and Bob's balls in a legal play on `K` share the same countable intersection. -/
theorem IsLegalPlayOn.iInter_alice_eq_iInter_bob (h : IsLegalPlayOn K α β B A) :
    (⋂ n, (A n).toSet) = ⋂ n, (B n).toSet := h.isLegalPlay.iInter_alice_eq_iInter_bob

/-- In a complete metric space, whenever `α * β < 1`, the intersection of a legal play on `K` is
nonempty. -/
theorem IsLegalPlayOn.nonempty_iInter [CompleteSpace X] (hαβ : α * β < 1)
    (h : IsLegalPlayOn K α β B A) : (⋂ n, (B n).toSet).Nonempty := h.isLegalPlay.nonempty_iInter hαβ

/-- On a proper metric space, the intersection of a legal play on `K` is nonempty. -/
theorem IsLegalPlayOn.nonempty_iInter_of_properSpace [ProperSpace X]
    (h : IsLegalPlayOn K α β B A) : (⋂ n, (B n).toSet).Nonempty :=
  h.isLegalPlay.nonempty_iInter_of_properSpace

end LegalPlayOnProps

/-- When `α * β < 1` on a complete metric space, every legal play on `K` determines a unique
point in `⋂ n, (B n).toSet`. -/
theorem existsUnique_mem_iInter_of_isLegalPlayOn {X : Type*} [MetricSpace X] [CompleteSpace X]
    {K : Set X} {α β : ℝ} {B A : ℕ → ClosedBall X} (hαβ : α * β < 1)
    (hplay : IsLegalPlayOn K α β B A) : ∃! x : X, x ∈ ⋂ n, (B n).toSet :=
  existsUnique_mem_iInter_of_isLegalPlay hαβ hplay.isLegalPlay

section LimitPointOn
variable {X : Type*} [MetricSpace X] [CompleteSpace X] {K : Set X} {α β : ℝ}
  {B A : ℕ → ClosedBall X} (hplay : IsLegalPlayOn K α β B A) (hαβ : α * β < 1)

/-- The unique limit point of a legal play on `K` when `α * β < 1`. -/
@[expose] noncomputable def IsLegalPlayOn.limitPoint : X := hplay.isLegalPlay.limitPoint hαβ

theorem IsLegalPlayOn.limitPoint_def :
    hplay.limitPoint hαβ = (existsUnique_mem_iInter_of_isLegalPlayOn hαβ hplay).choose := rfl

/-- The limit point belongs to `⋂ n, (B n).toSet`. -/
theorem IsLegalPlayOn.limitPoint_mem_iInter_bob : hplay.limitPoint hαβ ∈ ⋂ n, (B n).toSet :=
  hplay.isLegalPlay.limitPoint_mem_iInter_bob hαβ

/-- The limit point belongs to every Bob ball `B n`. -/
theorem IsLegalPlayOn.limitPoint_mem_bob (n : ℕ) : hplay.limitPoint hαβ ∈ (B n).toSet :=
  hplay.isLegalPlay.limitPoint_mem_bob hαβ n

/-- The limit point belongs to every Alice ball `A n`. -/
theorem IsLegalPlayOn.limitPoint_mem_alice (n : ℕ) : hplay.limitPoint hαβ ∈ (A n).toSet :=
  hplay.isLegalPlay.limitPoint_mem_alice hαβ n

/-- Uniqueness of the limit point: any element of `⋂ n, (B n).toSet` equals `limitPoint`. -/
theorem IsLegalPlayOn.limitPoint_unique {x : X} (hx : x ∈ ⋂ n, (B n).toSet) :
    x = hplay.limitPoint hαβ := hplay.isLegalPlay.limitPoint_unique hαβ hx

/-- The intersection of Bob's balls equals `{limitPoint}`. -/
theorem IsLegalPlayOn.iInter_bob_eq_singleton : (⋂ n, (B n).toSet) = {hplay.limitPoint hαβ} :=
  hplay.isLegalPlay.iInter_bob_eq_singleton hαβ

/-- The intersection of Alice's balls equals `{limitPoint}`. -/
theorem IsLegalPlayOn.iInter_alice_eq_singleton : (⋂ n, (A n).toSet) = {hplay.limitPoint hαβ} :=
  hplay.isLegalPlay.iInter_alice_eq_singleton hαβ

/-- When `K` is closed, the limit point of every legal play on `K` lies in `K`. -/
theorem IsLegalPlayOn.limitPoint_mem_of_isClosed (hK : IsClosed K) :
    hplay.limitPoint hαβ ∈ K := by
  have htend_rad : Tendsto (fun n : ℕ ↦ (α * β) ^ n * (B 0).radius) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hplay.alpha_pos.le hplay.beta_pos.le) hαβ).mul_const (B 0).radius
  have htend_dist : Tendsto (fun n ↦ dist (B n).center (hplay.limitPoint hαβ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by
      rw [dist_comm, ← hplay.radius_bob n]
      exact ClosedBall.mem_toSet_iff.mp (hplay.limitPoint_mem_bob hαβ n)) htend_rad
  exact hK.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.mpr htend_dist)
    (Eventually.of_forall hplay.center_bob_mem)

end LimitPointOn

/-! ### Winning predicates, density, and basic closure properties -/

section WinningDefs
variable {X : Type*} [MetricSpace X]

/-- Alice strategy `τ` is winning for `(α, β, S)` if it is legal and forces every legal play's
intersection to meet `S`. -/
@[expose] def IsWinningAliceStrategy (α β : ℝ) (S : Set X) (τ : AliceStrategy X) : Prop :=
  IsLegalAliceStrategy α β τ ∧
    ∀ B, IsLegalPlay α β B (playAlice τ B) → ((⋂ n, (B n).toSet) ∩ S).Nonempty

theorem isWinningAliceStrategy_def (α β : ℝ) (S : Set X) (τ : AliceStrategy X) :
    IsWinningAliceStrategy α β S τ = (IsLegalAliceStrategy α β τ ∧
      ∀ B, IsLegalPlay α β B (playAlice τ B) → ((⋂ n, (B n).toSet) ∩ S).Nonempty) := rfl

@[simp, grind =] theorem isWinningAliceStrategy_iff (α β : ℝ) (S : Set X) (τ : AliceStrategy X) :
    IsWinningAliceStrategy α β S τ ↔ IsLegalAliceStrategy α β τ ∧
      ∀ B, IsLegalPlay α β B (playAlice τ B) → ((⋂ n, (B n).toSet) ∩ S).Nonempty := .rfl

/-- `S` is `(α, β)`-winning in Schmidt's game on `X` if Alice has a winning strategy. -/
@[expose] def IsSchmidtWinning (α β : ℝ) (S : Set X) : Prop :=
  ∃ τ : AliceStrategy X, IsWinningAliceStrategy α β S τ

theorem isSchmidtWinning_def (α β : ℝ) (S : Set X) :
    IsSchmidtWinning α β S = ∃ τ : AliceStrategy X, IsWinningAliceStrategy α β S τ := rfl

@[simp, grind =] theorem isSchmidtWinning_iff (α β : ℝ) (S : Set X) :
    IsSchmidtWinning α β S ↔ ∃ τ : AliceStrategy X, IsWinningAliceStrategy α β S τ := .rfl

/-- `S` is `α`-winning in Schmidt's game on `X` if it is `(α, β)`-winning for every `β ∈ (0, 1)`. -/
@[expose] def IsAlphaWinning (α : ℝ) (S : Set X) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → IsSchmidtWinning α β S

theorem isAlphaWinning_def (α : ℝ) (S : Set X) :
    IsAlphaWinning α S = ∀ β : ℝ, 0 < β → β < 1 → IsSchmidtWinning α β S := rfl

@[simp, grind =] theorem isAlphaWinning_iff (α : ℝ) (S : Set X) :
    IsAlphaWinning α S ↔ ∀ β : ℝ, 0 < β → β < 1 → IsSchmidtWinning α β S := .rfl

/-- `S` is winning in Schmidt's game on `X` if it is `α`-winning for some `α ∈ (0, 1)`. -/
@[expose] def IsWinning (S : Set X) : Prop := ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinning α S

theorem isWinning_def (S : Set X) :
    IsWinning S = ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinning α S := rfl

@[simp, grind =] theorem isWinning_iff (S : Set X) :
    IsWinning S ↔ ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinning α S := .rfl

end WinningDefs

section WinningOnDefs
variable {X : Type*} [MetricSpace X] (K : Set X)

/-- Alice strategy `τ` is winning for `(K, α, β, E)` if it is legal on `K` and forces every legal
play's intersection into `E`. -/
@[expose] def IsWinningAliceStrategyOn (α β : ℝ) (E : Set X) (τ : AliceStrategy X) : Prop :=
  IsLegalAliceStrategyOn K α β τ ∧
    ∀ B, IsLegalPlayOn K α β B (playAlice τ B) → (⋂ n, (B n).toSet) ⊆ E

theorem isWinningAliceStrategyOn_def (α β : ℝ) (E : Set X) (τ : AliceStrategy X) :
    IsWinningAliceStrategyOn K α β E τ = (IsLegalAliceStrategyOn K α β τ ∧
      ∀ B, IsLegalPlayOn K α β B (playAlice τ B) → (⋂ n, (B n).toSet) ⊆ E) := rfl

@[simp, grind =] theorem isWinningAliceStrategyOn_iff (α β : ℝ) (E : Set X)
    (τ : AliceStrategy X) : IsWinningAliceStrategyOn K α β E τ ↔
      IsLegalAliceStrategyOn K α β τ ∧
        ∀ B, IsLegalPlayOn K α β B (playAlice τ B) → (⋂ n, (B n).toSet) ⊆ E := .rfl

/-- `E` is `(α, β)`-winning on `K` if Alice has a winning strategy for `(K, α, β, E)`. -/
@[expose] def IsSchmidtWinningOn (α β : ℝ) (E : Set X) : Prop :=
  ∃ τ : AliceStrategy X, IsWinningAliceStrategyOn K α β E τ

theorem isSchmidtWinningOn_def (α β : ℝ) (E : Set X) :
    IsSchmidtWinningOn K α β E = ∃ τ : AliceStrategy X, IsWinningAliceStrategyOn K α β E τ := rfl

@[simp, grind =] theorem isSchmidtWinningOn_iff (α β : ℝ) (E : Set X) :
    IsSchmidtWinningOn K α β E ↔
      ∃ τ : AliceStrategy X, IsWinningAliceStrategyOn K α β E τ := .rfl

/-- `E` is `α`-winning on `K` if it is `(α, β)`-winning on `K` for every `β ∈ (0, 1)`. -/
@[expose] def IsAlphaWinningOn (α : ℝ) (E : Set X) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → IsSchmidtWinningOn K α β E

theorem isAlphaWinningOn_def (α : ℝ) (E : Set X) :
    IsAlphaWinningOn K α E = ∀ β : ℝ, 0 < β → β < 1 → IsSchmidtWinningOn K α β E := rfl

@[simp, grind =] theorem isAlphaWinningOn_iff (α : ℝ) (E : Set X) :
    IsAlphaWinningOn K α E ↔ ∀ β : ℝ, 0 < β → β < 1 → IsSchmidtWinningOn K α β E := .rfl

/-- `E` is winning on `K` if it is `α`-winning on `K` for some `α ∈ (0, 1)`. -/
@[expose] def IsWinningOn (E : Set X) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinningOn K α E

theorem isWinningOn_def (E : Set X) :
    IsWinningOn K E = ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinningOn K α E := rfl

@[simp, grind =] theorem isWinningOn_iff (E : Set X) :
    IsWinningOn K E ↔ ∃ α : ℝ, 0 < α ∧ α < 1 ∧ IsAlphaWinningOn K α E := .rfl

end WinningOnDefs

section BasicWinningProps
variable {X : Type*} [MetricSpace X] {S T : Set X} {α β : ℝ}

/-- On a complete metric space with `α * β < 1`, `(⋂ n, (B n).toSet) ∩ S` is nonempty iff
`(⋂ n, (B n).toSet) ⊆ S`. -/
theorem IsLegalPlay.iInter_inter_nonempty_iff_subset [CompleteSpace X] {B A : ℕ → ClosedBall X}
    (hαβ : α * β < 1) (hplay : IsLegalPlay α β B A) :
    ((⋂ n, (B n).toSet) ∩ S).Nonempty ↔ (⋂ n, (B n).toSet) ⊆ S := by
  rw [hplay.iInter_bob_eq_singleton hαβ]; simp

/-- `(α, β)`-winning is upward-closed under set inclusion. -/
theorem IsSchmidtWinning.mono_set (hS : IsSchmidtWinning α β S) (hST : S ⊆ T) :
    IsSchmidtWinning α β T :=
  let ⟨τ, hleg, hwin⟩ := hS
  ⟨τ, hleg, fun B hplay ↦ let ⟨x, hxB, hxS⟩ := hwin B hplay; ⟨x, hxB, hST hxS⟩⟩

/-- `α`-winning is upward-closed under set inclusion. -/
theorem IsAlphaWinning.mono_set (hS : IsAlphaWinning α S) (hST : S ⊆ T) :
    IsAlphaWinning α T := fun β hβ0 hβ1 ↦ (hS β hβ0 hβ1).mono_set hST

/-- Winning is upward-closed under set inclusion. -/
theorem IsWinning.mono_set (hS : IsWinning S) (hST : S ⊆ T) : IsWinning T :=
  let ⟨α, hα0, hα1, h⟩ := hS; ⟨α, hα0, hα1, h.mono_set hST⟩

/-- On a complete metric space, `Set.univ` is `(α, β)`-winning for `0 < α ≤ 1` with `α * β < 1`. -/
theorem isSchmidtWinning_univ [CompleteSpace X] (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαβ : α * β < 1) :
    IsSchmidtWinning α β (Set.univ : Set X) := by
  refine ⟨fun n B ↦ ⟨(B (Fin.last n)).center, α * (B (Fin.last n)).radius⟩,
    fun n B hpre ↦ ?_, fun B hplay ↦ ?_⟩
  · cases n with
    | zero => exact isLegalMove_concentric hα0 hα1 hpre.1
    | succ m => exact isLegalMove_concentric hα0 hα1 (hpre.2.2 (Fin.last m)).1
  · obtain ⟨x, hx⟩ := hplay.nonempty_iInter hαβ
    exact ⟨x, hx, Set.mem_univ x⟩

/-- On a complete metric space, `Set.univ` is `α`-winning for `0 < α ≤ 1`. -/
theorem isAlphaWinning_univ [CompleteSpace X] (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsAlphaWinning α (Set.univ : Set X) := fun _ hβ0 hβ1 ↦
  isSchmidtWinning_univ hα0 hα1 ((mul_le_of_le_one_left hβ0.le hα1).trans_lt hβ1)

/-- On a complete metric space, `Set.univ` is winning. -/
theorem isWinning_univ [CompleteSpace X] : IsWinning (Set.univ : Set X) :=
  ⟨1 / 2, by norm_num, by norm_num, isAlphaWinning_univ (by norm_num) (by norm_num)⟩

private def concentricBob {X : Type*} (x₀ : X) (r₀ β : ℝ) : BobStrategy X
  | 0, _ => ⟨x₀, r₀⟩
  | m + 1, A => ⟨(A (Fin.last m)).center, β * (A (Fin.last m)).radius⟩

private lemma isLegalBobStrategy_concentricBob {X : Type*} [MetricSpace X] {α β r₀ : ℝ}
    (x₀ : X) (hr₀ : 0 < r₀) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsLegalBobStrategy α β (concentricBob x₀ r₀ β) :=
  ⟨hr₀, fun m _ hpre ↦ isLegalMove_concentric hβ0 hβ1 (hpre.2.1 (Fin.last m)).1⟩

private lemma isLegalBobStrategyOn_concentricBob {X : Type*} [MetricSpace X] {K : Set X}
    {α β r₀ : ℝ} {x₀ : X} (hx₀ : x₀ ∈ K) (hr₀ : 0 < r₀) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsLegalBobStrategyOn K α β (concentricBob x₀ r₀ β) :=
  ⟨hr₀, hx₀, fun m _ hpre ↦
    isLegalMoveOn_concentric hβ0 hβ1 (hpre.2.1 (Fin.last m)).1 (hpre.2.1 (Fin.last m)).2.1⟩

/-- On any nonempty metric space, `∅` is never `(α, β)`-winning when `0 < β ≤ 1`. -/
theorem not_isSchmidtWinning_empty [Nonempty X] (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ¬ IsSchmidtWinning α β (∅ : Set X) := by
  rintro ⟨τ, hleg, hwin⟩; obtain ⟨x₀⟩ := ‹Nonempty X›
  have hplay := isLegalPlay_playStrategies (isLegalBobStrategy_concentricBob x₀ one_pos hβ0 hβ1)
    hleg
  have hAeq : (fun n ↦ (playStrategies (concentricBob x₀ 1 β) τ n).2) =
      playAlice τ (fun n ↦ (playStrategies (concentricBob x₀ 1 β) τ n).1) :=
    funext fun n ↦ playStrategies_snd_eq_playAlice _ τ n
  obtain ⟨_, _, hx⟩ := hwin _ (hAeq ▸ hplay); exact hx

/-- On any nonempty metric space, `∅` is never `α`-winning. -/
theorem not_isAlphaWinning_empty [Nonempty X] : ¬ IsAlphaWinning α (∅ : Set X) :=
  fun h ↦ not_isSchmidtWinning_empty (by norm_num) (by norm_num)
    (h (1 / 2) (by norm_num) (by norm_num))

/-- On any nonempty metric space, `∅` is never winning. -/
theorem not_isWinning_empty [Nonempty X] : ¬ IsWinning (∅ : Set X) :=
  fun ⟨_, _, _, h⟩ ↦ not_isAlphaWinning_empty h

/-- **Density**: if `S` is `(α, β)`-winning with `0 < β ≤ 1`, then `S` meets
every nonempty open set in `X`, hence `S` is dense in `X`. -/
theorem IsSchmidtWinning.dense (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hS : IsSchmidtWinning α β S) :
    Dense S := by
  rw [Metric.dense_iff]; intro x r hr; obtain ⟨τ, hleg, hwin⟩ := hS
  let σ := concentricBob x (r / 2) β
  have hplay := isLegalPlay_playStrategies
    (isLegalBobStrategy_concentricBob x (half_pos hr) hβ0 hβ1) hleg
  have hAeq : (fun n ↦ (playStrategies σ τ n).2) =
      playAlice τ (fun n ↦ (playStrategies σ τ n).1) :=
    funext fun n ↦ playStrategies_snd_eq_playAlice σ τ n
  obtain ⟨y, hyB, hyS⟩ := hwin _ (hAeq ▸ hplay)
  have hy0 : y ∈ (playStrategies σ τ 0).1.toSet := Set.mem_iInter.mp hyB 0
  rw [playStrategies_zero_fst] at hy0
  exact ⟨y, Metric.mem_ball.mpr (lt_of_le_of_lt (ClosedBall.mem_toSet_iff.mp hy0)
    (half_lt_self hr)), hyS⟩

/-- If `S` is `α`-winning in Schmidt's game, then `S` is dense in `X`. -/
theorem IsAlphaWinning.dense (hS : IsAlphaWinning α S) : Dense S :=
  (hS (1 / 2) (by norm_num) (by norm_num)).dense (by norm_num) (by norm_num)

/-- If `S` is winning in Schmidt's game, then `S` is dense in `X`. -/
theorem IsWinning.dense (hS : IsWinning S) : Dense S :=
  let ⟨_, _, _, h⟩ := hS; h.dense

end BasicWinningProps

/-- Positive witness: on any complete metric space `X`, `Set.univ` is winning. -/
theorem exists_isWinning (X : Type*) [MetricSpace X] [CompleteSpace X] :
    ∃ S : Set X, IsWinning S := ⟨Set.univ, isWinning_univ⟩

/-- Negative witness: on any nonempty metric space `X`, `∅` is not winning. -/
theorem exists_not_isWinning (X : Type*) [MetricSpace X] [Nonempty X] :
    ∃ S : Set X, ¬ IsWinning S := ⟨∅, not_isWinning_empty⟩

section BasicWinningOnProps
variable {X : Type*} [MetricSpace X] {K E F : Set X} {α β : ℝ}

/-- `(α, β)`-winning on `K` is upward-closed under set inclusion. -/
theorem IsSchmidtWinningOn.mono_set (hE : IsSchmidtWinningOn K α β E) (hEF : E ⊆ F) :
    IsSchmidtWinningOn K α β F :=
  let ⟨τ, hleg, hwin⟩ := hE; ⟨τ, hleg, fun B hplay ↦ (hwin B hplay).trans hEF⟩

/-- `α`-winning on `K` is upward-closed under set inclusion. -/
theorem IsAlphaWinningOn.mono_set (hE : IsAlphaWinningOn K α E) (hEF : E ⊆ F) :
    IsAlphaWinningOn K α F := fun β hβ0 hβ1 ↦ (hE β hβ0 hβ1).mono_set hEF

/-- Winning on `K` is upward-closed under set inclusion. -/
theorem IsWinningOn.mono_set (hE : IsWinningOn K E) (hEF : E ⊆ F) : IsWinningOn K F :=
  let ⟨α, hα0, hα1, h⟩ := hE; ⟨α, hα0, hα1, h.mono_set hEF⟩

/-- The whole space `Set.univ` is `(α, β)`-winning on any `K` for `0 < α ≤ 1`. -/
theorem isSchmidtWinningOn_univ (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsSchmidtWinningOn K α β (Set.univ : Set X) := by
  refine ⟨fun n B ↦ ⟨(B (Fin.last n)).center, α * (B (Fin.last n)).radius⟩,
    fun n B hpre ↦ ?_, fun _ _ ↦ Set.subset_univ _⟩
  cases n with
  | zero => exact isLegalMoveOn_concentric hα0 hα1 hpre.1 hpre.2.1
  | succ m =>
    simpa only [Fin.succ_last] using isLegalMoveOn_concentric hα0 hα1
      (hpre.2.2.2 (Fin.last m)).1 (hpre.2.2.2 (Fin.last m)).2.1

/-- The whole space `Set.univ` is `α`-winning on any `K` for `0 < α ≤ 1`. -/
theorem isAlphaWinningOn_univ (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsAlphaWinningOn K α (Set.univ : Set X) := fun _ _ _ ↦ isSchmidtWinningOn_univ hα0 hα1

/-- The whole space `Set.univ` is winning on any `K`. -/
theorem isWinningOn_univ : IsWinningOn K (Set.univ : Set X) :=
  ⟨1 / 2, by norm_num, by norm_num, isAlphaWinningOn_univ (by norm_num) (by norm_num)⟩

private lemma empty_not_winningOn_of_nonempty {X : Type*} [MetricSpace X] {K : Set X} {α β : ℝ}
    (hK : K.Nonempty) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hwin : IsSchmidtWinningOn K α β (∅ : Set X))
    (hne : ∀ {B A : ℕ → ClosedBall X}, IsLegalPlayOn K α β B A → (⋂ n, (B n).toSet).Nonempty) :
    False := by
  obtain ⟨τ, hleg, hwin_τ⟩ := hwin; obtain ⟨x₀, hx₀⟩ := hK
  let σ := concentricBob x₀ 1 β
  have hplay := isLegalPlayOn_playStrategies
    (isLegalBobStrategyOn_concentricBob hx₀ one_pos hβ0 hβ1) hleg
  have hAeq : (fun n ↦ (playStrategies σ τ n).2) =
      playAlice τ (fun n ↦ (playStrategies σ τ n).1) :=
    funext fun n ↦ playStrategies_snd_eq_playAlice σ τ n
  obtain ⟨_, hx⟩ := hne hplay; exact hwin_τ _ (hAeq ▸ hplay) hx

/-- On a proper metric space, for any nonempty set `K`, the empty set is never `(α, β)`-winning
when `0 < β ≤ 1`. -/
theorem not_isSchmidtWinningOn_empty [ProperSpace X] (hK : K.Nonempty) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) : ¬ IsSchmidtWinningOn K α β (∅ : Set X) :=
  fun hwin ↦ empty_not_winningOn_of_nonempty hK hβ0 hβ1 hwin
    (fun hplay ↦ hplay.nonempty_iInter_of_properSpace)

/-- On a complete metric space, for any nonempty set `K`, the empty set is never `(α, β)`-winning
when `0 < β ≤ 1` and `α * β < 1`. -/
theorem not_isSchmidtWinningOn_empty_of_lt_one [CompleteSpace X] (hK : K.Nonempty) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hαβ : α * β < 1) : ¬ IsSchmidtWinningOn K α β (∅ : Set X) :=
  fun hwin ↦ empty_not_winningOn_of_nonempty hK hβ0 hβ1 hwin (fun hplay ↦ hplay.nonempty_iInter hαβ)

/-- On a proper metric space, for any nonempty set `K`, `∅` is never `α`-winning. -/
theorem not_isAlphaWinningOn_empty [ProperSpace X] (hK : K.Nonempty) :
    ¬ IsAlphaWinningOn K α (∅ : Set X) :=
  fun h ↦ not_isSchmidtWinningOn_empty hK (by norm_num) (by norm_num)
    (h (1 / 2) (by norm_num) (by norm_num))

/-- On a complete metric space, for any nonempty set `K`, `∅` is never `α`-winning. -/
theorem not_isAlphaWinningOn_empty_of_completeSpace [CompleteSpace X] (hK : K.Nonempty) :
    ¬ IsAlphaWinningOn K α (∅ : Set X) := fun h ↦ by
  let β : ℝ := min (1 / 2) (1 / (2 * max α 1))
  have hmax : (1 : ℝ) ≤ max α 1 := le_max_right _ _
  have hβ0 : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ1 : β < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hαβ : α * β < 1 := by
    by_cases hα0 : α ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hα0 hβ0.le).trans_lt one_pos
    · have h1 : α * β ≤ α * (1 / (2 * max α 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (not_le.mp hα0).le
      have h2 := mul_le_mul_of_nonneg_right (le_max_left α 1)
        (by positivity : 0 ≤ 1 / (2 * max α 1))
      have h3 : max α 1 * (1 / (2 * max α 1)) = 1 / 2 := by
        field_simp [(zero_lt_one.trans_le hmax).ne']
      linarith [h1.trans h2]
  exact not_isSchmidtWinningOn_empty_of_lt_one hK hβ0 hβ1.le hαβ (h β hβ0 hβ1)

/-- On a proper metric space, for any nonempty set `K`, `∅` is never winning. -/
theorem not_isWinningOn_empty [ProperSpace X] (hK : K.Nonempty) : ¬ IsWinningOn K (∅ : Set X) :=
  fun ⟨_, _, _, h⟩ ↦ not_isAlphaWinningOn_empty hK h

/-- On a complete metric space, for any nonempty set `K`, `∅` is never winning. -/
theorem not_isWinningOn_empty_of_completeSpace [CompleteSpace X] (hK : K.Nonempty) :
    ¬ IsWinningOn K (∅ : Set X) :=
  fun ⟨_, _, _, h⟩ ↦ not_isAlphaWinningOn_empty_of_completeSpace hK h

/-- Positive witness: on any metric space `X`, `Set.univ` is winning on `Set.univ`. -/
theorem exists_isWinningOn_univ (X : Type*) [MetricSpace X] :
    ∃ E : Set X, IsWinningOn Set.univ E := ⟨Set.univ, isWinningOn_univ⟩

/-- Negative witness: on any nonempty complete metric space `X`, `∅` is not winning on
`Set.univ`. -/
theorem exists_not_isWinningOn_univ (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X] :
    ∃ E : Set X, ¬ IsWinningOn Set.univ E :=
  ⟨∅, not_isWinningOn_empty_of_completeSpace Set.univ_nonempty⟩

/-- On a complete metric space, for `α ≤ 1`, `α`-winning coincides with `α`-winning on
`Set.univ`. -/
theorem isAlphaWinning_iff_isAlphaWinningOn_univ [CompleteSpace X] {α : ℝ} (hα1 : α ≤ 1)
    {S : Set X} : IsAlphaWinning α S ↔ IsAlphaWinningOn Set.univ α S := by
  constructor <;> intro h β hβ0 hβ1 <;> obtain ⟨τ, hleg, hwin⟩ := h β hβ0 hβ1 <;>
    have hαβ : α * β < 1 := (mul_le_of_le_one_left hβ0.le hα1).trans_lt hβ1
  · exact ⟨τ, isLegalAliceStrategyOn_univ_iff.mpr hleg, fun B hplay ↦
      (hplay.isLegalPlay.iInter_inter_nonempty_iff_subset hαβ).mp (hwin B hplay.isLegalPlay)⟩
  · exact ⟨τ, isLegalAliceStrategyOn_univ_iff.mp hleg, fun B hplay ↦
      (hplay.iInter_inter_nonempty_iff_subset hαβ).mpr (hwin B (isLegalPlayOn_univ_iff.mpr hplay))⟩

/-- On a complete metric space, `IsWinning S` coincides with `IsWinningOn Set.univ S`. -/
theorem isWinning_iff_isWinningOn_univ [CompleteSpace X] {S : Set X} :
    IsWinning S ↔ IsWinningOn Set.univ S := by
  constructor <;> rintro ⟨α, hα0, hα1, h⟩
  · exact ⟨α, hα0, hα1, (isAlphaWinning_iff_isAlphaWinningOn_univ hα1.le).mp h⟩
  · exact ⟨α, hα0, hα1, (isAlphaWinning_iff_isAlphaWinningOn_univ hα1.le).mpr h⟩

end BasicWinningOnProps

/-! ### Monotonicity in $\alpha$ -/

section MonotonicityAlpha
private def shrinkStrategy {X : Type*} (α' : ℝ) (τ : AliceStrategy X) : AliceStrategy X :=
  fun n B ↦ ⟨(τ n B).center, α' * (B (Fin.last n)).radius⟩

private lemma isPosBall_bob_prefixOn {X : Type*} [MetricSpace X] {K : Set X} {α β : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall X} {A : Fin n → ClosedBall X}
    (hpre : IsLegalBobPrefixOn K α β n B A) (i : Fin (n + 1)) : IsPosBall (B i) :=
  Fin.cases hpre.1 (fun k ↦ (hpre.2.2.2 k).1) i

private lemma center_bob_prefixOn_mem {X : Type*} [MetricSpace X] {K : Set X} {α β : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall X} {A : Fin n → ClosedBall X}
    (hpre : IsLegalBobPrefixOn K α β n B A) (i : Fin (n + 1)) : (B i).center ∈ K :=
  Fin.cases hpre.2.1 (fun k ↦ (hpre.2.2.2 k).2.1) i

private lemma shrinkStrategy_subset {X : Type*} [MetricSpace X] {K : Set X}
    {α' α : ℝ} (hle : α' ≤ α) {τ : AliceStrategy X} {n : ℕ} {B : Fin (n + 1) → ClosedBall X}
    (hpos : IsPosBall (B (Fin.last n))) (hm : IsLegalMoveOn K α (B (Fin.last n)) (τ n B)) :
    (shrinkStrategy α' τ n B).toSet ⊆ (τ n B).toSet :=
  Metric.closedBall_subset_closedBall
    (hm.2.2.2 ▸ mul_le_mul_of_nonneg_right hle hpos.radius_nonneg)

private lemma isLegalBobPrefixOn_of_shrinkStrategy {X : Type*} [MetricSpace X] {K : Set X}
    {α' α β' : ℝ} (hα'0 : 0 < α') (hle : α' ≤ α) {τ : AliceStrategy X}
    (hτ : IsLegalAliceStrategyOn K α ((α' / α) * β') τ) :
    ∀ (n : ℕ) (B : Fin (n + 1) → ClosedBall X),
      IsLegalBobPrefixOn K α' β' n B (prefixAlice (shrinkStrategy α' τ) B) →
      IsLegalBobPrefixOn K α ((α' / α) * β') n B (prefixAlice τ B) := by
  have hα0 : 0 < α := lt_of_lt_of_le hα'0 hle
  intro n; induction n with
  | zero => intro B hpre'; exact ⟨hpre'.1, hpre'.2.1, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | succ n ih =>
    intro B hpre'; let Binit : Fin (n + 1) → ClosedBall X := fun i ↦ B i.castSucc
    have hpre'_init : IsLegalBobPrefixOn K α' β' n Binit
        (prefixAlice (shrinkStrategy α' τ) Binit) :=
      ⟨hpre'.1, hpre'.2.1, fun k ↦ hpre'.2.2.1 k.castSucc, fun k ↦ hpre'.2.2.2 k.castSucc⟩
    have hpre_init := ih Binit hpre'_init
    have hAn : IsLegalMoveOn K α (Binit (Fin.last n)) (τ n Binit) := hτ n Binit hpre_init
    have hsub_n := shrinkStrategy_subset hle (isPosBall_bob_prefixOn hpre'_init (Fin.last n)) hAn
    have hBn1' := hpre'.2.2.2 (Fin.last n)
    have hBn1 : IsLegalMoveOn K ((α' / α) * β') (τ n Binit) (B (Fin.last n).succ) := by
      refine ⟨hBn1'.1, hBn1'.2.1, hBn1'.2.2.1.trans hsub_n, ?_⟩
      have hrad_sh : (prefixAlice (shrinkStrategy α' τ) B (Fin.last n)).radius =
          α' * (Binit (Fin.last n)).radius := rfl
      rw [hBn1'.2.2.2, hrad_sh, hAn.2.2.2]; have hαne := hα0.ne'; field_simp [hαne]
    refine ⟨hpre'.1, hpre'.2.1, fun k ↦ ?_, fun k ↦ ?_⟩
    · cases k using Fin.lastCases with
      | last => exact hAn
      | cast j => exact hpre_init.2.2.1 j
    · cases k using Fin.lastCases with
      | last => exact hBn1
      | cast j => exact hpre_init.2.2.2 j

/-- If $0 < \alpha' \le \alpha$ and $E$ is $(\alpha, (\alpha'/\alpha)\beta')$-winning on `K`,
then $E$ is $(\alpha', \beta')$-winning on `K`. -/
theorem IsSchmidtWinningOn.of_le_alpha_mul {X : Type*} [MetricSpace X] {K E : Set X}
    {α' α β' : ℝ} (hα'0 : 0 < α') (hle : α' ≤ α)
    (h : IsSchmidtWinningOn K α ((α' / α) * β') E) : IsSchmidtWinningOn K α' β' E := by
  obtain ⟨τ, hleg, hwin⟩ := h
  refine ⟨shrinkStrategy α' τ, fun n B hpre' ↦ ?_, fun B hplay' ↦ ?_⟩
  · have hm := hleg n B (isLegalBobPrefixOn_of_shrinkStrategy hα'0 hle hleg n B hpre')
    have hpos := isPosBall_bob_prefixOn hpre' (Fin.last n)
    exact ⟨mul_pos hα'0 hpos.radius_pos, hm.2.1,
      (shrinkStrategy_subset hle hpos hm).trans hm.2.2.1, rfl⟩
  · have hpref : ∀ n : ℕ, IsLegalBobPrefixOn K α ((α' / α) * β') n (fun i : Fin (n + 1) ↦ B i.val)
        (prefixAlice τ (fun i : Fin (n + 1) ↦ B i.val)) := fun n ↦
      isLegalBobPrefixOn_of_shrinkStrategy hα'0 hle hleg n (fun i ↦ B i.val)
        ⟨hplay'.1, hplay'.2.1, fun k ↦ hplay'.2.2.1 k.val, fun k ↦ hplay'.2.2.2 k.val⟩
    exact hwin B ⟨hplay'.1, hplay'.2.1, fun n ↦ (hpref (n + 1)).2.2.1 (Fin.last n),
      fun n ↦ (hpref (n + 1)).2.2.2 (Fin.last n)⟩

/-- **Monotonicity in $\alpha$**: if $0 < \alpha' \le \alpha$ and $E$ is $\alpha$-winning on `K`,
then $E$ is $\alpha'$-winning on `K`. -/
theorem IsAlphaWinningOn.mono_alpha {X : Type*} [MetricSpace X] {K E : Set X}
    {α' α : ℝ} (hα'0 : 0 < α') (hle : α' ≤ α) (h : IsAlphaWinningOn K α E) :
    IsAlphaWinningOn K α' E := by
  have hα0 : 0 < α := lt_of_lt_of_le hα'0 hle
  intro β' hβ'0 hβ'1
  exact (h ((α' / α) * β') (mul_pos (div_pos hα'0 hα0) hβ'0)
    ((mul_le_of_le_one_left hβ'0.le ((div_le_one hα0).mpr hle)).trans_lt hβ'1)).of_le_alpha_mul
    hα'0 hle

/-- If $0 < \alpha' \le \alpha$ and $S$ is $(\alpha, (\alpha'/\alpha)\beta')$-winning,
then $S$ is $(\alpha', \beta')$-winning. -/
theorem IsSchmidtWinning.of_le_alpha_mul {X : Type*} [MetricSpace X] {S : Set X}
    {α' α β' : ℝ} (hα'0 : 0 < α') (hle : α' ≤ α)
    (h : IsSchmidtWinning α ((α' / α) * β') S) : IsSchmidtWinning α' β' S := by
  obtain ⟨τ, hleg, hwin⟩ := h
  have hleg' := isLegalAliceStrategyOn_univ_iff.mpr hleg
  refine ⟨shrinkStrategy α' τ, fun n B hpre' ↦ ?_, fun B hplay' ↦ ?_⟩
  · have hm := hleg' n B (isLegalBobPrefixOn_of_shrinkStrategy hα'0 hle hleg' n B
      (isLegalBobPrefixOn_univ_iff.mpr hpre'))
    have hpos := isPosBall_bob_prefixOn (isLegalBobPrefixOn_univ_iff.mpr hpre') (Fin.last n)
    exact ⟨mul_pos hα'0 hpos.radius_pos,
      (shrinkStrategy_subset hle hpos hm).trans hm.2.2.1, rfl⟩
  · have hpref : ∀ n : ℕ, IsLegalBobPrefixOn Set.univ α ((α' / α) * β') n
        (fun i : Fin (n + 1) ↦ B i.val)
        (prefixAlice τ (fun i : Fin (n + 1) ↦ B i.val)) := fun n ↦
      isLegalBobPrefixOn_of_shrinkStrategy hα'0 hle hleg' n (fun i ↦ B i.val)
        ⟨hplay'.1, Set.mem_univ _, fun k ↦ (isLegalMoveOn_univ_iff _ _ _).mpr (hplay'.2.1 k.val),
          fun k ↦ (isLegalMoveOn_univ_iff _ _ _).mpr (hplay'.2.2 k.val)⟩
    exact hwin B (IsLegalPlayOn.isLegalPlay ⟨hplay'.1, Set.mem_univ _,
      fun n ↦ (hpref (n + 1)).2.2.1 (Fin.last n), fun n ↦ (hpref (n + 1)).2.2.2 (Fin.last n)⟩)

/-- **Monotonicity in $\alpha$**: if $0 < \alpha' \le \alpha$ and $S$ is $\alpha$-winning,
then $S$ is $\alpha'$-winning. -/
theorem IsAlphaWinning.mono_alpha {X : Type*} [MetricSpace X] {S : Set X}
    {α' α : ℝ} (hα'0 : 0 < α') (hle : α' ≤ α) (h : IsAlphaWinning α S) :
    IsAlphaWinning α' S := by
  have hα0 : 0 < α := lt_of_lt_of_le hα'0 hle
  intro β' hβ'0 hβ'1
  exact (h ((α' / α) * β') (mul_pos (div_pos hα'0 hα0) hβ'0)
    ((mul_le_of_le_one_left hβ'0.le ((div_le_one hα0).mpr hle)).trans_lt hβ'1)).of_le_alpha_mul
    hα'0 hle
end MonotonicityAlpha

/-! ### Countable intersection of $\alpha$-winning sets -/

section CountableIntersection
private lemma radius_bob_prefixOn {X : Type*} [MetricSpace X] {K : Set X} {α β : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall X} {A : Fin n → ClosedBall X}
    (hpre : IsLegalBobPrefixOn K α β n B A) (i : Fin (n + 1)) :
    (B i).radius = (α * β) ^ i.val * (B 0).radius := by
  rcases i with ⟨v, hv⟩; induction v with
  | zero => simp
  | succ j ih =>
    have hj : j < n := Nat.lt_of_succ_lt_succ hv
    have hmA := hpre.2.2.1 ⟨j, hj⟩; have hmB := hpre.2.2.2 ⟨j, hj⟩
    have ihj := ih (lt_trans (Nat.lt_succ_self j) hv)
    have hsucc : (⟨j, hj⟩ : Fin n).succ = ⟨j + 1, hv⟩ := rfl
    have hcast : (⟨j, hj⟩ : Fin n).castSucc = ⟨j, lt_trans (Nat.lt_succ_self j) hv⟩ := rfl
    rw [hsucc] at hmB; rw [hcast] at hmA; rw [hmB.2.2.2, hmA.2.2.2, ihj, pow_succ]; ring

private lemma bob_subset_of_le_prefixOn {X : Type*} [MetricSpace X] {K : Set X} {α β : ℝ}
    {n : ℕ} {B : Fin (n + 1) → ClosedBall X} {A : Fin n → ClosedBall X}
    (hpre : IsLegalBobPrefixOn K α β n B A) {i j : Fin (n + 1)} (hij : i.val ≤ j.val) :
    (B j).toSet ⊆ (B i).toSet := by
  rcases i with ⟨u, hu⟩; rcases j with ⟨v, hv⟩; dsimp only at hij
  induction v, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m hm ih =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hv
    exact ((hpre.2.2.2 ⟨m, hm'⟩).2.2.1.trans (hpre.2.2.1 ⟨m, hm'⟩).2.2.1).trans
      (ih (lt_trans (Nat.lt_succ_self m) hv))

private def scheduleIdx (k m : ℕ) : ℕ := 2 ^ k * (2 * m + 1) - 1

private lemma scheduleIdx_add_one (k m : ℕ) : scheduleIdx k m + 1 = 2 ^ k * (2 * m + 1) := by
  have : 1 ≤ 2 ^ k * (2 * m + 1) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos _)
  dsimp [scheduleIdx]; omega

private lemma scheduleIdx_succ (k m : ℕ) :
    scheduleIdx k (m + 1) = scheduleIdx k m + 2 ^ (k + 1) := by
  have h1 := scheduleIdx_add_one k (m + 1); have h2 := scheduleIdx_add_one k m
  have h3 : 2 ^ k * (2 * (m + 1) + 1) = 2 ^ k * (2 * m + 1) + 2 ^ (k + 1) := by ring
  omega

private lemma scheduleIdx_strictMono (k : ℕ) : StrictMono (scheduleIdx k) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [scheduleIdx_succ]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos (k + 1))

private def twoAdicSplit : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => if (n + 1) % 2 = 0 then let p := twoAdicSplit ((n + 1) / 2); (p.1 + 1, p.2)
      else (0, n / 2)

private lemma twoAdicSplit_spec (N : ℕ) (hN : 0 < N) :
    2 ^ (twoAdicSplit N).1 * (2 * (twoAdicSplit N).2 + 1) = N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => exact absurd hN (Nat.lt_irrefl 0)
    | succ n =>
      rw [twoAdicSplit]; by_cases he : (n + 1) % 2 = 0
      · simp only [he, ↓reduceIte]
        have hih := ih ((n + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n) (by decide)) (by omega)
        rw [pow_succ', mul_assoc, hih]; omega
      · simp only [he, ↓reduceIte, pow_zero, one_mul]; omega

private lemma twoAdicSplit_mul_odd (k m : ℕ) : twoAdicSplit (2 ^ k * (2 * m + 1)) = (k, m) := by
  induction k with
  | zero => simp [twoAdicSplit]
  | succ k ih =>
    have hpos : 0 < 2 ^ (k + 1) * (2 * m + 1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    have hev : (2 ^ (k + 1) * (2 * m + 1)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : 2 ^ (k + 1) * (2 * m + 1) / 2 = 2 ^ k * (2 * m + 1) := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_div_cancel_left _ (by decide)
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hpos
    rw [show 2 ^ (k + 1) * (2 * m + 1) = n + 1 by omega, twoAdicSplit,
      show n + 1 = 2 ^ (k + 1) * (2 * m + 1) by omega]
    simp only [hev, ↓reduceIte, hdiv, ih]

private def sched (n : ℕ) : ℕ × ℕ := twoAdicSplit (n + 1)

private lemma scheduleIdx_sched (n : ℕ) : scheduleIdx (sched n).1 (sched n).2 = n := by
  have h1 := scheduleIdx_add_one (sched n).1 (sched n).2
  have h2 := twoAdicSplit_spec (n + 1) (Nat.succ_pos n); dsimp [sched] at h1 ⊢; omega

private lemma sched_scheduleIdx (k m : ℕ) : sched (scheduleIdx k m) = (k, m) := by
  dsimp [sched]; rw [scheduleIdx_add_one]; exact twoAdicSplit_mul_odd k m

private noncomputable def effBeta (α β : ℝ) (k : ℕ) : ℝ := β * (α * β) ^ (2 ^ (k + 1) - 1)

private lemma effBeta_mul_alpha (α β : ℝ) (k : ℕ) :
    effBeta α β k * α = (α * β) ^ (2 ^ (k + 1)) := by
  dsimp [effBeta]
  calc β * (α * β) ^ (2 ^ (k + 1) - 1) * α = (α * β) ^ (2 ^ (k + 1) - 1 + 1) := by ring
    _ = (α * β) ^ (2 ^ (k + 1)) := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]

private def interleaveStrategy {X : Type*} (τ : ℕ → AliceStrategy X) : AliceStrategy X :=
  fun n B ↦ τ (sched n).1 (sched n).2 fun i : Fin ((sched n).2 + 1) ↦
    B ⟨scheduleIdx (sched n).1 i.val, Nat.lt_succ_of_le (((scheduleIdx_strictMono _).monotone
      (Nat.lt_succ_iff.mp i.isLt)).trans_eq (scheduleIdx_sched n))⟩

private lemma aliceStrategy_eval_eq {X : Type*} (τ : ℕ → AliceStrategy X)
    {k₁ k₂ m₁ m₂ : ℕ} (hk : k₁ = k₂) (hm : m₁ = m₂)
    {B₁ : Fin (m₁ + 1) → ClosedBall X} {B₂ : Fin (m₂ + 1) → ClosedBall X}
    (hB : ∀ i : ℕ, (h1 : i < m₁ + 1) → (h2 : i < m₂ + 1) → B₁ ⟨i, h1⟩ = B₂ ⟨i, h2⟩) :
    τ k₁ m₁ B₁ = τ k₂ m₂ B₂ := by
  subst hk; subst hm; congr 1; funext i; exact hB i.val i.isLt i.isLt

private lemma interleaveStrategy_at_scheduleIdx {X : Type*} (τ : ℕ → AliceStrategy X)
    (k m : ℕ) (B : Fin (scheduleIdx k m + 1) → ClosedBall X) :
    interleaveStrategy τ (scheduleIdx k m) B =
      τ k m (fun i : Fin (m + 1) ↦ B ⟨scheduleIdx k i.val,
        Nat.lt_succ_of_le ((scheduleIdx_strictMono k).monotone (Nat.lt_succ_iff.mp i.isLt))⟩) := by
  dsimp only [interleaveStrategy]; have hs := sched_scheduleIdx k m
  have hk : (sched (scheduleIdx k m)).1 = k := congrArg Prod.fst hs
  exact aliceStrategy_eval_eq τ hk (congrArg Prod.snd hs) fun i _ _ ↦ by
    congr 1; ext; dsimp only; rw [hk]

private lemma isLegalBobPrefixOn_subgame {X : Type*} [MetricSpace X] {K : Set X}
    {α β : ℝ} {τ : ℕ → AliceStrategy X} {n : ℕ} {B : Fin (n + 1) → ClosedBall X}
    (hpre : IsLegalBobPrefixOn K α β n B (prefixAlice (interleaveStrategy τ) B))
    {k m : ℕ} (hkm : scheduleIdx k m = n) :
    IsLegalBobPrefixOn K α (effBeta α β k) m
      (fun i : Fin (m + 1) ↦ B ⟨scheduleIdx k i.val,
        Nat.lt_succ_of_le (((scheduleIdx_strictMono k).monotone
          (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩)
      (prefixAlice (τ k) (fun i : Fin (m + 1) ↦ B ⟨scheduleIdx k i.val,
        Nat.lt_succ_of_le (((scheduleIdx_strictMono k).monotone
          (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩)) := by
  let Bsub : Fin (m + 1) → ClosedBall X := fun i ↦ B ⟨scheduleIdx k i.val,
    Nat.lt_succ_of_le (((scheduleIdx_strictMono k).monotone
      (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩
  have hjlt : ∀ j : Fin m, scheduleIdx k j.val < n := fun j ↦ hkm ▸ scheduleIdx_strictMono k j.isLt
  have hAeq : ∀ j : Fin m, prefixAlice (τ k) Bsub j =
      prefixAlice (interleaveStrategy τ) B ⟨scheduleIdx k j.val, hjlt j⟩ := fun j ↦ by
    rw [prefixAlice_apply, prefixAlice_apply]
    exact (interleaveStrategy_at_scheduleIdx τ k j.val fun i ↦
      B ⟨i.val, lt_trans i.isLt (Nat.succ_lt_succ (hjlt j))⟩).symm
  refine ⟨isPosBall_bob_prefixOn hpre _, center_bob_prefixOn_mem hpre _, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hAeq j]; exact hpre.2.2.1 ⟨scheduleIdx k j.val, hjlt j⟩
  · rw [hAeq j]
    have hsub_le : scheduleIdx k j.val + 1 ≤ scheduleIdx k (j.val + 1) := by
      rw [scheduleIdx_succ]; exact Nat.add_le_add_left Nat.one_le_two_pow _
    have hmA := hpre.2.2.1 ⟨scheduleIdx k j.val, hjlt j⟩
    have hrad1 := radius_bob_prefixOn hpre (⟨scheduleIdx k j.val, hjlt j⟩ : Fin n).castSucc
    have hrad2 := radius_bob_prefixOn hpre ⟨scheduleIdx k (j.val + 1),
      Nat.lt_succ_of_le (((scheduleIdx_strictMono k).monotone j.isLt).trans_eq hkm)⟩
    refine ⟨isPosBall_bob_prefixOn hpre _, center_bob_prefixOn_mem hpre _,
      (bob_subset_of_le_prefixOn hpre (i := (⟨scheduleIdx k j.val, hjlt j⟩ : Fin n).succ)
        (j := ⟨scheduleIdx k (j.val + 1),
          Nat.lt_succ_of_le (((scheduleIdx_strictMono k).monotone j.isLt).trans_eq hkm)⟩)
        hsub_le).trans (hpre.2.2.2 ⟨scheduleIdx k j.val, hjlt j⟩).2.2.1, ?_⟩
    dsimp only [Bsub, Fin.val_succ] at hrad2 ⊢
    rw [hrad2, hmA.2.2.2, hrad1, Fin.val_castSucc, scheduleIdx_succ, pow_add, ← effBeta_mul_alpha]
    ring

private lemma isLegalPlayOn_subgame {X : Type*} [MetricSpace X] {K : Set X}
    {α β : ℝ} {τ : ℕ → AliceStrategy X} {B : ℕ → ClosedBall X}
    (hplay : IsLegalPlayOn K α β B (playAlice (interleaveStrategy τ) B)) (k : ℕ) :
    IsLegalPlayOn K α (effBeta α β k) (fun m ↦ B (scheduleIdx k m))
      (playAlice (τ k) (fun m ↦ B (scheduleIdx k m))) := by
  have hpa : ∀ m, playAlice (interleaveStrategy τ) B (scheduleIdx k m) =
      playAlice (τ k) (fun j ↦ B (scheduleIdx k j)) m := fun m ↦ by
    rw [playAlice_apply, playAlice_apply, interleaveStrategy_at_scheduleIdx]
  refine ⟨hplay.isPosBall_bob (scheduleIdx k 0), hplay.center_bob_mem (scheduleIdx k 0),
    fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [← hpa m]; exact hplay.2.2.1 (scheduleIdx k m)
  · rw [← hpa m]
    have hmA := hplay.2.2.1 (scheduleIdx k m); have hmB := hplay.2.2.2 (scheduleIdx k m)
    have hle : scheduleIdx k m + 1 ≤ scheduleIdx k (m + 1) := by
      rw [scheduleIdx_succ]; exact Nat.add_le_add_left Nat.one_le_two_pow _
    refine ⟨hplay.isPosBall_bob (scheduleIdx k (m + 1)),
      hplay.center_bob_mem (scheduleIdx k (m + 1)), (hplay.antitone_bob hle).trans hmB.2.2.1, ?_⟩
    rw [hplay.radius_bob (scheduleIdx k (m + 1)), hmA.2.2.2, hplay.radius_bob (scheduleIdx k m),
      scheduleIdx_succ, pow_add, ← effBeta_mul_alpha]; ring

/-- **Countable intersection (`ℕ`-indexed) on `K`**: for $0 < \alpha \le 1$, the countable
intersection of $\alpha$-winning sets on `K` is $\alpha$-winning on `K`. -/
theorem IsAlphaWinningOn.iInter_nat {X : Type*} [MetricSpace X] {K : Set X} {α : ℝ}
    {E : ℕ → Set X} (hα0 : 0 < α) (hα1 : α ≤ 1) (hE : ∀ n : ℕ, IsAlphaWinningOn K α (E n)) :
    IsAlphaWinningOn K α (⋂ n, E n) := by
  intro β hβ0 hβ1
  have hwin_k : ∀ k : ℕ, ∃ σ : AliceStrategy X,
      IsWinningAliceStrategyOn K α (effBeta α β k) (E k) σ := fun k ↦
    hE k (effBeta α β k) (mul_pos hβ0 (pow_pos (mul_pos hα0 hβ0) _))
      ((mul_le_of_le_one_right hβ0.le (pow_le_one₀ (mul_nonneg hα0.le hβ0.le)
        ((mul_le_of_le_one_left hβ0.le hα1).trans hβ1.le))).trans_lt hβ1)
  let τ : ℕ → AliceStrategy X := fun k ↦ (hwin_k k).choose
  have hτ : ∀ k, IsWinningAliceStrategyOn K α (effBeta α β k) (E k) (τ k) :=
    fun k ↦ (hwin_k k).choose_spec
  refine ⟨interleaveStrategy τ, fun n B hpre ↦ ?_, fun B hplay x hx ↦ ?_⟩
  · have hres := (hτ (sched n).1).1 (sched n).2 _
      (isLegalBobPrefixOn_subgame hpre (scheduleIdx_sched n))
    have hlast : (⟨scheduleIdx (sched n).1 (Fin.last (sched n).2).val,
        Nat.lt_succ_of_le (((scheduleIdx_strictMono (sched n).1).monotone
          (Nat.lt_succ_iff.mp (Fin.last (sched n).2).isLt)).trans_eq (scheduleIdx_sched n))⟩ :
        Fin (n + 1)) = Fin.last n := by ext; exact scheduleIdx_sched n
    simpa only [interleaveStrategy, hlast] using hres
  · exact Set.mem_iInter.mpr fun k ↦ (hτ k).2 _ (isLegalPlayOn_subgame hplay k)
      (Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mp hx (scheduleIdx k m))

/-- **Countable intersection on `K`**: for $0 < \alpha \le 1$ and any countable index type `ι`,
`⋂ i, E i` is $\alpha$-winning on `K` whenever each `E i` is. -/
theorem IsAlphaWinningOn.iInter {X : Type*} [MetricSpace X] {ι : Sort*} [Countable ι]
    {K : Set X} {α : ℝ} {E : ι → Set X} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hE : ∀ i, IsAlphaWinningOn K α (E i)) : IsAlphaWinningOn K α (⋂ i, E i) := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [Set.iInter_of_empty]; exact isAlphaWinningOn_univ hα0 hα1
  · have : Nonempty (PLift ι) := h.map PLift.up
    obtain ⟨f, hf⟩ := exists_surjective_nat (PLift ι)
    refine (IsAlphaWinningOn.iInter_nat hα0 hα1 fun n ↦ hE (f n).down).mono_set fun x hx ↦ ?_
    refine Set.mem_iInter.mpr fun i ↦ ?_; obtain ⟨n, hn⟩ := hf (PLift.up i)
    have hi : (f n).down = i := congrArg PLift.down hn
    exact hi ▸ Set.mem_iInter.mp hx n

/-- For $0 < \alpha \le 1$, the intersection `⋂₀ S` of a countable family `S` of $\alpha$-winning
sets on `K` is $\alpha$-winning on `K`. -/
theorem IsAlphaWinningOn.sInter {X : Type*} [MetricSpace X] {K : Set X} {α : ℝ}
    {S : Set (Set X)} (hα0 : 0 < α) (hα1 : α ≤ 1) (hSc : S.Countable)
    (hS : ∀ E ∈ S, IsAlphaWinningOn K α E) : IsAlphaWinningOn K α (⋂₀ S) := by
  rw [Set.sInter_eq_iInter]; have := hSc.to_subtype
  exact IsAlphaWinningOn.iInter hα0 hα1 fun s ↦ hS s.val s.property

/-- For $0 < \alpha \le 1$, the binary intersection of two $\alpha$-winning sets on `K` is
$\alpha$-winning on `K`. -/
theorem IsAlphaWinningOn.inter {X : Type*} [MetricSpace X] {K E F : Set X} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hE : IsAlphaWinningOn K α E) (hF : IsAlphaWinningOn K α F) :
    IsAlphaWinningOn K α (E ∩ F) := by
  have heq : E ∩ F = ⋂ b : Bool, cond b E F := by ext x; simp [Bool.forall_bool, and_comm]
  rw [heq]; exact IsAlphaWinningOn.iInter hα0 hα1 fun b ↦ by cases b <;> assumption

/-- **Countable intersection (`ℕ`-indexed)**: on a complete metric space, for
$0 < \alpha \le 1$, the countable intersection of $\alpha$-winning sets is $\alpha$-winning. -/
theorem IsAlphaWinning.iInter_nat {X : Type*} [MetricSpace X] [CompleteSpace X] {α : ℝ}
    {E : ℕ → Set X} (hα0 : 0 < α) (hα1 : α ≤ 1) (hE : ∀ n : ℕ, IsAlphaWinning α (E n)) :
    IsAlphaWinning α (⋂ n, E n) := (isAlphaWinning_iff_isAlphaWinningOn_univ hα1).mpr
  (IsAlphaWinningOn.iInter_nat hα0 hα1
    fun n ↦ (isAlphaWinning_iff_isAlphaWinningOn_univ hα1).mp (hE n))

/-- **Countable intersection**: on a complete metric space, for $0 < \alpha \le 1$
and any countable index type `ι`, `⋂ i, E i` is $\alpha$-winning whenever each `E i` is. -/
theorem IsAlphaWinning.iInter {X : Type*} [MetricSpace X] [CompleteSpace X] {ι : Sort*}
    [Countable ι] {α : ℝ} {E : ι → Set X} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hE : ∀ i, IsAlphaWinning α (E i)) : IsAlphaWinning α (⋂ i, E i) :=
  (isAlphaWinning_iff_isAlphaWinningOn_univ hα1).mpr (IsAlphaWinningOn.iInter hα0 hα1 fun i ↦
    (isAlphaWinning_iff_isAlphaWinningOn_univ hα1).mp (hE i))

/-- For $0 < \alpha \le 1$, the intersection `⋂₀ S` of a countable family `S` of $\alpha$-winning
sets is $\alpha$-winning. -/
theorem IsAlphaWinning.sInter {X : Type*} [MetricSpace X] [CompleteSpace X] {α : ℝ}
    {S : Set (Set X)} (hα0 : 0 < α) (hα1 : α ≤ 1) (hSc : S.Countable)
    (hS : ∀ E ∈ S, IsAlphaWinning α E) : IsAlphaWinning α (⋂₀ S) :=
  (isAlphaWinning_iff_isAlphaWinningOn_univ hα1).mpr (IsAlphaWinningOn.sInter hα0 hα1 hSc
    fun E hE ↦ (isAlphaWinning_iff_isAlphaWinningOn_univ hα1).mp (hS E hE))

/-- For $0 < \alpha \le 1$, the binary intersection of two $\alpha$-winning sets is
$\alpha$-winning. -/
theorem IsAlphaWinning.inter {X : Type*} [MetricSpace X] [CompleteSpace X] {E F : Set X} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hE : IsAlphaWinning α E) (hF : IsAlphaWinning α F) :
    IsAlphaWinning α (E ∩ F) := (isAlphaWinning_iff_isAlphaWinningOn_univ hα1).mpr
  (IsAlphaWinningOn.inter hα0 hα1 ((isAlphaWinning_iff_isAlphaWinningOn_univ hα1).mp hE)
    ((isAlphaWinning_iff_isAlphaWinningOn_univ hα1).mp hF))
end CountableIntersection

end MetricSchmidtGame
