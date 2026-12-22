module

public import PaperLib.InformationTheory.Entropy.Nonstochastic.MaximalLeakage

/-!
# Overlap Partitions, Maximin Information, and Zero-Error Capacity Bounds

Overlap connectedness, overlap isolation, existence, uniqueness, and symmetry of the overlap
partition $\llbracket X \mid Y \rrbracket_\star$, the common uncertain variable $X \wedge Y$,
maximin information $I_\star(X; Y)$, its one-shot guessing characterization and comparison
$I_\star(X; Y) \le \mathcal{L}_\star(X \to Y)$, and the single-letter zero-error capacity bound
for $\varepsilon$-non-stochastically identifiable channels:

- Overlap connectedness `PaperLib.InformationTheory.OverlapConnected` on
  $\llbracket X \rrbracket$ as an equivalence relation, overlap-connected subsets
  `PaperLib.InformationTheory.IsOverlapConnectedSet`, overlap-isolated pairs
  `PaperLib.InformationTheory.IsOverlapIsolated`, and overlap partitions
  `PaperLib.InformationTheory.IsOverlapPartition`.
- Overlap equivalence classes `PaperLib.InformationTheory.overlapClass`, the canonical overlap
  partition `PaperLib.InformationTheory.overlapPartition`, uniqueness
  `PaperLib.InformationTheory.eq_overlapPartition_of_isOverlapPartition`, canonical symmetry
  bijection `PaperLib.InformationTheory.overlapPartitionEquiv`, and finite-range finset projection
  `PaperLib.InformationTheory.overlapPartitionFinset`.
- The common uncertain variable `PaperLib.InformationTheory.commonUV` ($X \wedge Y$), its marginal
  range and singleton conditional fibers
  `PaperLib.InformationTheory.condFinset_commonUV_card_eq_one`, and base-$b$ / natural-logarithm
  maximin information `PaperLib.InformationTheory.maximinInfoBase` and
  `PaperLib.InformationTheory.maximinInfo` with nonnegativity and symmetry.
- One-shot guessing characterization
  `PaperLib.InformationTheory.maximinInfo_eq_sup_oneShot_comp` and
  `PaperLib.InformationTheory.maximinInfo_eq_sup_oneShot_markov` over one-shot attributes and
  Markov chains, attainment by $X \wedge Y$, and the inequality
  `PaperLib.InformationTheory.maximinInfo_le_maximalGuessingLeakage`.
- Discrete memoryless uncertain channels `PaperLib.InformationTheory.UncertainChannelOmega`,
  single-letter zero-error capacity `PaperLib.InformationTheory.singleLetterZeroErrorCapBase` and
  `PaperLib.InformationTheory.singleLetterZeroErrorCap`, the maximal-leakage upper bound
  `PaperLib.InformationTheory.singleLetterZeroErrorCap_le_sup_maximalGuessingLeakage`, and the
  identifiability bound `PaperLib.InformationTheory.singleLetterZeroErrorCap_le_of_identifiable`.

## Main declarations

- `PaperLib.InformationTheory.OverlapConnected`, `PaperLib.InformationTheory.IsOverlapConnectedSet`,
  `PaperLib.InformationTheory.IsOverlapIsolated`, `PaperLib.InformationTheory.IsOverlapPartition`.
- `PaperLib.InformationTheory.overlapClass`, `PaperLib.InformationTheory.overlapPartition`,
  `PaperLib.InformationTheory.isOverlapPartition_overlapPartition`,
  `PaperLib.InformationTheory.eq_overlapPartition_of_isOverlapPartition`,
  `PaperLib.InformationTheory.overlapPartitionEquiv`,
  `PaperLib.InformationTheory.overlapPartitionFinset`,
  `PaperLib.InformationTheory.card_overlapPartitionFinset_symm`.
- `PaperLib.InformationTheory.commonUV`, `PaperLib.InformationTheory.marginalRange_commonUV`,
  `PaperLib.InformationTheory.condFinset_commonUV_card_eq_one`,
  `PaperLib.InformationTheory.maximinInfoBase`, `PaperLib.InformationTheory.maximinInfo`,
  `PaperLib.InformationTheory.maximinInfo_nonneg`, `PaperLib.InformationTheory.maximinInfo_symm`.
- `PaperLib.InformationTheory.guessingLeakageBase_le_maximinInfoBase_of_oneShot_markov`,
  `PaperLib.InformationTheory.guessingLeakageBase_le_maximinInfoBase_of_oneShot_comp`,
  `PaperLib.InformationTheory.guessingLeakage_commonUV_eq`,
  `PaperLib.InformationTheory.maximinInfo_eq_sup_oneShot_comp`,
  `PaperLib.InformationTheory.maximinInfo_eq_sup_oneShot_markov`,
  `PaperLib.InformationTheory.maximinInfo_le_maximalGuessingLeakage`.
- `PaperLib.InformationTheory.UncertainChannelOmega`,
  `PaperLib.InformationTheory.uncertainChannelInput`,
  `PaperLib.InformationTheory.uncertainChannelOutput`,
  `PaperLib.InformationTheory.singleLetterZeroErrorCapBase`,
  `PaperLib.InformationTheory.singleLetterZeroErrorCap`,
  `PaperLib.InformationTheory.singleLetterZeroErrorCap_le_sup_maximalGuessingLeakage`,
  `PaperLib.InformationTheory.singleLetterZeroErrorCap_le_of_identifiable`.

## References

* Ni Ding, Farhad Farokhi, *Measuring Information Leakage in Non-stochastic Brute-Force
  Guessing*, arXiv:2107.01113 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.InformationTheory

section OverlapPartition

variable {Ω α β : Type*}

/-- Two values $x, x' \in \alpha$ are $\llbracket X \mid Y \rrbracket$-overlap connected if
there exists $n \ge 1$ and $y_1, \dots, y_n \in \llbracket Y \rrbracket$ such that
$x \in \llbracket X \mid Y(\omega) = y_1 \rrbracket$,
$x' \in \llbracket X \mid Y(\omega) = y_n \rrbracket$, and
$\llbracket X \mid Y(\omega) = y_i \rrbracket \cap
\llbracket X \mid Y(\omega) = y_{i+1} \rrbracket \ne \emptyset$ for all $1 \le i < n$. -/
def OverlapConnected (X : Ω → α) (Y : Ω → β) (x x' : α) : Prop :=
  ∃ (n : ℕ) (y : Fin (n + 1) → β),
    (∀ i, y i ∈ marginalRange Y) ∧
    x ∈ condRange X Y (y 0) ∧
    x' ∈ condRange X Y (y ⟨n, Nat.lt_succ_self n⟩) ∧
    ∀ i : Fin n, (condRange X Y (y i.castSucc) ∩ condRange X Y (y i.succ)).Nonempty

/-- Definitional unfolding of `OverlapConnected`. -/
lemma overlapConnected_def (X : Ω → α) (Y : Ω → β) (x x' : α) :
    OverlapConnected X Y x x' ↔
      ∃ (n : ℕ) (y : Fin (n + 1) → β),
        (∀ i, y i ∈ marginalRange Y) ∧
        x ∈ condRange X Y (y 0) ∧
        x' ∈ condRange X Y (y ⟨n, Nat.lt_succ_self n⟩) ∧
        ∀ i : Fin n, (condRange X Y (y i.castSucc) ∩ condRange X Y (y i.succ)).Nonempty :=
  Iff.rfl

private lemma overlapConnected_left_mem {X : Ω → α} {Y : Ω → β} {x x' : α}
    (h : OverlapConnected X Y x x') : x ∈ marginalRange X := by
  rcases h with ⟨_, y, _, hx, _, _⟩
  exact condRange_subset_marginalRange X Y (y 0) hx

private lemma overlapConnected_right_mem {X : Ω → α} {Y : Ω → β} {x x' : α}
    (h : OverlapConnected X Y x x') : x' ∈ marginalRange X := by
  rcases h with ⟨n, y, _, _, hx', _⟩
  exact condRange_subset_marginalRange X Y (y ⟨n, Nat.lt_succ_self n⟩) hx'

private lemma overlapConnected_of_mem_condRange {X : Ω → α} {Y : Ω → β} {y : β} {x x' : α}
    (hx : x ∈ condRange X Y y) (hx' : x' ∈ condRange X Y y) :
    OverlapConnected X Y x x' := by
  have hy : y ∈ marginalRange Y := (condRange_nonempty_iff X Y y).mp ⟨x, hx⟩
  exact ⟨0, fun _ ↦ y, fun _ ↦ hy, hx, hx', fun i ↦ i.elim0⟩

/-- Reflexivity of `OverlapConnected` on $\llbracket X \rrbracket$. -/
theorem overlapConnected_self {X : Ω → α} {Y : Ω → β} {x : α} (hx : x ∈ marginalRange X) :
    OverlapConnected X Y x x := by
  rcases (mem_marginalRange X x).mp hx with ⟨ω, rfl⟩
  exact overlapConnected_of_mem_condRange ⟨ω, rfl, rfl⟩ ⟨ω, rfl, rfl⟩

/-- Reflexive overlap connectedness holds if and only if $x \in \llbracket X \rrbracket$. -/
@[simp]
lemma overlapConnected_self_iff (X : Ω → α) (Y : Ω → β) (x : α) :
    OverlapConnected X Y x x ↔ x ∈ marginalRange X :=
  ⟨overlapConnected_left_mem, overlapConnected_self⟩

/-- Symmetry of `OverlapConnected`. -/
theorem overlapConnected_symm {X : Ω → α} {Y : Ω → β} {x x' : α}
    (h : OverlapConnected X Y x x') : OverlapConnected X Y x' x := by
  rcases h with ⟨n, y, hy, hx, hx', hchain⟩
  refine ⟨n, fun i ↦ y i.rev, fun i ↦ hy i.rev, ?_, ?_, fun i ↦ ?_⟩
  · have h0 : (0 : Fin (n + 1)).rev = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp)
    change x' ∈ condRange X Y (y (0 : Fin (n + 1)).rev)
    rw [h0]
    exact hx'
  · have hn : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).rev = 0 := Fin.ext (by simp)
    change x ∈ condRange X Y (y (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).rev)
    rw [hn]
    exact hx
  · have hcast : (i.castSucc.rev : Fin (n + 1)) = i.rev.succ := by
      ext
      simp [Fin.val_castSucc]
      omega
    have hsucc : (i.succ.rev : Fin (n + 1)) = i.rev.castSucc := by
      ext
      simp
    change (condRange X Y (y i.castSucc.rev) ∩ condRange X Y (y i.succ.rev)).Nonempty
    rw [hcast, hsucc, Set.inter_comm]
    exact hchain i.rev

/-- Transitivity of `OverlapConnected`. -/
theorem overlapConnected_trans {X : Ω → α} {Y : Ω → β} {x₁ x₂ x₃ : α}
    (h₁₂ : OverlapConnected X Y x₁ x₂) (h₂₃ : OverlapConnected X Y x₂ x₃) :
    OverlapConnected X Y x₁ x₃ := by
  rcases h₁₂ with ⟨n₁, y₁, hy₁, hx₁, hx₂_left, hchain₁⟩
  rcases h₂₃ with ⟨n₂, y₂, hy₂, hx₂_right, hx₃, hchain₂⟩
  let y : Fin (n₁ + n₂ + 1 + 1) → β := fun i ↦
    if hi : i.val ≤ n₁ then y₁ ⟨i.val, Nat.lt_succ_of_le hi⟩
    else y₂ ⟨i.val - (n₁ + 1), by omega⟩
  refine ⟨n₁ + n₂ + 1, y, fun i ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
  · dsimp only [y]
    split_ifs
    · exact hy₁ _
    · exact hy₂ _
  · have h0 : (0 : Fin (n₁ + n₂ + 2)).val ≤ n₁ := Nat.zero_le n₁
    dsimp only [y]
    rw [dite_eq_left h0]
    exact hx₁
  · have hlast : ¬ (⟨n₁ + n₂ + 1, Nat.lt_succ_self _⟩ : Fin (n₁ + n₂ + 2)).val ≤ n₁ := by
      dsimp only
      omega
    dsimp only [y]
    rw [dite_eq_right hlast]
    have hidx : (⟨n₁ + n₂ + 1 - (n₁ + 1), by omega⟩ : Fin (n₂ + 1)) =
        ⟨n₂, Nat.lt_succ_self n₂⟩ := by
      ext
      dsimp only
      omega
    rw [hidx]
    exact hx₃
  · rcases lt_trichotomy i.val n₁ with hlt | heq | hgt
    · have h1 : i.castSucc.val ≤ n₁ := by rw [Fin.val_castSucc]; exact hlt.le
      have h2 : i.succ.val ≤ n₁ := by simp; omega
      dsimp only [y]
      rw [dite_eq_left h1, dite_eq_left h2]
      let j : Fin n₁ := ⟨i.val, hlt⟩
      have hj1 : (⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (n₁ + 1)) = j.castSucc := by
        ext; simp [j, Fin.val_castSucc]
      have hj2 : (⟨i.succ.val, Nat.lt_succ_of_le h2⟩ : Fin (n₁ + 1)) = j.succ := by
        ext; simp [j]
      rw [hj1, hj2]
      exact hchain₁ j
    · have h1 : i.castSucc.val ≤ n₁ := by rw [Fin.val_castSucc]; exact heq.le
      have h2 : ¬ i.succ.val ≤ n₁ := by simp; omega
      dsimp only [y]
      rw [dite_eq_left h1, dite_eq_right h2]
      have hj1 : (⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (n₁ + 1)) =
          ⟨n₁, Nat.lt_succ_self n₁⟩ := by
        ext; simp [Fin.val_castSucc, heq]
      have hj2 : (⟨i.succ.val - (n₁ + 1), by omega⟩ : Fin (n₂ + 1)) = 0 := by
        ext; simp [heq]
      rw [hj1, hj2]
      exact ⟨x₂, hx₂_left, hx₂_right⟩
    · have h1 : ¬ i.castSucc.val ≤ n₁ := by rw [Fin.val_castSucc]; omega
      have h2 : ¬ i.succ.val ≤ n₁ := by simp; omega
      dsimp only [y]
      rw [dite_eq_right h1, dite_eq_right h2]
      let j : Fin n₂ := ⟨i.val - (n₁ + 1), by omega⟩
      have hj1 : (⟨i.castSucc.val - (n₁ + 1), by omega⟩ : Fin (n₂ + 1)) = j.castSucc := by
        ext; simp [j, Fin.val_castSucc]
      have hj2 : (⟨i.succ.val - (n₁ + 1), by omega⟩ : Fin (n₂ + 1)) = j.succ := by
        ext; simp [j]; omega
      rw [hj1, hj2]
      exact hchain₂ j

/-- A subset $\mathcal{A} \subseteq \alpha$ is $\llbracket X \mid Y \rrbracket$-overlap connected
if $\mathcal{A} \subseteq \llbracket X \rrbracket$ and every pair $x, x' \in \mathcal{A}$ is
$\llbracket X \mid Y \rrbracket$-overlap connected. -/
def IsOverlapConnectedSet (X : Ω → α) (Y : Ω → β) (A : Set α) : Prop :=
  A ⊆ marginalRange X ∧ ∀ x ∈ A, ∀ x' ∈ A, OverlapConnected X Y x x'

/-- Definitional unfolding of `IsOverlapConnectedSet`. -/
lemma isOverlapConnectedSet_def (X : Ω → α) (Y : Ω → β) (A : Set α) :
    IsOverlapConnectedSet X Y A ↔
      A ⊆ marginalRange X ∧ ∀ x ∈ A, ∀ x' ∈ A, OverlapConnected X Y x x' :=
  Iff.rfl

/-- The empty set is vacuously overlap connected. -/
@[simp]
lemma isOverlapConnectedSet_empty (X : Ω → α) (Y : Ω → β) :
    IsOverlapConnectedSet X Y ∅ :=
  ⟨Set.empty_subset _, fun _ h ↦ h.elim⟩

/-- Two subsets $\mathcal{A}, \mathcal{B} \subseteq \alpha$ are
$\llbracket X \mid Y \rrbracket$-overlap isolated if no $x \in \mathcal{A}$ and
$x' \in \mathcal{B}$ are $\llbracket X \mid Y \rrbracket$-overlap connected. -/
def IsOverlapIsolated (X : Ω → α) (Y : Ω → β) (A B : Set α) : Prop :=
  ∀ x ∈ A, ∀ x' ∈ B, ¬ OverlapConnected X Y x x'

/-- Definitional unfolding of `IsOverlapIsolated`. -/
lemma isOverlapIsolated_def (X : Ω → α) (Y : Ω → β) (A B : Set α) :
    IsOverlapIsolated X Y A B ↔ ∀ x ∈ A, ∀ x' ∈ B, ¬ OverlapConnected X Y x x' :=
  Iff.rfl

/-- Any subset is overlap isolated from the empty set on the left. -/
@[simp]
lemma isOverlapIsolated_empty_left (X : Ω → α) (Y : Ω → β) (B : Set α) :
    IsOverlapIsolated X Y ∅ B :=
  fun _ h ↦ h.elim

/-- Any subset is overlap isolated from the empty set on the right. -/
@[simp]
lemma isOverlapIsolated_empty_right (X : Ω → α) (Y : Ω → β) (A : Set α) :
    IsOverlapIsolated X Y A ∅ :=
  fun _ _ _ h ↦ h.elim

/-- A collection $\mathcal{P}$ of subsets of $\alpha$ is an
$\llbracket X \mid Y \rrbracket$-overlap partition if it partitions $\llbracket X \rrbracket$ into
nonempty $\llbracket X \mid Y \rrbracket$-overlap-connected subsets that are pairwise
$\llbracket X \mid Y \rrbracket$-overlap isolated. -/
def IsOverlapPartition (X : Ω → α) (Y : Ω → β) (P : Set (Set α)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  ⋃₀ P = marginalRange X ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  (∀ A ∈ P, IsOverlapConnectedSet X Y A) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → IsOverlapIsolated X Y A B)

/-- Definitional unfolding of `IsOverlapPartition`. -/
lemma isOverlapPartition_def (X : Ω → α) (Y : Ω → β) (P : Set (Set α)) :
    IsOverlapPartition X Y P ↔
      (∀ A ∈ P, A.Nonempty) ∧
      ⋃₀ P = marginalRange X ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ A ∈ P, IsOverlapConnectedSet X Y A) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → IsOverlapIsolated X Y A B) :=
  Iff.rfl

/-- The $\llbracket X \mid Y \rrbracket$-overlap equivalence class of $x \in \alpha$. -/
def overlapClass (X : Ω → α) (Y : Ω → β) (x : α) : Set α :=
  {x' | OverlapConnected X Y x x'}

/-- Definitional unfolding of `overlapClass`. -/
lemma overlapClass_def (X : Ω → α) (Y : Ω → β) (x : α) :
    overlapClass X Y x = {x' | OverlapConnected X Y x x'} := (rfl)

/-- Membership characterization for `overlapClass`. -/
@[simp, grind =]
lemma mem_overlapClass (X : Ω → α) (Y : Ω → β) (x x' : α) :
    x' ∈ overlapClass X Y x ↔ OverlapConnected X Y x x' :=
  Iff.rfl

private lemma overlapClass_subset_marginalRange (X : Ω → α) (Y : Ω → β) (x : α) :
    overlapClass X Y x ⊆ marginalRange X :=
  fun _ hx ↦ overlapConnected_right_mem hx

private lemma overlapClass_eq_of_overlapConnected {X : Ω → α} {Y : Ω → β} {x x' : α}
    (h : OverlapConnected X Y x x') : overlapClass X Y x = overlapClass X Y x' := by
  ext z
  simp only [mem_overlapClass]
  exact ⟨fun hxz ↦ overlapConnected_trans (overlapConnected_symm h) hxz,
    fun hx'z ↦ overlapConnected_trans h hx'z⟩

private lemma disjoint_overlapClass_of_ne {X : Ω → α} {Y : Ω → β} {x x' : α}
    (hne : overlapClass X Y x ≠ overlapClass X Y x') :
    Disjoint (overlapClass X Y x) (overlapClass X Y x') := by
  rw [Set.disjoint_left]
  intro z hzx hzx'
  exact hne (overlapClass_eq_of_overlapConnected
    (overlapConnected_trans hzx (overlapConnected_symm hzx')))

/-- The canonical $\llbracket X \mid Y \rrbracket$-overlap partition
$\llbracket X \mid Y \rrbracket_\star$ formed by the overlap equivalence classes of
$\llbracket X \rrbracket$. -/
def overlapPartition (X : Ω → α) (Y : Ω → β) : Set (Set α) :=
  {A | ∃ x ∈ marginalRange X, A = overlapClass X Y x}

/-- Definitional unfolding of `overlapPartition`. -/
lemma overlapPartition_def (X : Ω → α) (Y : Ω → β) :
    overlapPartition X Y = {A | ∃ x ∈ marginalRange X, A = overlapClass X Y x} := (rfl)

/-- Membership characterization for `overlapPartition`. -/
@[simp, grind =]
lemma mem_overlapPartition (X : Ω → α) (Y : Ω → β) (A : Set α) :
    A ∈ overlapPartition X Y ↔ ∃ x ∈ marginalRange X, A = overlapClass X Y x :=
  Iff.rfl

/-- The canonical collection `overlapPartition X Y` is an $\llbracket X \mid Y \rrbracket$-overlap
partition. -/
theorem isOverlapPartition_overlapPartition (X : Ω → α) (Y : Ω → β) :
    IsOverlapPartition X Y (overlapPartition X Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨x, hx, rfl⟩
    exact ⟨x, overlapConnected_self hx⟩
  · ext x
    simp only [Set.mem_sUnion, mem_overlapPartition]
    constructor
    · rintro ⟨A, ⟨x₀, _, rfl⟩, hxx₀⟩
      exact overlapConnected_right_mem hxx₀
    · intro hx
      exact ⟨overlapClass X Y x, ⟨x, hx, rfl⟩, overlapConnected_self hx⟩
  · rintro A ⟨x, _, rfl⟩ B ⟨x', _, rfl⟩ hne
    exact disjoint_overlapClass_of_ne hne
  · rintro A ⟨x, _, rfl⟩
    refine ⟨overlapClass_subset_marginalRange X Y x, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    exact overlapConnected_trans (overlapConnected_symm hx₁) hx₂
  · rintro A ⟨x, _, rfl⟩ B ⟨x', _, rfl⟩ hne x₁ hx₁ x₂ hx₂ hconn
    exact hne (overlapClass_eq_of_overlapConnected
      (overlapConnected_trans hx₁ (overlapConnected_trans hconn (overlapConnected_symm hx₂))))

/-- Uniqueness of the $\llbracket X \mid Y \rrbracket$-overlap partition: any overlap partition
equals `overlapPartition X Y`. -/
theorem eq_overlapPartition_of_isOverlapPartition {X : Ω → α} {Y : Ω → β} {P : Set (Set α)}
    (hP : IsOverlapPartition X Y P) : P = overlapPartition X Y := by
  rcases hP with ⟨hnonempty, hunion, _, hconn, hisol⟩
  have hmem_eq : ∀ A ∈ P, ∀ x ∈ A, A = overlapClass X Y x := by
    intro A hA x hxA
    ext x'
    rw [mem_overlapClass]
    constructor
    · intro hx'A
      exact (hconn A hA).2 x hxA x' hx'A
    · intro hxx'
      have hx'marg : x' ∈ marginalRange X := overlapConnected_right_mem hxx'
      rw [← hunion, Set.mem_sUnion] at hx'marg
      rcases hx'marg with ⟨B, hB, hx'B⟩
      by_cases hAB : A = B
      · rwa [hAB]
      · exact False.elim (hisol A hA B hB hAB x hxA x' hx'B hxx')
  ext A
  rw [mem_overlapPartition]
  constructor
  · intro hA
    obtain ⟨x, hxA⟩ := hnonempty A hA
    exact ⟨x, (hconn A hA).1 hxA, hmem_eq A hA x hxA⟩
  · rintro ⟨x, hx, rfl⟩
    have hx_union : x ∈ ⋃₀ P := by rw [hunion]; exact hx
    rcases Set.mem_sUnion.mp hx_union with ⟨A, hA, hxA⟩
    rwa [← hmem_eq A hA x hxA]

/-- Characterization of $\llbracket X \mid Y \rrbracket$-overlap partitions as equality with
`overlapPartition X Y`. -/
@[simp]
lemma isOverlapPartition_iff_eq_overlapPartition (X : Ω → α) (Y : Ω → β) (P : Set (Set α)) :
    IsOverlapPartition X Y P ↔ P = overlapPartition X Y :=
  ⟨eq_overlapPartition_of_isOverlapPartition,
    fun h ↦ h ▸ isOverlapPartition_overlapPartition X Y⟩

private lemma overlapConnected_swap_of_mem_condRange {X : Ω → α} {Y : Ω → β}
    {x₀ x : α} {y₀ y : β} (hx₀ : x₀ ∈ condRange X Y y₀) (hx : x ∈ condRange X Y y)
    (hconn : OverlapConnected Y X y₀ y) : OverlapConnected X Y x₀ x := by
  rcases hconn with ⟨m, z, _, hy₀, hy, hchain⟩
  have hmem_pair : ∀ j : Fin m,
      ∃ w : β, z j.castSucc ∈ condRange X Y w ∧ z j.succ ∈ condRange X Y w := by
    intro j
    rcases hchain j with ⟨w, hw1, hw2⟩
    rcases (mem_condRange Y X (z j.castSucc) w).mp hw1 with ⟨ω₁, hy1, hz1⟩
    rcases (mem_condRange Y X (z j.succ) w).mp hw2 with ⟨ω₂, hy2, hz2⟩
    exact ⟨w, ⟨ω₁, hz1, hy1⟩, ⟨ω₂, hz2, hy2⟩⟩
  choose w hw using hmem_pair
  let ySeq : Fin (m + 2) → β := fun i ↦
    if h0 : i.val = 0 then y₀
    else if hm : i.val ≤ m then w ⟨i.val - 1, by omega⟩
    else y
  have hz_cast : ∀ k : Fin (m + 1), z k ∈ condRange X Y (ySeq k.castSucc) := by
    intro k
    dsimp only [ySeq]
    by_cases hk0 : k.val = 0
    · have hk0' : k.castSucc.val = 0 := by rw [Fin.val_castSucc]; exact hk0
      rw [dite_eq_left hk0']
      have hk_eq : k = 0 := Fin.ext hk0
      rw [hk_eq]
      rcases (mem_condRange Y X (z 0) y₀).mp hy₀ with ⟨ω, hyω, hzω⟩
      exact ⟨ω, hzω, hyω⟩
    · have hk0' : k.castSucc.val ≠ 0 := by rw [Fin.val_castSucc]; exact hk0
      have hkm' : k.castSucc.val ≤ m := by rw [Fin.val_castSucc]; omega
      rw [dite_eq_right hk0', dite_eq_left hkm']
      let j : Fin m := Fin.pred k (fun h ↦ hk0 (congrArg Fin.val h))
      have hidx : (⟨k.castSucc.val - 1, by omega⟩ : Fin m) = j := by
        ext; simp [j, Fin.val_castSucc]
      rw [hidx, ← Fin.succ_pred k (fun h ↦ hk0 (congrArg Fin.val h))]
      exact (hw j).2
  have hz_succ : ∀ k : Fin (m + 1), z k ∈ condRange X Y (ySeq k.succ) := by
    intro k
    dsimp only [ySeq]
    have hk0' : k.succ.val ≠ 0 := by simp
    rw [dite_eq_right hk0']
    by_cases hkm : k.val = m
    · have hkm' : ¬ k.succ.val ≤ m := by simp; omega
      rw [dite_eq_right hkm']
      have hk_eq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hkm
      rw [hk_eq]
      rcases (mem_condRange Y X (z ⟨m, Nat.lt_succ_self m⟩) y).mp hy with ⟨ω, hyω, hzω⟩
      exact ⟨ω, hzω, hyω⟩
    · have hkm' : k.succ.val ≤ m := by simp; omega
      rw [dite_eq_left hkm']
      let j : Fin m := Fin.castPred k (fun h ↦ hkm (congrArg Fin.val h))
      have hidx : (⟨k.succ.val - 1, by omega⟩ : Fin m) = j := by
        ext; simp [j]
      rw [hidx, ← Fin.castSucc_castPred k (fun h ↦ hkm (congrArg Fin.val h))]
      exact (hw j).1
  refine ⟨m + 1, ySeq, fun i ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
  · dsimp only [ySeq]
    split_ifs with h0 hm
    · exact (condRange_nonempty_iff X Y y₀).mp ⟨x₀, hx₀⟩
    · exact (condRange_nonempty_iff X Y (w ⟨i.val - 1, by omega⟩)).mp ⟨_, (hw _).1⟩
    · exact (condRange_nonempty_iff X Y y).mp ⟨x, hx⟩
  · have h0 : (0 : Fin (m + 2)).val = 0 := rfl
    dsimp only [ySeq]
    rw [dite_eq_left h0]
    exact hx₀
  · have hlast1 : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)).val ≠ 0 := by
      dsimp only; omega
    have hlast2 : ¬ (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)).val ≤ m := by
      dsimp only; omega
    dsimp only [ySeq]
    rw [dite_eq_right hlast1, dite_eq_right hlast2]
    exact hx
  · exact ⟨z ⟨i.val, i.isLt⟩, hz_cast ⟨i.val, i.isLt⟩, hz_succ ⟨i.val, i.isLt⟩⟩

private lemma overlapDual_overlapClass (X : Ω → α) (Y : Ω → β) (ω₀ : Ω) :
    {y ∈ marginalRange Y | condRange X Y y ⊆ overlapClass X Y (X ω₀)} =
      overlapClass Y X (Y ω₀) := by
  ext y
  simp only [Set.mem_sep_iff, mem_overlapClass]
  constructor
  · rintro ⟨hy, hsub⟩
    obtain ⟨x, hx⟩ := (condRange_nonempty_iff X Y y).mpr hy
    rcases (mem_condRange X Y y x).mp hx with ⟨ω₁, hx₁, hy₁⟩
    exact overlapConnected_swap_of_mem_condRange ⟨ω₀, rfl, rfl⟩ ⟨ω₁, hy₁, hx₁⟩ (hsub hx)
  · intro hconn
    refine ⟨overlapConnected_right_mem hconn, fun x hx ↦ ?_⟩
    exact overlapConnected_swap_of_mem_condRange ⟨ω₀, rfl, rfl⟩ hx hconn

/-- Canonical symmetry bijection
$\llbracket X \mid Y \rrbracket_\star \simeq \llbracket Y \mid X \rrbracket_\star$ mapping each
block $\mathcal{A}$ to $\{y \in \llbracket Y \rrbracket :
\llbracket X \mid Y(\omega) = y \rrbracket \subseteq \mathcal{A}\}$. -/
def overlapPartitionEquiv (X : Ω → α) (Y : Ω → β) :
    overlapPartition X Y ≃ overlapPartition Y X where
  toFun A := ⟨{y ∈ marginalRange Y | condRange X Y y ⊆ (A : Set α)}, by
    rcases (mem_overlapPartition X Y A).mp A.property with ⟨x, hx, hA⟩
    rcases (mem_marginalRange X x).mp hx with ⟨ω₀, rfl⟩
    rw [hA, overlapDual_overlapClass]
    exact ⟨Y ω₀, ⟨ω₀, rfl⟩, rfl⟩⟩
  invFun B := ⟨{x ∈ marginalRange X | condRange Y X x ⊆ (B : Set β)}, by
    rcases (mem_overlapPartition Y X B).mp B.property with ⟨y, hy, hB⟩
    rcases (mem_marginalRange Y y).mp hy with ⟨ω₀, rfl⟩
    rw [hB, overlapDual_overlapClass]
    exact ⟨X ω₀, ⟨ω₀, rfl⟩, rfl⟩⟩
  left_inv A := by
    ext x
    rcases (mem_overlapPartition X Y A).mp A.property with ⟨x₀, hx₀, hA⟩
    rcases (mem_marginalRange X x₀).mp hx₀ with ⟨ω₀, rfl⟩
    simp only [hA, overlapDual_overlapClass]
  right_inv B := by
    ext y
    rcases (mem_overlapPartition Y X B).mp B.property with ⟨y₀, hy₀, hB⟩
    rcases (mem_marginalRange Y y₀).mp hy₀ with ⟨ω₀, rfl⟩
    simp only [hB, overlapDual_overlapClass]

/-- Forward action of `overlapPartitionEquiv`. -/
@[simp]
lemma overlapPartitionEquiv_apply (X : Ω → α) (Y : Ω → β) (A : overlapPartition X Y) :
    ((overlapPartitionEquiv X Y A : Set β)) =
      {y ∈ marginalRange Y | condRange X Y y ⊆ (A : Set α)} :=
  (rfl)

/-- Inverse action of `overlapPartitionEquiv`. -/
@[simp]
lemma overlapPartitionEquiv_symm_apply (X : Ω → α) (Y : Ω → β) (B : overlapPartition Y X) :
    (((overlapPartitionEquiv X Y).symm B : Set α)) =
      {x ∈ marginalRange X | condRange Y X x ⊆ (B : Set β)} :=
  (rfl)

/-- Definitional characterization of `overlapPartitionEquiv`. -/
lemma overlapPartitionEquiv_def (X : Ω → α) (Y : Ω → β) :
    overlapPartitionEquiv X Y =
      { toFun := fun A ↦ ⟨{y ∈ marginalRange Y | condRange X Y y ⊆ (A : Set α)}, by
          have h := (overlapPartitionEquiv X Y A).property
          rw [overlapPartitionEquiv_apply] at h
          exact h⟩
        invFun := fun B ↦ ⟨{x ∈ marginalRange X | condRange Y X x ⊆ (B : Set β)}, by
          have h := ((overlapPartitionEquiv X Y).symm B).property
          rw [overlapPartitionEquiv_symm_apply] at h
          exact h⟩
        left_inv := fun A ↦ by
          apply Subtype.ext
          dsimp only
          have h1 : {y ∈ marginalRange Y | condRange X Y y ⊆ (A : Set α)} =
              (overlapPartitionEquiv X Y A : Set β) :=
            (overlapPartitionEquiv_apply X Y A).symm
          have h2 : {x ∈ marginalRange X |
              condRange Y X x ⊆ (overlapPartitionEquiv X Y A : Set β)} =
              ((overlapPartitionEquiv X Y).symm (overlapPartitionEquiv X Y A) : Set α) :=
            (overlapPartitionEquiv_symm_apply X Y (overlapPartitionEquiv X Y A)).symm
          rw [h1, h2]
          exact congrArg Subtype.val ((overlapPartitionEquiv X Y).left_inv A)
        right_inv := fun B ↦ by
          apply Subtype.ext
          dsimp only
          have h1 : {x ∈ marginalRange X | condRange Y X x ⊆ (B : Set β)} =
              ((overlapPartitionEquiv X Y).symm B : Set α) :=
            (overlapPartitionEquiv_symm_apply X Y B).symm
          have h2 : {y ∈ marginalRange Y |
              condRange X Y y ⊆ ((overlapPartitionEquiv X Y).symm B : Set α)} =
              (overlapPartitionEquiv X Y ((overlapPartitionEquiv X Y).symm B) : Set β) :=
            (overlapPartitionEquiv_apply X Y ((overlapPartitionEquiv X Y).symm B)).symm
          rw [h1, h2]
          exact congrArg Subtype.val ((overlapPartitionEquiv X Y).right_inv B) } := by
  ext A x
  exact Set.ext_iff.mp (overlapPartitionEquiv_apply X Y A) x

/-- If $X$ has finite marginal range, then `overlapPartition X Y` is finite. -/
lemma overlapPartition_finite (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    (overlapPartition X Y).Finite := by
  have himg : overlapPartition X Y = overlapClass X Y '' marginalRange X := by
    ext A
    simp only [mem_overlapPartition, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [himg]
  exact hX.image (overlapClass X Y)

/-- Canonical `Finset` representing the finite overlap partition
$\llbracket X \mid Y \rrbracket_\star$. -/
def overlapPartitionFinset (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    Finset (Set α) :=
  (overlapPartition_finite X Y hX).toFinset

/-- Definitional unfolding of `overlapPartitionFinset`. -/
lemma overlapPartitionFinset_def (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    overlapPartitionFinset X Y hX = (overlapPartition_finite X Y hX).toFinset := (rfl)

/-- Membership characterization for `overlapPartitionFinset`. -/
@[simp, grind =]
lemma mem_overlapPartitionFinset (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite)
    (A : Set α) :
    A ∈ overlapPartitionFinset X Y hX ↔ A ∈ overlapPartition X Y :=
  (overlapPartition_finite X Y hX).mem_toFinset

/-- Coercion of `overlapPartitionFinset` back to `Set (Set α)`. -/
@[simp]
lemma coe_overlapPartitionFinset (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    (overlapPartitionFinset X Y hX : Set (Set α)) = overlapPartition X Y :=
  (overlapPartition_finite X Y hX).coe_toFinset

/-- On a nonempty uncertainty space, `overlapPartitionFinset` is nonempty. -/
lemma overlapPartitionFinset_nonempty (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) :
    (overlapPartitionFinset X Y hX).Nonempty := by
  obtain ⟨x, hx⟩ := marginalRange_nonempty X
  exact ⟨overlapClass X Y x, (mem_overlapPartitionFinset X Y hX _).mpr ⟨x, hx, rfl⟩⟩

/-- On a nonempty uncertainty space, the cardinality of `overlapPartitionFinset` is positive. -/
lemma card_overlapPartitionFinset_pos (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) :
    0 < (overlapPartitionFinset X Y hX).card :=
  Finset.card_pos.mpr (overlapPartitionFinset_nonempty X Y hX)

/-- Symmetry of the cardinality of the overlap partition:
$|\llbracket X \mid Y \rrbracket_\star| = |\llbracket Y \mid X \rrbracket_\star|$. -/
theorem card_overlapPartitionFinset_symm (X : Ω → α) (Y : Ω → β)
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    (overlapPartitionFinset X Y hX).card = (overlapPartitionFinset Y X hY).card := by
  classical
  let e₁ : ↥(overlapPartitionFinset X Y hX) ≃ overlapPartition X Y :=
    Equiv.subtypeEquivRight fun A ↦ mem_overlapPartitionFinset X Y hX A
  let e₂ : ↥(overlapPartitionFinset Y X hY) ≃ overlapPartition Y X :=
    Equiv.subtypeEquivRight fun B ↦ mem_overlapPartitionFinset Y X hY B
  have heq : Fintype.card ↥(overlapPartitionFinset X Y hX) =
      Fintype.card ↥(overlapPartitionFinset Y X hY) :=
    Fintype.card_congr ((e₁.trans (overlapPartitionEquiv X Y)).trans e₂.symm)
  simpa only [Fintype.card_coe] using heq

end OverlapPartition

section CommonUVAndMaximinInfo

variable {Ω α β : Type*}

/-- The common uncertain variable $X \wedge Y$, mapping $\omega \in \Omega$ to the unique block
of $\llbracket X \mid Y \rrbracket_\star$ containing $X(\omega)$. -/
def commonUV (X : Ω → α) (Y : Ω → β) : Ω → Set α :=
  fun ω ↦ overlapClass X Y (X ω)

/-- Definitional unfolding of `commonUV`. -/
lemma commonUV_def (X : Ω → α) (Y : Ω → β) :
    commonUV X Y = fun ω ↦ overlapClass X Y (X ω) := (rfl)

/-- Every value of $X \wedge Y$ belongs to the overlap partition
$\llbracket X \mid Y \rrbracket_\star$. -/
lemma commonUV_mem_overlapPartition (X : Ω → α) (Y : Ω → β) (ω : Ω) :
    commonUV X Y ω ∈ overlapPartition X Y :=
  ⟨X ω, ⟨ω, rfl⟩, rfl⟩

/-- The marginal range of $X \wedge Y$ coincides with $\llbracket X \mid Y \rrbracket_\star$. -/
@[simp]
lemma marginalRange_commonUV (X : Ω → α) (Y : Ω → β) :
    marginalRange (commonUV X Y) = overlapPartition X Y := by
  ext A
  simp only [mem_marginalRange, commonUV_def, mem_overlapPartition]
  constructor
  · rintro ⟨ω, rfl⟩
    exact ⟨X ω, ⟨ω, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨ω, rfl⟩, rfl⟩
    exact ⟨ω, rfl⟩

/-- If $X$ has finite marginal range, then $X \wedge Y$ has finite marginal range. -/
lemma marginalRange_finite_commonUV (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    (marginalRange (commonUV X Y)).Finite := by
  rw [marginalRange_commonUV]
  exact overlapPartition_finite X Y hX

/-- The marginal finset cardinality of $X \wedge Y$ equals the cardinality of the overlap
partition. -/
@[simp]
lemma card_marginalFinset_commonUV (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    (marginalFinset (commonUV X Y) (marginalRange_finite_commonUV X Y hX)).card =
      (overlapPartitionFinset X Y hX).card := by
  classical
  have hset : marginalFinset (commonUV X Y) (marginalRange_finite_commonUV X Y hX) =
      overlapPartitionFinset X Y hX := by
    rw [← Finset.coe_inj, coe_marginalFinset, coe_overlapPartitionFinset, marginalRange_commonUV]
  rw [hset]

/-- Upon observing $Y(\omega) = y$ ($y \in \llbracket Y \rrbracket$), the conditional range of
$X \wedge Y$ has cardinality $1$. -/
@[simp]
lemma condFinset_commonUV_card_eq_one (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite)
    {y : β} (hy : y ∈ marginalRange Y) :
    (condFinset (commonUV X Y) Y (marginalRange_finite_commonUV X Y hX) y).card = 1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := (condRange_nonempty_iff X Y y).mpr hy
  have hset : condFinset (commonUV X Y) Y (marginalRange_finite_commonUV X Y hX) y =
      {overlapClass X Y x₀} := by
    ext A
    simp only [mem_condFinset, mem_condRange, commonUV_def, Finset.mem_singleton]
    constructor
    · rintro ⟨ω, rfl, hyω⟩
      exact (overlapClass_eq_of_overlapConnected
        (overlapConnected_of_mem_condRange hx₀ ⟨ω, rfl, hyω⟩)).symm
    · rintro rfl
      rcases (mem_condRange X Y y x₀).mp hx₀ with ⟨ω, rfl, hyω⟩
      exact ⟨ω, rfl, hyω⟩
  rw [hset, Finset.card_singleton]

/-- Base-$b$ maximin information
$I_{\star, b}(X; Y) = \log_b |\llbracket X \mid Y \rrbracket_\star|$
between finite-range uncertain variables $X$ and $Y$. -/
def maximinInfoBase (b : ℝ) (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) : ℝ :=
  Real.logb b (overlapPartitionFinset X Y hX).card

/-- Definitional unfolding of `maximinInfoBase`. -/
lemma maximinInfoBase_def (b : ℝ) (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    maximinInfoBase b X Y hX = Real.logb b (overlapPartitionFinset X Y hX).card := (rfl)

/-- Natural-logarithm maximin information
$I_\star(X; Y) = \log |\llbracket X \mid Y \rrbracket_\star|$
between finite-range uncertain variables $X$ and $Y$. -/
def maximinInfo (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) : ℝ :=
  Real.log (overlapPartitionFinset X Y hX).card

/-- Definitional unfolding of `maximinInfo`. -/
lemma maximinInfo_def (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    maximinInfo X Y hX = Real.log (overlapPartitionFinset X Y hX).card := (rfl)

/-- Relation between base-$b$ and natural-logarithm maximin information. -/
lemma maximinInfoBase_eq_div_log (b : ℝ) (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    maximinInfoBase b X Y hX = maximinInfo X Y hX / Real.log b := (rfl)

/-- Base-$e$ maximin information coincides with natural-logarithm maximin information. -/
@[simp]
lemma maximinInfoBase_exp_one (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    maximinInfoBase (Real.exp 1) X Y hX = maximinInfo X Y hX := by
  rw [maximinInfoBase_eq_div_log, Real.log_exp, div_one]

/-- On a nonempty uncertainty space, base-$b$ maximin information is nonnegative ($b > 1$). -/
theorem maximinInfoBase_nonneg {b : ℝ} (hb : 1 < b) (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) :
    0 ≤ maximinInfoBase b X Y hX := by
  rw [maximinInfoBase_def]
  apply Real.logb_nonneg hb
  exact_mod_cast card_overlapPartitionFinset_pos X Y hX

/-- On a nonempty uncertainty space, maximin information is nonnegative:
$0 \le I_\star(X; Y)$. -/
theorem maximinInfo_nonneg (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) :
    0 ≤ maximinInfo X Y hX := by
  rw [← maximinInfoBase_exp_one]
  exact maximinInfoBase_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) X Y hX

/-- Symmetry of base-$b$ maximin information: $I_{\star, b}(X; Y) = I_{\star, b}(Y; X)$. -/
theorem maximinInfoBase_symm (b : ℝ) (X : Ω → α) (Y : Ω → β)
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfoBase b X Y hX = maximinInfoBase b Y X hY := by
  rw [maximinInfoBase_def, maximinInfoBase_def, card_overlapPartitionFinset_symm X Y hX hY]

/-- Symmetry of maximin information: $I_\star(X; Y) = I_\star(Y; X)$. -/
theorem maximinInfo_symm (X : Ω → α) (Y : Ω → β)
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfo X Y hX = maximinInfo Y X hY := by
  rw [maximinInfo_def, maximinInfo_def, card_overlapPartitionFinset_symm X Y hX hY]

end CommonUVAndMaximinInfo

section OneShotCharacterization

variable {Ω α β δ : Type*}

private lemma eq_of_overlapConnected_of_cond_const
    {X : Ω → α} {Y : Ω → β} {g : α → δ}
    (hg : ∀ y ∈ marginalRange Y, ∀ x₁ ∈ condRange X Y y, ∀ x₂ ∈ condRange X Y y, g x₁ = g x₂)
    {x x' : α} (h : OverlapConnected X Y x x') : g x = g x' := by
  rcases h with ⟨n, y, hy, hx, hx', hchain⟩
  induction n generalizing x x' with
  | zero =>
      have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
      rw [h0] at hx'
      exact hg (y 0) (hy 0) x hx x' hx'
  | succ n ih =>
      obtain ⟨z, hz1, hz2⟩ := hchain ⟨n, Nat.lt_succ_self n⟩
      have hxz : g x = g z :=
        ih (fun i ↦ y i.castSucc) (fun i ↦ hy i.castSucc) hx hz1
          (fun i ↦ hchain i.castSucc)
      have hzx' : g z = g x' :=
        hg (y ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) (hy ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
          z hz2 x' hx'
      exact hxz.trans hzx'

/-- Any one-shot deterministic attribute $U = g \circ X$ (with arbitrary codomain $\delta$,
satisfying $|\llbracket U \mid Y = y \rrbracket| = 1$ for all $y \in \llbracket Y \rrbracket$) has
base-$b$ guessing leakage at most $I_{\star, b}(X; Y)$ ($b > 1$). -/
theorem guessingLeakageBase_le_maximinInfoBase_of_oneShot_comp
    {b : ℝ} (hb : 1 < b) (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (g : α → δ) (hg : (marginalRange (g ∘ X)).Finite)
    (hone : ∀ y ∈ marginalRange Y, (condFinset (g ∘ X) Y hg y).card = 1) :
    guessingLeakageBase b (g ∘ X) Y hg hY ≤ maximinInfoBase b X Y hX := by
  classical
  have hg_cond : ∀ y ∈ marginalRange Y,
      ∀ x₁ ∈ condRange X Y y, ∀ x₂ ∈ condRange X Y y, g x₁ = g x₂ := by
    intro y hy x₁ hx₁ x₂ hx₂
    rcases (mem_condRange X Y y x₁).mp hx₁ with ⟨ω₁, rfl, hy₁⟩
    rcases (mem_condRange X Y y x₂).mp hx₂ with ⟨ω₂, rfl, hy₂⟩
    have h1 : g (X ω₁) ∈ condFinset (g ∘ X) Y hg y :=
      (mem_condFinset (g ∘ X) Y hg y _).mpr ⟨ω₁, rfl, hy₁⟩
    have h2 : g (X ω₂) ∈ condFinset (g ∘ X) Y hg y :=
      (mem_condFinset (g ∘ X) Y hg y _).mpr ⟨ω₂, rfl, hy₂⟩
    exact Finset.card_le_one.mp (hone y hy).le _ h1 _ h2
  have hg_conn : ∀ {x x' : α}, OverlapConnected X Y x x' → g x = g x' :=
    fun h ↦ eq_of_overlapConnected_of_cond_const hg_cond h
  let φ : Set α → δ := fun A ↦
    if hA : A.Nonempty then g hA.some else g (X (Classical.arbitrary Ω))
  have hφ_eq : ∀ ω : Ω, φ (commonUV X Y ω) = g (X ω) := by
    intro ω
    have hA : (commonUV X Y ω).Nonempty :=
      ⟨X ω, overlapConnected_self ⟨ω, rfl⟩⟩
    dsimp only [φ]
    rw [dite_eq_left hA]
    exact (hg_conn hA.some_mem).symm
  have hsub : marginalFinset (g ∘ X) hg ⊆ (overlapPartitionFinset X Y hX).image φ := by
    intro u hu
    rcases (mem_marginalRange (g ∘ X) u).mp ((mem_marginalFinset (g ∘ X) hg u).mp hu) with
      ⟨ω, rfl⟩
    refine Finset.mem_image.mpr ⟨commonUV X Y ω, ?_, hφ_eq ω⟩
    exact (mem_overlapPartitionFinset X Y hX _).mpr (commonUV_mem_overlapPartition X Y ω)
  have hcard_le : (marginalFinset (g ∘ X) hg).card ≤ (overlapPartitionFinset X Y hX).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hM_pos : (0 : ℝ) < (marginalFinset (g ∘ X) hg).card := by
    exact_mod_cast card_marginalFinset_pos (g ∘ X) hg
  have hm_pos : (0 : ℝ) < minCondCard (g ∘ X) Y hg hY := by
    exact_mod_cast minCondCard_pos (g ∘ X) Y hg hY
  have hm_ge : (1 : ℝ) ≤ minCondCard (g ∘ X) Y hg hY := by
    exact_mod_cast one_le_minCondCard (g ∘ X) Y hg hY
  have hcard_real : ((marginalFinset (g ∘ X) hg).card : ℝ) ≤
      (overlapPartitionFinset X Y hX).card := by
    exact_mod_cast hcard_le
  have hratio_le : ((marginalFinset (g ∘ X) hg).card : ℝ) /
      minCondCard (g ∘ X) Y hg hY ≤ (overlapPartitionFinset X Y hX).card := by
    calc
      ((marginalFinset (g ∘ X) hg).card : ℝ) / minCondCard (g ∘ X) Y hg hY
          ≤ ((marginalFinset (g ∘ X) hg).card : ℝ) / 1 :=
            div_le_div_of_nonneg_left hM_pos.le zero_lt_one hm_ge
      _ = (marginalFinset (g ∘ X) hg).card := div_one _
      _ ≤ (overlapPartitionFinset X Y hX).card := hcard_real
  rw [guessingLeakageBase_def, maximinInfoBase_def]
  exact (Real.logb_le_logb hb (div_pos hM_pos hm_pos) (by linarith)).mpr hratio_le

private lemma exists_comp_eq_of_oneShot_markov
    {U : Ω → δ} {X : Ω → α} {Y : Ω → β} [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hUXY : UncertainMarkov U X Y)
    (hone : ∀ y ∈ marginalRange Y, (condFinset U Y hU y).card = 1) :
    ∃ g : α → δ, g ∘ X = U := by
  classical
  have hfun : ∀ ω₁ ω₂ : Ω, X ω₁ = X ω₂ → U ω₁ = U ω₂ := by
    intro ω₁ ω₂ hXeq
    have hyx : (Y ω₁, X ω₁) ∈ jointRange Y X := ⟨ω₁, rfl⟩
    rw [uncertainMarkov_def, condUnrelated_def] at hUXY
    have h1 : U ω₁ ∈ condRange₂ U Y X (Y ω₁) (X ω₁) := by
      rw [hUXY (Y ω₁) (X ω₁) hyx]
      exact ⟨ω₁, rfl, rfl⟩
    have h2 : U ω₂ ∈ condRange₂ U Y X (Y ω₁) (X ω₁) := by
      rw [hUXY (Y ω₁) (X ω₁) hyx]
      exact ⟨ω₂, rfl, hXeq.symm⟩
    rcases (mem_condRange₂ U Y X (Y ω₁) (X ω₁) (U ω₁)).mp h1 with ⟨ω₁', hu₁, hy₁, _⟩
    rcases (mem_condRange₂ U Y X (Y ω₁) (X ω₁) (U ω₂)).mp h2 with ⟨ω₂', hu₂, hy₂, _⟩
    have hf1 : U ω₁ ∈ condFinset U Y hU (Y ω₁) :=
      (mem_condFinset U Y hU (Y ω₁) (U ω₁)).mpr ⟨ω₁', hu₁, hy₁⟩
    have hf2 : U ω₂ ∈ condFinset U Y hU (Y ω₁) :=
      (mem_condFinset U Y hU (Y ω₁) (U ω₂)).mpr ⟨ω₂', hu₂, hy₂⟩
    exact Finset.card_le_one.mp (hone (Y ω₁) ⟨ω₁, rfl⟩).le _ hf1 _ hf2
  let g : α → δ := fun x ↦
    if hx : ∃ ω, X ω = x then U hx.choose else U (Classical.arbitrary Ω)
  refine ⟨g, funext fun ω ↦ ?_⟩
  have hx : ∃ ω', X ω' = X ω := ⟨ω, rfl⟩
  dsimp only [Function.comp_apply, g]
  rw [dite_eq_left hx]
  exact hfun hx.choose ω hx.choose_spec

/-- Any uncertain variable $U$ forming an uncertain Markov chain $U - X - Y$ with
$|\llbracket U \mid Y = y \rrbracket| = 1$ for all $y \in \llbracket Y \rrbracket$ (for arbitrary
codomain $\delta$) has base-$b$ guessing leakage at most $I_{\star, b}(X; Y)$ ($b > 1$). -/
theorem guessingLeakageBase_le_maximinInfoBase_of_oneShot_markov
    {b : ℝ} (hb : 1 < b) {U : Ω → δ} {X : Ω → α} {Y : Ω → β} [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hX : (marginalRange X).Finite)
    (hY : (marginalRange Y).Finite) (hUXY : UncertainMarkov U X Y)
    (hone : ∀ y ∈ marginalRange Y, (condFinset U Y hU y).card = 1) :
    guessingLeakageBase b U Y hU hY ≤ maximinInfoBase b X Y hX := by
  obtain ⟨g, rfl⟩ := exists_comp_eq_of_oneShot_markov hU hUXY hone
  exact guessingLeakageBase_le_maximinInfoBase_of_oneShot_comp hb X Y hX hY g hU hone

/-- Natural-logarithm one-shot bound for deterministic attributes $U = g \circ X$. -/
theorem guessingLeakage_le_maximinInfo_of_oneShot_comp
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (g : α → δ) (hg : (marginalRange (g ∘ X)).Finite)
    (hone : ∀ y ∈ marginalRange Y, (condFinset (g ∘ X) Y hg y).card = 1) :
    guessingLeakage (g ∘ X) Y hg hY ≤ maximinInfo X Y hX := by
  rw [← guessingLeakageBase_exp_one, ← maximinInfoBase_exp_one]
  exact guessingLeakageBase_le_maximinInfoBase_of_oneShot_comp
    (Real.one_lt_exp_iff.mpr zero_lt_one) X Y hX hY g hg hone

/-- Natural-logarithm one-shot bound along an uncertain Markov chain $U - X - Y$. -/
theorem guessingLeakage_le_maximinInfo_of_oneShot_markov
    {U : Ω → δ} {X : Ω → α} {Y : Ω → β} [Nonempty Ω]
    (hU : (marginalRange U).Finite) (hX : (marginalRange X).Finite)
    (hY : (marginalRange Y).Finite) (hUXY : UncertainMarkov U X Y)
    (hone : ∀ y ∈ marginalRange Y, (condFinset U Y hU y).card = 1) :
    guessingLeakage U Y hU hY ≤ maximinInfo X Y hX := by
  rw [← guessingLeakageBase_exp_one, ← maximinInfoBase_exp_one]
  exact guessingLeakageBase_le_maximinInfoBase_of_oneShot_markov
    (Real.one_lt_exp_iff.mpr zero_lt_one) hU hX hY hUXY hone

/-- The common uncertain variable $X \wedge Y$ attains base-$b$ maximin information:
$\mathcal{L}_b(X \wedge Y \to Y) = I_{\star, b}(X; Y)$. -/
theorem guessingLeakageBase_commonUV_eq (b : ℝ) (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    guessingLeakageBase b (commonUV X Y) Y (marginalRange_finite_commonUV X Y hX) hY =
      maximinInfoBase b X Y hX := by
  have hmin : minCondCard (commonUV X Y) Y (marginalRange_finite_commonUV X Y hX) hY = 1 := by
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := exists_mem_marginalRange_card_condFinset_eq_minCondCard
      (commonUV X Y) Y (marginalRange_finite_commonUV X Y hX) hY
    rw [← hy₀_eq, condFinset_commonUV_card_eq_one X Y hX hy₀]
  rw [guessingLeakageBase_def, card_marginalFinset_commonUV, hmin, Nat.cast_one, div_one,
    maximinInfoBase_def]

/-- The common uncertain variable $X \wedge Y$ attains maximin information:
$\mathcal{L}(X \wedge Y \to Y) = I_\star(X; Y)$. -/
theorem guessingLeakage_commonUV_eq (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    guessingLeakage (commonUV X Y) Y (marginalRange_finite_commonUV X Y hX) hY =
      maximinInfo X Y hX := by
  rw [← guessingLeakageBase_exp_one, ← maximinInfoBase_exp_one]
  exact guessingLeakageBase_commonUV_eq (Real.exp 1) X Y hX hY

private lemma exists_nat_comp_oneShot_attaining_maximinInfoBase (b : ℝ)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    ∃ (g : α → ℕ) (hg : (marginalRange (g ∘ X)).Finite),
      (∀ y ∈ marginalRange Y, (condFinset (g ∘ X) Y hg y).card = 1) ∧
      guessingLeakageBase b (g ∘ X) Y hg hY = maximinInfoBase b X Y hX := by
  classical
  let P := overlapPartitionFinset X Y hX
  let e : ↥P ≃ Fin P.card := P.equivFin
  let ψ : Set α → ℕ := fun A ↦ if hA : A ∈ P then (e ⟨A, hA⟩ : ℕ) else 0
  let g : α → ℕ := fun x ↦ ψ (overlapClass X Y x)
  have hg : (marginalRange (g ∘ X)).Finite := marginalRange_finite_comp g hX
  have hψ_inj : Set.InjOn ψ P := by
    intro A₁ hA₁ A₂ hA₂ heq
    have h1 : A₁ ∈ P := hA₁
    have h2 : A₂ ∈ P := hA₂
    dsimp only [ψ] at heq
    rw [dite_eq_left h1, dite_eq_left h2] at heq
    exact congrArg Subtype.val (e.injective (Fin.ext heq))
  have hcard_marg : (marginalFinset (g ∘ X) hg).card = P.card := by
    have hset : marginalFinset (g ∘ X) hg = P.image ψ := by
      ext n
      simp only [mem_marginalFinset, mem_marginalRange, Function.comp_apply, Finset.mem_image,
        g, P, mem_overlapPartitionFinset, mem_overlapPartition]
      constructor
      · rintro ⟨ω, rfl⟩
        exact ⟨overlapClass X Y (X ω), ⟨X ω, ⟨ω, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨A, ⟨x, ⟨ω, rfl⟩, rfl⟩, rfl⟩
        exact ⟨ω, rfl⟩
    rw [hset, Finset.card_image_of_injOn hψ_inj]
  have hone : ∀ y ∈ marginalRange Y, (condFinset (g ∘ X) Y hg y).card = 1 := by
    intro y hy
    have hset : condFinset (g ∘ X) Y hg y =
        (condFinset (commonUV X Y) Y (marginalRange_finite_commonUV X Y hX) y).image ψ := by
      ext n
      simp only [mem_condFinset, mem_condRange, Function.comp_apply, Finset.mem_image,
        commonUV_def, g]
      constructor
      · rintro ⟨ω, rfl, hyω⟩
        exact ⟨overlapClass X Y (X ω), ⟨ω, rfl, hyω⟩, rfl⟩
      · rintro ⟨A, ⟨ω, rfl, hyω⟩, rfl⟩
        exact ⟨ω, rfl, hyω⟩
    have hsub_P :
        (condFinset (commonUV X Y) Y (marginalRange_finite_commonUV X Y hX) y : Set (Set α)) ⊆
          P := by
      intro A hA
      rcases (mem_condRange (commonUV X Y) Y y A).mp ((mem_condFinset _ Y _ y A).mp hA) with
        ⟨ω, rfl, _⟩
      exact (mem_overlapPartitionFinset X Y hX _).mpr (commonUV_mem_overlapPartition X Y ω)
    rw [hset, Finset.card_image_of_injOn (hψ_inj.mono hsub_P),
      condFinset_commonUV_card_eq_one X Y hX hy]
  have hmin : minCondCard (g ∘ X) Y hg hY = 1 := by
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := exists_mem_marginalRange_card_condFinset_eq_minCondCard
      (g ∘ X) Y hg hY
    rw [← hy₀_eq, hone y₀ hy₀]
  refine ⟨g, hg, hone, ?_⟩
  rw [guessingLeakageBase_def, hcard_marg, hmin, Nat.cast_one, div_one, maximinInfoBase_def]

/-- **One-shot guessing characterization of base-$b$ maximin information** ($b > 1$) over
deterministic attributes $U = g \circ X$ with $|\llbracket U \mid Y = y \rrbracket| = 1$ for
every $y \in \llbracket Y \rrbracket$. -/
theorem maximinInfoBase_eq_sup_oneShot_comp {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfoBase b X Y hX =
      sSup { r : ℝ | ∃ (g : α → ℕ) (hg : (marginalRange (g ∘ X)).Finite),
        (∀ y ∈ marginalRange Y, (condFinset (g ∘ X) Y hg y).card = 1) ∧
        r = guessingLeakageBase b (g ∘ X) Y hg hY } := by
  obtain ⟨g₀, hg₀, hone₀, hleak₀⟩ :=
    exists_nat_comp_oneShot_attaining_maximinInfoBase b X Y hX hY
  refine le_antisymm ?_ ?_
  · rw [← hleak₀]
    refine le_csSup ⟨maximinInfoBase b X Y hX, ?_⟩ ⟨g₀, hg₀, hone₀, rfl⟩
    rintro r ⟨g, hg, hone, rfl⟩
    exact guessingLeakageBase_le_maximinInfoBase_of_oneShot_comp hb X Y hX hY g hg hone
  · refine csSup_le ⟨guessingLeakageBase b (g₀ ∘ X) Y hg₀ hY, ⟨g₀, hg₀, hone₀, rfl⟩⟩ ?_
    rintro r ⟨g, hg, hone, rfl⟩
    exact guessingLeakageBase_le_maximinInfoBase_of_oneShot_comp hb X Y hX hY g hg hone

/-- **One-shot guessing characterization of base-$b$ maximin information** ($b > 1$) over
uncertain Markov chains $U - X - Y$ with $|\llbracket U \mid Y = y \rrbracket| = 1$ for every
$y \in \llbracket Y \rrbracket$. -/
theorem maximinInfoBase_eq_sup_oneShot_markov {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfoBase b X Y hX =
      sSup { r : ℝ | ∃ (U : Ω → ℕ) (hU : (marginalRange U).Finite),
        UncertainMarkov U X Y ∧
        (∀ y ∈ marginalRange Y, (condFinset U Y hU y).card = 1) ∧
        r = guessingLeakageBase b U Y hU hY } := by
  obtain ⟨g₀, hg₀, hone₀, hleak₀⟩ :=
    exists_nat_comp_oneShot_attaining_maximinInfoBase b X Y hX hY
  have hM₀ : UncertainMarkov (g₀ ∘ X) X Y := uncertainMarkov_of_comp_left g₀ X Y
  refine le_antisymm ?_ ?_
  · rw [← hleak₀]
    refine le_csSup ⟨maximinInfoBase b X Y hX, ?_⟩ ⟨g₀ ∘ X, hg₀, hM₀, hone₀, rfl⟩
    rintro r ⟨U, hU, hUXY, hone, rfl⟩
    exact guessingLeakageBase_le_maximinInfoBase_of_oneShot_markov hb hU hX hY hUXY hone
  · refine csSup_le ⟨guessingLeakageBase b (g₀ ∘ X) Y hg₀ hY,
        ⟨g₀ ∘ X, hg₀, hM₀, hone₀, rfl⟩⟩ ?_
    rintro r ⟨U, hU, hUXY, hone, rfl⟩
    exact guessingLeakageBase_le_maximinInfoBase_of_oneShot_markov hb hU hX hY hUXY hone

/-- **One-shot guessing characterization of maximin information** over deterministic attributes
$U = g \circ X$ with $|\llbracket U \mid Y = y \rrbracket| = 1$ for every
$y \in \llbracket Y \rrbracket$. -/
theorem maximinInfo_eq_sup_oneShot_comp
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfo X Y hX =
      sSup { r : ℝ | ∃ (g : α → ℕ) (hg : (marginalRange (g ∘ X)).Finite),
        (∀ y ∈ marginalRange Y, (condFinset (g ∘ X) Y hg y).card = 1) ∧
        r = guessingLeakage (g ∘ X) Y hg hY } := by
  have h := maximinInfoBase_eq_sup_oneShot_comp (Real.one_lt_exp_iff.mpr zero_lt_one) X Y hX hY
  rw [maximinInfoBase_exp_one] at h
  simpa only [guessingLeakageBase_exp_one] using h

/-- **One-shot guessing characterization of maximin information** over uncertain Markov chains
$U - X - Y$ with $|\llbracket U \mid Y = y \rrbracket| = 1$ for every
$y \in \llbracket Y \rrbracket$. -/
theorem maximinInfo_eq_sup_oneShot_markov
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfo X Y hX =
      sSup { r : ℝ | ∃ (U : Ω → ℕ) (hU : (marginalRange U).Finite),
        UncertainMarkov U X Y ∧
        (∀ y ∈ marginalRange Y, (condFinset U Y hU y).card = 1) ∧
        r = guessingLeakage U Y hU hY } := by
  have h := maximinInfoBase_eq_sup_oneShot_markov (Real.one_lt_exp_iff.mpr zero_lt_one)
    X Y hX hY
  rw [maximinInfoBase_exp_one] at h
  simpa only [guessingLeakageBase_exp_one] using h

/-- Base-$b$ maximin information is bounded above by base-$b$ maximal guessing leakage ($b > 1$):
$I_{\star, b}(X; Y) \le \mathcal{L}_{\star, b}(X \to Y)$. -/
theorem maximinInfoBase_le_maximalGuessingLeakageBase {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfoBase b X Y hX ≤ maximalGuessingLeakageBase b X Y hX hY := by
  obtain ⟨g₀, hg₀, _, hleak₀⟩ :=
    exists_nat_comp_oneShot_attaining_maximinInfoBase b X Y hX hY
  rw [← hleak₀]
  exact guessingLeakageBase_comp_le_maximal hb X Y hX hY g₀ hg₀

/-- Maximin information is bounded above by maximal guessing leakage:
$I_\star(X; Y) \le \mathcal{L}_\star(X \to Y)$. -/
theorem maximinInfo_le_maximalGuessingLeakage
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfo X Y hX ≤ maximalGuessingLeakage X Y hX hY := by
  rw [← maximinInfoBase_exp_one, maximalGuessingLeakage_def]
  exact maximinInfoBase_le_maximalGuessingLeakageBase (Real.one_lt_exp_iff.mpr zero_lt_one)
    X Y hX hY

end OneShotCharacterization

section ZeroErrorCapacity

variable {α β : Type*}

/-- Canonical uncertainty space $\Omega_{K, S} = \{(x, y) : x \in S,\, y \in K(x)\}$ induced
by a discrete memoryless uncertain channel $K : \alpha \to \mathrm{Finset}\,\beta$ restricted
to an input subset $S \subseteq \alpha$. -/
@[ext] structure UncertainChannelOmega {α β : Type*} (K : α → Finset β) (S : Finset α) where
  /-- Channel input symbol. -/
  input : α
  /-- Channel output symbol. -/
  output : β
  /-- Proof that the input symbol belongs to the restricted input subset `S`. -/
  input_mem : input ∈ S
  /-- Proof that the output symbol belongs to the channel fiber `K input`. -/
  output_mem : output ∈ K input

/-- Constructor for elements of `UncertainChannelOmega K S`. -/
def uncertainChannelMk {K : α → Finset β} {S : Finset α}
    (x : α) (y : β) (hx : x ∈ S) (hy : y ∈ K x) : UncertainChannelOmega K S :=
  ⟨x, y, hx, hy⟩

/-- Definitional unfolding of `uncertainChannelMk`. -/
lemma uncertainChannelMk_def {K : α → Finset β} {S : Finset α}
    (x : α) (y : β) (hx : x ∈ S) (hy : y ∈ K x) :
    uncertainChannelMk x y hx hy =
      (⟨x, y, hx, hy⟩ : UncertainChannelOmega K S) :=
  (rfl)

/-- Input uncertain variable $X_S : \Omega_{K, S} \to \alpha$ of the restricted channel. -/
def uncertainChannelInput (K : α → Finset β) (S : Finset α) (p : UncertainChannelOmega K S) : α :=
  p.input

/-- Definitional unfolding of `uncertainChannelInput`. -/
lemma uncertainChannelInput_def (K : α → Finset β) (S : Finset α)
    (p : UncertainChannelOmega K S) :
    uncertainChannelInput K S p = p.input := (rfl)

/-- Output uncertain variable $Y_S : \Omega_{K, S} \to \beta$ of the restricted channel. -/
def uncertainChannelOutput (K : α → Finset β) (S : Finset α) (p : UncertainChannelOmega K S) :
    β :=
  p.output

/-- Definitional unfolding of `uncertainChannelOutput`. -/
lemma uncertainChannelOutput_def (K : α → Finset β) (S : Finset α)
    (p : UncertainChannelOmega K S) :
    uncertainChannelOutput K S p = p.output := (rfl)

/-- Input evaluation on `uncertainChannelMk`. -/
@[simp]
lemma uncertainChannelInput_mk {K : α → Finset β} {S : Finset α}
    (x : α) (y : β) (hx : x ∈ S) (hy : y ∈ K x) :
    uncertainChannelInput K S (uncertainChannelMk x y hx hy) = x := (rfl)

/-- Output evaluation on `uncertainChannelMk`. -/
@[simp]
lemma uncertainChannelOutput_mk {K : α → Finset β} {S : Finset α}
    (x : α) (y : β) (hx : x ∈ S) (hy : y ∈ K x) :
    uncertainChannelOutput K S (uncertainChannelMk x y hx hy) = y := (rfl)

/-- Extensionality for `UncertainChannelOmega K S`. -/
@[ext]
lemma uncertainChannelOmega_ext {K : α → Finset β} {S : Finset α}
    {p q : UncertainChannelOmega K S}
    (hx : uncertainChannelInput K S p = uncertainChannelInput K S q)
    (hy : uncertainChannelOutput K S p = uncertainChannelOutput K S q) : p = q :=
  UncertainChannelOmega.ext hx hy

/-- Input membership for elements of `UncertainChannelOmega K S`. -/
@[simp]
lemma uncertainChannelInput_mem {K : α → Finset β} {S : Finset α}
    (p : UncertainChannelOmega K S) : uncertainChannelInput K S p ∈ S :=
  p.input_mem

/-- Output membership in the channel fiber for elements of `UncertainChannelOmega K S`. -/
@[simp]
lemma uncertainChannelOutput_mem {K : α → Finset β} {S : Finset α}
    (p : UncertainChannelOmega K S) :
    uncertainChannelOutput K S p ∈ K (uncertainChannelInput K S p) :=
  p.output_mem

/-- If $S$ is nonempty and $K(x)$ is nonempty for every $x \in S$, then `UncertainChannelOmega K S`
is nonempty. -/
lemma nonempty_uncertainChannelOmega {K : α → Finset β} {S : Finset α}
    (hS : S.Nonempty) (hK : ∀ x ∈ S, (K x).Nonempty) :
    Nonempty (UncertainChannelOmega K S) := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨y, hy⟩ := hK x hx
  exact ⟨uncertainChannelMk x y hx hy⟩

/-- The induced channel input variable $X_S$ has finite marginal range. -/
lemma uncertainChannelInput_finite (K : α → Finset β) (S : Finset α) :
    (marginalRange (uncertainChannelInput K S)).Finite := by
  refine S.finite_toSet.subset ?_
  rintro x ⟨p, rfl⟩
  exact uncertainChannelInput_mem p

/-- The induced channel output variable $Y_S$ has finite marginal range. -/
lemma uncertainChannelOutput_finite (K : α → Finset β) (S : Finset α) :
    (marginalRange (uncertainChannelOutput K S)).Finite := by
  classical
  refine (S.biUnion K).finite_toSet.subset ?_
  rintro y ⟨p, rfl⟩
  rw [Finset.mem_coe, Finset.mem_biUnion]
  exact ⟨uncertainChannelInput K S p, uncertainChannelInput_mem p,
    uncertainChannelOutput_mem p⟩

/-- Base-$b$ single-letter (feedback) zero-error capacity
$C_{0, b}^{(1)}(K) = \sup_{\emptyset \ne S \subseteq \alpha} I_{\star, b}(X_S; Y_S)$ of a
discrete memoryless uncertain channel $K : \alpha \to \mathrm{Finset}\,\beta$. -/
def singleLetterZeroErrorCapBase (b : ℝ) (K : α → Finset β) : ℝ :=
  sSup { r : ℝ | ∃ (S : Finset α), S.Nonempty ∧ (∀ x ∈ S, (K x).Nonempty) ∧
    r = maximinInfoBase b (uncertainChannelInput K S) (uncertainChannelOutput K S)
      (uncertainChannelInput_finite K S) }

/-- Definitional unfolding of `singleLetterZeroErrorCapBase`. -/
lemma singleLetterZeroErrorCapBase_def (b : ℝ) (K : α → Finset β) :
    singleLetterZeroErrorCapBase b K =
      sSup { r : ℝ | ∃ (S : Finset α), S.Nonempty ∧ (∀ x ∈ S, (K x).Nonempty) ∧
        r = maximinInfoBase b (uncertainChannelInput K S) (uncertainChannelOutput K S)
          (uncertainChannelInput_finite K S) } :=
  (rfl)

/-- Natural-logarithm single-letter (feedback) zero-error capacity
$C_0^{(1)}(K) = \sup_{\emptyset \ne S \subseteq \alpha} I_\star(X_S; Y_S)$ of a discrete
memoryless uncertain channel $K : \alpha \to \mathrm{Finset}\,\beta$. -/
def singleLetterZeroErrorCap (K : α → Finset β) : ℝ :=
  singleLetterZeroErrorCapBase (Real.exp 1) K

/-- Definitional unfolding of `singleLetterZeroErrorCap`. -/
lemma singleLetterZeroErrorCap_def (K : α → Finset β) :
    singleLetterZeroErrorCap K = singleLetterZeroErrorCapBase (Real.exp 1) K := (rfl)

/-- Base-$e$ single-letter zero-error capacity coincides with natural-logarithm capacity. -/
@[simp]
lemma singleLetterZeroErrorCapBase_exp_one (K : α → Finset β) :
    singleLetterZeroErrorCapBase (Real.exp 1) K = singleLetterZeroErrorCap K := (rfl)

/-- Single-letter zero-error capacity is bounded above by the supremum of maximal guessing leakage
over nonempty input subsets ($b > 1$):
$C_{0, b}^{(1)}(K) \le \sup_{\emptyset \ne S \subseteq \alpha} \mathcal{L}_{\star, b}(X_S \to Y_S)$.
-/
theorem singleLetterZeroErrorCapBase_le_sup_maximalGuessingLeakageBase
    {b : ℝ} (hb : 1 < b) (K : α → Finset β) [Finite α] [Nonempty α]
    (hK : ∀ x, (K x).Nonempty) :
    singleLetterZeroErrorCapBase b K ≤
      sSup { r : ℝ | ∃ (S : Finset α) (hS : S.Nonempty) (hK' : ∀ x ∈ S, (K x).Nonempty),
        let _ := nonempty_uncertainChannelOmega hS hK'
        r = maximalGuessingLeakageBase b (uncertainChannelInput K S)
          (uncertainChannelOutput K S) (uncertainChannelInput_finite K S)
          (uncertainChannelOutput_finite K S) } := by
  let _ := Fintype.ofFinite α
  rw [singleLetterZeroErrorCapBase_def]
  have hS₀ : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  have hK₀ : ∀ x ∈ (Finset.univ : Finset α), (K x).Nonempty := fun x _ ↦ hK x
  let _ := nonempty_uncertainChannelOmega hS₀ hK₀
  have hne : ({ r : ℝ | ∃ (S : Finset α), S.Nonempty ∧ (∀ x ∈ S, (K x).Nonempty) ∧
      r = maximinInfoBase b (uncertainChannelInput K S) (uncertainChannelOutput K S)
        (uncertainChannelInput_finite K S) }).Nonempty :=
    ⟨_, Finset.univ, hS₀, hK₀, rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ (S : Finset α) (hS : S.Nonempty)
      (hK' : ∀ x ∈ S, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega hS hK'
      r = maximalGuessingLeakageBase b (uncertainChannelInput K S)
        (uncertainChannelOutput K S) (uncertainChannelInput_finite K S)
        (uncertainChannelOutput_finite K S) } := by
    refine ⟨Real.logb b (Fintype.card α), ?_⟩
    rintro r ⟨S, hS, hK', rfl⟩
    let _ := nonempty_uncertainChannelOmega hS hK'
    have h1 := maximalGuessingLeakageBase_le_hartleyEntropyBase hb (uncertainChannelInput K S)
      (uncertainChannelOutput K S) (uncertainChannelInput_finite K S)
      (uncertainChannelOutput_finite K S)
    rw [hartleyEntropyBase_def] at h1
    have hcard_pos : (0 : ℝ) < (marginalFinset (uncertainChannelInput K S)
        (uncertainChannelInput_finite K S)).card := by
      exact_mod_cast card_marginalFinset_pos (uncertainChannelInput K S)
        (uncertainChannelInput_finite K S)
    have hcard_le : ((marginalFinset (uncertainChannelInput K S)
        (uncertainChannelInput_finite K S)).card : ℝ) ≤ Fintype.card α := by
      exact_mod_cast Finset.card_le_univ _
    exact h1.trans ((Real.logb_le_logb hb hcard_pos (by linarith)).mpr hcard_le)
  refine csSup_le hne ?_
  rintro r ⟨S, hS, hK', rfl⟩
  let _ := nonempty_uncertainChannelOmega hS hK'
  exact (maximinInfoBase_le_maximalGuessingLeakageBase hb
    (uncertainChannelInput K S) (uncertainChannelOutput K S)
    (uncertainChannelInput_finite K S) (uncertainChannelOutput_finite K S)).trans
    (le_csSup hbdd ⟨S, hS, hK', rfl⟩)

/-- Natural-logarithm single-letter zero-error capacity is bounded above by the supremum of
maximal guessing leakage over nonempty input subsets:
$C_0^{(1)}(K) \le \sup_{\emptyset \ne S \subseteq \alpha} \mathcal{L}_\star(X_S \to Y_S)$. -/
theorem singleLetterZeroErrorCap_le_sup_maximalGuessingLeakage
    (K : α → Finset β) [Finite α] [Nonempty α] (hK : ∀ x, (K x).Nonempty) :
    singleLetterZeroErrorCap K ≤
      sSup { r : ℝ | ∃ (S : Finset α) (hS : S.Nonempty) (hK' : ∀ x ∈ S, (K x).Nonempty),
        let _ := nonempty_uncertainChannelOmega hS hK'
        r = maximalGuessingLeakage (uncertainChannelInput K S)
          (uncertainChannelOutput K S) (uncertainChannelInput_finite K S)
          (uncertainChannelOutput_finite K S) } := by
  rw [singleLetterZeroErrorCap_def]
  simpa only [maximalGuessingLeakage_def] using
    singleLetterZeroErrorCapBase_le_sup_maximalGuessingLeakageBase
      (Real.one_lt_exp_iff.mpr zero_lt_one) K hK

/-- If the full-input channel pair $(X_\alpha, Y_\alpha)$ is base-$b$
$\varepsilon$-non-stochastically identifiable ($b > 1$), then
$C_{0, b}^{(1)}(K) \le \log_b\bigl(|\alpha|(1 - b^{-\varepsilon}) + 1\bigr)$. -/
theorem singleLetterZeroErrorCapBase_le_of_identifiable
    {b ε : ℝ} (hb : 1 < b) (K : α → Finset β) [Fintype α] [Nonempty α]
    (hK : ∀ x, (K x).Nonempty)
    (hId :
      let _ := nonempty_uncertainChannelOmega
        (Finset.univ_nonempty : (Finset.univ : Finset α).Nonempty) (fun x _ ↦ hK x)
      IsNonstochasticIdentifiableBase b ε (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ)) :
    singleLetterZeroErrorCapBase b K ≤
      Real.logb b (Fintype.card α * (1 - b ^ (-ε)) + 1) := by
  classical
  have hS₀ : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  have hK₀ : ∀ x ∈ (Finset.univ : Finset α), (K x).Nonempty := fun x _ ↦ hK x
  let _ := nonempty_uncertainChannelOmega hS₀ hK₀
  let X_full := uncertainChannelInput K Finset.univ
  let Y_full := uncertainChannelOutput K Finset.univ
  have hX_full := uncertainChannelInput_finite K Finset.univ
  have hY_full := uncertainChannelOutput_finite K Finset.univ
  have hId' : IsNonstochasticIdentifiableBase b ε X_full Y_full hX_full hY_full := hId
  have hmarg_full : (marginalFinset X_full hX_full).card = Fintype.card α := by
    have hset : marginalFinset X_full hX_full = Finset.univ := by
      ext x
      simp only [mem_marginalFinset, mem_marginalRange, Finset.mem_univ, iff_true]
      obtain ⟨y, hy⟩ := hK x
      exact ⟨uncertainChannelMk x y (Finset.mem_univ x) hy, rfl⟩
    rw [hset, Finset.card_univ]
  rw [singleLetterZeroErrorCapBase_def]
  refine csSup_le ⟨maximinInfoBase b X_full Y_full hX_full, ⟨Finset.univ, hS₀, hK₀, rfl⟩⟩ ?_
  rintro r ⟨S, hS, hK', rfl⟩
  let _ := nonempty_uncertainChannelOmega hS hK'
  let X_S := uncertainChannelInput K S
  let Y_S := uncertainChannelOutput K S
  have hX_S := uncertainChannelInput_finite K S
  let P_S := overlapPartitionFinset X_S Y_S hX_S
  have hP_pos : 1 ≤ P_S.card :=
    Finset.card_pos.mpr (overlapPartitionFinset_nonempty X_S Y_S hX_S)
  obtain ⟨B₀, hB₀⟩ := overlapPartitionFinset_nonempty X_S Y_S hX_S
  have hB_mem_S : ∀ B ∈ P_S, ∃ x ∈ B, x ∈ S := by
    intro B hB
    rcases (mem_overlapPartition X_S Y_S B).mp
      ((mem_overlapPartitionFinset X_S Y_S hX_S B).mp hB) with ⟨x, hx, rfl⟩
    rcases (mem_marginalRange X_S x).mp hx with ⟨p, rfl⟩
    exact ⟨X_S p, overlapConnected_self ⟨p, rfl⟩, uncertainChannelInput_mem p⟩
  choose rep hrep_mem hrep_S using fun B (hB : B ∈ P_S) ↦ hB_mem_S B hB
  let rep' : Set α → α := fun B ↦ if hB : B ∈ P_S then rep B hB else Classical.arbitrary α
  have hrep'_mem : ∀ B ∈ P_S, rep' B ∈ B := fun B hB ↦ by
    dsimp only [rep']; rw [dite_eq_left hB]; exact hrep_mem B hB
  have hrep'_S : ∀ B ∈ P_S, rep' B ∈ S := fun B hB ↦ by
    dsimp only [rep']; rw [dite_eq_left hB]; exact hrep_S B hB
  have hrep'_inj : Set.InjOn rep' P_S := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    have hdisj : Disjoint B₁ B₂ :=
      (isOverlapPartition_overlapPartition X_S Y_S).2.2.1 B₁
        ((mem_overlapPartitionFinset X_S Y_S hX_S B₁).mp hB₁) B₂
        ((mem_overlapPartitionFinset X_S Y_S hX_S B₂).mp hB₂) hne
    exact (Set.disjoint_left.mp hdisj) (hrep'_mem B₁ hB₁) (heq ▸ hrep'_mem B₂ hB₂)
  obtain ⟨y₀, hy₀⟩ := hK (rep' B₀)
  have hy₀_full : y₀ ∈ marginalRange Y_full :=
    ⟨uncertainChannelMk (rep' B₀) y₀ (Finset.mem_univ _) hy₀, rfl⟩
  have hy₀_notMem : ∀ B ∈ P_S.erase B₀, y₀ ∉ K (rep' B) := by
    intro B hB hyB
    rw [Finset.mem_erase] at hB
    rcases hB with ⟨hne, hBP⟩
    let p₀ := uncertainChannelMk (rep' B₀) y₀ (hrep'_S B₀ hB₀) hy₀
    let p₁ := uncertainChannelMk (rep' B) y₀ (hrep'_S B hBP) hyB
    have hconn : OverlapConnected X_S Y_S (rep' B₀) (rep' B) :=
      overlapConnected_of_mem_condRange ⟨p₀, rfl, rfl⟩ ⟨p₁, rfl, rfl⟩
    have hisol : IsOverlapIsolated X_S Y_S B₀ B :=
      (isOverlapPartition_overlapPartition X_S Y_S).2.2.2.2 B₀
        ((mem_overlapPartitionFinset X_S Y_S hX_S B₀).mp hB₀) B
        ((mem_overlapPartitionFinset X_S Y_S hX_S B).mp hBP) (Ne.symm hne)
    exact hisol (rep' B₀) (hrep'_mem B₀ hB₀) (rep' B) (hrep'_mem B hBP) hconn
  have hdisj_fiber :
      Disjoint (condFinset X_full Y_full hX_full y₀) ((P_S.erase B₀).image rep') := by
    rw [Finset.disjoint_left]
    intro x hx_cond hx_img
    rcases Finset.mem_image.mp hx_img with ⟨B, hB, rfl⟩
    rcases (mem_condRange X_full Y_full y₀ (rep' B)).mp
      ((mem_condFinset X_full Y_full hX_full y₀ (rep' B)).mp hx_cond) with ⟨p, hpX, hpY⟩
    have hmem : Y_full p ∈ K (X_full p) := uncertainChannelOutput_mem p
    rw [hpX, hpY] at hmem
    exact hy₀_notMem B hB hmem
  have hsum_le :
      (condFinset X_full Y_full hX_full y₀).card + ((P_S.erase B₀).image rep').card ≤
        Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj_fiber, ← Finset.card_univ]
    exact Finset.card_le_univ _
  have himg_card : ((P_S.erase B₀).image rep').card = P_S.card - 1 := by
    rw [Finset.card_image_of_injOn (hrep'_inj.mono (Finset.erase_subset B₀ P_S)),
      Finset.card_erase_of_mem hB₀]
  have hP_nat_le : P_S.card ≤ Fintype.card α - (condFinset X_full Y_full hX_full y₀).card + 1 := by
    omega
  have hcond_le_univ : (condFinset X_full Y_full hX_full y₀).card ≤ Fintype.card α :=
    Finset.card_le_univ _
  have hP_real_le : (P_S.card : ℝ) ≤
      (Fintype.card α : ℝ) - (condFinset X_full Y_full hX_full y₀).card + 1 := by
    have hcast : ((P_S.card : ℕ) : ℝ) ≤
        (((Fintype.card α - (condFinset X_full Y_full hX_full y₀).card + 1 : ℕ)) : ℝ) := by
      exact_mod_cast hP_nat_le
    rwa [Nat.cast_add, Nat.cast_sub hcond_le_univ, Nat.cast_one] at hcast
  have hpt := (isNonstochasticIdentifiableBase_iff_forall hb X_full Y_full hX_full hY_full).mp
    hId' y₀ hy₀_full
  rw [hmarg_full] at hpt
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have hM_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : (0 : ℝ) < (condFinset X_full Y_full hX_full y₀).card := by
    exact_mod_cast card_condFinset_pos X_full Y_full hX_full hy₀_full
  have hratio_le : (Fintype.card α : ℝ) / (condFinset X_full Y_full hX_full y₀).card ≤ b ^ ε :=
    (Real.logb_le_iff_le_rpow hb (div_pos hM_pos hc_pos)).mp hpt
  have hbε_pos : 0 < b ^ ε := Real.rpow_pos_of_pos hb_pos ε
  have hc_ge : (Fintype.card α : ℝ) * b ^ (-ε) ≤
      (condFinset X_full Y_full hX_full y₀).card := by
    rw [Real.rpow_neg hb_pos.le, ← div_eq_mul_inv, div_le_iff₀ hbε_pos]
    have h := (div_le_iff₀ hc_pos).mp hratio_le
    linarith
  have hP_pos_real : (0 : ℝ) < P_S.card := Nat.cast_pos.mpr hP_pos
  have hrhs_pos : (0 : ℝ) < Fintype.card α * (1 - b ^ (-ε)) + 1 := by linarith
  rw [maximinInfoBase_def]
  exact (Real.logb_le_logb hb hP_pos_real hrhs_pos).mpr (by linarith)

/-- If the full-input channel pair $(X_\alpha, Y_\alpha)$ is $\varepsilon$-non-stochastically
identifiable, then $C_0^{(1)}(K) \le \log\bigl(|\alpha|(1 - e^{-\varepsilon}) + 1\bigr)$. -/
theorem singleLetterZeroErrorCap_le_of_identifiable
    {ε : ℝ} (K : α → Finset β) [Fintype α] [Nonempty α]
    (hK : ∀ x, (K x).Nonempty)
    (hId :
      let _ := nonempty_uncertainChannelOmega
        (Finset.univ_nonempty : (Finset.univ : Finset α).Nonempty) (fun x _ ↦ hK x)
      IsNonstochasticIdentifiable ε (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ)) :
    singleLetterZeroErrorCap K ≤
      Real.log (Fintype.card α * (1 - Real.exp (-ε)) + 1) := by
  have hS₀ : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  have hK₀ : ∀ x ∈ (Finset.univ : Finset α), (K x).Nonempty := fun x _ ↦ hK x
  let _ := nonempty_uncertainChannelOmega hS₀ hK₀
  have hId_base : IsNonstochasticIdentifiableBase (Real.exp 1) ε
      (uncertainChannelInput K Finset.univ) (uncertainChannelOutput K Finset.univ)
      (uncertainChannelInput_finite K Finset.univ)
      (uncertainChannelOutput_finite K Finset.univ) := by
    rw [isNonstochasticIdentifiableBase_def, guessingLeakageBase_exp_one]
    exact hId
  have h := singleLetterZeroErrorCapBase_le_of_identifiable
    (Real.one_lt_exp_iff.mpr zero_lt_one) K hK hId_base
  rw [singleLetterZeroErrorCap_def]
  have hexp : Real.exp 1 ^ (-ε) = Real.exp (-ε) := by
    rw [← Real.exp_mul, one_mul]
  simpa [Real.logb, Real.log_exp, hexp] using h

end ZeroErrorCapacity

end PaperLib.InformationTheory
