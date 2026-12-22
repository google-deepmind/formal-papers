module

public import Mathlib.Data.Fin.VecNotation

/-!
# Modes and Unimodality of Finite Sequences

This module develops order-theoretic properties of modes and unimodality for finite sequences
`Fin n → α` valued in a preordered type `α`:

- Modes (`IsModeOfFin`) and unimodality (`IsUnimodalFin`), upper-bound attainment at any mode
  (`IsModeOfFin.le_mode`, `IsUnimodalFin.le_mode`), and characterization via adjacent step
  inequalities (`isModeOfFin_iff_adjacent`, `IsModeOfFin.of_adjacent`).
- Unimodality of monotone, antitone, and constant sequences (`isModeOfFin_last_of_monotone`,
  `IsUnimodalFin.of_monotone`, `isModeOfFin_zero_of_antitone`, `IsUnimodalFin.of_antitone`,
  `IsUnimodalFin.const`).
- Invariance under order isomorphisms (`OrderIso.isModeOfFin_iff`, `OrderIso.isUnimodalFin_iff`)
  and index reversal (`isModeOfFin_comp_rev_iff`, `isUnimodalFin_comp_rev_iff`).
- Strict interior-peak (`isModeOfFin_one_peak`, `not_isModeOfFin_zero_peak`, `isUnimodalFin_peak`)
  and non-unimodal valley (`not_isUnimodalFin_valley`) witnesses on `Fin 3 → ℕ`, together with
  nontrivial existential separation witnesses.

## Main declarations

- `IsModeOfFin`, `IsUnimodalFin`, `IsUnimodalFin.mode`: modes and unimodality of finite sequences
  `Fin n → α`.
- `isModeOfFin_iff_adjacent`, `IsModeOfFin.of_adjacent`: adjacent-step characterization of modes.
- `IsUnimodalFin.of_monotone`, `IsUnimodalFin.of_antitone`, `IsUnimodalFin.const`: monotonicity,
  antitonicity, and constant-sequence unimodality.
- `OrderIso.isModeOfFin_iff`, `OrderIso.isUnimodalFin_iff`, `isModeOfFin_comp_rev_iff`,
  `isUnimodalFin_comp_rev_iff`: order-isomorphism invariance and index-reversal symmetry.
- `isModeOfFin_one_peak`, `not_isModeOfFin_zero_peak`, `isUnimodalFin_peak`,
  `not_isUnimodalFin_valley`: nontrivial positive and negative separation witnesses.
-/

@[expose] public section

section UnimodalFinPreorder

variable {α : Type*} [Preorder α] {n : ℕ}

/-- An index $k \in \mathrm{Fin}\, n$ is a mode of a finite sequence
$a : \mathrm{Fin}\, n \to \alpha$ if $a$ is non-decreasing up to $k$ ($a_i \le a_j$ for
$i \le j \le k$) and non-increasing from $k$ onwards ($a_j \le a_i$ for $k \le i \le j$). -/
def IsModeOfFin (a : Fin n → α) (k : Fin n) : Prop :=
  (∀ i j : Fin n, i ≤ j → j ≤ k → a i ≤ a j) ∧
    (∀ i j : Fin n, k ≤ i → i ≤ j → a j ≤ a i)

/-- Definitional equality for `IsModeOfFin`. -/
lemma isModeOfFin_def (a : Fin n → α) (k : Fin n) :
    IsModeOfFin a k =
      ((∀ i j : Fin n, i ≤ j → j ≤ k → a i ≤ a j) ∧
        (∀ i j : Fin n, k ≤ i → i ≤ j → a j ≤ a i)) :=
  rfl

/-- Unfolding equivalence characterizing `IsModeOfFin a k` by non-decreasing behavior up to $k$
and non-increasing behavior from $k$ onwards. -/
@[simp, grind =]
lemma isModeOfFin_iff {a : Fin n → α} {k : Fin n} :
    IsModeOfFin a k ↔
      (∀ i j : Fin n, i ≤ j → j ≤ k → a i ≤ a j) ∧
        (∀ i j : Fin n, k ≤ i → i ≤ j → a j ≤ a i) :=
  Iff.rfl

/-- If $k$ is a mode of $a : \mathrm{Fin}\, n \to \alpha$, then $a$ is non-decreasing on
$\{0, \dots, k\}$. -/
lemma IsModeOfFin.mono_left {a : Fin n → α} {k : Fin n} (h : IsModeOfFin a k)
    {i j : Fin n} (hij : i ≤ j) (hjk : j ≤ k) : a i ≤ a j :=
  h.1 i j hij hjk

/-- If $k$ is a mode of $a : \mathrm{Fin}\, n \to \alpha$, then $a$ is non-increasing on
$\{k, \dots, n - 1\}$. -/
lemma IsModeOfFin.anti_right {a : Fin n → α} {k : Fin n} (h : IsModeOfFin a k)
    {i j : Fin n} (hki : k ≤ i) (hij : i ≤ j) : a j ≤ a i :=
  h.2 i j hki hij

/-- If $k$ is a mode of $a : \mathrm{Fin}\, n \to \alpha$, then $a_k$ is an upper bound of $a$. -/
theorem IsModeOfFin.le_mode {a : Fin n → α} {k : Fin n} (h : IsModeOfFin a k) (i : Fin n) :
    a i ≤ a k := by
  rcases le_total i k with hik | hki
  · exact h.mono_left hik le_rfl
  · exact h.anti_right le_rfl hki

/-- Characterization of a mode $k \in \mathrm{Fin}\, n$ by adjacent comparisons:
$a_i \le a_{i+1}$ for every $i < k$ with $i + 1 < n$, and $a_{j+1} \le a_j$ for every $j \ge k$
with $j + 1 < n$. -/
theorem isModeOfFin_iff_adjacent {a : Fin n → α} {k : Fin n} :
    IsModeOfFin a k ↔
      (∀ (i : Fin n) (hi : i.val + 1 < n), i < k → a i ≤ a ⟨i.val + 1, hi⟩) ∧
        (∀ (j : Fin n) (hj : j.val + 1 < n), k ≤ j → a ⟨j.val + 1, hj⟩ ≤ a j) := by
  refine ⟨fun h ↦ ⟨fun i hi hik ↦ h.mono_left (Nat.le_succ i.val) hik,
      fun j hj hkj ↦ h.anti_right hkj (Nat.le_succ j.val)⟩,
    fun h ↦ ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ hij hjk ↦ ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hki hij ↦ ?_⟩⟩
  · rw [Fin.mk_le_mk] at hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      have hm : m < n := Nat.lt_of_succ_lt hj
      have hmk : (⟨m, hm⟩ : Fin n) < k := Nat.lt_of_succ_le hjk
      exact le_trans (ih hm (le_of_lt hmk)) (h.1 ⟨m, hm⟩ hj hmk)
  · rw [Fin.mk_le_mk] at hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m him ih =>
      have hm : m < n := Nat.lt_of_succ_lt hj
      exact le_trans (h.2 ⟨m, hm⟩ hj (le_trans hki him)) (ih hm)

/-- Constructor for `IsModeOfFin` from adjacent step inequalities. -/
lemma IsModeOfFin.of_adjacent {a : Fin n → α} {k : Fin n}
    (hleft : ∀ (i : Fin n) (hi : i.val + 1 < n), i < k → a i ≤ a ⟨i.val + 1, hi⟩)
    (hright : ∀ (j : Fin n) (hj : j.val + 1 < n), k ≤ j → a ⟨j.val + 1, hj⟩ ≤ a j) :
    IsModeOfFin a k :=
  isModeOfFin_iff_adjacent.mpr ⟨hleft, hright⟩

/-- A finite sequence $a : \mathrm{Fin}\, n \to \alpha$ is unimodal if there exists a mode
$k \in \mathrm{Fin}\, n$. -/
def IsUnimodalFin (a : Fin n → α) : Prop :=
  ∃ k : Fin n, IsModeOfFin a k

/-- Definitional equality for `IsUnimodalFin`. -/
lemma isUnimodalFin_def (a : Fin n → α) :
    IsUnimodalFin a = (∃ k : Fin n, IsModeOfFin a k) :=
  rfl

/-- Unfolding equivalence characterizing `IsUnimodalFin a` by the existence of a mode
$k \in \mathrm{Fin}\, n$. -/
@[simp, grind =]
lemma isUnimodalFin_iff {a : Fin n → α} :
    IsUnimodalFin a ↔ ∃ k : Fin n, IsModeOfFin a k :=
  Iff.rfl

/-- Extract a chosen mode of a unimodal finite sequence $a : \mathrm{Fin}\, n \to \alpha$. -/
noncomputable def IsUnimodalFin.mode {a : Fin n → α} (h : IsUnimodalFin a) : Fin n :=
  Exists.choose h

/-- Definitional equality for `IsUnimodalFin.mode`. -/
lemma IsUnimodalFin.mode_def {a : Fin n → α} (h : IsUnimodalFin a) :
    h.mode = Exists.choose h :=
  rfl

/-- The chosen mode of a unimodal finite sequence $a : \mathrm{Fin}\, n \to \alpha$ satisfies
`IsModeOfFin`. -/
lemma IsUnimodalFin.isModeOfFin_mode {a : Fin n → α} (h : IsUnimodalFin a) :
    IsModeOfFin a h.mode :=
  Exists.choose_spec h

/-- The chosen mode of a unimodal finite sequence $a : \mathrm{Fin}\, n \to \alpha$ attains an
upper bound of $a$. -/
theorem IsUnimodalFin.le_mode {a : Fin n → α} (h : IsUnimodalFin a) (i : Fin n) :
    a i ≤ a h.mode :=
  h.isModeOfFin_mode.le_mode i

/-- For a monotone sequence on $\mathrm{Fin}\, (n + 1)$, the last index is a mode. -/
theorem isModeOfFin_last_of_monotone {a : Fin (n + 1) → α} (ha : Monotone a) :
    IsModeOfFin a (Fin.last n) :=
  ⟨fun _ _ hij _ ↦ ha hij, fun i j hki hij ↦ by
    obtain rfl : i = Fin.last n := le_antisymm (Fin.le_last i) hki
    obtain rfl : j = Fin.last n := le_antisymm (Fin.le_last j) hij
    exact le_rfl⟩

/-- Every monotone sequence on $\mathrm{Fin}\, (n + 1)$ is unimodal. -/
theorem IsUnimodalFin.of_monotone {a : Fin (n + 1) → α} (ha : Monotone a) :
    IsUnimodalFin a :=
  ⟨Fin.last n, isModeOfFin_last_of_monotone ha⟩

/-- For an antitone sequence on $\mathrm{Fin}\, (n + 1)$, the index $0$ is a mode. -/
theorem isModeOfFin_zero_of_antitone {a : Fin (n + 1) → α} (ha : Antitone a) :
    IsModeOfFin a 0 :=
  ⟨fun i j hij hjk ↦ by
    obtain rfl : j = 0 := le_antisymm hjk (Fin.zero_le j)
    obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le i)
    exact le_rfl,
    fun _ _ _ hij ↦ ha hij⟩

/-- Every antitone sequence on $\mathrm{Fin}\, (n + 1)$ is unimodal. -/
theorem IsUnimodalFin.of_antitone {a : Fin (n + 1) → α} (ha : Antitone a) :
    IsUnimodalFin a :=
  ⟨0, isModeOfFin_zero_of_antitone ha⟩

variable (n) in
/-- Every constant sequence on $\mathrm{Fin}\, (n + 1)$ is unimodal. -/
theorem IsUnimodalFin.const (c : α) :
    IsUnimodalFin (fun _ : Fin (n + 1) ↦ c) :=
  IsUnimodalFin.of_monotone monotone_const

/-- Invariance of `IsModeOfFin` under post-composition with an order isomorphism. -/
theorem OrderIso.isModeOfFin_iff {β : Type*} [Preorder β] (e : α ≃o β) {a : Fin n → α}
    {k : Fin n} :
    IsModeOfFin (e ∘ a) k ↔ IsModeOfFin a k := by
  simp only [_root_.isModeOfFin_iff, Function.comp_apply, OrderIso.le_iff_le]

/-- Invariance of `IsUnimodalFin` under post-composition with an order isomorphism. -/
theorem OrderIso.isUnimodalFin_iff {β : Type*} [Preorder β] (e : α ≃o β) {a : Fin n → α} :
    IsUnimodalFin (e ∘ a) ↔ IsUnimodalFin a :=
  exists_congr fun _ ↦ e.isModeOfFin_iff

/-- Reversing a finite sequence via `Fin.rev` maps a mode $k$ to $k.\mathrm{rev}$. -/
theorem isModeOfFin_comp_rev_iff {a : Fin n → α} {k : Fin n} :
    IsModeOfFin (a ∘ Fin.rev) k ↔ IsModeOfFin a k.rev := by
  constructor
  · intro h
    refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
    · have h1 : k ≤ j.rev := Fin.le_rev_iff.mpr hjk
      have h2 : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
      simpa only [Function.comp_apply, Fin.rev_rev] using h.anti_right h1 h2
    · have h1 : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
      have h2 : i.rev ≤ k := Fin.rev_le_iff.mpr hki
      simpa only [Function.comp_apply, Fin.rev_rev] using h.mono_left h1 h2
  · intro h
    refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
    · exact h.anti_right (Fin.rev_le_rev.mpr hjk) (Fin.rev_le_rev.mpr hij)
    · exact h.mono_left (Fin.rev_le_rev.mpr hij) (Fin.rev_le_rev.mpr hki)

/-- Reversing a finite sequence via `Fin.rev` preserves unimodality. -/
theorem isUnimodalFin_comp_rev_iff {a : Fin n → α} :
    IsUnimodalFin (a ∘ Fin.rev) ↔ IsUnimodalFin a := by
  rw [isUnimodalFin_iff, isUnimodalFin_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k.rev, isModeOfFin_comp_rev_iff.mp hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k.rev, isModeOfFin_comp_rev_iff.mpr ?_⟩⟩
  rwa [Fin.rev_rev]

end UnimodalFinPreorder

section UnimodalFinWitnesses

/-- Positive witness with a strict interior mode: index $1 \in \mathrm{Fin}\, 3$ is a mode of
$(0, 2, 0)$. -/
theorem isModeOfFin_one_peak :
    IsModeOfFin (![0, 2, 0] : Fin 3 → ℕ) 1 := by
  rw [isModeOfFin_iff]
  decide

/-- Negative witness for `IsModeOfFin`: index $0 \in \mathrm{Fin}\, 3$ is not a mode of the
interior-peak sequence $(0, 2, 0)$. -/
theorem not_isModeOfFin_zero_peak :
    ¬ IsModeOfFin (![0, 2, 0] : Fin 3 → ℕ) 0 := by
  rw [isModeOfFin_iff]
  decide

/-- The strict interior-peak sequence $(0, 2, 0) : \mathrm{Fin}\, 3 \to \mathbb{N}$ is unimodal. -/
theorem isUnimodalFin_peak :
    IsUnimodalFin (![0, 2, 0] : Fin 3 → ℕ) :=
  ⟨1, isModeOfFin_one_peak⟩

/-- Negative witness for `IsUnimodalFin`: the valley sequence
$(1, 0, 1) : \mathrm{Fin}\, 3 \to \mathbb{N}$ is not unimodal. -/
theorem not_isUnimodalFin_valley :
    ¬ IsUnimodalFin (![1, 0, 1] : Fin 3 → ℕ) := by
  simp only [isUnimodalFin_iff, isModeOfFin_iff]
  decide

/-- Positive witness for `IsModeOfFin` on a nontrivial index and value carrier. -/
theorem exists_nontrivial_isModeOfFin :
    ∃ (n : ℕ) (a : Fin n → ℕ) (k : Fin n), Nontrivial (Fin n) ∧ IsModeOfFin a k :=
  ⟨3, ![0, 2, 0], 1, inferInstance, isModeOfFin_one_peak⟩

/-- Negative witness for `IsModeOfFin` on a nontrivial index and value carrier. -/
theorem exists_nontrivial_not_isModeOfFin :
    ∃ (n : ℕ) (a : Fin n → ℕ) (k : Fin n), Nontrivial (Fin n) ∧ ¬ IsModeOfFin a k :=
  ⟨3, ![0, 2, 0], 0, inferInstance, not_isModeOfFin_zero_peak⟩

/-- Positive witness for `IsUnimodalFin` on a nontrivial index and value carrier. -/
theorem exists_nontrivial_isUnimodalFin :
    ∃ (n : ℕ) (a : Fin n → ℕ), Nontrivial (Fin n) ∧ IsUnimodalFin a :=
  ⟨3, ![0, 2, 0], inferInstance, isUnimodalFin_peak⟩

/-- Negative witness for `IsUnimodalFin` on a nontrivial index and value carrier. -/
theorem exists_nontrivial_not_isUnimodalFin :
    ∃ (n : ℕ) (a : Fin n → ℕ), Nontrivial (Fin n) ∧ ¬ IsUnimodalFin a :=
  ⟨3, ![1, 0, 1], inferInstance, not_isUnimodalFin_valley⟩

end UnimodalFinWitnesses
