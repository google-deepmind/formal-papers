module

public import PaperLib.Topology.SelectionPrinciples.Basic

/-!
# Topological Selection Games $\mathsf{G}_{\mathrm{fin}}$ and $\mathsf{G}_1$

Scheepers--Aurichi--Dias two-player selection games $\mathsf{G}_{\mathrm{fin}}(\mathcal{F},
\mathcal{G})$ and $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$ on arbitrary set families
$\mathcal{F}, \mathcal{G} \subseteq \mathcal{P}(Y)$:

- Finite-selection game $\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$: Player I chooses
  sets $\sigma(s) \in \mathcal{F}$ along finite histories $s : \mathrm{List}\,(\mathrm{Finset}\,Y)$
  (`PaperLib.Topology.IsFinGameStrategy`), Player II responds with finite subsets
  $F_n \subseteq \sigma(F_0, \dots, F_{n-1})$ (`PaperLib.Topology.IsLegalFinPlay`), and $\sigma$ is
  winning for Player I when $\bigcup_n F_n \notin \mathcal{G}$
  (`PaperLib.Topology.IsWinningFinOne`, `PaperLib.Topology.HasWinningFinStrategyOne`).
- Single-selection game $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$: Player I chooses sets
  $\sigma(s) \in \mathcal{F}$ along finite histories $s : \mathrm{List}\,Y$
  (`PaperLib.Topology.IsSingleGameStrategy`), Player II responds with single elements
  $u_n \in \sigma(u_0, \dots, u_{n-1})$ (`PaperLib.Topology.IsLegalSinglePlay`), and $\sigma$ is
  winning for Player I when $\{u_n : n \in \mathbb{N}\} \notin \mathcal{G}$
  (`PaperLib.Topology.IsWinningSingleOne`, `PaperLib.Topology.HasWinningSingleStrategyOne`).
- Selection--game bridges (`HasFinSelection.of_not_hasWinningFinStrategyOne`,
  `HasSingleSelection.of_not_hasWinningSingleStrategyOne`,
  `HasWinningFinStrategyOne.hasWinningSingleStrategyOne`), subcover-shrinking strategy reductions
  (`IsWinningFinOne.of_subset`, `exists_countable_isWinningFinOne`), proper-versus-unrestricted
  cover equivalences (`properOpenCovers` vs `unrestrictedCoversIn`), and concrete witnesses on
  $\mathbb{N}$ and $\mathbb{N} \to \mathrm{Bool}$.

## Main declarations

- `PaperLib.Topology.IsFinGameStrategy`, `PaperLib.Topology.IsLegalFinPlay`,
  `PaperLib.Topology.IsWinningFinOne`, `PaperLib.Topology.HasWinningFinStrategyOne` (with `_def`,
  `_iff`, `.mono`, and helper lemmas).
- `PaperLib.Topology.IsSingleGameStrategy`, `PaperLib.Topology.IsLegalSinglePlay`,
  `PaperLib.Topology.IsWinningSingleOne`, `PaperLib.Topology.HasWinningSingleStrategyOne` (with
  `_def`, `_iff`, `.mono`, and helper lemmas).
- `PaperLib.Topology.HasFinSelection.of_not_hasWinningFinStrategyOne`,
  `PaperLib.Topology.HasSingleSelection.of_not_hasWinningSingleStrategyOne`,
  `PaperLib.Topology.HasWinningFinStrategyOne.hasWinningSingleStrategyOne`.
- `PaperLib.Topology.IsWinningFinOne.of_subset`, `PaperLib.Topology.IsWinningSingleOne.of_subset`,
  `PaperLib.Topology.exists_countable_isWinningFinOne`,
  `PaperLib.Topology.exists_countable_isWinningSingleOne`.
- `PaperLib.Topology.hasFinSelection_properCoversIn_iff_unrestricted`,
  `PaperLib.Topology.hasSingleSelection_properCoversIn_iff_unrestricted`,
  `PaperLib.Topology.hasWinningFinStrategyOne_properCoversIn_iff_unrestricted`,
  `PaperLib.Topology.hasWinningSingleStrategyOne_properCoversIn_iff_unrestricted`,
  `PaperLib.Topology.hasFinSelection_properOpenCovers_iff_unrestricted`,
  `PaperLib.Topology.hasSingleSelection_properOpenCovers_iff_unrestricted`,
  `PaperLib.Topology.hasWinningFinStrategyOne_properOpenCovers_iff_unrestricted`,
  `PaperLib.Topology.hasWinningSingleStrategyOne_properOpenCovers_iff_unrestricted`.
- `PaperLib.Topology.not_hasWinningSingleStrategyOne_gammaCoversIn_nat`,
  `PaperLib.Topology.not_hasWinningFinStrategyOne_gammaCoversIn_nat`,
  `PaperLib.Topology.hasWinningFinStrategyOne_properCoversIn_gammaCoversIn_nat`,
  `PaperLib.Topology.hasWinningSingleStrategyOne_properCoversIn_gammaCoversIn_nat`,
  `PaperLib.Topology.exists_hasWinningSingleStrategyOne_not_hasWinningFinStrategyOne`.

## References

* Renan Maneli Mezabarba, *Pointless proofs of the Menger and Rothberger games*,
  arXiv:2102.12901 (2021) (source licensed under CC BY 4.0).
-/

public section

open _root_.Topology

namespace PaperLib.Topology

/-! ### Finite-selection game $\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$ -/

section FinSelectionGame

variable {Y : Type*} {ℱ ℱ' 𝒢 𝒢' : Set (Set Y)}

/-- A Player I strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$: a map sending
every finite sequence of Player II's `Finset Y` moves to a member of $\mathcal{F}$. -/
def IsFinGameStrategy (ℱ : Set (Set Y)) (σ : List (Finset Y) → Set Y) : Prop :=
  ∀ s : List (Finset Y), σ s ∈ ℱ

theorem isFinGameStrategy_def (ℱ : Set (Set Y)) (σ : List (Finset Y) → Set Y) :
    IsFinGameStrategy ℱ σ = (∀ s : List (Finset Y), σ s ∈ ℱ) := by rfl

@[grind =] theorem isFinGameStrategy_iff {ℱ : Set (Set Y)}
    {σ : List (Finset Y) → Set Y} :
    IsFinGameStrategy ℱ σ ↔ ∀ s : List (Finset Y), σ s ∈ ℱ := by rfl

/-- Evaluating a `Fin` game strategy at any finite history yields a member of $\mathcal{F}$. -/
theorem IsFinGameStrategy.mem {σ : List (Finset Y) → Set Y} (h : IsFinGameStrategy ℱ σ)
    (s : List (Finset Y)) : σ s ∈ ℱ := h s

/-- Monotonicity of `IsFinGameStrategy` in the family $\mathcal{F}$. -/
theorem IsFinGameStrategy.mono {σ : List (Finset Y) → Set Y} (h : IsFinGameStrategy ℱ σ)
    (hℱ : ℱ ⊆ ℱ') : IsFinGameStrategy ℱ' σ := fun s ↦ hℱ (h s)

/-- A sequence $F : \mathbb{N} \to \mathrm{Finset}\,Y$ is a legal Player II play against $\sigma$
in $\mathsf{G}_{\mathrm{fin}}$ if $F(n) \subseteq \sigma(F_0, \dots, F_{n-1})$ for all $n$. -/
def IsLegalFinPlay (σ : List (Finset Y) → Set Y) (F : ℕ → Finset Y) : Prop :=
  ∀ n : ℕ, (F n : Set Y) ⊆ σ (List.ofFn fun i : Fin n ↦ F i)

theorem isLegalFinPlay_def (σ : List (Finset Y) → Set Y) (F : ℕ → Finset Y) :
    IsLegalFinPlay σ F = (∀ n : ℕ, (F n : Set Y) ⊆ σ (List.ofFn fun i : Fin n ↦ F i)) := by rfl

@[grind =] theorem isLegalFinPlay_iff {σ : List (Finset Y) → Set Y} {F : ℕ → Finset Y} :
    IsLegalFinPlay σ F ↔ ∀ n : ℕ, (F n : Set Y) ⊆ σ (List.ofFn fun i : Fin n ↦ F i) := by rfl

/-- In a legal $\mathsf{G}_{\mathrm{fin}}$ play against $\sigma$, the $n$-th move is a subset of
$\sigma(F_0, \dots, F_{n-1})$. -/
theorem IsLegalFinPlay.subset {σ : List (Finset Y) → Set Y} {F : ℕ → Finset Y}
    (h : IsLegalFinPlay σ F) (n : ℕ) :
    (F n : Set Y) ⊆ σ (List.ofFn fun i : Fin n ↦ F i) := h n

/-- A legal play against a pointwise smaller strategy $\tau$ remains legal against $\sigma$. -/
theorem IsLegalFinPlay.of_subset {σ τ : List (Finset Y) → Set Y} {F : ℕ → Finset Y}
    (h : IsLegalFinPlay τ F) (hsub : ∀ s, τ s ⊆ σ s) : IsLegalFinPlay σ F :=
  fun n ↦ (h n).trans (hsub _)

/-- A strategy $\sigma$ is winning for Player I in $\mathsf{G}_{\mathrm{fin}}(\mathcal{F},
\mathcal{G})$ if it is a valid $\mathcal{F}$-strategy and every legal play $F$ has
$\bigcup_n F(n) \notin \mathcal{G}$. -/
def IsWinningFinOne (ℱ 𝒢 : Set (Set Y)) (σ : List (Finset Y) → Set Y) : Prop :=
  IsFinGameStrategy ℱ σ ∧ ∀ F : ℕ → Finset Y, IsLegalFinPlay σ F → (⋃ n : ℕ, (F n : Set Y)) ∉ 𝒢

theorem isWinningFinOne_def (ℱ 𝒢 : Set (Set Y)) (σ : List (Finset Y) → Set Y) :
    IsWinningFinOne ℱ 𝒢 σ =
      (IsFinGameStrategy ℱ σ ∧
        ∀ F : ℕ → Finset Y, IsLegalFinPlay σ F → (⋃ n : ℕ, (F n : Set Y)) ∉ 𝒢) := by rfl

@[grind =] theorem isWinningFinOne_iff {ℱ 𝒢 : Set (Set Y)}
    {σ : List (Finset Y) → Set Y} :
    IsWinningFinOne ℱ 𝒢 σ ↔
      IsFinGameStrategy ℱ σ ∧
        ∀ F : ℕ → Finset Y, IsLegalFinPlay σ F → (⋃ n : ℕ, (F n : Set Y)) ∉ 𝒢 := by rfl

/-- A winning Player I strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$ is a
valid $\mathcal{F}$-strategy. -/
theorem IsWinningFinOne.isFinGameStrategy {σ : List (Finset Y) → Set Y}
    (h : IsWinningFinOne ℱ 𝒢 σ) : IsFinGameStrategy ℱ σ := h.1

/-- Every legal play against a winning $\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$
strategy has union outside $\mathcal{G}$. -/
theorem IsWinningFinOne.not_mem {σ : List (Finset Y) → Set Y} (h : IsWinningFinOne ℱ 𝒢 σ)
    {F : ℕ → Finset Y} (hF : IsLegalFinPlay σ F) : (⋃ n : ℕ, (F n : Set Y)) ∉ 𝒢 := h.2 F hF

/-- Monotonicity of `IsWinningFinOne`: enlarging $\mathcal{F}$ and shrinking $\mathcal{G}$
preserves winning strategies for Player I. -/
theorem IsWinningFinOne.mono {σ : List (Finset Y) → Set Y} (h : IsWinningFinOne ℱ 𝒢 σ)
    (hℱ : ℱ ⊆ ℱ') (h𝒢 : 𝒢' ⊆ 𝒢) : IsWinningFinOne ℱ' 𝒢' σ :=
  ⟨h.1.mono hℱ, fun F hF hmem ↦ h.2 F hF (h𝒢 hmem)⟩

/-- Player I has a winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$. -/
def HasWinningFinStrategyOne (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∃ σ, IsWinningFinOne ℱ 𝒢 σ

theorem hasWinningFinStrategyOne_def (ℱ 𝒢 : Set (Set Y)) :
    HasWinningFinStrategyOne ℱ 𝒢 = ∃ σ, IsWinningFinOne ℱ 𝒢 σ := by rfl

@[grind =] theorem hasWinningFinStrategyOne_iff {ℱ 𝒢 : Set (Set Y)} :
    HasWinningFinStrategyOne ℱ 𝒢 ↔ ∃ σ, IsWinningFinOne ℱ 𝒢 σ := by rfl

/-- An explicit winning strategy witnesses `HasWinningFinStrategyOne`. -/
theorem IsWinningFinOne.hasWinningFinStrategyOne {σ : List (Finset Y) → Set Y}
    (h : IsWinningFinOne ℱ 𝒢 σ) : HasWinningFinStrategyOne ℱ 𝒢 := ⟨σ, h⟩

/-- Monotonicity of `HasWinningFinStrategyOne`: enlarging $\mathcal{F}$ and shrinking $\mathcal{G}$
preserves existence of a winning Player I strategy. -/
theorem HasWinningFinStrategyOne.mono (h : HasWinningFinStrategyOne ℱ 𝒢) (hℱ : ℱ ⊆ ℱ')
    (h𝒢 : 𝒢' ⊆ 𝒢) : HasWinningFinStrategyOne ℱ' 𝒢' :=
  let ⟨σ, hσ⟩ := h; ⟨σ, hσ.mono hℱ h𝒢⟩

end FinSelectionGame

/-! ### Single-selection game $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$ -/

section SingleSelectionGame

variable {Y : Type*} {ℱ ℱ' 𝒢 𝒢' : Set (Set Y)}

/-- A Player I strategy in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$: a map sending every finite
sequence of Player II's elements of $Y$ to a member of $\mathcal{F}$. -/
def IsSingleGameStrategy (ℱ : Set (Set Y)) (σ : List Y → Set Y) : Prop :=
  ∀ s : List Y, σ s ∈ ℱ

theorem isSingleGameStrategy_def (ℱ : Set (Set Y)) (σ : List Y → Set Y) :
    IsSingleGameStrategy ℱ σ = (∀ s : List Y, σ s ∈ ℱ) := by rfl

@[grind =] theorem isSingleGameStrategy_iff {ℱ : Set (Set Y)} {σ : List Y → Set Y} :
    IsSingleGameStrategy ℱ σ ↔ ∀ s : List Y, σ s ∈ ℱ := by rfl

/-- Evaluating a single-selection strategy at any finite history yields a member of $\mathcal{F}$.
-/
theorem IsSingleGameStrategy.mem {σ : List Y → Set Y} (h : IsSingleGameStrategy ℱ σ)
    (s : List Y) : σ s ∈ ℱ := h s

/-- Monotonicity of `IsSingleGameStrategy` in the family $\mathcal{F}$. -/
theorem IsSingleGameStrategy.mono {σ : List Y → Set Y} (h : IsSingleGameStrategy ℱ σ)
    (hℱ : ℱ ⊆ ℱ') : IsSingleGameStrategy ℱ' σ := fun s ↦ hℱ (h s)

/-- A sequence $u : \mathbb{N} \to Y$ is a legal Player II play against $\sigma$ in $\mathsf{G}_1$
if $u(n) \in \sigma(u_0, \dots, u_{n-1})$ for all $n$. -/
def IsLegalSinglePlay (σ : List Y → Set Y) (u : ℕ → Y) : Prop :=
  ∀ n : ℕ, u n ∈ σ (List.ofFn fun i : Fin n ↦ u i)

theorem isLegalSinglePlay_def (σ : List Y → Set Y) (u : ℕ → Y) :
    IsLegalSinglePlay σ u = (∀ n : ℕ, u n ∈ σ (List.ofFn fun i : Fin n ↦ u i)) := by rfl

@[grind =] theorem isLegalSinglePlay_iff {σ : List Y → Set Y} {u : ℕ → Y} :
    IsLegalSinglePlay σ u ↔ ∀ n : ℕ, u n ∈ σ (List.ofFn fun i : Fin n ↦ u i) := by rfl

/-- In a legal $\mathsf{G}_1$ play against $\sigma$, the $n$-th move belongs to
$\sigma(u_0, \dots, u_{n-1})$. -/
theorem IsLegalSinglePlay.mem {σ : List Y → Set Y} {u : ℕ → Y} (h : IsLegalSinglePlay σ u)
    (n : ℕ) : u n ∈ σ (List.ofFn fun i : Fin n ↦ u i) := h n

/-- A legal $\mathsf{G}_1$ play against a pointwise smaller strategy $\tau$ remains legal against
$\sigma$. -/
theorem IsLegalSinglePlay.of_subset {σ τ : List Y → Set Y} {u : ℕ → Y}
    (h : IsLegalSinglePlay τ u) (hsub : ∀ s, τ s ⊆ σ s) : IsLegalSinglePlay σ u :=
  fun n ↦ hsub _ (h n)

/-- A strategy $\sigma$ is winning for Player I in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$ if it
is a valid $\mathcal{F}$-strategy and every legal play $u$ has $\mathrm{range}(u) \notin
\mathcal{G}$. -/
def IsWinningSingleOne (ℱ 𝒢 : Set (Set Y)) (σ : List Y → Set Y) : Prop :=
  IsSingleGameStrategy ℱ σ ∧ ∀ u : ℕ → Y, IsLegalSinglePlay σ u → Set.range u ∉ 𝒢

theorem isWinningSingleOne_def (ℱ 𝒢 : Set (Set Y)) (σ : List Y → Set Y) :
    IsWinningSingleOne ℱ 𝒢 σ =
      (IsSingleGameStrategy ℱ σ ∧ ∀ u : ℕ → Y, IsLegalSinglePlay σ u → Set.range u ∉ 𝒢) := by rfl

@[grind =] theorem isWinningSingleOne_iff {ℱ 𝒢 : Set (Set Y)} {σ : List Y → Set Y} :
    IsWinningSingleOne ℱ 𝒢 σ ↔
      IsSingleGameStrategy ℱ σ ∧ ∀ u : ℕ → Y, IsLegalSinglePlay σ u → Set.range u ∉ 𝒢 := by rfl

/-- A winning Player I strategy in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$ is a valid
$\mathcal{F}$-strategy. -/
theorem IsWinningSingleOne.isSingleGameStrategy {σ : List Y → Set Y}
    (h : IsWinningSingleOne ℱ 𝒢 σ) : IsSingleGameStrategy ℱ σ := h.1

/-- Every legal play against a winning $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$ strategy has
range outside $\mathcal{G}$. -/
theorem IsWinningSingleOne.not_mem {σ : List Y → Set Y} (h : IsWinningSingleOne ℱ 𝒢 σ)
    {u : ℕ → Y} (hu : IsLegalSinglePlay σ u) : Set.range u ∉ 𝒢 := h.2 u hu

/-- Monotonicity of `IsWinningSingleOne`: enlarging $\mathcal{F}$ and shrinking $\mathcal{G}$
preserves winning strategies for Player I. -/
theorem IsWinningSingleOne.mono {σ : List Y → Set Y} (h : IsWinningSingleOne ℱ 𝒢 σ)
    (hℱ : ℱ ⊆ ℱ') (h𝒢 : 𝒢' ⊆ 𝒢) : IsWinningSingleOne ℱ' 𝒢' σ :=
  ⟨h.1.mono hℱ, fun u hu hmem ↦ h.2 u hu (h𝒢 hmem)⟩

/-- Player I has a winning strategy in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$. -/
def HasWinningSingleStrategyOne (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∃ σ, IsWinningSingleOne ℱ 𝒢 σ

theorem hasWinningSingleStrategyOne_def (ℱ 𝒢 : Set (Set Y)) :
    HasWinningSingleStrategyOne ℱ 𝒢 = ∃ σ, IsWinningSingleOne ℱ 𝒢 σ := by rfl

@[grind =] theorem hasWinningSingleStrategyOne_iff {ℱ 𝒢 : Set (Set Y)} :
    HasWinningSingleStrategyOne ℱ 𝒢 ↔ ∃ σ, IsWinningSingleOne ℱ 𝒢 σ := by rfl

/-- An explicit winning strategy witnesses `HasWinningSingleStrategyOne`. -/
theorem IsWinningSingleOne.hasWinningSingleStrategyOne {σ : List Y → Set Y}
    (h : IsWinningSingleOne ℱ 𝒢 σ) : HasWinningSingleStrategyOne ℱ 𝒢 := ⟨σ, h⟩

/-- Monotonicity of `HasWinningSingleStrategyOne`: enlarging $\mathcal{F}$ and shrinking
$\mathcal{G}$ preserves existence of a winning Player I strategy. -/
theorem HasWinningSingleStrategyOne.mono (h : HasWinningSingleStrategyOne ℱ 𝒢) (hℱ : ℱ ⊆ ℱ')
    (h𝒢 : 𝒢' ⊆ 𝒢) : HasWinningSingleStrategyOne ℱ' 𝒢' :=
  let ⟨σ, hσ⟩ := h; ⟨σ, hσ.mono hℱ h𝒢⟩

end SingleSelectionGame

/-! ### Fundamental selection--game bridges -/

section SelectionGameBridges

variable {Y : Type*} {ℱ 𝒢 : Set (Set Y)}

/-- If Player I has no winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$,
then the finite-selection principle $S_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$ holds. -/
theorem HasFinSelection.of_not_hasWinningFinStrategyOne
    (h : ¬ HasWinningFinStrategyOne ℱ 𝒢) : HasFinSelection ℱ 𝒢 := by
  rw [hasFinSelection_iff]
  intro U hU
  let σ : List (Finset Y) → Set Y := fun s ↦ U s.length
  have hσ_strat : IsFinGameStrategy ℱ σ := fun s ↦ hU s.length
  have hnot : ¬ IsWinningFinOne ℱ 𝒢 σ := fun hwin ↦ h ⟨σ, hwin⟩
  rw [isWinningFinOne_iff] at hnot
  push Not at hnot
  obtain ⟨F, hF_legal, hF_mem⟩ := hnot hσ_strat
  refine ⟨fun n ↦ (F n : Set Y), fun n ↦ ⟨?_, (F n).finite_toSet⟩, hF_mem⟩
  simpa [σ, List.length_ofFn] using hF_legal n

/-- If Player I has no winning strategy in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$, then the
single-selection principle $S_1(\mathcal{F}, \mathcal{G})$ holds. -/
theorem HasSingleSelection.of_not_hasWinningSingleStrategyOne
    (h : ¬ HasWinningSingleStrategyOne ℱ 𝒢) : HasSingleSelection ℱ 𝒢 := by
  rw [hasSingleSelection_iff]
  intro U hU
  let σ : List Y → Set Y := fun s ↦ U s.length
  have hσ_strat : IsSingleGameStrategy ℱ σ := fun s ↦ hU s.length
  have hnot : ¬ IsWinningSingleOne ℱ 𝒢 σ := fun hwin ↦ h ⟨σ, hwin⟩
  rw [isWinningSingleOne_iff] at hnot
  push Not at hnot
  obtain ⟨u, hu_legal, hu_mem⟩ := hnot hσ_strat
  refine ⟨u, fun n ↦ ?_, hu_mem⟩
  simpa [σ, List.length_ofFn] using hu_legal n

/-- Every winning Player I strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$
induces a winning Player I strategy in $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$. -/
theorem HasWinningFinStrategyOne.hasWinningSingleStrategyOne
    (h : HasWinningFinStrategyOne ℱ 𝒢) : HasWinningSingleStrategyOne ℱ 𝒢 := by
  obtain ⟨σ, hσ⟩ := h
  let τ : List Y → Set Y := fun s ↦ σ (s.map fun y ↦ ({y} : Finset Y))
  refine ⟨τ, fun s ↦ hσ.1 _, fun u hu_legal ↦ ?_⟩
  let F : ℕ → Finset Y := fun n ↦ {u n}
  have hF_legal : IsLegalFinPlay σ F := fun n ↦ by
    have hmem : u n ∈ τ (List.ofFn fun i : Fin n ↦ u i) := hu_legal n
    dsimp only [τ] at hmem
    rw [List.map_ofFn] at hmem
    simpa [F, Function.comp_def] using hmem
  have hnot := hσ.2 F hF_legal
  simpa [F, Set.iUnion_singleton_eq_range] using hnot

end SelectionGameBridges

/-! ### Subcover shrinking and countable strategy reductions -/

section SubcoverReduction

variable {Y : Type*} {ℱ 𝒢 : Set (Set Y)}

/-- Shrinking each move of a winning $\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$
strategy $\sigma$ within $\mathcal{F}$ yields a winning strategy $\tau$. -/
theorem IsWinningFinOne.of_subset {σ τ : List (Finset Y) → Set Y}
    (hσ : IsWinningFinOne ℱ 𝒢 σ) (hτ : IsFinGameStrategy ℱ τ) (hsub : ∀ s, τ s ⊆ σ s) :
    IsWinningFinOne ℱ 𝒢 τ :=
  ⟨hτ, fun _ hF ↦ hσ.2 _ (hF.of_subset hsub)⟩

/-- Shrinking each move of a winning $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$ strategy $\sigma$
within $\mathcal{F}$ yields a winning strategy $\tau$. -/
theorem IsWinningSingleOne.of_subset {σ τ : List Y → Set Y}
    (hσ : IsWinningSingleOne ℱ 𝒢 σ) (hτ : IsSingleGameStrategy ℱ τ) (hsub : ∀ s, τ s ⊆ σ s) :
    IsWinningSingleOne ℱ 𝒢 τ :=
  ⟨hτ, fun _ hu ↦ hσ.2 _ (hu.of_subset hsub)⟩

/-- If every member of $\mathcal{F}$ contains a countable subset in $\mathcal{F}$, then any
winning $\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$ strategy can be shrunk to a
winning strategy whose moves are all countable. -/
theorem exists_countable_isWinningFinOne
    (hcnt : ∀ A ∈ ℱ, ∃ B ⊆ A, B.Countable ∧ B ∈ ℱ) (h : HasWinningFinStrategyOne ℱ 𝒢) :
    ∃ τ : List (Finset Y) → Set Y, IsWinningFinOne ℱ 𝒢 τ ∧ ∀ s, (τ s).Countable := by
  classical
  obtain ⟨σ, hσ⟩ := h
  choose τ hτ_sub hτ_cnt hτ_mem using fun s ↦ hcnt (σ s) (hσ.1 s)
  exact ⟨τ, hσ.of_subset hτ_mem hτ_sub, hτ_cnt⟩

/-- If every member of $\mathcal{F}$ contains a countable subset in $\mathcal{F}$, then any
winning $\mathsf{G}_1(\mathcal{F}, \mathcal{G})$ strategy can be shrunk to a winning strategy
whose moves are all countable. -/
theorem exists_countable_isWinningSingleOne
    (hcnt : ∀ A ∈ ℱ, ∃ B ⊆ A, B.Countable ∧ B ∈ ℱ) (h : HasWinningSingleStrategyOne ℱ 𝒢) :
    ∃ τ : List Y → Set Y, IsWinningSingleOne ℱ 𝒢 τ ∧ ∀ s, (τ s).Countable := by
  classical
  obtain ⟨σ, hσ⟩ := h
  choose τ hτ_sub hτ_cnt hτ_mem using fun s ↦ hcnt (σ s) (hσ.1 s)
  exact ⟨τ, hσ.of_subset hτ_mem hτ_sub, hτ_cnt⟩

end SubcoverReduction

/-! ### Proper versus unrestricted cover bridges -/

section ProperVsUnrestricted

section GeneralFamily

variable {X : Type*} {𝒜 : Set (Set X)}

/-- When `Set.univ ∈ 𝒜`, $S_{\mathrm{fin}}$ on proper covers in $\mathcal{A}$ is equivalent to
$S_{\mathrm{fin}}$ on unrestricted covers in $\mathcal{A}$. -/
theorem hasFinSelection_properCoversIn_iff_unrestricted (h𝒜 : Set.univ ∈ 𝒜) :
    HasFinSelection (properCoversIn 𝒜) (properCoversIn 𝒜) ↔
      HasFinSelection (unrestrictedCoversIn 𝒜) (unrestrictedCoversIn 𝒜) := by
  classical
  rw [hasFinSelection_iff, hasFinSelection_iff]
  constructor
  · intro h U hU
    by_cases hex : ∃ n, Set.univ ∈ U n
    · obtain ⟨n₀, hn₀⟩ := hex
      refine ⟨fun n ↦ if n = n₀ then {Set.univ} else ∅, fun n ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with hn
        · exact ⟨Set.singleton_subset_iff.mpr (hn ▸ hn₀), Set.finite_singleton _⟩
        · exact ⟨Set.empty_subset _, Set.finite_empty⟩
      · have hun : (⋃ n, if n = n₀ then ({Set.univ} : Set (Set X)) else ∅) = {Set.univ} := by
          ext W; simp
        rw [hun]
        exact mem_unrestrictedCoversIn_iff.mpr
          ⟨Set.singleton_subset_iff.mpr h𝒜, isUnrestrictedCover_iff.mpr (Set.sUnion_singleton _)⟩
    · push Not at hex
      obtain ⟨V, hV, hcov⟩ := h U fun n ↦
        mem_properCoversIn_iff_unrestricted.mpr ⟨hU n, hex n⟩
      exact ⟨V, hV, properCoversIn_subset_unrestrictedCoversIn 𝒜 hcov⟩
  · intro h U hU
    obtain ⟨V, hV, hcov⟩ := h U fun n ↦
      properCoversIn_subset_unrestrictedCoversIn 𝒜 (hU n)
    refine ⟨V, hV, mem_properCoversIn_iff_unrestricted.mpr ⟨hcov, fun hu ↦ ?_⟩⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    exact (mem_properCoversIn_iff_unrestricted.mp (hU n)).2 ((hV n).1 hn)

/-- On a nonempty type $X$, when `Set.univ ∈ 𝒜`, $S_1$ on proper covers in $\mathcal{A}$ is
equivalent to $S_1$ on unrestricted covers in $\mathcal{A}$. -/
theorem hasSingleSelection_properCoversIn_iff_unrestricted [Nonempty X] (h𝒜 : Set.univ ∈ 𝒜) :
    HasSingleSelection (properCoversIn 𝒜) (properCoversIn 𝒜) ↔
      HasSingleSelection (unrestrictedCoversIn 𝒜) (unrestrictedCoversIn 𝒜) := by
  classical
  rw [hasSingleSelection_iff, hasSingleSelection_iff]
  constructor
  · intro h U hU
    by_cases hex : ∃ n, Set.univ ∈ U n
    · obtain ⟨n₀, hn₀⟩ := hex
      obtain ⟨x₀⟩ := ‹Nonempty X›
      have hne : ∀ n, ∃ W ∈ U n, x₀ ∈ W := fun n ↦
        Set.mem_sUnion.mp ((isUnrestrictedCover_iff.mp
          (mem_unrestrictedCoversIn_iff.mp (hU n)).2).symm ▸ Set.mem_univ x₀)
      choose w hwU _ using hne
      let u : ℕ → Set X := fun n ↦ if n = n₀ then Set.univ else w n
      refine ⟨u, fun n ↦ ?_, mem_unrestrictedCoversIn_iff.mpr ⟨fun W hW ↦ ?_, ?_⟩⟩
      · dsimp only [u]
        split_ifs with hn
        · exact hn ▸ hn₀
        · exact hwU n
      · rcases hW with ⟨n, rfl⟩
        dsimp only [u]
        split_ifs
        · exact h𝒜
        · exact (mem_unrestrictedCoversIn_iff.mp (hU n)).1 (hwU n)
      · rw [isUnrestrictedCover_iff]
        refine Set.eq_univ_of_univ_subset fun x _ ↦ Set.mem_sUnion.mpr ⟨Set.univ, ⟨n₀, ?_⟩, ?_⟩
        · simp [u]
        · exact Set.mem_univ x
    · push Not at hex
      obtain ⟨u, hu, hrng⟩ := h U fun n ↦
        mem_properCoversIn_iff_unrestricted.mpr ⟨hU n, hex n⟩
      exact ⟨u, hu, properCoversIn_subset_unrestrictedCoversIn 𝒜 hrng⟩
  · intro h U hU
    obtain ⟨u, hu, hrng⟩ := h U fun n ↦
      properCoversIn_subset_unrestrictedCoversIn 𝒜 (hU n)
    refine ⟨u, hu, mem_properCoversIn_iff_unrestricted.mpr ⟨hrng, fun ⟨n, hn⟩ ↦ ?_⟩⟩
    exact (mem_properCoversIn_iff_unrestricted.mp (hU n)).2 (hn ▸ hu n)

/-- When `Set.univ ∈ 𝒜`, Player I has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(\mathcal{A}), \mathcal{O}(\mathcal{A}))$ iff Player I has
a winning strategy in $\mathsf{G}_{\mathrm{fin}}$ on unrestricted covers in $\mathcal{A}$. -/
theorem hasWinningFinStrategyOne_properCoversIn_iff_unrestricted (h𝒜 : Set.univ ∈ 𝒜) :
    HasWinningFinStrategyOne (properCoversIn 𝒜) (properCoversIn 𝒜) ↔
      HasWinningFinStrategyOne (unrestrictedCoversIn 𝒜) (unrestrictedCoversIn 𝒜) := by
  classical
  constructor
  · rintro ⟨σ, hσ_strat, hσ_win⟩
    refine ⟨σ, fun s ↦ properCoversIn_subset_unrestrictedCoversIn 𝒜 (hσ_strat s),
      fun F hF_legal hF_mem ↦ hσ_win F hF_legal ?_⟩
    refine mem_properCoversIn_iff_unrestricted.mpr ⟨hF_mem, fun hu ↦ ?_⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    exact (mem_properCoversIn_iff_unrestricted.mp (hσ_strat _)).2 (hF_legal n hn)
  · rintro ⟨σ, hσ_strat, hσ_win⟩
    have hno_univ : ∀ (n : ℕ) (F : ℕ → Finset (Set X)),
        (∀ k < n, (F k : Set (Set X)) ⊆ σ (List.ofFn fun i : Fin k ↦ F i)) →
        Set.univ ∉ σ (List.ofFn fun i : Fin n ↦ F i) := by
      intro n F hF_pref huniv
      let G : ℕ → Finset (Set X) := fun k ↦
        if k < n then F k else if k = n then {Set.univ} else ∅
      have hG_pref : ∀ k ≤ n, List.ofFn (fun i : Fin k ↦ G i) =
          List.ofFn (fun i : Fin k ↦ F i) := fun k hk ↦
        congrArg List.ofFn (funext fun i ↦ by dsimp only [G]; simp [Nat.lt_of_lt_of_le i.isLt hk])
      have hG_legal : IsLegalFinPlay σ G := fun k ↦ by
        rcases lt_trichotomy k n with hlt | rfl | hgt
        · dsimp only [G]
          simp only [hlt, ↓reduceIte]
          rw [hG_pref k hlt.le]
          exact hF_pref k hlt
        · dsimp only [G]
          simp only [lt_irrefl, ↓reduceIte]
          rw [hG_pref k le_rfl]
          simpa using huniv
        · dsimp only [G]
          simp [hgt.not_gt, hgt.ne']
      refine hσ_win G hG_legal (mem_unrestrictedCoversIn_iff.mpr ⟨?_, ?_⟩)
      · refine Set.iUnion_subset fun k W hW ↦ ?_
        rcases lt_trichotomy k n with _hlt | rfl | hgt
        · exact (mem_unrestrictedCoversIn_iff.mp (hσ_strat _)).1 (hG_legal k hW)
        · dsimp only [G] at hW
          simp only [lt_irrefl, ↓reduceIte, Finset.coe_singleton, Set.mem_singleton_iff] at hW
          exact hW ▸ h𝒜
        · dsimp only [G] at hW
          simp [hgt.not_gt, hgt.ne'] at hW
      · rw [isUnrestrictedCover_iff]
        refine Set.eq_univ_of_univ_subset fun x _ ↦
          Set.mem_sUnion.mpr ⟨Set.univ, ?_, Set.mem_univ x⟩
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        dsimp only [G]
        simp
    have hnil : Set.univ ∉ σ [] := by
      simpa using hno_univ 0 (fun _ ↦ ∅) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
    let τ : List (Finset (Set X)) → Set (Set X) := fun s ↦ if Set.univ ∉ σ s then σ s else σ []
    refine ⟨τ, fun s ↦ ?_, fun F hF_legal hF_mem ↦ ?_⟩
    · by_cases hs : Set.univ ∉ σ s
      · dsimp only [τ]; simp only [hs]
        exact mem_properCoversIn_iff_unrestricted.mpr ⟨hσ_strat s, hs⟩
      · dsimp only [τ]; simp only [hs, ↓reduceIte]
        exact mem_properCoversIn_iff_unrestricted.mpr ⟨hσ_strat [], hnil⟩
    · have hnot_mem : ∀ n, Set.univ ∉ σ (List.ofFn fun i : Fin n ↦ F i) := fun n ↦ by
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          refine hno_univ n F fun k hk ↦ ?_
          have hFk := hF_legal k
          dsimp only [τ] at hFk
          simpa [ih k hk] using hFk
      have hF_σ : IsLegalFinPlay σ F := fun n ↦ by
        have hFn := hF_legal n
        dsimp only [τ] at hFn
        simpa [hnot_mem n] using hFn
      exact hσ_win F hF_σ (properCoversIn_subset_unrestrictedCoversIn 𝒜 hF_mem)

/-- On a nonempty type $X$, when `Set.univ ∈ 𝒜`, Player I has a winning strategy in
$\mathsf{G}_1(\mathcal{O}(\mathcal{A}), \mathcal{O}(\mathcal{A}))$ iff Player I has a winning
strategy in $\mathsf{G}_1$ on unrestricted covers in $\mathcal{A}$. -/
theorem hasWinningSingleStrategyOne_properCoversIn_iff_unrestricted [Nonempty X]
    (h𝒜 : Set.univ ∈ 𝒜) :
    HasWinningSingleStrategyOne (properCoversIn 𝒜) (properCoversIn 𝒜) ↔
      HasWinningSingleStrategyOne (unrestrictedCoversIn 𝒜) (unrestrictedCoversIn 𝒜) := by
  classical
  constructor
  · rintro ⟨σ, hσ_strat, hσ_win⟩
    refine ⟨σ, fun s ↦ properCoversIn_subset_unrestrictedCoversIn 𝒜 (hσ_strat s),
      fun u hu_legal hu_mem ↦ hσ_win u hu_legal ?_⟩
    refine mem_properCoversIn_iff_unrestricted.mpr ⟨hu_mem, fun ⟨n, hn⟩ ↦ ?_⟩
    exact (mem_properCoversIn_iff_unrestricted.mp (hσ_strat _)).2 (hn ▸ hu_legal n)
  · rintro ⟨σ, hσ_strat, hσ_win⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    choose pick hpick_mem _ using fun s : List (Set X) ↦
      Set.mem_sUnion.mp ((isUnrestrictedCover_iff.mp
        (mem_unrestrictedCoversIn_iff.mp (hσ_strat s)).2).symm ▸ Set.mem_univ x₀)
    have hno_univ : ∀ (n : ℕ) (u : ℕ → Set X),
        (∀ k < n, u k ∈ σ (List.ofFn fun i : Fin k ↦ u i)) →
        Set.univ ∉ σ (List.ofFn fun i : Fin n ↦ u i) := by
      intro n u hu_pref huniv
      let step (k : ℕ) (prev : ∀ i, i < k → Set X) : Set X :=
        if k < n then u k else if k = n then Set.univ else
          pick (List.ofFn fun i : Fin k ↦ prev i.val i.isLt)
      let g : ℕ → Set X := WellFounded.fix Nat.lt_wfRel.wf step
      have hg : ∀ k, g k = step k (fun i _ ↦ g i) := WellFounded.fix_eq Nat.lt_wfRel.wf step
      have hg_lt : ∀ k < n, g k = u k := fun k hk ↦ by
        rw [hg]; dsimp only [step]; simp [hk]
      have hg_eq : g n = Set.univ := by
        rw [hg]; dsimp only [step]; simp
      have hg_gt : ∀ k, n < k → g k = pick (List.ofFn fun i : Fin k ↦ g i) := fun k hk ↦ by
        rw [hg]; dsimp only [step]; simp [hk.not_gt, hk.ne']
      have hg_pref : ∀ k ≤ n, List.ofFn (fun i : Fin k ↦ g i) =
          List.ofFn (fun i : Fin k ↦ u i) := fun k hk ↦
        congrArg List.ofFn (funext fun i ↦ hg_lt i.val (lt_of_lt_of_le i.isLt hk))
      have hg_legal : IsLegalSinglePlay σ g := fun k ↦ by
        rcases lt_trichotomy k n with hlt | rfl | hgt
        · rw [hg_lt k hlt, hg_pref k hlt.le]
          exact hu_pref k hlt
        · rw [hg_eq, hg_pref k le_rfl]
          exact huniv
        · rw [hg_gt k hgt]
          exact hpick_mem _
      refine hσ_win g hg_legal (mem_unrestrictedCoversIn_iff.mpr ⟨?_, ?_⟩)
      · rintro _ ⟨k, rfl⟩
        rcases lt_trichotomy k n with _hlt | rfl | _hgt
        · exact (mem_unrestrictedCoversIn_iff.mp (hσ_strat _)).1 (hg_legal k)
        · rw [hg_eq]; exact h𝒜
        · exact (mem_unrestrictedCoversIn_iff.mp (hσ_strat _)).1 (hg_legal k)
      · rw [isUnrestrictedCover_iff]
        exact Set.eq_univ_of_univ_subset fun x _ ↦
          Set.mem_sUnion.mpr ⟨Set.univ, ⟨n, hg_eq⟩, Set.mem_univ x⟩
    have hnil : Set.univ ∉ σ [] := by
      simpa using hno_univ 0 (fun _ ↦ ∅) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
    let τ : List (Set X) → Set (Set X) := fun s ↦ if Set.univ ∉ σ s then σ s else σ []
    refine ⟨τ, fun s ↦ ?_, fun u hu_legal hu_mem ↦ ?_⟩
    · by_cases hs : Set.univ ∉ σ s
      · dsimp only [τ]; simp only [hs]
        exact mem_properCoversIn_iff_unrestricted.mpr ⟨hσ_strat s, hs⟩
      · dsimp only [τ]; simp only [hs, ↓reduceIte]
        exact mem_properCoversIn_iff_unrestricted.mpr ⟨hσ_strat [], hnil⟩
    · have hnot_mem : ∀ n, Set.univ ∉ σ (List.ofFn fun i : Fin n ↦ u i) := fun n ↦ by
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          refine hno_univ n u fun k hk ↦ ?_
          have huk := hu_legal k
          dsimp only [τ] at huk
          simpa [ih k hk] using huk
      have hu_σ : IsLegalSinglePlay σ u := fun n ↦ by
        have hun := hu_legal n
        dsimp only [τ] at hun
        simpa [hnot_mem n] using hun
      exact hσ_win u hu_σ (properCoversIn_subset_unrestrictedCoversIn 𝒜 hu_mem)

end GeneralFamily

section OpenCovers

variable {X : Type*} [TopologicalSpace X]

/-- $S_{\mathrm{fin}}$ on proper open covers of $X$ is equivalent to $S_{\mathrm{fin}}$ on
unrestricted open covers of $X$. -/
theorem hasFinSelection_properOpenCovers_iff_unrestricted :
    HasFinSelection (properOpenCovers X) (properOpenCovers X) ↔
      HasFinSelection (unrestrictedCoversIn {U : Set X | IsOpen U})
        (unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [properOpenCovers_def]
  exact hasFinSelection_properCoversIn_iff_unrestricted (Set.mem_ofPred_eq.mpr isOpen_univ)

/-- On a nonempty topological space $X$, $S_1$ on proper open covers of $X$ is equivalent to $S_1$
on unrestricted open covers of $X$. -/
theorem hasSingleSelection_properOpenCovers_iff_unrestricted [Nonempty X] :
    HasSingleSelection (properOpenCovers X) (properOpenCovers X) ↔
      HasSingleSelection (unrestrictedCoversIn {U : Set X | IsOpen U})
        (unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [properOpenCovers_def]
  exact hasSingleSelection_properCoversIn_iff_unrestricted (Set.mem_ofPred_eq.mpr isOpen_univ)

/-- Player I has a winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(X), \mathcal{O}(X))$
iff Player I has a winning strategy in $\mathsf{G}_{\mathrm{fin}}$ on unrestricted open covers
of $X$. -/
theorem hasWinningFinStrategyOne_properOpenCovers_iff_unrestricted :
    HasWinningFinStrategyOne (properOpenCovers X) (properOpenCovers X) ↔
      HasWinningFinStrategyOne (unrestrictedCoversIn {U : Set X | IsOpen U})
        (unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [properOpenCovers_def]
  exact hasWinningFinStrategyOne_properCoversIn_iff_unrestricted (Set.mem_ofPred_eq.mpr isOpen_univ)

/-- On a nonempty topological space $X$, Player I has a winning strategy in
$\mathsf{G}_1(\mathcal{O}(X), \mathcal{O}(X))$ iff Player I has a winning strategy in
$\mathsf{G}_1$ on unrestricted open covers of $X$. -/
theorem hasWinningSingleStrategyOne_properOpenCovers_iff_unrestricted [Nonempty X] :
    HasWinningSingleStrategyOne (properOpenCovers X) (properOpenCovers X) ↔
      HasWinningSingleStrategyOne (unrestrictedCoversIn {U : Set X | IsOpen U})
        (unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [properOpenCovers_def]
  exact hasWinningSingleStrategyOne_properCoversIn_iff_unrestricted
    (Set.mem_ofPred_eq.mpr isOpen_univ)

end OpenCovers

end ProperVsUnrestricted

/-! ### Non-vacuity and strictness witnesses -/

section Witnesses

/-- Negative witness on $\mathbb{N}$: Player I has no winning strategy in
$\mathsf{G}_1(\Gamma(\mathcal{P}(\mathbb{N})), \Gamma(\mathcal{P}(\mathbb{N})))$. -/
theorem not_hasWinningSingleStrategyOne_gammaCoversIn_nat :
    ¬ HasWinningSingleStrategyOne (gammaCoversIn (Set.univ : Set (Set ℕ)))
      (gammaCoversIn (Set.univ : Set (Set ℕ))) := by
  rintro ⟨σ, hσ_strat, hσ_win⟩
  have hex : ∀ (n : ℕ) (s : List (Set ℕ)),
      ∃ U ∈ σ s, ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) ⊆ U := fun n s ↦
    (isOmegaCover_iff.mp (mem_gammaCoversIn_iff.mp (hσ_strat s)).2.isOmegaCover).2
      (Finset.range (n + 1))
  choose pick hpick_mem hpick_sub using hex
  let u : ℕ → Set ℕ :=
    WellFounded.fix Nat.lt_wfRel.wf fun n prev ↦ pick n
        (List.ofFn fun i : Fin n ↦ prev i.val i.isLt)
  have hu_eq : ∀ n, u n = pick n (List.ofFn fun i : Fin n ↦ u i) :=
    WellFounded.fix_eq Nat.lt_wfRel.wf _
  have hu_legal : IsLegalSinglePlay σ u := fun n ↦ by rw [hu_eq n]; exact hpick_mem n _
  have hu_univ : ∀ n, u n ≠ Set.univ := fun n hn ↦
    (isProperCover_iff.mp (isGammaCover_iff.mp
      (mem_gammaCoversIn_iff.mp (hσ_strat _)).2).1).2 (hn ▸ hu_legal n)
  have hu_evt : ∀ x : ℕ, ∀ᶠ n in Filter.atTop, x ∈ u n := fun x ↦
    Filter.eventually_atTop.mpr ⟨x, fun n hn ↦ by
      rw [hu_eq n]
      exact hpick_sub n _ (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))⟩
  exact hσ_win u hu_legal (mem_gammaCoversIn_iff.mpr
    ⟨Set.subset_univ _, isGammaCover_range_of_eventually_mem hu_univ hu_evt⟩)

/-- Negative witness on $\mathbb{N}$: Player I has no winning strategy in
$\mathsf{G}_{\mathrm{fin}}(\Gamma(\mathcal{P}(\mathbb{N})), \Gamma(\mathcal{P}(\mathbb{N})))$. -/
theorem not_hasWinningFinStrategyOne_gammaCoversIn_nat :
    ¬ HasWinningFinStrategyOne (gammaCoversIn (Set.univ : Set (Set ℕ)))
      (gammaCoversIn (Set.univ : Set (Set ℕ))) :=
  fun h ↦ not_hasWinningSingleStrategyOne_gammaCoversIn_nat h.hasWinningSingleStrategyOne

/-- Positive witness on $\mathbb{N}$: Player I has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(\mathcal{P}(\mathbb{N})),
\Gamma(\mathcal{P}(\mathbb{N})))$. -/
theorem hasWinningFinStrategyOne_properCoversIn_gammaCoversIn_nat :
    HasWinningFinStrategyOne (properCoversIn (Set.univ : Set (Set ℕ)))
      (gammaCoversIn (Set.univ : Set (Set ℕ))) := by
  let 𝒰₀ : Set (Set ℕ) := Set.range fun n : ℕ ↦ ({n} : Set ℕ)
  have h𝒰₀ : 𝒰₀ ∈ properCoversIn (Set.univ : Set (Set ℕ)) :=
    mem_properCoversIn_iff.mpr ⟨Set.subset_univ _, isProperCover_iff.mpr
      ⟨Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩,
        fun ⟨n, hn⟩ ↦ by
          dsimp only at hn
          have hmem : n + 1 ∈ ({n} : Set ℕ) := hn ▸ Set.mem_univ _
          simp at hmem⟩⟩
  refine ⟨fun _ ↦ 𝒰₀, fun _ ↦ h𝒰₀, fun F hF hgam ↦ ?_⟩
  have hG := isGammaCover_iff.mp (mem_gammaCoversIn_iff.mp hgam).2
  exact (hG.2.1.sdiff (Set.finite_singleton ({0} : Set ℕ))) ((hG.2.2 0).subset fun W ⟨hW, hne⟩ ↦
    ⟨hW, fun h0 ↦ hne (by
      rcases Set.mem_iUnion.mp hW with ⟨n, hn⟩
      rcases (hF n hn) with ⟨k, rfl⟩
      simp [Set.mem_singleton_iff.mp h0])⟩)

/-- Positive witness on $\mathbb{N}$: Player I has a winning strategy in
$\mathsf{G}_1(\mathcal{O}(\mathcal{P}(\mathbb{N})), \Gamma(\mathcal{P}(\mathbb{N})))$. -/
theorem hasWinningSingleStrategyOne_properCoversIn_gammaCoversIn_nat :
    HasWinningSingleStrategyOne (properCoversIn (Set.univ : Set (Set ℕ)))
      (gammaCoversIn (Set.univ : Set (Set ℕ))) :=
  hasWinningFinStrategyOne_properCoversIn_gammaCoversIn_nat.hasWinningSingleStrategyOne

/-- Strictness witness on $\mathbb{N} \to \mathrm{Bool}$: a winning strategy for Player I in
$\mathsf{G}_1(\mathcal{F}, \mathcal{G})$ need not yield a winning strategy in
$\mathsf{G}_{\mathrm{fin}}(\mathcal{F}, \mathcal{G})$. -/
theorem exists_hasWinningSingleStrategyOne_not_hasWinningFinStrategyOne :
    ∃ ℱ 𝒢 : Set (Set (Set (ℕ → Bool))),
      HasWinningSingleStrategyOne ℱ 𝒢 ∧ ¬ HasWinningFinStrategyOne ℱ 𝒢 := by
  let cyl (n : ℕ) (b : Bool) : Set (ℕ → Bool) := {f | f n = b}
  let C (n : ℕ) : Set (Set (ℕ → Bool)) := {cyl n false, cyl n true}
  let ℱ : Set (Set (Set (ℕ → Bool))) := Set.range C
  let 𝒢 : Set (Set (Set (ℕ → Bool))) := {𝒰 | ⋃₀ 𝒰 = Set.univ}
  have hC_fin : ∀ n, (C n).Finite := fun n ↦
    (Set.finite_singleton (cyl n true)).insert (cyl n false)
  have hC_cov : ∀ n, ⋃₀ C n = Set.univ := fun n ↦ Set.eq_univ_iff_forall.mpr fun f ↦ by
    by_cases hf : f n = false
    · exact Set.mem_sUnion.mpr ⟨cyl n false, Set.mem_insert _ _, hf⟩
    · exact Set.mem_sUnion.mpr ⟨cyl n true, Set.mem_insert_of_mem _ rfl,
        Bool.eq_true_of_not_eq_false hf⟩
  refine ⟨ℱ, 𝒢, ⟨fun s ↦ C s.length, fun s ↦ ⟨s.length, rfl⟩, fun u hu_legal hu_cov ↦ ?_⟩, ?_⟩
  · classical
    let g : ℕ → Bool := fun n ↦ if u n = cyl n false then true else false
    obtain ⟨W, ⟨n, rfl⟩, hgn⟩ := Set.mem_sUnion.mp (hu_cov.symm ▸ Set.mem_univ g)
    have hun : u n ∈ C n := by simpa [List.length_ofFn] using hu_legal n
    rcases hun with hfalse | htrue
    · have hgf : g n = true := by dsimp only [g]; simp [hfalse]
      have hgf' : g n = false := by rw [hfalse] at hgn; exact hgn
      simp [hgf] at hgf'
    · have hne : cyl n true ≠ cyl n false := fun hEq ↦ by
        have hconst : (fun _ : ℕ ↦ true) ∈ cyl n false := hEq ▸ rfl
        simp [cyl] at hconst
      have hgt : g n = false := by
        dsimp only [g]
        rw [Set.mem_singleton_iff.mp htrue]
        simp [hne]
      have hgt' : g n = true := by
        rw [Set.mem_singleton_iff.mp htrue] at hgn
        exact hgn
      simp [hgt] at hgt'
  · rintro ⟨σ, hσ_strat, hσ_win⟩
    obtain ⟨n₀, hn₀⟩ := hσ_strat []
    let F : ℕ → Finset (Set (ℕ → Bool)) := fun k ↦
      if k = 0 then (hC_fin n₀).toFinset else ∅
    have hF_legal : IsLegalFinPlay σ F := fun k ↦ by
      cases k with
      | zero =>
        intro W hW
        dsimp only [F] at hW
        simp only [↓reduceIte, Finset.mem_coe, Set.Finite.mem_toFinset] at hW
        simpa [hn₀] using hW
      | succ k =>
        simp [F]
    refine hσ_win F hF_legal ?_
    have hun : (⋃ k, (F k : Set (Set (ℕ → Bool)))) = C n₀ := by
      ext W
      simp only [Set.mem_iUnion, F]
      constructor
      · rintro ⟨k, hk⟩
        split_ifs at hk with hk0
        · simpa [Set.Finite.mem_toFinset] using hk
        · simp at hk
      · intro hW
        exact ⟨0, by simp [hW]⟩
    change ⋃₀ (⋃ k, (F k : Set (Set (ℕ → Bool)))) = Set.univ
    rw [hun, hC_cov n₀]

end Witnesses

end PaperLib.Topology

end
