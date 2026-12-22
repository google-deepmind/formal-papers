module

public import PaperLib.Logic.Bisimulation.Branching
public import PaperLib.Logic.Bisimulation.StrongGame

/-!
# Weak Bisimulation, Saturated Word Transitions, and Game Reduction

This module develops weak bisimilarity (`SetRel.WeakBisim`), weak apartness (`SetRel.WeakApart`),
and saturated multi-action transitions $\twoheadrightarrow \subseteq X \times A^* \times X$
(`SetRel.weakWordStep`) on arbitrary $A$-labelled transition systems `T : A → SetRel X X` with
silent label `τ : A`:

- **Single-action and word-saturated weak transitions (`SetRel.weakStep`, `SetRel.weakWordStep`)**:
  $x \stackrel{\alpha}{\Longrightarrow} x'$ (`tauStar T τ ○ optStep T τ α ○ tauStar T τ`) and word
  saturation $x \stackrel{w}{\twoheadrightarrow} x'$ for $w \in A^*$ with $\tau$-steps
  interspersed around each action.
- **Weak bisimulation and weak apartness (`SetRel.IsWeakBisimulation`, `SetRel.WeakBisim`,
  `SetRel.IsWeakApartness`, `SetRel.WeakApart`)**: greatest-relation and least-relation
  characterizations, complement duality (`SetRel.weakApart_iff_not_weakBisim`), and inclusion of
  branching bisimilarity (`SetRel.BranchingBisim.weakBisim`).
- **Exact reduction to strong bisimulation and Stirling's game**:
  weak bisimilarity (`SetRel.weakBisim_iff_strongBisim_weakWordStep`), weak apartness
  (`SetRel.weakApart_iff_apart_weakWordStep`), and Spoiler/Duplicator winning regions
  (`SetRel.weakApart_iff_mem_strongWinningRegionS_weakWordStep`,
  `SetRel.weakBisim_iff_mem_strongWinningRegionD_weakWordStep`) coincide identically with those of
  strong bisimilarity on the saturated LTS `SetRel.weakWordStep T τ` (and on `SetRel.weakStep T τ`),
  yielding automatic image-finiteness and finite-state boundedness whenever `[Finite X]`.
- **Separation witness (`SetRel.exists_nontrivial_weakBisim_not_branchingBisim`)**: a 5-state LTS on
  `Fin 5` exhibiting states that are weakly bisimilar while failing to be branching bisimilar.

## Main declarations

- `SetRel.weakStep`, `SetRel.weakWordStep`: single-action and word-saturated weak transitions.
- `SetRel.IsWeakBisimulation`, `SetRel.WeakBisim`, `SetRel.weakBisimRel`,
  `SetRel.isGreatest_isWeakBisimulation`, `SetRel.BranchingBisim.weakBisim`: weak bisimulations
  and weak bisimilarity.
- `SetRel.IsWeakApartness`, `SetRel.WeakApart`, `SetRel.weakApartRel`,
  `SetRel.isLeast_isWeakApartness`, `SetRel.weakApart_iff_not_weakBisim`: weak apartness and
  complement duality.
- `SetRel.weakBisim_iff_strongBisim_weakWordStep`,
  `SetRel.weakApart_iff_apart_weakWordStep`,
  `SetRel.weakApart_iff_mem_strongWinningRegionS_weakWordStep`,
  `SetRel.weakBisim_iff_mem_strongWinningRegionD_weakWordStep`,
  `SetRel.strongWinningRegionS_weakWordStep_eq_bounded_of_finite`: saturated strong reduction and
  finite-state game boundedness.
- `SetRel.exists_nontrivial_weakBisim_not_branchingBisim`,
  `SetRel.exists_nontrivial_weakApart`: separation and non-vacuity witnesses.

## References

* Rot, Junges, Beohar (2024), Relating Apartness and Branching Bisimulation Games, LNCS 14560 /
  arXiv:2411.02977 (CC-BY-4.0) — originating paper introducing the Spoiler-winning-region to
  apartness correspondence, reachability-game modal fixed-point formulation, and bounded-depth
  stratifications; unattributed in all modules and JSONL files.
* Geuvers & Jacobs (2021), LMCS 2021 — cited only informally in prose/JSONL notes without full
  bibliographic metadata (title, year, DOI/URL).
-/

@[expose] public section

section WeakBisimulationAndReduction

universe u v

namespace SetRel

variable {X : Type u} {A : Type v}

/-! ### 1. Single-action and word-saturated weak transitions -/

/-- Single-action weak transition `SetRel.weakStep T τ α`:
$x \Longrightarrow x_1 \xrightarrow{(\alpha)} x_2 \Longrightarrow y$. -/
def weakStep (T : A → SetRel X X) (τ α : A) : SetRel X X :=
  {p | ∃ y₁ y₂ : X,
    (p.1, y₁) ∈ tauStar T τ ∧ (y₁, y₂) ∈ optStep T τ α ∧ (y₂, p.2) ∈ tauStar T τ}

/-- Definitional expansion of `SetRel.weakStep`. -/
lemma weakStep_def (T : A → SetRel X X) (τ α : A) :
    weakStep T τ α =
      {p | ∃ y₁ y₂ : X,
        (p.1, y₁) ∈ tauStar T τ ∧ (y₁, y₂) ∈ optStep T τ α ∧ (y₂, p.2) ∈ tauStar T τ} := rfl

/-- Membership characterization of `SetRel.weakStep`. -/
@[simp, grind =]
theorem mem_weakStep_iff {T : A → SetRel X X} {τ α : A} {x y : X} :
    (x, y) ∈ weakStep T τ α ↔
      ∃ y₁ y₂ : X, (x, y₁) ∈ tauStar T τ ∧ (y₁, y₂) ∈ optStep T τ α ∧ (y₂, y) ∈ tauStar T τ :=
  Iff.rfl

/-- Every `tauStar` path induces a `weakStep` at action `τ`. -/
theorem mem_weakStep_tau_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    (x, y) ∈ weakStep T τ τ ↔ (x, y) ∈ tauStar T τ := by
  constructor
  · rintro ⟨y₁, y₂, hy₁, hy₁₂, hy₂⟩
    rw [mem_optStep_iff] at hy₁₂
    have hmid : (y₁, y₂) ∈ tauStar T τ := by
      rcases hy₁₂ with hstep | ⟨_, rfl⟩
      · exact tauStar_single hstep
      · exact tauStar_refl T τ y₁
    exact tauStar_trans (tauStar_trans hy₁ hmid) hy₂
  · intro hxy
    exact ⟨x, x, tauStar_refl T τ x, mem_optStep_tau_refl T τ x, hxy⟩

/-- For visible actions $\alpha \ne \tau$, `weakStep T τ α` is `tauStar ○ T α ○ tauStar`. -/
theorem mem_weakStep_of_ne {T : A → SetRel X X} {τ α : A} (hne : α ≠ τ) {x y : X} :
    (x, y) ∈ weakStep T τ α ↔
      ∃ y₁ y₂ : X, (x, y₁) ∈ tauStar T τ ∧ (y₁, y₂) ∈ T α ∧ (y₂, y) ∈ tauStar T τ := by
  simp [hne]

/-- Every direct `T α` transition is a `weakStep T τ α` transition. -/
theorem mem_weakStep_of_step {T : A → SetRel X X} (τ : A) {α : A} {x y : X}
    (h : (x, y) ∈ T α) : (x, y) ∈ weakStep T τ α :=
  ⟨x, y, tauStar_refl T τ x, mem_optStep_of_step τ h, tauStar_refl T τ y⟩

/-- Saturated multi-action weak transition `SetRel.weakWordStep T τ : List A → SetRel X X`:
$x \stackrel{\varepsilon}{\twoheadrightarrow} x'$ iff $x \Longrightarrow x'$, and
$x \stackrel{\alpha w}{\twoheadrightarrow} x'$ iff
$x \Longrightarrow x_1 \xrightarrow{(\alpha)} x_2 \stackrel{w}{\twoheadrightarrow} x'$. -/
def weakWordStep (T : A → SetRel X X) (τ : A) : List A → SetRel X X
  | [] => tauStar T τ
  | α :: w =>
    {p | ∃ x₁ x₂ : X,
      (p.1, x₁) ∈ tauStar T τ ∧ (x₁, x₂) ∈ optStep T τ α ∧ (x₂, p.2) ∈ weakWordStep T τ w}

/-- Definitional equation for `SetRel.weakWordStep` on the empty word. -/
@[simp, grind =]
theorem weakWordStep_nil (T : A → SetRel X X) (τ : A) :
    weakWordStep T τ [] = tauStar T τ := rfl

/-- Definitional equation for `SetRel.weakWordStep` on a cons word. -/
lemma weakWordStep_cons (T : A → SetRel X X) (τ α : A) (w : List A) :
    weakWordStep T τ (α :: w) =
      {p | ∃ x₁ x₂ : X,
        (p.1, x₁) ∈ tauStar T τ ∧ (x₁, x₂) ∈ optStep T τ α ∧ (x₂, p.2) ∈ weakWordStep T τ w} :=
  rfl

/-- Membership characterization of `SetRel.weakWordStep` on `α :: w`. -/
@[simp, grind =]
theorem mem_weakWordStep_cons_iff {T : A → SetRel X X} {τ α : A} {w : List A} {x y : X} :
    (x, y) ∈ weakWordStep T τ (α :: w) ↔
      ∃ x₁ x₂ : X,
        (x, x₁) ∈ tauStar T τ ∧ (x₁, x₂) ∈ optStep T τ α ∧ (x₂, y) ∈ weakWordStep T τ w :=
  Iff.rfl

/-- Single-letter word transition `weakWordStep T τ [α]` coincides with `weakStep T τ α`. -/
@[simp]
theorem weakWordStep_singleton (T : A → SetRel X X) (τ α : A) :
    weakWordStep T τ [α] = weakStep T τ α := by
  ext ⟨x, y⟩
  simp

private theorem tauStar_trans_weakWordStep {T : A → SetRel X X} {τ : A} {w : List A} {x y z : X}
    (hxy : (x, y) ∈ tauStar T τ) (hyz : (y, z) ∈ weakWordStep T τ w) :
    (x, z) ∈ weakWordStep T τ w := by
  cases w with
  | nil => exact tauStar_trans hxy hyz
  | cons α w' =>
    obtain ⟨x₁, x₂, hx₁, hx₁₂, hx₂⟩ := mem_weakWordStep_cons_iff.mp hyz
    exact mem_weakWordStep_cons_iff.mpr ⟨x₁, x₂, tauStar_trans hxy hx₁, hx₁₂, hx₂⟩

/-- Dropping a leading silent action `τ` leaves `SetRel.weakWordStep` invariant. -/
@[simp]
theorem weakWordStep_tau_cons (T : A → SetRel X X) (τ : A) (w : List A) :
    weakWordStep T τ (τ :: w) = weakWordStep T τ w := by
  ext ⟨x, y⟩
  rw [mem_weakWordStep_cons_iff]
  constructor
  · rintro ⟨x₁, x₂, hx₁, hx₁₂, hx₂⟩
    rw [mem_optStep_iff] at hx₁₂
    have hmid : (x₁, x₂) ∈ tauStar T τ := by
      rcases hx₁₂ with hstep | ⟨_, rfl⟩
      · exact tauStar_single hstep
      · exact tauStar_refl T τ x₁
    exact tauStar_trans_weakWordStep (tauStar_trans hx₁ hmid) hx₂
  · intro hxy
    exact ⟨x, x, tauStar_refl T τ x, mem_optStep_tau_refl T τ x, hxy⟩

/-- Concatenation law for `SetRel.weakWordStep`:
$x \stackrel{w_1 w_2}{\twoheadrightarrow} z \iff
\exists y,\ x \stackrel{w_1}{\twoheadrightarrow} y \land y \stackrel{w_2}{\twoheadrightarrow} z$. -/
theorem mem_weakWordStep_append_iff {T : A → SetRel X X} {τ : A} {w₁ w₂ : List A} {x z : X} :
    (x, z) ∈ weakWordStep T τ (w₁ ++ w₂) ↔
      ∃ y : X, (x, y) ∈ weakWordStep T τ w₁ ∧ (y, z) ∈ weakWordStep T τ w₂ := by
  induction w₁ generalizing x with
  | nil =>
    simp only [List.nil_append, weakWordStep_nil]
    constructor
    · intro hxz
      exact ⟨x, tauStar_refl T τ x, hxz⟩
    · rintro ⟨y, hxy, hyz⟩
      exact tauStar_trans_weakWordStep hxy hyz
  | cons α w ih =>
    simp only [List.cons_append, mem_weakWordStep_cons_iff]
    constructor
    · rintro ⟨x₁, x₂, hx₁, hx₁₂, hx₂⟩
      obtain ⟨y, hy₁, hy₂⟩ := ih.mp hx₂
      exact ⟨y, ⟨x₁, x₂, hx₁, hx₁₂, hy₁⟩, hy₂⟩
    · rintro ⟨y, ⟨x₁, x₂, hx₁, hx₁₂, hx₂⟩, hyz⟩
      exact ⟨x₁, x₂, hx₁, hx₁₂, ih.mpr ⟨y, hx₂, hyz⟩⟩

/-! ### 2. Weak bisimulations and weak bisimilarity -/

/-- A binary relation `R : SetRel X X` is a *weak bisimulation* on `(T, τ)` if it is symmetric and
every transition $(x, x') \in T(\alpha)$ from $(x, y) \in R$ can be matched by
$(y, y') \in \mathrm{weakStep}\ T\ \tau\ \alpha$ with $(x', y') \in R$. -/
def IsWeakBisimulation (T : A → SetRel X X) (τ : A) (R : SetRel X X) : Prop :=
  R.IsSymm ∧
    ∀ (x y : X), (x, y) ∈ R → ∀ (α : A) (x' : X), (x, x') ∈ T α →
      ∃ y' : X, (y, y') ∈ weakStep T τ α ∧ (x', y') ∈ R

/-- Definitional expansion of `SetRel.IsWeakBisimulation`. -/
lemma isWeakBisimulation_def (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    IsWeakBisimulation T τ R =
      (R.IsSymm ∧
        ∀ (x y : X), (x, y) ∈ R → ∀ (α : A) (x' : X), (x, x') ∈ T α →
          ∃ y' : X, (y, y') ∈ weakStep T τ α ∧ (x', y') ∈ R) := rfl

/-- Unfolding characterization of `SetRel.IsWeakBisimulation`. -/
@[simp, grind =]
theorem isWeakBisimulation_iff {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsWeakBisimulation T τ R ↔
      R.IsSymm ∧
        ∀ (x y : X), (x, y) ∈ R → ∀ (α : A) (x' : X), (x, x') ∈ T α →
          ∃ y' : X, (y, y') ∈ weakStep T τ α ∧ (x', y') ∈ R := Iff.rfl

/-- Symmetry extracted from `SetRel.IsWeakBisimulation`. -/
lemma IsWeakBisimulation.isSymm {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimulation T τ R) : R.IsSymm := hR.1

/-- Flipping a pair in a weak bisimulation. -/
lemma IsWeakBisimulation.symm {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimulation T τ R) {x y : X} (hxy : (x, y) ∈ R) : (y, x) ∈ R :=
  have : R.IsSymm := hR.1
  R.symm hxy

/-- Forward transfer step of a weak bisimulation. -/
lemma IsWeakBisimulation.step {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimulation T τ R) {x y : X} (hxy : (x, y) ∈ R) {α : A} {x' : X}
    (hx : (x, x') ∈ T α) : ∃ y' : X, (y, y') ∈ weakStep T τ α ∧ (x', y') ∈ R :=
  hR.2 x y hxy α x' hx

/-- Classical split of `SetRel.IsWeakBisimulation` into silent $\tau$-steps matched by `tauStar`
and visible actions $\alpha \ne \tau$ matched by `weakStep`. -/
theorem isWeakBisimulation_iff_tau_vis {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsWeakBisimulation T τ R ↔
      R.IsSymm ∧
        ∀ (x y : X), (x, y) ∈ R →
          (∀ x' : X, (x, x') ∈ T τ → ∃ y' : X, (y, y') ∈ tauStar T τ ∧ (x', y') ∈ R) ∧
          (∀ (a : A), a ≠ τ → ∀ x' : X, (x, x') ∈ T a →
            ∃ y₁ y₂ y' : X, (y, y₁) ∈ tauStar T τ ∧ (y₁, y₂) ∈ T a ∧
              (y₂, y') ∈ tauStar T τ ∧ (x', y') ∈ R) := by
  constructor
  · intro hR
    refine ⟨hR.1, fun x y hxy ↦ ⟨fun x' hx ↦ ?_, fun a hne x' hx ↦ ?_⟩⟩
    · obtain ⟨y', hy', hmem⟩ := hR.step hxy hx
      exact ⟨y', mem_weakStep_tau_iff.mp hy', hmem⟩
    · obtain ⟨y', hy', hmem⟩ := hR.step hxy hx
      obtain ⟨y₁, y₂, hy₁, hy₁₂, hy₂⟩ := (mem_weakStep_of_ne hne).mp hy'
      exact ⟨y₁, y₂, y', hy₁, hy₁₂, hy₂, hmem⟩
  · rintro ⟨hsym, h⟩
    refine ⟨hsym, fun x y hxy α x' hx ↦ ?_⟩
    by_cases hα : α = τ
    · subst hα
      obtain ⟨y', hy', hmem⟩ := (h x y hxy).1 x' hx
      exact ⟨y', mem_weakStep_tau_iff.mpr hy', hmem⟩
    · obtain ⟨y₁, y₂, y', hy₁, hy₁₂, hy₂, hmem⟩ := (h x y hxy).2 α hα x' hx
      exact ⟨y', (mem_weakStep_of_ne hα).mpr ⟨y₁, y₂, hy₁, hy₁₂, hy₂⟩, hmem⟩

private lemma isWeakBisimulation_tauStar {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimulation T τ R) {x y x' : X} (hxy : (x, y) ∈ R) (hx : (x, x') ∈ tauStar T τ) :
    ∃ y' : X, (y, y') ∈ tauStar T τ ∧ (x', y') ∈ R := by
  rw [mem_tauStar_iff] at hx
  induction hx using Relation.ReflTransGen.head_induction_on generalizing y with
  | refl => exact ⟨y, tauStar_refl T τ y, hxy⟩
  | head hstep _ ih =>
    obtain ⟨y₁, hy₁, hR₁⟩ := hR.step hxy hstep
    obtain ⟨y', hy', hR'⟩ := ih hR₁
    exact ⟨y', tauStar_trans (mem_weakStep_tau_iff.mp hy₁) hy', hR'⟩

private lemma isWeakBisimulation_weakStep {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimulation T τ R) {x y x' : X} {α : A} (hxy : (x, y) ∈ R)
    (hx : (x, x') ∈ weakStep T τ α) :
    ∃ y' : X, (y, y') ∈ weakStep T τ α ∧ (x', y') ∈ R := by
  obtain ⟨x₁, x₂, hx₁, hx₁₂, hx₂⟩ := mem_weakStep_iff.mp hx
  obtain ⟨y₁, hy₁, hR₁⟩ := isWeakBisimulation_tauStar hR hxy hx₁
  obtain ⟨y₂, hy₂, hR₂⟩ : ∃ y₂ : X, (y₁, y₂) ∈ weakStep T τ α ∧ (x₂, y₂) ∈ R := by
    rcases (mem_optStep_iff.mp hx₁₂) with hstep | ⟨hα, rfl⟩
    · exact hR.step hR₁ hstep
    · rw [hα]
      exact ⟨y₁, mem_weakStep_tau_iff.mpr (tauStar_refl T τ y₁), hR₁⟩
  obtain ⟨z₁, z₂, hz₁, hz₁₂, hz₂⟩ := mem_weakStep_iff.mp hy₂
  obtain ⟨y', hy', hR'⟩ := isWeakBisimulation_tauStar hR hR₂ hx₂
  exact ⟨y', ⟨z₁, z₂, tauStar_trans hy₁ hz₁, hz₁₂, tauStar_trans hz₂ hy'⟩, hR'⟩

private lemma isWeakBisimulation_weakWordStep {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsWeakBisimulation T τ R) {w : List A} {x y x' : X} (hxy : (x, y) ∈ R)
    (hx : (x, x') ∈ weakWordStep T τ w) :
    ∃ y' : X, (y, y') ∈ weakWordStep T τ w ∧ (x', y') ∈ R := by
  induction w generalizing x y with
  | nil =>
    rw [weakWordStep_nil] at hx ⊢
    exact isWeakBisimulation_tauStar hR hxy hx
  | cons α w ih =>
    obtain ⟨x₁, x₂, hx₁, hx₁₂, hx₂⟩ := mem_weakWordStep_cons_iff.mp hx
    obtain ⟨y₁, hy₁, hR₁⟩ := isWeakBisimulation_tauStar hR hxy hx₁
    obtain ⟨y₂, hy₂, hR₂⟩ : ∃ y₂ : X, (y₁, y₂) ∈ weakStep T τ α ∧ (x₂, y₂) ∈ R := by
      rcases (mem_optStep_iff.mp hx₁₂) with hstep | ⟨hα, rfl⟩
      · exact hR.step hR₁ hstep
      · rw [hα]
        exact ⟨y₁, mem_weakStep_tau_iff.mpr (tauStar_refl T τ y₁), hR₁⟩
    obtain ⟨y', hy', hR'⟩ := ih hR₂ hx₂
    obtain ⟨z₁, z₂, hz₁, hz₁₂, hz₂⟩ := mem_weakStep_iff.mp hy₂
    exact ⟨y', mem_weakWordStep_cons_iff.mpr
      ⟨z₁, z₂, tauStar_trans hy₁ hz₁, hz₁₂, tauStar_trans_weakWordStep hz₂ hy'⟩, hR'⟩

/-- Equivalence between weak bisimulations on `(T, τ)` and strong bisimulations on the
single-action saturated LTS `SetRel.weakStep T τ`. -/
theorem isWeakBisimulation_iff_isStrongBisimulation_weakStep
    {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsWeakBisimulation T τ R ↔ IsStrongBisimulation (weakStep T τ) R := by
  constructor
  · intro hR
    exact ⟨hR.1, fun x y hxy α x' hx ↦ isWeakBisimulation_weakStep hR hxy hx⟩
  · intro hR
    exact ⟨hR.1, fun x y hxy α x' hx ↦ hR.step hxy (mem_weakStep_of_step τ hx)⟩

/-- Equivalence between weak bisimulations on `(T, τ)` and strong bisimulations on the
word-saturated LTS `SetRel.weakWordStep T τ`. -/
theorem isWeakBisimulation_iff_isStrongBisimulation_weakWordStep
    {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsWeakBisimulation T τ R ↔ IsStrongBisimulation (weakWordStep T τ) R := by
  constructor
  · intro hR
    exact ⟨hR.1, fun x y hxy w x' hx ↦ isWeakBisimulation_weakWordStep hR hxy hx⟩
  · intro hR
    refine ⟨hR.1, fun x y hxy α x' hx ↦ ?_⟩
    obtain ⟨y', hy', hmem⟩ := hR.step hxy (a := [α])
      (by rw [weakWordStep_singleton]; exact mem_weakStep_of_step τ hx)
    rw [weakWordStep_singleton] at hy'
    exact ⟨y', hy', hmem⟩

/-- Every branching bisimulation on `(T, τ)` is a weak bisimulation on `(T, τ)`. -/
theorem IsBranchingBisimulation.isWeakBisimulation {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsBranchingBisimulation T τ R) : IsWeakBisimulation T τ R := by
  refine ⟨hR.1, fun x y hxy α x' hx ↦ ?_⟩
  obtain ⟨y', y'', hy', hy'', _, hx'y''⟩ := hR.step hxy hx
  exact ⟨y'', ⟨y', y'', hy', hy'', tauStar_refl T τ y''⟩, hx'y''⟩

/-- Two states $x, y \in X$ are *weakly bisimilar* (`SetRel.WeakBisim T τ x y`) if $(x, y) \in R$
for some weak bisimulation `R` on `(T, τ)`. -/
def WeakBisim (T : A → SetRel X X) (τ : A) (x y : X) : Prop :=
  ∃ R : SetRel X X, IsWeakBisimulation T τ R ∧ (x, y) ∈ R

/-- The weak bisimilarity relation `{p : X × X | WeakBisim T τ p.1 p.2}` as a `SetRel X X`. -/
def weakBisimRel (T : A → SetRel X X) (τ : A) : SetRel X X :=
  {p : X × X | WeakBisim T τ p.1 p.2}

/-- Definitional expansion of `SetRel.WeakBisim`. -/
lemma weakBisim_def (T : A → SetRel X X) (τ : A) (x y : X) :
    WeakBisim T τ x y = (∃ R : SetRel X X, IsWeakBisimulation T τ R ∧ (x, y) ∈ R) := rfl

/-- Unfolding characterization of `SetRel.WeakBisim`. -/
@[simp, grind =]
theorem weakBisim_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    WeakBisim T τ x y ↔ ∃ R : SetRel X X, IsWeakBisimulation T τ R ∧ (x, y) ∈ R := Iff.rfl

/-- Definitional expansion of `SetRel.weakBisimRel`. -/
lemma weakBisimRel_def (T : A → SetRel X X) (τ : A) :
    weakBisimRel T τ = {p : X × X | WeakBisim T τ p.1 p.2} := rfl

/-- Membership characterization of `SetRel.weakBisimRel`. -/
@[simp, grind =]
theorem mem_weakBisimRel_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    (x, y) ∈ weakBisimRel T τ ↔ WeakBisim T τ x y := Iff.rfl

/-- Weak bisimilarity coincides with strong bisimilarity on `SetRel.weakStep T τ`. -/
theorem weakBisim_iff_strongBisim_weakStep {T : A → SetRel X X} {τ : A} {x y : X} :
    WeakBisim T τ x y ↔ StrongBisim (weakStep T τ) x y := by
  simp only [weakBisim_iff, strongBisim_iff,
    isWeakBisimulation_iff_isStrongBisimulation_weakStep]

/-- Weak bisimilarity coincides with strong bisimilarity on `SetRel.weakWordStep T τ`. -/
theorem weakBisim_iff_strongBisim_weakWordStep {T : A → SetRel X X} {τ : A} {x y : X} :
    WeakBisim T τ x y ↔ StrongBisim (weakWordStep T τ) x y := by
  simp only [weakBisim_iff, strongBisim_iff,
    isWeakBisimulation_iff_isStrongBisimulation_weakWordStep]

/-- Reflexivity of `SetRel.WeakBisim`. -/
@[refl]
theorem WeakBisim.refl (T : A → SetRel X X) (τ : A) (x : X) : WeakBisim T τ x x :=
  weakBisim_iff_strongBisim_weakWordStep.mpr (StrongBisim.refl (weakWordStep T τ) x)

/-- Symmetry of `SetRel.WeakBisim`. -/
@[symm]
theorem WeakBisim.symm {T : A → SetRel X X} {τ : A} {x y : X} (h : WeakBisim T τ x y) :
    WeakBisim T τ y x :=
  weakBisim_iff_strongBisim_weakWordStep.mpr
    (weakBisim_iff_strongBisim_weakWordStep.mp h).symm

/-- Transitivity of `SetRel.WeakBisim`. -/
@[trans]
theorem WeakBisim.trans {T : A → SetRel X X} {τ : A} {x y z : X}
    (hxy : WeakBisim T τ x y) (hyz : WeakBisim T τ y z) : WeakBisim T τ x z :=
  weakBisim_iff_strongBisim_weakWordStep.mpr
    ((weakBisim_iff_strongBisim_weakWordStep.mp hxy).trans
      (weakBisim_iff_strongBisim_weakWordStep.mp hyz))

/-- Weak bisimilarity `SetRel.weakBisimRel T τ` is itself a weak bisimulation. -/
theorem isWeakBisimulation_weakBisimRel (T : A → SetRel X X) (τ : A) :
    IsWeakBisimulation T τ (weakBisimRel T τ) := by
  have heq : weakBisimRel T τ = strongBisimRel (weakWordStep T τ) := by
    ext ⟨x, y⟩
    exact weakBisim_iff_strongBisim_weakWordStep
  rw [isWeakBisimulation_iff_isStrongBisimulation_weakWordStep, heq]
  exact isStrongBisimulation_strongBisimRel (weakWordStep T τ)

/-- Weak bisimilarity `SetRel.weakBisimRel T τ` is the greatest weak bisimulation on `(T, τ)`
under inclusion. -/
theorem isGreatest_isWeakBisimulation (T : A → SetRel X X) (τ : A) :
    IsGreatest {R : SetRel X X | IsWeakBisimulation T τ R} (weakBisimRel T τ) := by
  refine ⟨isWeakBisimulation_weakBisimRel T τ, fun R hR ⟨x, y⟩ hxy ↦ ?_⟩
  exact ⟨R, hR, hxy⟩

/-- Branching bisimilarity implies weak bisimilarity. -/
theorem BranchingBisim.weakBisim {T : A → SetRel X X} {τ : A} {x y : X}
    (h : BranchingBisim T τ x y) : WeakBisim T τ x y := by
  obtain ⟨R, hR, hxy⟩ := h
  exact ⟨R, hR.isWeakBisimulation, hxy⟩

/-! ### 3. Weak apartness, complement duality, and game reduction -/

/-- A binary relation `R : SetRel X X` is a *weak apartness relation* on `(T, τ)` if it is
symmetric and whenever $(x, x') \in T(\alpha)$ and $(x', y') \in R$ for all $y'$ with
$(y, y') \in \mathrm{weakStep}\ T\ \tau\ \alpha$, then $(x, y) \in R$. -/
def IsWeakApartness (T : A → SetRel X X) (τ : A) (R : SetRel X X) : Prop :=
  R.IsSymm ∧
    ∀ (x y : X) (α : A) (x' : X), (x, x') ∈ T α →
      (∀ y' : X, (y, y') ∈ weakStep T τ α → (x', y') ∈ R) → (x, y) ∈ R

/-- Definitional expansion of `SetRel.IsWeakApartness`. -/
lemma isWeakApartness_def (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    IsWeakApartness T τ R =
      (R.IsSymm ∧
        ∀ (x y : X) (α : A) (x' : X), (x, x') ∈ T α →
          (∀ y' : X, (y, y') ∈ weakStep T τ α → (x', y') ∈ R) → (x, y) ∈ R) := rfl

/-- Unfolding characterization of `SetRel.IsWeakApartness`. -/
@[simp, grind =]
theorem isWeakApartness_iff {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsWeakApartness T τ R ↔
      R.IsSymm ∧
        ∀ (x y : X) (α : A) (x' : X), (x, x') ∈ T α →
          (∀ y' : X, (y, y') ∈ weakStep T τ α → (x', y') ∈ R) → (x, y) ∈ R := Iff.rfl

private lemma compl_isSymm_iff_weak {R : SetRel X X} : Rᶜ.IsSymm ↔ R.IsSymm := by
  constructor
  · intro h
    exact ⟨fun a b hab ↦ by_contra fun hba ↦ (h.symm b a hba) hab⟩
  · intro h
    exact ⟨fun a b hab hba ↦ hab (h.symm b a hba)⟩

/-- Complement duality between `SetRel.IsWeakApartness` and `SetRel.IsWeakBisimulation`. -/
theorem isWeakApartness_compl_iff_isWeakBisimulation
    (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    IsWeakApartness T τ Rᶜ ↔ IsWeakBisimulation T τ R := by
  constructor
  · intro ⟨hsym, hrule⟩
    refine ⟨compl_isSymm_iff_weak.mp hsym, fun x y hxy α x' hx ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    exact (hrule x y α x' hx hnone) hxy
  · intro ⟨hsym, hstep⟩
    refine ⟨compl_isSymm_iff_weak.mpr hsym, fun x y α x' hx hall hxy ↦ ?_⟩
    obtain ⟨y', hy', hmem⟩ := hstep x y hxy α x' hx
    exact hall y' hy' hmem

/-- Equivalence between weak apartness relations on `(T, τ)` and strong apartness relations on
`SetRel.weakStep T τ`. -/
theorem isWeakApartness_iff_isApartness_weakStep
    {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsWeakApartness T τ R ↔ IsApartness (weakStep T τ) R := by
  rw [← compl_compl R, isWeakApartness_compl_iff_isWeakBisimulation,
    isApartness_compl_iff_isStrongBisimulation,
    isWeakBisimulation_iff_isStrongBisimulation_weakStep]

/-- Equivalence between weak apartness relations on `(T, τ)` and strong apartness relations on
`SetRel.weakWordStep T τ`. -/
theorem isWeakApartness_iff_isApartness_weakWordStep
    {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsWeakApartness T τ R ↔ IsApartness (weakWordStep T τ) R := by
  rw [← compl_compl R, isWeakApartness_compl_iff_isWeakBisimulation,
    isApartness_compl_iff_isStrongBisimulation,
    isWeakBisimulation_iff_isStrongBisimulation_weakWordStep]

/-- Two states $x, y \in X$ are *weakly apart* (`SetRel.WeakApart T τ x y`) if $(x, y) \in R$ for
every weak apartness relation `R` on `(T, τ)`. -/
def WeakApart (T : A → SetRel X X) (τ : A) (x y : X) : Prop :=
  ∀ R : SetRel X X, IsWeakApartness T τ R → (x, y) ∈ R

/-- The weak apartness relation `{p : X × X | WeakApart T τ p.1 p.2}` as a `SetRel X X`. -/
def weakApartRel (T : A → SetRel X X) (τ : A) : SetRel X X :=
  {p : X × X | WeakApart T τ p.1 p.2}

/-- Definitional expansion of `SetRel.WeakApart`. -/
lemma weakApart_def (T : A → SetRel X X) (τ : A) (x y : X) :
    WeakApart T τ x y = (∀ R : SetRel X X, IsWeakApartness T τ R → (x, y) ∈ R) := rfl

/-- Unfolding characterization of `SetRel.WeakApart`. -/
@[simp, grind =]
theorem weakApart_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    WeakApart T τ x y ↔ ∀ R : SetRel X X, IsWeakApartness T τ R → (x, y) ∈ R := Iff.rfl

/-- Definitional expansion of `SetRel.weakApartRel`. -/
lemma weakApartRel_def (T : A → SetRel X X) (τ : A) :
    weakApartRel T τ = {p : X × X | WeakApart T τ p.1 p.2} := rfl

/-- Membership characterization of `SetRel.weakApartRel`. -/
@[simp, grind =]
theorem mem_weakApartRel_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    (x, y) ∈ weakApartRel T τ ↔ WeakApart T τ x y := Iff.rfl

/-- Weak apartness coincides with strong apartness on `SetRel.weakStep T τ`. -/
theorem weakApart_iff_apart_weakStep {T : A → SetRel X X} {τ : A} {x y : X} :
    WeakApart T τ x y ↔ Apart (weakStep T τ) x y := by
  simp only [weakApart_iff, apart_iff, isWeakApartness_iff_isApartness_weakStep]

/-- Weak apartness coincides with strong apartness on `SetRel.weakWordStep T τ`. -/
theorem weakApart_iff_apart_weakWordStep {T : A → SetRel X X} {τ : A} {x y : X} :
    WeakApart T τ x y ↔ Apart (weakWordStep T τ) x y := by
  simp only [weakApart_iff, apart_iff, isWeakApartness_iff_isApartness_weakWordStep]

/-- Weak apartness `SetRel.weakApartRel T τ` is the least weak apartness relation on `(T, τ)`
under inclusion. -/
theorem isLeast_isWeakApartness (T : A → SetRel X X) (τ : A) :
    IsLeast {R : SetRel X X | IsWeakApartness T τ R} (weakApartRel T τ) := by
  have heq : weakApartRel T τ = apartRel (weakWordStep T τ) := by
    ext ⟨x, y⟩
    exact weakApart_iff_apart_weakWordStep
  have hle := isLeast_isApartness (weakWordStep T τ)
  rw [← heq] at hle
  constructor
  · exact isWeakApartness_iff_isApartness_weakWordStep.mpr hle.1
  · intro R hR
    exact hle.2 (isWeakApartness_iff_isApartness_weakWordStep.mp hR)

/-- Complement duality for weak bisimilarity: two states are weakly apart if and only if they are
not weakly bisimilar. -/
theorem weakApart_iff_not_weakBisim {T : A → SetRel X X} {τ : A} {x y : X} :
    WeakApart T τ x y ↔ ¬ WeakBisim T τ x y := by
  rw [weakApart_iff_apart_weakWordStep, weakBisim_iff_strongBisim_weakWordStep,
    apart_iff_not_strongBisim]

/-- Set-level complement duality: `SetRel.weakApartRel T τ = (SetRel.weakBisimRel T τ)ᶜ`. -/
theorem weakApartRel_eq_compl_weakBisimRel (T : A → SetRel X X) (τ : A) :
    weakApartRel T τ = (weakBisimRel T τ)ᶜ := by
  ext ⟨x, y⟩
  rw [mem_weakApartRel_iff, Set.mem_compl_iff, mem_weakBisimRel_iff,
    weakApart_iff_not_weakBisim]

/-- Weak apartness implies branching apartness. -/
theorem WeakApart.branchingApart {T : A → SetRel X X} {τ : A} {x y : X}
    (h : WeakApart T τ x y) : BranchingApart T τ x y := by
  rw [branchingApart_iff_not_branchingBisim]
  intro hbb
  exact (weakApart_iff_not_weakBisim.mp h) hbb.weakBisim

/-- Two states are weakly apart iff `(x, y)` is winning for Spoiler in Stirling's strong
bisimulation game on `SetRel.weakStep T τ`. -/
theorem weakApart_iff_mem_strongWinningRegionS_weakStep {T : A → SetRel X X} {τ : A} {x y : X} :
    WeakApart T τ x y ↔ (x, y) ∈ strongWinningRegionS (weakStep T τ) := by
  rw [weakApart_iff_apart_weakStep, apart_iff_mem_strongWinningRegionS]

/-- Two states are weakly apart iff `(x, y)` is winning for Spoiler in Stirling's strong
bisimulation game on the word-saturated LTS `SetRel.weakWordStep T τ`. -/
theorem weakApart_iff_mem_strongWinningRegionS_weakWordStep
    {T : A → SetRel X X} {τ : A} {x y : X} :
    WeakApart T τ x y ↔ (x, y) ∈ strongWinningRegionS (weakWordStep T τ) := by
  rw [weakApart_iff_apart_weakWordStep, apart_iff_mem_strongWinningRegionS]

/-- Two states are weakly bisimilar iff `(x, y)` is winning for Duplicator in Stirling's strong
bisimulation game on the word-saturated LTS `SetRel.weakWordStep T τ`. -/
theorem weakBisim_iff_mem_strongWinningRegionD_weakWordStep
    {T : A → SetRel X X} {τ : A} {x y : X} :
    WeakBisim T τ x y ↔ (x, y) ∈ strongWinningRegionD (weakWordStep T τ) := by
  rw [weakBisim_iff_strongBisim_weakWordStep, strongBisim_iff_mem_strongWinningRegionD]

/-- On a finite state space `X`, the word-saturated LTS `SetRel.weakWordStep T τ` is
image-finite. -/
theorem isImageFiniteLTS_weakWordStep_of_finite [Finite X] (T : A → SetRel X X) (τ : A) :
    IsImageFiniteLTS (weakWordStep T τ) :=
  IsImageFiniteLTS.of_finite (weakWordStep T τ)

/-- On a finite state space `X`, Spoiler's winning region for Stirling's game on the saturated
LTS `SetRel.weakWordStep T τ` equals the bounded-depth region at depth `Nat.card (X × X)` (and
coincides with `SetRel.weakApartRel T τ`). -/
theorem strongWinningRegionS_weakWordStep_eq_bounded_of_finite [Finite X]
    (T : A → SetRel X X) (τ : A) :
    strongWinningRegionS (weakWordStep T τ) =
      ReachabilityGame.boundedAltWinningRegionS
        (strongSpoilerStep (weakWordStep T τ)) (strongDuplicatorStep (weakWordStep T τ))
        (Nat.card (X × X)) :=
  strongWinningRegionS_eq_bounded_of_finite (weakWordStep T τ)

/-! ### 4. Separation and non-vacuity witnesses -/

/-- Separation witness on `Fin 5` (`Option Bool` actions): two states that are weakly bisimilar
(`0 -τ→ 1 -a→ 4`, `0 -b→ 4` versus `2 -τ→ 3 -a→ 4`, `2 -a→ 4`, `2 -b→ 4`) while failing to be
branching bisimilar. -/
theorem exists_nontrivial_weakBisim_not_branchingBisim :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X) (x y : X),
      WeakBisim T τ x y ∧ ¬ BranchingBisim T τ x y := by
  let τ : Option Bool := none
  let actA : Option Bool := some false
  let actB : Option Bool := some true
  let T : Option Bool → SetRel (Fin 5) (Fin 5) := fun α ↦ match α with
    | none => {(0, 1), (2, 3)}
    | some false => {(1, 4), (2, 4), (3, 4)}
    | some true => {(0, 4), (2, 4)}
  let R : SetRel (Fin 5) (Fin 5) := SetRel.id ∪ {(0, 2), (2, 0), (1, 3), (3, 1)}
  have htau1 : ∀ x : Fin 5, (1, x) ∈ tauStar T τ → x = 1 := by
    intro x hx
    rw [mem_tauStar_iff] at hx
    cases hx using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head h _ => simp [T, τ] at h
  have htau0 : ∀ x : Fin 5, (0, x) ∈ tauStar T τ → x = 0 ∨ x = 1 := by
    intro x hx
    rw [mem_tauStar_iff] at hx
    rcases Relation.ReflTransGen.cases_head hx with rfl | ⟨b, h, htail⟩
    · exact Or.inl rfl
    · have hb : b = 1 := by simpa [T, τ] using h
      subst hb
      exact Or.inr (htau1 x htail)
  refine ⟨Fin 5, inferInstance, Option Bool, τ, T, 0, 2, ⟨R, ⟨⟨?_⟩, ?_⟩, Or.inr (Or.inl rfl)⟩, ?_⟩
  · rintro x y (rfl | h | h | h | h)
    · exact Or.inl rfl
    · rcases h with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl rfl))
    · rcases h with ⟨rfl, rfl⟩; exact Or.inr (Or.inl rfl)
    · rcases h with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rcases h with ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · intro x y hxy α x' hx
    rcases hxy with rfl | h | h | h | h
    · exact ⟨x', mem_weakStep_of_step τ hx, Or.inl rfl⟩
    · rcases h with ⟨rfl, rfl⟩
      cases α with
      | none =>
        have hx' : x' = 1 := by simpa [T] using hx
        subst hx'
        exact ⟨3, mem_weakStep_tau_iff.mpr (tauStar_single (by simp [T, τ])),
          Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      | some b =>
        cases b
        · simp [T] at hx
        · have hx' : x' = 4 := by simpa [T] using hx
          subst hx'
          exact ⟨4, mem_weakStep_of_step τ (by simp [T]), Or.inl rfl⟩
    · rcases h with ⟨rfl, rfl⟩
      cases α with
      | none =>
        have hx' : x' = 3 := by simpa [T] using hx
        subst hx'
        exact ⟨1, mem_weakStep_tau_iff.mpr (tauStar_single (by simp [T, τ])),
          Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
      | some b =>
        cases b
        · have hx' : x' = 4 := by simpa [T] using hx
          subst hx'
          exact ⟨4,
            ⟨1, 4, tauStar_single (by simp [T, τ]), mem_optStep_of_step τ (by simp [T]),
              tauStar_refl T τ 4⟩,
            Or.inl rfl⟩
        · have hx' : x' = 4 := by simpa [T] using hx
          subst hx'
          exact ⟨4, mem_weakStep_of_step τ (by simp [T]), Or.inl rfl⟩
    · rcases h with ⟨rfl, rfl⟩
      cases α with
      | none => simp [T] at hx
      | some b =>
        cases b
        · have hx' : x' = 4 := by simpa [T] using hx
          subst hx'
          exact ⟨4, mem_weakStep_of_step τ (by simp [T]), Or.inl rfl⟩
        · simp [T] at hx
    · rcases h with ⟨rfl, rfl⟩
      cases α with
      | none => simp [T] at hx
      | some b =>
        cases b
        · have hx' : x' = 4 := by simpa [T] using hx
          subst hx'
          exact ⟨4, mem_weakStep_of_step τ (by simp [T]), Or.inl rfl⟩
        · simp [T] at hx
  · rw [← branchingApart_iff_not_branchingBisim]
    refine BranchingApart.symm ?_
    refine BranchingApart.step (α := actA) (x' := 4) (by simp [T, actA]) fun y' y'' hy' hy'' ↦ ?_
    rcases htau0 y' hy' with rfl | rfl
    · simp [T, actA, τ] at hy''
    · refine Or.inl ?_
      refine BranchingApart.step (α := actB) (x' := 4) (by simp [T, actB])
        fun z' z'' hz' hz'' ↦ ?_
      have hz1 : z' = 1 := htau1 z' hz'
      subst hz1
      simp [T, actB, τ] at hz''

/-- Positive non-vacuity witness for `SetRel.WeakApart` on `ℤ` (`Option Unit` actions). -/
theorem exists_nontrivial_weakApart :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X) (x y : X),
      WeakApart T τ x y ∧ ¬ WeakBisim T τ x y := by
  let τ : Option Unit := none
  let a : Option Unit := some ()
  let T : Option Unit → SetRel ℤ ℤ := fun α ↦ match α with
    | none => ∅
    | some () => {(0, 1)}
  have hap : WeakApart T τ 0 1 := by
    refine (weakApart_iff.mpr fun R hR ↦ ?_)
    refine hR.2 0 1 a 1 (by simp [T, a]) fun y' hy' ↦ ?_
    obtain ⟨y₁, y₂, hy₁, hy₁₂, _⟩ := (mem_weakStep_of_ne (by decide : a ≠ τ)).mp hy'
    have h1 : y₁ = 1 := by
      rw [mem_tauStar_iff] at hy₁
      cases hy₁ using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head h _ => simp [T, τ] at h
    subst h1
    simp [T, a] at hy₁₂
  exact ⟨ℤ, inferInstance, Option Unit, τ, T, 0, 1, hap,
    weakApart_iff_not_weakBisim.mp hap⟩

end SetRel

end WeakBisimulationAndReduction
