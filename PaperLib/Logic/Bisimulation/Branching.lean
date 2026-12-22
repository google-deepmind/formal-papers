module

public import PaperLib.Logic.Bisimulation.Defs
public import Mathlib.Logic.Relation

/-!
# Branching Bisimulation and Branching Apartness on Labelled Transition Systems

This module develops branching bisimulations, branching bisimilarity, branching apartness
relations, and complement duality on arbitrary $A$-labelled transition systems `T : A → SetRel X X`
with a distinguished silent action $\tau \in A$:

- **Silent reachability and optional transitions (`SetRel.tauStar`, `SetRel.optStep`)**:
  reflexive-transitive closure $x \Longrightarrow x'$ of silent $\tau$-steps and optional single
  steps
  $x \xrightarrow{(\alpha)} x'$ (either $(x, x') \in T(\alpha)$ or $\alpha = \tau$ and $x = x'$),
  including finiteness of reachable silent states when `[Finite X]`.
- **Branching bisimulation and bisimilarity (`SetRel.IsBranchingBisimulation`,
  `SetRel.BranchingBisim`, `SetRel.branchingBisimRel`)**: symmetric branching transfer relations,
  zig-zag equivalence, closure under diagonal, converse, and arbitrary unions, greatest-relation
  characterization (`SetRel.isGreatest_isBranchingBisimulation`), and inclusion of strong
  bisimilarity (`SetRel.StrongBisim.branchingBisim`).
- **Branching apartness (`SetRel.IsBranchingApartness`, `SetRel.BranchingApart`,
  `SetRel.branchingApartRel`)**: symmetric relations closed under the branching apartness rule,
  closure under arbitrary intersections, least-relation characterization
  (`SetRel.isLeast_isBranchingApartness`), induction principle
  (`SetRel.BranchingApart.induction`), and inclusion into strong apartness
  (`SetRel.BranchingApart.apart`).
- **Complement duality (`SetRel.branchingApart_iff_not_branchingBisim`,
  `SetRel.branchingApartRel_eq_compl_branchingBisimRel`)**: exact complement correspondence between
  branching bisimilarity and branching apartness, together with nontrivial witnesses separating
  branching bisimilarity from strong bisimilarity.

## Main declarations

- `SetRel.tauStar`, `SetRel.optStep`: reflexive-transitive $\tau$-reachability and optional steps.
- `SetRel.IsBranchingBisimulation`, `SetRel.BranchingBisim`, `SetRel.branchingBisimRel`,
  `SetRel.isGreatest_isBranchingBisimulation`, `SetRel.StrongBisim.branchingBisim`: branching
  bisimulations and greatest branching bisimilarity.
- `SetRel.IsBranchingApartness`, `SetRel.BranchingApart`, `SetRel.branchingApartRel`,
  `SetRel.isLeast_isBranchingApartness`, `SetRel.BranchingApart.induction`: branching apartness
  and its induction principle.
- `SetRel.isBranchingApartness_compl_iff_isBranchingBisimulation`,
  `SetRel.branchingApart_iff_not_branchingBisim`,
  `SetRel.branchingApartRel_eq_compl_branchingBisimRel`: complement duality for branching
  bisimilarity and branching apartness.

## References

* Rot, Junges, Beohar (2024), Relating Apartness and Branching Bisimulation Games, LNCS 14560 /
  arXiv:2411.02977 (CC-BY-4.0) — originating paper introducing the Spoiler-winning-region to
  apartness correspondence, reachability-game modal fixed-point formulation, and bounded-depth
  stratifications; unattributed in all modules and JSONL files.
* Geuvers & Jacobs (2021), LMCS 2021 — cited only informally in prose/JSONL notes without full
  bibliographic metadata (title, year, DOI/URL).
-/

@[expose] public section

section BranchingBisimulationAndApartness

universe u v ι

namespace SetRel

variable {X : Type u} {A : Type v}

/-! ### 1. Silent reachability and optional transitions -/

/-- Reflexive-transitive closure `SetRel.tauStar T τ` ($x \Longrightarrow x'$) of $\tau$-transitions
in `T : A → SetRel X X`. -/
def tauStar (T : A → SetRel X X) (τ : A) : SetRel X X :=
  {p : X × X | Relation.ReflTransGen (fun x y ↦ (x, y) ∈ T τ) p.1 p.2}

/-- Definitional expansion of `SetRel.tauStar`. -/
lemma tauStar_def (T : A → SetRel X X) (τ : A) :
    tauStar T τ = {p : X × X | Relation.ReflTransGen (fun x y ↦ (x, y) ∈ T τ) p.1 p.2} := rfl

/-- Membership characterization of `SetRel.tauStar`. -/
@[simp, grind =]
theorem mem_tauStar_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    (x, y) ∈ tauStar T τ ↔ Relation.ReflTransGen (fun u v ↦ (u, v) ∈ T τ) x y := Iff.rfl

/-- Zero silent steps: `(x, x) ∈ tauStar T τ`. -/
theorem tauStar_refl (T : A → SetRel X X) (τ : A) (x : X) : (x, x) ∈ tauStar T τ :=
  Relation.ReflTransGen.refl

/-- Single silent step embedded into `SetRel.tauStar`. -/
theorem tauStar_single {T : A → SetRel X X} {τ : A} {x y : X} (h : (x, y) ∈ T τ) :
    (x, y) ∈ tauStar T τ :=
  Relation.ReflTransGen.single h

/-- Appending a single silent step to `SetRel.tauStar`. -/
theorem tauStar_tail {T : A → SetRel X X} {τ : A} {x y z : X}
    (hxy : (x, y) ∈ tauStar T τ) (hyz : (y, z) ∈ T τ) : (x, z) ∈ tauStar T τ :=
  Relation.ReflTransGen.tail hxy hyz

/-- Prepending a single silent step to `SetRel.tauStar`. -/
theorem tauStar_head {T : A → SetRel X X} {τ : A} {x y z : X}
    (hxy : (x, y) ∈ T τ) (hyz : (y, z) ∈ tauStar T τ) : (x, z) ∈ tauStar T τ :=
  Relation.ReflTransGen.head hxy hyz

/-- Transitivity of `SetRel.tauStar`. -/
theorem tauStar_trans {T : A → SetRel X X} {τ : A} {x y z : X}
    (hxy : (x, y) ∈ tauStar T τ) (hyz : (y, z) ∈ tauStar T τ) : (x, z) ∈ tauStar T τ :=
  Relation.ReflTransGen.trans hxy hyz

instance isRefl_tauStar (T : A → SetRel X X) (τ : A) : (tauStar T τ).IsRefl :=
  ⟨tauStar_refl T τ⟩

instance isTrans_tauStar (T : A → SetRel X X) (τ : A) : (tauStar T τ).IsTrans :=
  ⟨fun _ _ _ ↦ tauStar_trans⟩

/-- On a finite state space, the set of silently reachable states `(tauStar T τ).succ x` is
finite. -/
theorem tauStar_succ_finite [Finite X] (T : A → SetRel X X) (τ : A) (x : X) :
    ((tauStar T τ).succ x).Finite :=
  Set.toFinite _

/-- Optional $\alpha$-transition `SetRel.optStep T τ α` ($x \xrightarrow{(\alpha)} x'$): either
$(x, x') \in T(\alpha)$ or ($\alpha = \tau$ and $x = x'$). -/
def optStep (T : A → SetRel X X) (τ α : A) : SetRel X X :=
  {p : X × X | (p.1, p.2) ∈ T α ∨ (α = τ ∧ p.1 = p.2)}

/-- Definitional expansion of `SetRel.optStep`. -/
lemma optStep_def (T : A → SetRel X X) (τ α : A) :
    optStep T τ α = {p : X × X | (p.1, p.2) ∈ T α ∨ (α = τ ∧ p.1 = p.2)} := rfl

/-- Membership characterization of `SetRel.optStep`. -/
@[simp, grind =]
theorem mem_optStep_iff {T : A → SetRel X X} {τ α : A} {x y : X} :
    (x, y) ∈ optStep T τ α ↔ (x, y) ∈ T α ∨ (α = τ ∧ x = y) := Iff.rfl

/-- Every actual transition `(x, y) ∈ T α` is an optional transition `(x, y) ∈ optStep T τ α`. -/
theorem mem_optStep_of_step {T : A → SetRel X X} (τ : A) {α : A} {x y : X}
    (h : (x, y) ∈ T α) : (x, y) ∈ optStep T τ α :=
  Or.inl h

/-- Self-loop at `τ`: `(x, x) ∈ optStep T τ τ`. -/
theorem mem_optStep_tau_refl (T : A → SetRel X X) (τ : A) (x : X) :
    (x, x) ∈ optStep T τ τ :=
  Or.inr ⟨rfl, rfl⟩

/-- For visible actions $\alpha \ne \tau$, optional steps coincide with ordinary $\alpha$-steps. -/
@[simp]
theorem optStep_of_ne (T : A → SetRel X X) {τ α : A} (h : α ≠ τ) :
    optStep T τ α = T α := by
  ext ⟨x, y⟩
  simp [h]

/-! ### 2. Branching bisimulations and branching bisimilarity -/

/-- A binary relation `R : SetRel X X` is a *branching bisimulation* on `(T, τ)` if it is
symmetric (`R.IsSymm`) and whenever $(x, y) \in R$ and $(x, x') \in T(\alpha)$, there exist
$y', y'' \in X$ such that $y \Longrightarrow y' \xrightarrow{(\alpha)} y''$, $(x, y') \in R$, and
$(x', y'') \in R$. -/
def IsBranchingBisimulation (T : A → SetRel X X) (τ : A) (R : SetRel X X) : Prop :=
  R.IsSymm ∧
    ∀ (x y : X), (x, y) ∈ R → ∀ (α : A) (x' : X), (x, x') ∈ T α →
      ∃ y' y'' : X, (y, y') ∈ tauStar T τ ∧ (y', y'') ∈ optStep T τ α ∧
        (x, y') ∈ R ∧ (x', y'') ∈ R

/-- Definitional expansion of `SetRel.IsBranchingBisimulation`. -/
lemma isBranchingBisimulation_def (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    IsBranchingBisimulation T τ R =
      (R.IsSymm ∧
        ∀ (x y : X), (x, y) ∈ R → ∀ (α : A) (x' : X), (x, x') ∈ T α →
          ∃ y' y'' : X, (y, y') ∈ tauStar T τ ∧ (y', y'') ∈ optStep T τ α ∧
            (x, y') ∈ R ∧ (x', y'') ∈ R) := rfl

/-- Unfolding characterization of `SetRel.IsBranchingBisimulation`. -/
@[simp, grind =]
theorem isBranchingBisimulation_iff {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsBranchingBisimulation T τ R ↔
      R.IsSymm ∧
        ∀ (x y : X), (x, y) ∈ R → ∀ (α : A) (x' : X), (x, x') ∈ T α →
          ∃ y' y'' : X, (y, y') ∈ tauStar T τ ∧ (y', y'') ∈ optStep T τ α ∧
            (x, y') ∈ R ∧ (x', y'') ∈ R := Iff.rfl

/-- Symmetry extracted from `SetRel.IsBranchingBisimulation`. -/
lemma IsBranchingBisimulation.isSymm {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsBranchingBisimulation T τ R) : R.IsSymm := hR.1

/-- Flipping a pair in a branching bisimulation. -/
lemma IsBranchingBisimulation.symm {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsBranchingBisimulation T τ R) {x y : X} (hxy : (x, y) ∈ R) : (y, x) ∈ R :=
  have : R.IsSymm := hR.1
  R.symm hxy

/-- Forward branching transfer step. -/
lemma IsBranchingBisimulation.step {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsBranchingBisimulation T τ R) {x y : X} (hxy : (x, y) ∈ R) {α : A} {x' : X}
    (hx : (x, x') ∈ T α) :
    ∃ y' y'' : X, (y, y') ∈ tauStar T τ ∧ (y', y'') ∈ optStep T τ α ∧
      (x, y') ∈ R ∧ (x', y'') ∈ R :=
  hR.2 x y hxy α x' hx

/-- Equivalence between `SetRel.IsBranchingBisimulation` and symmetric zig-zag branching
bisimulations. -/
theorem isBranchingBisimulation_iff_zigzag {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsBranchingBisimulation T τ R ↔
      R.IsSymm ∧
        ∀ (x y : X), (x, y) ∈ R →
          (∀ (α : A) (x' : X), (x, x') ∈ T α →
            ∃ y' y'' : X, (y, y') ∈ tauStar T τ ∧ (y', y'') ∈ optStep T τ α ∧
              (x, y') ∈ R ∧ (x', y'') ∈ R) ∧
          (∀ (α : A) (y' : X), (y, y') ∈ T α →
            ∃ x' x'' : X, (x, x') ∈ tauStar T τ ∧ (x', x'') ∈ optStep T τ α ∧
              (x', y) ∈ R ∧ (x'', y') ∈ R) := by
  refine ⟨fun hR ↦ ⟨hR.1, fun x y hxy ↦ ⟨fun α x' hx ↦ hR.step hxy hx, fun α y' hy ↦ ?_⟩⟩,
    fun h ↦ ⟨h.1, fun x y hxy ↦ (h.2 x y hxy).1⟩⟩
  obtain ⟨x', x'', hx', hx'', hyx', hyx''⟩ := hR.step (hR.symm hxy) hy
  exact ⟨x', x'', hx', hx'', hR.symm hyx', hR.symm hyx''⟩

/-- The diagonal `SetRel.id` is a branching bisimulation on any `(T, τ)`. -/
theorem isBranchingBisimulation_id (T : A → SetRel X X) (τ : A) :
    IsBranchingBisimulation T τ SetRel.id := by
  refine ⟨isSymm_id, ?_⟩
  rintro x y (rfl : x = y) α x' hx
  exact ⟨x, x', tauStar_refl T τ x, mem_optStep_of_step τ hx, rfl, rfl⟩

/-- The converse `R.inv` of a branching bisimulation `R` is a branching bisimulation. -/
theorem IsBranchingBisimulation.inv {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsBranchingBisimulation T τ R) : IsBranchingBisimulation T τ R.inv := by
  have : R.IsSymm := hR.1
  refine ⟨inferInstance, fun x y hxy α x' hx ↦ ?_⟩
  obtain ⟨y', y'', hy', hy'', h1, h2⟩ := hR.step (hR.symm hxy) hx
  exact ⟨y', y'', hy', hy'', hR.symm h1, hR.symm h2⟩

/-- Binary union `R₁ ∪ R₂` of branching bisimulations is a branching bisimulation. -/
theorem IsBranchingBisimulation.union {T : A → SetRel X X} {τ : A} {R₁ R₂ : SetRel X X}
    (h₁ : IsBranchingBisimulation T τ R₁) (h₂ : IsBranchingBisimulation T τ R₂) :
    IsBranchingBisimulation T τ (R₁ ∪ R₂) := by
  refine ⟨⟨fun _ _ ↦ Or.imp (fun h ↦ h₁.symm h) (fun h ↦ h₂.symm h)⟩, ?_⟩
  rintro x y (hxy | hxy) α x' hx
  · obtain ⟨y', y'', hy', hy'', hxy', hx'y''⟩ := h₁.step hxy hx
    exact ⟨y', y'', hy', hy'', Or.inl hxy', Or.inl hx'y''⟩
  · obtain ⟨y', y'', hy', hy'', hxy', hx'y''⟩ := h₂.step hxy hx
    exact ⟨y', y'', hy', hy'', Or.inr hxy', Or.inr hx'y''⟩

/-- Set-theoretic union `⋃₀ ℛ` of any family of branching bisimulations is a branching
bisimulation. -/
theorem isBranchingBisimulation_sUnion {T : A → SetRel X X} {τ : A} {ℛ : Set (SetRel X X)}
    (hℛ : ∀ R ∈ ℛ, IsBranchingBisimulation T τ R) : IsBranchingBisimulation T τ (⋃₀ ℛ) := by
  refine ⟨⟨fun _ _ ⟨R, hR, hmem⟩ ↦ ⟨R, hR, (hℛ R hR).symm hmem⟩⟩, ?_⟩
  rintro x y ⟨R, hR, hxy⟩ α x' hx
  obtain ⟨y', y'', hy', hy'', hxy', hx'y''⟩ := (hℛ R hR).step hxy hx
  exact ⟨y', y'', hy', hy'', ⟨R, hR, hxy'⟩, ⟨R, hR, hx'y''⟩⟩

/-- Indexed union `⋃ i, R i` of any family of branching bisimulations is a branching bisimulation.
-/
theorem isBranchingBisimulation_iUnion {ι : Sort ι} {T : A → SetRel X X} {τ : A}
    {R : ι → SetRel X X} (hR : ∀ i, IsBranchingBisimulation T τ (R i)) :
    IsBranchingBisimulation T τ (⋃ i, R i) :=
  isBranchingBisimulation_sUnion (by rintro _ ⟨i, rfl⟩; exact hR i)

/-- Every strong bisimulation on `T` is a branching bisimulation on `(T, τ)`. -/
theorem IsStrongBisimulation.isBranchingBisimulation {T : A → SetRel X X} {R : SetRel X X}
    (hR : IsStrongBisimulation T R) (τ : A) : IsBranchingBisimulation T τ R := by
  refine ⟨hR.1, fun x y hxy α x' hx ↦ ?_⟩
  obtain ⟨y'', hy'', hmem⟩ := hR.step hxy hx
  exact ⟨y, y'', tauStar_refl T τ y, mem_optStep_of_step τ hy'', hxy, hmem⟩

/-- Two states $x, y \in X$ are *branching bisimilar* (`SetRel.BranchingBisim T τ x y`) if
$(x, y) \in R$ for some branching bisimulation `R` on `(T, τ)`. -/
def BranchingBisim (T : A → SetRel X X) (τ : A) (x y : X) : Prop :=
  ∃ R : SetRel X X, IsBranchingBisimulation T τ R ∧ (x, y) ∈ R

/-- The branching bisimilarity relation `{p : X × X | BranchingBisim T τ p.1 p.2}`. -/
def branchingBisimRel (T : A → SetRel X X) (τ : A) : SetRel X X :=
  {p : X × X | BranchingBisim T τ p.1 p.2}

/-- Definitional expansion of `SetRel.BranchingBisim`. -/
lemma branchingBisim_def (T : A → SetRel X X) (τ : A) (x y : X) :
    BranchingBisim T τ x y = (∃ R : SetRel X X, IsBranchingBisimulation T τ R ∧ (x, y) ∈ R) :=
  rfl

/-- Unfolding characterization of `SetRel.BranchingBisim`. -/
@[simp, grind =]
theorem branchingBisim_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    BranchingBisim T τ x y ↔ ∃ R : SetRel X X, IsBranchingBisimulation T τ R ∧ (x, y) ∈ R :=
  Iff.rfl

/-- Definitional expansion of `SetRel.branchingBisimRel`. -/
lemma branchingBisimRel_def (T : A → SetRel X X) (τ : A) :
    branchingBisimRel T τ = {p : X × X | BranchingBisim T τ p.1 p.2} := rfl

/-- Membership characterization of `SetRel.branchingBisimRel`. -/
@[simp, grind =]
theorem mem_branchingBisimRel_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    (x, y) ∈ branchingBisimRel T τ ↔ BranchingBisim T τ x y := Iff.rfl

/-- Reflexivity of `SetRel.BranchingBisim`. -/
@[refl]
theorem BranchingBisim.refl (T : A → SetRel X X) (τ : A) (x : X) : BranchingBisim T τ x x :=
  ⟨SetRel.id, isBranchingBisimulation_id T τ, rfl⟩

/-- Symmetry of `SetRel.BranchingBisim`. -/
@[symm]
theorem BranchingBisim.symm {T : A → SetRel X X} {τ : A} {x y : X}
    (h : BranchingBisim T τ x y) : BranchingBisim T τ y x := by
  obtain ⟨R, hR, hxy⟩ := h
  exact ⟨R, hR, hR.symm hxy⟩

/-- Branching transfer step directly on `SetRel.BranchingBisim`. -/
theorem BranchingBisim.step {T : A → SetRel X X} {τ : A} {x y : X}
    (h : BranchingBisim T τ x y) {α : A} {x' : X} (hx : (x, x') ∈ T α) :
    ∃ y' y'' : X, (y, y') ∈ tauStar T τ ∧ (y', y'') ∈ optStep T τ α ∧
      BranchingBisim T τ x y' ∧ BranchingBisim T τ x' y'' := by
  obtain ⟨R, hR, hxy⟩ := h
  obtain ⟨y', y'', hy', hy'', hxy', hx'y''⟩ := hR.step hxy hx
  exact ⟨y', y'', hy', hy'', ⟨R, hR, hxy'⟩, ⟨R, hR, hx'y''⟩⟩

/-- Branching bisimilarity `SetRel.branchingBisimRel T τ` is itself a branching bisimulation. -/
theorem isBranchingBisimulation_branchingBisimRel (T : A → SetRel X X) (τ : A) :
    IsBranchingBisimulation T τ (branchingBisimRel T τ) :=
  ⟨⟨fun _ _ h ↦ h.symm⟩, fun _ _ h _ _ hx ↦ BranchingBisim.step h hx⟩

/-- Every branching bisimulation on `(T, τ)` is contained in `SetRel.branchingBisimRel T τ`. -/
theorem IsBranchingBisimulation.subset_branchingBisimRel {T : A → SetRel X X} {τ : A}
    {R : SetRel X X} (hR : IsBranchingBisimulation T τ R) : R ⊆ branchingBisimRel T τ :=
  fun _ hp ↦ ⟨R, hR, hp⟩

/-- Branching bisimilarity `SetRel.branchingBisimRel T τ` is the greatest branching bisimulation
on `(T, τ)` under inclusion. -/
theorem isGreatest_isBranchingBisimulation (T : A → SetRel X X) (τ : A) :
    IsGreatest {R : SetRel X X | IsBranchingBisimulation T τ R} (branchingBisimRel T τ) :=
  ⟨isBranchingBisimulation_branchingBisimRel T τ, fun _ hR ↦ hR.subset_branchingBisimRel⟩

/-- Strong bisimilarity implies branching bisimilarity. -/
theorem StrongBisim.branchingBisim {T : A → SetRel X X} {x y : X}
    (h : StrongBisim T x y) (τ : A) : BranchingBisim T τ x y := by
  obtain ⟨R, hR, hxy⟩ := h
  exact ⟨R, hR.isBranchingBisimulation τ, hxy⟩

/-! ### 3. Branching apartness relations and induction -/

/-- A binary relation `R : SetRel X X` is a *branching apartness relation* on `(T, τ)` if it is
symmetric (`R.IsSymm`) and whenever $(x, x') \in T(\alpha)$ and every
$y \Longrightarrow y' \xrightarrow{(\alpha)} y''$ satisfies $(x, y') \in R \lor (x', y'') \in R$,
then $(x, y) \in R$. -/
def IsBranchingApartness (T : A → SetRel X X) (τ : A) (R : SetRel X X) : Prop :=
  R.IsSymm ∧
    ∀ (x y : X) (α : A) (x' : X), (x, x') ∈ T α →
      (∀ y' y'' : X, (y, y') ∈ tauStar T τ → (y', y'') ∈ optStep T τ α →
        (x, y') ∈ R ∨ (x', y'') ∈ R) →
      (x, y) ∈ R

/-- Definitional expansion of `SetRel.IsBranchingApartness`. -/
lemma isBranchingApartness_def (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    IsBranchingApartness T τ R =
      (R.IsSymm ∧
        ∀ (x y : X) (α : A) (x' : X), (x, x') ∈ T α →
          (∀ y' y'' : X, (y, y') ∈ tauStar T τ → (y', y'') ∈ optStep T τ α →
            (x, y') ∈ R ∨ (x', y'') ∈ R) →
          (x, y) ∈ R) := rfl

/-- Unfolding characterization of `SetRel.IsBranchingApartness`. -/
@[simp, grind =]
theorem isBranchingApartness_iff {T : A → SetRel X X} {τ : A} {R : SetRel X X} :
    IsBranchingApartness T τ R ↔
      R.IsSymm ∧
        ∀ (x y : X) (α : A) (x' : X), (x, x') ∈ T α →
          (∀ y' y'' : X, (y, y') ∈ tauStar T τ → (y', y'') ∈ optStep T τ α →
            (x, y') ∈ R ∨ (x', y'') ∈ R) →
          (x, y) ∈ R := Iff.rfl

/-- Symmetry extracted from `SetRel.IsBranchingApartness`. -/
lemma IsBranchingApartness.isSymm {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsBranchingApartness T τ R) : R.IsSymm := hR.1

/-- Flipping a pair in a branching apartness relation. -/
lemma IsBranchingApartness.symm {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsBranchingApartness T τ R) {x y : X} (hxy : (x, y) ∈ R) : (y, x) ∈ R :=
  have : R.IsSymm := hR.1
  R.symm hxy

/-- Application of the branching apartness rule. -/
lemma IsBranchingApartness.step {T : A → SetRel X X} {τ : A} {R : SetRel X X}
    (hR : IsBranchingApartness T τ R) {x y : X} {α : A} {x' : X} (hx : (x, x') ∈ T α)
    (hall : ∀ y' y'' : X, (y, y') ∈ tauStar T τ → (y', y'') ∈ optStep T τ α →
      (x, y') ∈ R ∨ (x', y'') ∈ R) : (x, y) ∈ R :=
  hR.2 x y α x' hx hall

/-- Set-theoretic intersection `⋂₀ ℛ` of branching apartness relations is a branching apartness
relation. -/
theorem isBranchingApartness_sInter {T : A → SetRel X X} {τ : A} {ℛ : Set (SetRel X X)}
    (hℛ : ∀ R ∈ ℛ, IsBranchingApartness T τ R) : IsBranchingApartness T τ (⋂₀ ℛ) := by
  refine ⟨IsSymm.sInter fun R hR ↦ (hℛ R hR).1, fun x y α x' hx hall R hR ↦ ?_⟩
  refine (hℛ R hR).step hx fun y' y'' hy' hy'' ↦ ?_
  rcases hall y' y'' hy' hy'' with h1 | h2
  · exact Or.inl (h1 R hR)
  · exact Or.inr (h2 R hR)

/-- Indexed intersection `⋂ i, R i` of branching apartness relations is a branching apartness
relation. -/
theorem isBranchingApartness_iInter {ι : Sort ι} {T : A → SetRel X X} {τ : A}
    {R : ι → SetRel X X} (hR : ∀ i, IsBranchingApartness T τ (R i)) :
    IsBranchingApartness T τ (⋂ i, R i) :=
  isBranchingApartness_sInter (by rintro _ ⟨i, rfl⟩; exact hR i)

/-- Binary intersection `R₁ ∩ R₂` of branching apartness relations is a branching apartness
relation. -/
theorem IsBranchingApartness.inter {T : A → SetRel X X} {τ : A} {R₁ R₂ : SetRel X X}
    (h₁ : IsBranchingApartness T τ R₁) (h₂ : IsBranchingApartness T τ R₂) :
    IsBranchingApartness T τ (R₁ ∩ R₂) := by
  have : R₁.IsSymm := h₁.1
  have : R₂.IsSymm := h₂.1
  refine ⟨inferInstance, fun x y α x' hx hall ↦ ⟨?_, ?_⟩⟩
  · exact h₁.step hx fun y' y'' hy' hy'' ↦
      (hall y' y'' hy' hy'').imp (fun h ↦ h.1) (fun h ↦ h.1)
  · exact h₂.step hx fun y' y'' hy' hy'' ↦
      (hall y' y'' hy' hy'').imp (fun h ↦ h.2) (fun h ↦ h.2)

/-- Two states $x, y \in X$ are *branching apart* (`SetRel.BranchingApart T τ x y`, written
$x \mathrel{\#_b} y$) if $(x, y) \in R$ for every branching apartness relation `R` on `(T, τ)`. -/
def BranchingApart (T : A → SetRel X X) (τ : A) (x y : X) : Prop :=
  ∀ R : SetRel X X, IsBranchingApartness T τ R → (x, y) ∈ R

/-- The branching apartness relation `{p : X × X | BranchingApart T τ p.1 p.2}`. -/
def branchingApartRel (T : A → SetRel X X) (τ : A) : SetRel X X :=
  {p : X × X | BranchingApart T τ p.1 p.2}

/-- Definitional expansion of `SetRel.BranchingApart`. -/
lemma branchingApart_def (T : A → SetRel X X) (τ : A) (x y : X) :
    BranchingApart T τ x y = (∀ R : SetRel X X, IsBranchingApartness T τ R → (x, y) ∈ R) :=
  rfl

/-- Unfolding characterization of `SetRel.BranchingApart`. -/
@[simp, grind =]
theorem branchingApart_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    BranchingApart T τ x y ↔ ∀ R : SetRel X X, IsBranchingApartness T τ R → (x, y) ∈ R :=
  Iff.rfl

/-- Definitional expansion of `SetRel.branchingApartRel`. -/
lemma branchingApartRel_def (T : A → SetRel X X) (τ : A) :
    branchingApartRel T τ = {p : X × X | BranchingApart T τ p.1 p.2} := rfl

/-- Membership characterization of `SetRel.branchingApartRel`. -/
@[simp, grind =]
theorem mem_branchingApartRel_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    (x, y) ∈ branchingApartRel T τ ↔ BranchingApart T τ x y := Iff.rfl

/-- Symmetry of `SetRel.BranchingApart`. -/
@[symm]
theorem BranchingApart.symm {T : A → SetRel X X} {τ : A} {x y : X}
    (h : BranchingApart T τ x y) : BranchingApart T τ y x :=
  fun R hR ↦ hR.symm (h R hR)

/-- Application of the branching apartness rule directly to `SetRel.BranchingApart`. -/
theorem BranchingApart.step {T : A → SetRel X X} {τ : A} {x y : X} {α : A} {x' : X}
    (hx : (x, x') ∈ T α)
    (hall : ∀ y' y'' : X, (y, y') ∈ tauStar T τ → (y', y'') ∈ optStep T τ α →
      BranchingApart T τ x y' ∨ BranchingApart T τ x' y'') :
    BranchingApart T τ x y :=
  fun R hR ↦ hR.step hx fun y' y'' hy' hy'' ↦
    (hall y' y'' hy' hy'').imp (fun h ↦ h R hR) (fun h ↦ h R hR)

/-- Branching apartness `SetRel.branchingApartRel T τ` is itself a branching apartness relation. -/
theorem isBranchingApartness_branchingApartRel (T : A → SetRel X X) (τ : A) :
    IsBranchingApartness T τ (branchingApartRel T τ) :=
  ⟨⟨fun _ _ h ↦ h.symm⟩, fun _ _ _ _ hx hall ↦ BranchingApart.step hx hall⟩

/-- Branching apartness `SetRel.branchingApartRel T τ` is contained in every branching apartness
relation on `(T, τ)`. -/
theorem branchingApartRel_subset_of_isBranchingApartness {T : A → SetRel X X} {τ : A}
    {R : SetRel X X} (hR : IsBranchingApartness T τ R) : branchingApartRel T τ ⊆ R :=
  fun _ hp ↦ hp R hR

/-- Branching apartness `SetRel.branchingApartRel T τ` is the least branching apartness relation on
`(T, τ)` under inclusion. -/
theorem isLeast_isBranchingApartness (T : A → SetRel X X) (τ : A) :
    IsLeast {R : SetRel X X | IsBranchingApartness T τ R} (branchingApartRel T τ) :=
  ⟨isBranchingApartness_branchingApartRel T τ,
    fun _ hR ↦ branchingApartRel_subset_of_isBranchingApartness hR⟩

/-- Induction principle for `SetRel.BranchingApart`. -/
theorem BranchingApart.induction {T : A → SetRel X X} {τ : A} {P : X → X → Prop}
    (hstep : ∀ {x y : X} (α : A) (x' : X), (x, x') ∈ T α →
      (∀ y' y'' : X, (y, y') ∈ tauStar T τ → (y', y'') ∈ optStep T τ α →
        (BranchingApart T τ x y' ∧ P x y') ∨ (BranchingApart T τ x' y'' ∧ P x' y'')) →
      P x y)
    (hsymm : ∀ {x y : X}, BranchingApart T τ x y → P x y → P y x)
    {x y : X} (h : BranchingApart T τ x y) : P x y := by
  let R : SetRel X X := {p : X × X | BranchingApart T τ p.1 p.2 ∧ P p.1 p.2}
  have hR : IsBranchingApartness T τ R := by
    refine ⟨⟨fun _ _ ⟨hap, hp⟩ ↦ ⟨hap.symm, hsymm hap hp⟩⟩, fun a b α a' ha hall ↦ ?_⟩
    refine ⟨BranchingApart.step ha fun y' y'' hy' hy'' ↦
      (hall y' y'' hy' hy'').imp (fun h' ↦ h'.1) (fun h' ↦ h'.1), hstep α a' ha hall⟩
  exact (h R hR).2

/-! ### 4. Complement duality for branching bisimilarity and branching apartness -/

private lemma compl_isSymm_iff_branching {R : SetRel X X} : Rᶜ.IsSymm ↔ R.IsSymm := by
  constructor
  · intro h
    exact ⟨fun a b hab ↦ by_contra fun hba ↦ (h.symm b a hba) hab⟩
  · intro h
    exact ⟨fun a b hab hba ↦ hab (h.symm b a hba)⟩

/-- The complement `Rᶜ` of `R : SetRel X X` is a branching apartness relation on `(T, τ)` if and
only if `R` is a branching bisimulation on `(T, τ)`. -/
theorem isBranchingApartness_compl_iff_isBranchingBisimulation
    (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    IsBranchingApartness T τ Rᶜ ↔ IsBranchingBisimulation T τ R := by
  constructor
  · intro ⟨hsym, hrule⟩
    refine ⟨compl_isSymm_iff_branching.mp hsym, fun x y hxy α x' hx ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    have hall : ∀ y' y'' : X, (y, y') ∈ tauStar T τ → (y', y'') ∈ optStep T τ α →
        (x, y') ∈ Rᶜ ∨ (x', y'') ∈ Rᶜ := by
      intro y' y'' hy' hy''
      by_cases hx1 : (x, y') ∈ R
      · exact Or.inr (hnone y' y'' hy' hy'' hx1)
      · exact Or.inl hx1
    exact (hrule x y α x' hx hall) hxy
  · intro ⟨hsym, hstep⟩
    refine ⟨compl_isSymm_iff_branching.mpr hsym, fun x y α x' hx hall hxy ↦ ?_⟩
    obtain ⟨y', y'', hy', hy'', h1, h2⟩ := hstep x y hxy α x' hx
    rcases hall y' y'' hy' hy'' with hn1 | hn2
    · exact hn1 h1
    · exact hn2 h2

/-- The complement `Rᶜ` of `R : SetRel X X` is a branching bisimulation on `(T, τ)` if and only
if `R` is a branching apartness relation on `(T, τ)`. -/
theorem isBranchingBisimulation_compl_iff_isBranchingApartness
    (T : A → SetRel X X) (τ : A) (R : SetRel X X) :
    IsBranchingBisimulation T τ Rᶜ ↔ IsBranchingApartness T τ R := by
  rw [← isBranchingApartness_compl_iff_isBranchingBisimulation, compl_compl]

/-- Complement duality for branching bisimilarity: two states are branching apart if and only if
they are not branching bisimilar. -/
theorem branchingApart_iff_not_branchingBisim {T : A → SetRel X X} {τ : A} {x y : X} :
    BranchingApart T τ x y ↔ ¬ BranchingBisim T τ x y := by
  constructor
  · intro hap hbis
    obtain ⟨R, hR, hxy⟩ := hbis
    have hRc : IsBranchingApartness T τ Rᶜ :=
      (isBranchingApartness_compl_iff_isBranchingBisimulation T τ R).mpr hR
    exact hap Rᶜ hRc hxy
  · intro hnot
    have hbis_c : IsBranchingBisimulation T τ (branchingApartRel T τ)ᶜ :=
      (isBranchingBisimulation_compl_iff_isBranchingApartness T τ (branchingApartRel T τ)).mpr
        (isBranchingApartness_branchingApartRel T τ)
    by_contra hap
    exact hnot ⟨(branchingApartRel T τ)ᶜ, hbis_c, hap⟩

/-- Set-level complement duality: `SetRel.branchingApartRel T τ = (SetRel.branchingBisimRel T τ)ᶜ`.
-/
theorem branchingApartRel_eq_compl_branchingBisimRel (T : A → SetRel X X) (τ : A) :
    branchingApartRel T τ = (branchingBisimRel T τ)ᶜ := by
  ext ⟨x, y⟩
  rw [mem_branchingApartRel_iff, Set.mem_compl_iff, mem_branchingBisimRel_iff,
    branchingApart_iff_not_branchingBisim]

/-- Difference-set complement duality for branching apartness. -/
theorem branchingApartRel_eq_univ_sdiff_branchingBisimRel (T : A → SetRel X X) (τ : A) :
    branchingApartRel T τ = Set.univ \ branchingBisimRel T τ := by
  rw [branchingApartRel_eq_compl_branchingBisimRel, Set.compl_eq_univ_sdiff]

/-- Branching apartness implies strong apartness. -/
theorem BranchingApart.apart {T : A → SetRel X X} {τ : A} {x y : X}
    (h : BranchingApart T τ x y) : Apart T x y := by
  rw [apart_iff_not_strongBisim]
  intro hsb
  rw [branchingApart_iff_not_branchingBisim] at h
  exact h (hsb.branchingBisim τ)

/-! ### 5. Non-vacuity and separation witnesses -/

/-- Separation witness on `Fin 3` (`Option Unit` actions): two states that are branching
bisimilar (via a silent $\tau$-shortcut) while failing to be strongly bisimilar. -/
theorem exists_nontrivial_branchingBisim_not_strongBisim :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X) (x y : X),
      BranchingBisim T τ x y ∧ ¬ StrongBisim T x y := by
  let τ : Option Unit := none
  let T : Option Unit → SetRel (Fin 3) (Fin 3) := fun α ↦ match α with
    | none => {(0, 1)}
    | some () => {(1, 2), (0, 2)}
  let R : SetRel (Fin 3) (Fin 3) := SetRel.id ∪ {(0, 1), (1, 0)}
  refine ⟨Fin 3, inferInstance, Option Unit, τ, T, 0, 1, ⟨R, ?_, Or.inr (Or.inl rfl)⟩, ?_⟩
  · refine ⟨⟨?_⟩, ?_⟩
    · rintro x y (rfl | h | h)
      · exact Or.inl rfl
      · rcases h with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr rfl)
      · rcases h with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl rfl)
    · intro x y hxy α x' hx
      rcases hxy with rfl | h | h
      · exact ⟨x, x', tauStar_refl T τ x, mem_optStep_of_step τ hx, Or.inl rfl, Or.inl rfl⟩
      · rcases h with ⟨rfl, rfl⟩
        cases α with
        | none =>
          have hx' : x' = 1 := by simpa [T] using hx
          subst hx'
          exact ⟨1, 1, tauStar_refl T τ 1, mem_optStep_tau_refl T τ 1,
            Or.inr (Or.inl rfl), Or.inl rfl⟩
        | some u =>
          cases u
          have hx' : x' = 2 := by simpa [T] using hx
          subst hx'
          exact ⟨1, 2, tauStar_refl T τ 1, mem_optStep_of_step τ (by simp [T]),
            Or.inr (Or.inl rfl), Or.inl rfl⟩
      · rcases h with ⟨rfl, rfl⟩
        cases α with
        | none => simp [T] at hx
        | some u =>
          cases u
          have hx' : x' = 2 := by simpa [T] using hx
          subst hx'
          exact ⟨0, 2, tauStar_refl T τ 0, mem_optStep_of_step τ (by simp [T]),
            Or.inr (Or.inr rfl), Or.inl rfl⟩
  · rw [← apart_iff_not_strongBisim]
    exact Apart.step (a := τ) (x' := 1) (by simp [T, τ]) fun y' hy' ↦ by simp [T, τ] at hy'

/-- Positive witness for `SetRel.BranchingApart` on `ℤ` (`Option Unit` actions). -/
theorem exists_nontrivial_branchingApart :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X) (x y : X),
      BranchingApart T τ x y ∧ ¬ BranchingBisim T τ x y := by
  let τ : Option Unit := none
  let a : Option Unit := some ()
  let T : Option Unit → SetRel ℤ ℤ := fun α ↦ match α with
    | none => ∅
    | some () => {(0, 1)}
  have hap : BranchingApart T τ 0 1 := by
    refine BranchingApart.step (α := a) (x' := 1) (by simp [T, a]) fun y' y'' hy' hy'' ↦ ?_
    have hy1 : y' = 1 := by
      rw [mem_tauStar_iff] at hy'
      cases hy' using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head h _ => simp [T, τ] at h
    simp [T, a, τ, hy1] at hy''
  exact ⟨ℤ, inferInstance, Option Unit, τ, T, 0, 1, hap,
    (branchingApart_iff_not_branchingBisim).mp hap⟩

end SetRel

end BranchingBisimulationAndApartness
