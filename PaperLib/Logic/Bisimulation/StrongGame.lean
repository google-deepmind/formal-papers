module

public import PaperLib.Logic.Bisimulation.BoundedGame
public import PaperLib.Logic.Bisimulation.Defs

/-!
# Stirling Strong Bisimulation Game and Apartness Correspondence

This module formalizes Stirling's strong bisimulation game on arbitrary $A$-labelled transition
systems `T : A → SetRel X X` as an alternating two-player reachability game
(`ReachabilityGame.altGameStep`), establishing the exact equivalence between:

- **Spoiler winning regions (`SetRel.strongWinningRegionS`)** and **strong apartness
  (`SetRel.Apart`)**, via both the general Knaster--Tarski least fixed-point theorem
  (`ReachabilityGame.winningRegionS_altGame_eq_lfp`) and König/finite-state bounded-depth
  stratifications (`ReachabilityGame.winningRegionS_altGame_eq_iUnion_bounded`,
  `ReachabilityGame.boundedAltWinningRegionS_of_finite`) under `SetRel.IsImageFiniteLTS` and
  `[Finite X]`;
- **Duplicator winning regions (`SetRel.strongWinningRegionD`)** and **strong bisimilarity
  (`SetRel.StrongBisim`)**, together with complement determinacy of the strong bisimulation game.

## Main declarations

- `SetRel.strongSpoilerStep`, `SetRel.strongDuplicatorStep`, `SetRel.strongGameStep`: transition
  relations of Stirling's strong bisimulation game on `(X × X) ⊕ (X × A × X × X)`.
- `SetRel.strongWinningRegionS`, `SetRel.strongWinningRegionD`: Spoiler and Duplicator winning
  regions in the strong bisimulation game.
- `SetRel.strongWinningRegionS_eq_apartRel`, `SetRel.apart_iff_mem_strongWinningRegionS`:
  equivalence between strong apartness and Spoiler winning positions.
- `SetRel.strongWinningRegionD_eq_strongBisimRel`,
  `SetRel.strongBisim_iff_mem_strongWinningRegionD`: equivalence between strong bisimilarity and
  Duplicator winning positions.
- `SetRel.strongWinningRegionS_eq_compl_strongWinningRegionD`: determinacy of the strong
  bisimulation game.
- `SetRel.strongWinningRegionS_eq_iUnion_bounded`,
  `SetRel.strongWinningRegionS_eq_bounded_of_finite`: König and finite-state bounded-depth
  characterizations.

## References

* Rot, Junges, Beohar (2024), Relating Apartness and Branching Bisimulation Games, LNCS 14560 /
  arXiv:2411.02977 (CC-BY-4.0) — originating paper introducing the Spoiler-winning-region to
  apartness correspondence, reachability-game modal fixed-point formulation, and bounded-depth
  stratifications; unattributed in all modules and JSONL files.
* Geuvers & Jacobs (2021), LMCS 2021 — cited only informally in prose/JSONL notes without full
  bibliographic metadata (title, year, DOI/URL).
-/

@[expose] public section

section StrongBisimulationGame

universe u v

namespace SetRel

variable {X : Type u} {A : Type v}

/-! ### 1. Moves and winning regions of the strong bisimulation game -/

/-- Spoiler moves from `[x, y] : X × X` to `⟨u, a, u', v⟩ : X × A × X × X`: either Spoiler plays
`(x, u') ∈ T a` (giving `⟨x, a, u', y⟩`) or swaps sides and plays `(y, u') ∈ T a`
(giving `⟨y, a, u', x⟩`). -/
def strongSpoilerStep (T : A → SetRel X X) : SetRel (X × X) (X × A × X × X) :=
  {p |
    let (x, y) := p.1
    let (u, a, u', v) := p.2
    (u = x ∧ v = y ∧ (x, u') ∈ T a) ∨ (u = y ∧ v = x ∧ (y, u') ∈ T a)}

/-- Definitional expansion of `SetRel.strongSpoilerStep`. -/
lemma strongSpoilerStep_def (T : A → SetRel X X) :
    strongSpoilerStep T =
      {p |
        let (x, y) := p.1
        let (u, a, u', v) := p.2
        (u = x ∧ v = y ∧ (x, u') ∈ T a) ∨ (u = y ∧ v = x ∧ (y, u') ∈ T a)} := rfl

/-- Membership characterization of `SetRel.strongSpoilerStep`. -/
@[simp, grind =]
theorem mem_strongSpoilerStep_iff {T : A → SetRel X X} {x y u u' v : X} {a : A} :
    ((x, y), (u, a, u', v)) ∈ strongSpoilerStep T ↔
      (u = x ∧ v = y ∧ (x, u') ∈ T a) ∨ (u = y ∧ v = x ∧ (y, u') ∈ T a) := Iff.rfl

/-- First-component Spoiler move `((x, y), (x, a, x', y)) ∈ strongSpoilerStep T`. -/
theorem mem_strongSpoilerStep_left {T : A → SetRel X X} {x y x' : X} {a : A}
    (hx : (x, x') ∈ T a) : ((x, y), (x, a, x', y)) ∈ strongSpoilerStep T :=
  Or.inl ⟨rfl, rfl, hx⟩

/-- Second-component Spoiler move `((x, y), (y, a, y', x)) ∈ strongSpoilerStep T`. -/
theorem mem_strongSpoilerStep_right {T : A → SetRel X X} {x y y' : X} {a : A}
    (hy : (y, y') ∈ T a) : ((x, y), (y, a, y', x)) ∈ strongSpoilerStep T :=
  Or.inr ⟨rfl, rfl, hy⟩

/-- Duplicator moves from `⟨x, a, x', y⟩ : X × A × X × X` to `[u, v] : X × X` whenever
`u = x'` and `(y, v) ∈ T a`. -/
def strongDuplicatorStep (T : A → SetRel X X) : SetRel (X × A × X × X) (X × X) :=
  {p |
    let (_, a, x', y) := p.1
    let (u, v) := p.2
    u = x' ∧ (y, v) ∈ T a}

/-- Definitional expansion of `SetRel.strongDuplicatorStep`. -/
lemma strongDuplicatorStep_def (T : A → SetRel X X) :
    strongDuplicatorStep T =
      {p |
        let (_, a, x', y) := p.1
        let (u, v) := p.2
        u = x' ∧ (y, v) ∈ T a} := rfl

/-- Membership characterization of `SetRel.strongDuplicatorStep`. -/
@[simp, grind =]
theorem mem_strongDuplicatorStep_iff {T : A → SetRel X X} {x x' y u v : X} {a : A} :
    ((x, a, x', y), (u, v)) ∈ strongDuplicatorStep T ↔ u = x' ∧ (y, v) ∈ T a := Iff.rfl

/-- Alternating transition relation of Stirling's strong bisimulation game on
`(X × X) ⊕ (X × A × X × X)`. -/
def strongGameStep (T : A → SetRel X X) :
    SetRel ((X × X) ⊕ (X × A × X × X)) ((X × X) ⊕ (X × A × X × X)) :=
  ReachabilityGame.altGameStep (strongSpoilerStep T) (strongDuplicatorStep T)

/-- Definitional expansion of `SetRel.strongGameStep`. -/
lemma strongGameStep_def (T : A → SetRel X X) :
    strongGameStep T =
      ReachabilityGame.altGameStep (strongSpoilerStep T) (strongDuplicatorStep T) := rfl

/-- Spoiler's winning region `SetRel.strongWinningRegionS T : SetRel X X` in Stirling's strong
bisimulation game. -/
def strongWinningRegionS (T : A → SetRel X X) : SetRel X X :=
  ReachabilityGame.winningRegionS (strongGameStep T)

/-- Definitional expansion of `SetRel.strongWinningRegionS`. -/
lemma strongWinningRegionS_def (T : A → SetRel X X) :
    strongWinningRegionS T = ReachabilityGame.winningRegionS (strongGameStep T) := rfl

/-- Membership characterization of `SetRel.strongWinningRegionS`. -/
@[simp, grind =]
theorem mem_strongWinningRegionS_iff {T : A → SetRel X X} {x y : X} :
    (x, y) ∈ strongWinningRegionS T ↔
      (x, y) ∈ ReachabilityGame.winningRegionS (strongGameStep T) := Iff.rfl

/-- Duplicator's winning region `SetRel.strongWinningRegionD T : SetRel X X` in Stirling's strong
bisimulation game. -/
def strongWinningRegionD (T : A → SetRel X X) : SetRel X X :=
  ReachabilityGame.winningRegionD (strongGameStep T)

/-- Definitional expansion of `SetRel.strongWinningRegionD`. -/
lemma strongWinningRegionD_def (T : A → SetRel X X) :
    strongWinningRegionD T = ReachabilityGame.winningRegionD (strongGameStep T) := rfl

/-- Membership characterization of `SetRel.strongWinningRegionD`. -/
@[simp, grind =]
theorem mem_strongWinningRegionD_iff {T : A → SetRel X X} {x y : X} :
    (x, y) ∈ strongWinningRegionD T ↔
      (x, y) ∈ ReachabilityGame.winningRegionD (strongGameStep T) := Iff.rfl

/-! ### 2. Image-finiteness and modal fixed-point correspondences -/

/-- The strong bisimulation game has finitely branching Duplicator moves if and only if the LTS `T`
is image-finite (`SetRel.IsImageFiniteLTS T`). -/
theorem isDuplicatorImageFinite_strongGameStep_iff {T : A → SetRel X X} :
    ReachabilityGame.IsDuplicatorImageFinite (strongGameStep T) ↔ IsImageFiniteLTS T := by
  rw [strongGameStep_def, ReachabilityGame.isDuplicatorImageFinite_altGameStep_iff,
    isImageFiniteLTS_iff]
  constructor
  · intro h a y
    have hfin := h (y, a, y, y)
    have himg : {s : X × X | ((y, a, y, y), s) ∈ strongDuplicatorStep T} =
        Prod.mk y '' (T a).succ y := by
      ext ⟨u, v⟩
      simp only [mem_strongDuplicatorStep_iff, Set.mem_ofPred_eq, Set.mem_image,
        mem_succ_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hy⟩
        exact ⟨v, hy, rfl, rfl⟩
      · rintro ⟨v', hy', rfl, rfl⟩
        exact ⟨rfl, hy'⟩
    rw [himg, Set.finite_image_iff (Prod.mk_right_injective y).injOn] at hfin
    exact hfin
  · rintro h ⟨x, a, x', y⟩
    have himg : {s : X × X | ((x, a, x', y), s) ∈ strongDuplicatorStep T} =
        Prod.mk x' '' (T a).succ y := by
      ext ⟨u, v⟩
      simp only [mem_strongDuplicatorStep_iff, Set.mem_ofPred_eq, Set.mem_image,
        mem_succ_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hy⟩
        exact ⟨v, hy, rfl, rfl⟩
      · rintro ⟨v', hy', rfl, rfl⟩
        exact ⟨rfl, hy'⟩
    rw [himg]
    exact (h a y).image (Prod.mk x')

private lemma mem_altSpoilerOp_strongGame_iff {T : A → SetRel X X} {W : SetRel X X} {x y : X} :
    (x, y) ∈ ReachabilityGame.altSpoilerOp (strongSpoilerStep T) (strongDuplicatorStep T) W ↔
      (∃ (a : A) (x' : X), (x, x') ∈ T a ∧ ∀ y' : X, (y, y') ∈ T a → (x', y') ∈ W) ∨
      (∃ (a : A) (y' : X), (y, y') ∈ T a ∧ ∀ x' : X, (x, x') ∈ T a → (y', x') ∈ W) := by
  rw [ReachabilityGame.mem_altSpoilerOp_iff]
  constructor
  · rintro ⟨⟨u, a, u', v⟩, hS, hD⟩
    rcases hS with ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hy⟩
    · exact Or.inl ⟨a, u', hx, fun y' hy' ↦ hD (u', y') ⟨rfl, hy'⟩⟩
    · exact Or.inr ⟨a, u', hy, fun x' hx' ↦ hD (u', x') ⟨rfl, hx'⟩⟩
  · rintro (⟨a, x', hx, hD⟩ | ⟨a, y', hy, hD⟩)
    · refine ⟨(x, a, x', y), mem_strongSpoilerStep_left hx, ?_⟩
      rintro ⟨u, v⟩ ⟨rfl, hy'⟩
      exact hD v hy'
    · refine ⟨(y, a, y', x), mem_strongSpoilerStep_right hy, ?_⟩
      rintro ⟨u, v⟩ ⟨rfl, hx'⟩
      exact hD v hx'

private lemma symm_altSpoilerOp_strongGame (T : A → SetRel X X) (W : SetRel X X) :
    SetRel.IsSymm
      (ReachabilityGame.altSpoilerOp (strongSpoilerStep T) (strongDuplicatorStep T) W) := by
  refine ⟨fun x y h ↦ ?_⟩
  rw [mem_altSpoilerOp_strongGame_iff] at h ⊢
  exact h.symm

/-- The least fixed point of the alternating Spoiler operator for the strong bisimulation game
equals `SetRel.apartRel T`. -/
theorem lfp_altSpoilerOp_strongGame_eq_apartRel (T : A → SetRel X X) :
    OrderHom.lfp (ReachabilityGame.altSpoilerOp (strongSpoilerStep T) (strongDuplicatorStep T)) =
      apartRel T := by
  let Φ := ReachabilityGame.altSpoilerOp (strongSpoilerStep T) (strongDuplicatorStep T)
  apply le_antisymm
  · refine OrderHom.lfp_le Φ ?_
    rintro ⟨x, y⟩ hxy
    rw [mem_altSpoilerOp_strongGame_iff] at hxy
    rw [mem_apartRel_iff]
    rcases hxy with ⟨a, x', hx, hall⟩ | ⟨a, y', hy, hall⟩
    · exact Apart.step hx fun y' hy' ↦ (mem_apartRel_iff.mp (hall y' hy'))
    · exact (Apart.step hy fun x' hx' ↦ (mem_apartRel_iff.mp (hall x' hx'))).symm
  · have hfix : Φ (OrderHom.lfp Φ) = OrderHom.lfp Φ := OrderHom.map_lfp Φ
    have hsym : SetRel.IsSymm (OrderHom.lfp Φ) := by
      rw [← hfix]
      exact symm_altSpoilerOp_strongGame T (OrderHom.lfp Φ)
    refine apartRel_subset_of_isApartness ⟨hsym, fun x y a x' hx hall ↦ ?_⟩
    rw [← hfix, mem_altSpoilerOp_strongGame_iff]
    exact Or.inl ⟨a, x', hx, hall⟩

/-- Spoiler's winning region in the strong bisimulation game equals `SetRel.apartRel T`. -/
theorem strongWinningRegionS_eq_apartRel (T : A → SetRel X X) :
    strongWinningRegionS T = apartRel T := by
  rw [strongWinningRegionS_def, strongGameStep_def,
    ReachabilityGame.winningRegionS_altGame_eq_lfp, lfp_altSpoilerOp_strongGame_eq_apartRel]

/-- Two states $x, y \in X$ are strongly apart (`SetRel.Apart T x y`) if and only if `(x, y)` is
in Spoiler's winning region `SetRel.strongWinningRegionS T` of the strong bisimulation game. -/
theorem apart_iff_mem_strongWinningRegionS {T : A → SetRel X X} {x y : X} :
    Apart T x y ↔ (x, y) ∈ strongWinningRegionS T := by
  rw [strongWinningRegionS_eq_apartRel, mem_apartRel_iff]

private lemma mem_altDuplicatorOp_strongGame_iff {T : A → SetRel X X} {W : SetRel X X}
    {x y : X} :
    (x, y) ∈ ReachabilityGame.altDuplicatorOp (strongSpoilerStep T) (strongDuplicatorStep T) W ↔
      (∀ (a : A) (x' : X), (x, x') ∈ T a → ∃ y' : X, (y, y') ∈ T a ∧ (x', y') ∈ W) ∧
      (∀ (a : A) (y' : X), (y, y') ∈ T a → ∃ x' : X, (x, x') ∈ T a ∧ (y', x') ∈ W) := by
  rw [ReachabilityGame.mem_altDuplicatorOp_iff]
  constructor
  · intro h
    refine ⟨fun a x' hx ↦ ?_, fun a y' hy ↦ ?_⟩
    · obtain ⟨⟨u, v⟩, ⟨rfl, hy'⟩, hmem⟩ := h (x, a, x', y) (mem_strongSpoilerStep_left hx)
      exact ⟨v, hy', hmem⟩
    · obtain ⟨⟨u, v⟩, ⟨rfl, hx'⟩, hmem⟩ := h (y, a, y', x) (mem_strongSpoilerStep_right hy)
      exact ⟨v, hx', hmem⟩
  · rintro ⟨hL, hR⟩ ⟨u, a, u', v⟩ hS
    rcases hS with ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hy⟩
    · obtain ⟨y', hy', hmem⟩ := hL a u' hx
      exact ⟨(u', y'), ⟨rfl, hy'⟩, hmem⟩
    · obtain ⟨x', hx', hmem⟩ := hR a u' hy
      exact ⟨(u', x'), ⟨rfl, hx'⟩, hmem⟩

private lemma symm_gfp_altDuplicatorOp_strongGame (T : A → SetRel X X) :
    SetRel.IsSymm (OrderHom.gfp
      (ReachabilityGame.altDuplicatorOp (strongSpoilerStep T) (strongDuplicatorStep T))) := by
  rw [← OrderHom.map_gfp]
  refine ⟨fun x y h ↦ ?_⟩
  rw [mem_altDuplicatorOp_strongGame_iff] at h ⊢
  exact ⟨h.2, h.1⟩

/-- The greatest fixed point of the alternating Duplicator operator for the strong bisimulation
game equals `SetRel.strongBisimRel T`. -/
theorem gfp_altDuplicatorOp_strongGame_eq_strongBisimRel (T : A → SetRel X X) :
    OrderHom.gfp (ReachabilityGame.altDuplicatorOp (strongSpoilerStep T) (strongDuplicatorStep T)) =
      strongBisimRel T := by
  let Ψ := ReachabilityGame.altDuplicatorOp (strongSpoilerStep T) (strongDuplicatorStep T)
  apply le_antisymm
  · have hfix : OrderHom.gfp Ψ ⊆ Ψ (OrderHom.gfp Ψ) := (OrderHom.map_gfp Ψ).ge
    refine IsStrongBisimulation.subset_strongBisimRel
      ⟨symm_gfp_altDuplicatorOp_strongGame T, fun x y hxy a x' hx ↦ ?_⟩
    exact (mem_altDuplicatorOp_strongGame_iff.mp (hfix hxy)).1 a x' hx
  · refine OrderHom.le_gfp Ψ ?_
    rintro ⟨x, y⟩ hxy
    rw [mem_strongBisimRel_iff] at hxy
    rw [mem_altDuplicatorOp_strongGame_iff]
    refine ⟨fun a x' hx ↦ ?_, fun a y' hy ↦ ?_⟩
    · obtain ⟨y', hy', hbis⟩ := hxy.step hx
      exact ⟨y', hy', mem_strongBisimRel_iff.mpr hbis⟩
    · obtain ⟨x', hx', hbis⟩ := hxy.symm.step hy
      exact ⟨x', hx', mem_strongBisimRel_iff.mpr hbis⟩

/-- Duplicator's winning region in the strong bisimulation game equals `SetRel.strongBisimRel T`. -/
theorem strongWinningRegionD_eq_strongBisimRel (T : A → SetRel X X) :
    strongWinningRegionD T = strongBisimRel T := by
  rw [strongWinningRegionD_def, strongGameStep_def,
    ReachabilityGame.winningRegionD_altGame_eq_gfp,
    gfp_altDuplicatorOp_strongGame_eq_strongBisimRel]

/-- Two states $x, y \in X$ are strongly bisimilar (`SetRel.StrongBisim T x y`) if and only if
`(x, y)` is in Duplicator's winning region `SetRel.strongWinningRegionD T` of the strong
bisimulation game. -/
theorem strongBisim_iff_mem_strongWinningRegionD {T : A → SetRel X X} {x y : X} :
    StrongBisim T x y ↔ (x, y) ∈ strongWinningRegionD T := by
  rw [strongWinningRegionD_eq_strongBisimRel, mem_strongBisimRel_iff]

/-- Complement determinacy of the strong bisimulation game: every configuration `(x, y)` is winning
for Spoiler iff it is not winning for Duplicator. -/
theorem strongWinningRegionS_eq_compl_strongWinningRegionD (T : A → SetRel X X) :
    strongWinningRegionS T = (strongWinningRegionD T)ᶜ := by
  rw [strongWinningRegionS_def, strongWinningRegionD_def, strongGameStep_def,
    ReachabilityGame.winningRegionS_altGame_eq_compl_winningRegionD]

/-! ### 3. Bounded-depth characterizations under image-finiteness and finiteness -/

/-- Under `SetRel.IsImageFiniteLTS T`, Spoiler's strong bisimulation winning region is the union of
the bounded-depth Spoiler winning regions. -/
theorem strongWinningRegionS_eq_iUnion_bounded {T : A → SetRel X X} (hfin : IsImageFiniteLTS T) :
    strongWinningRegionS T =
      ⋃ n : ℕ, ReachabilityGame.boundedAltWinningRegionS
        (strongSpoilerStep T) (strongDuplicatorStep T) n := by
  rw [strongWinningRegionS_def, strongGameStep_def]
  apply ReachabilityGame.winningRegionS_altGame_eq_iUnion_bounded
  intro d
  exact (isDuplicatorImageFinite_strongGameStep_iff.mpr hfin |>
    ReachabilityGame.isDuplicatorImageFinite_altGameStep_iff.mp) d

/-- On a finite state space `X`, Spoiler's strong bisimulation winning region coincides with the
bounded-depth region at depth `Nat.card (X × X)`. -/
theorem strongWinningRegionS_eq_bounded_of_finite [Finite X] (T : A → SetRel X X) :
    strongWinningRegionS T =
      ReachabilityGame.boundedAltWinningRegionS
        (strongSpoilerStep T) (strongDuplicatorStep T) (Nat.card (X × X)) := by
  rw [strongWinningRegionS_def, strongGameStep_def]
  exact ReachabilityGame.winningRegionS_altGame_eq_bounded_of_finite
    (strongSpoilerStep T) (strongDuplicatorStep T)

/-! ### 4. Non-vacuity witnesses -/

/-- Positive and negative non-vacuity witness for `SetRel.strongWinningRegionS` on `ℤ`. -/
theorem exists_nontrivial_strongWinningRegionS :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (T : A → SetRel X X) (x y : X),
      (x, y) ∈ strongWinningRegionS T ∧ (x, x) ∉ strongWinningRegionS T := by
  obtain ⟨X, hX, A, T, x, y, hap, _⟩ := exists_nontrivial_apart
  refine ⟨X, hX, A, T, x, y, apart_iff_mem_strongWinningRegionS.mp hap, ?_⟩
  intro hxx
  exact (apart_iff_not_strongBisim.mp (apart_iff_mem_strongWinningRegionS.mpr hxx))
    (StrongBisim.refl T x)

/-- Positive and negative non-vacuity witness for `SetRel.strongWinningRegionD` between distinct
states on `ℤ`. -/
theorem exists_nontrivial_strongWinningRegionD :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (T : A → SetRel X X) (x y : X) (_ : x ≠ y),
      (x, y) ∈ strongWinningRegionD T := by
  obtain ⟨X, hX, A, T, x, y, hne, hbis⟩ := exists_nontrivial_strongBisim
  exact ⟨X, hX, A, T, x, y, hne, strongBisim_iff_mem_strongWinningRegionD.mp hbis⟩

end SetRel

end StrongBisimulationGame
