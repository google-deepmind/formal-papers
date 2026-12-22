module

public import PaperLib.Combinatorics.BlockDesign.SteinerQuasigroup

import Mathlib.Algebra.Field.ZMod

/-!
# Pasch Configurations, Anti-Pasch Designs, Binary Projective `PG(k, 2)`, and Veblen–Young

Pasch configurations (`SteinerTriple.IsPaschConfig`, quadrilaterals of four blocks on six distinct
points), their algebraic characterization in terms of `SteinerTriple.third`
(`SteinerTriple.exists_paschConfig_subset_insert_iff`), six-point exclusion
(`SteinerTriple.third_third_notMem_six`), anti-Pasch Steiner triple designs
(`SteinerTriple.IsAntiPasch`) together with Fano non-anti-Pasch and `ZMod 3 × ZMod 3` (and
`Fin 3 × Fin 3`) anti-Pasch witnesses, binary projective Steiner triple designs
`SteinerTriple.projectiveBlocks k` on `{v : Fin (k + 1) → ZMod 2 // v ≠ 0}` of size
`2 ^ (k + 1) - 1`, associative and projective Steiner triple design classes
(`IsAssociativeSteiner`, `IsProjectiveSteiner`), the Veblen–Young vector space theorem
(`SteinerTriple.isProjectiveSteiner_iff_isAssociativeSteiner`), associativity for order `≤ 7`
(`SteinerTriple.isAssociativeSteiner_of_card_le_seven`), isomorphism of `STS(7)` to `PG(2, 2)` and
uniqueness up to `SteinerTriple.Iso`
(`SteinerTriple.nonempty_iso_projectiveBlocks_two_of_card_eq_seven`,
`SteinerTriple.nonempty_iso_of_card_eq_seven`), and non-projectivity of order-`3` and order-`9`
(`ZMod 3 × ZMod 3`) Steiner triple designs.

## Main declarations

- `SteinerTriple.IsPaschConfig`, `SteinerTriple.isPaschConfig_iff`,
  `SteinerTriple.exists_paschConfig_subset_insert_iff`, `SteinerTriple.third_third_notMem_six`:
  Pasch configurations, algebraic characterization in `blocks ∪ {B}`, and six-point exclusion.
- `SteinerTriple.IsAntiPasch`, `SteinerTriple.Iso.isAntiPasch_iff`,
  `SteinerTriple.not_isAntiPasch_fanoBlocks`, `SteinerTriple.isAntiPasch_prod_finThreeBlocks`,
  `SteinerTriple.isAntiPasch_affineMidpointBlocks_zmodThreeProd`: anti-Pasch predicate, isomorphism
  invariance, Fano non-anti-Pasch witness, and order-`9` affine anti-Pasch witnesses.
- `SteinerTriple.PGPoint`, `SteinerTriple.pgOp`, `SteinerTriple.projectiveBlocks`,
  `SteinerTriple.instIsSteinerTripleProjectiveBlocks`, `SteinerTriple.card_pgPoint`: binary
  projective Steiner triple designs of order `2 ^ (k + 1) - 1`.
- `IsAssociativeSteiner`, `IsProjectiveSteiner`, `SteinerTriple.SteinerSpace`,
  `SteinerTriple.isProjectiveSteiner_iff_isAssociativeSteiner`: associative and projective Steiner
  classes, `ZMod 2`-vector space extension, and the Veblen–Young characterization for
  `3 < Fintype.card X`.
- `SteinerTriple.isAssociativeSteiner_of_card_le_seven`,
  `SteinerTriple.isProjectiveSteiner_of_card_eq_seven`,
  `SteinerTriple.nonempty_iso_projectiveBlocks_two_of_card_eq_seven`,
  `SteinerTriple.nonempty_iso_fanoBlocks_of_card_eq_seven`,
  `SteinerTriple.nonempty_iso_of_card_eq_seven`,
  `SteinerTriple.not_isProjectiveSteiner_of_card_eq_three`,
  `SteinerTriple.not_isProjectiveSteiner_finThreeBlocks`,
  `SteinerTriple.not_isProjectiveSteiner_affineMidpointBlocks_zmodThreeProd`,
  `SteinerTriple.not_isProjectiveSteiner_prod_finThreeBlocks`: order `≤ 7` associativity,
  uniqueness of `STS(7)` up to `SteinerTriple.Iso`, and order-`3` and order-`9` negative witnesses.
-/

@[expose] public section

open Finset

section PaschAndAntiPasch

namespace SteinerTriple

variable {X Y : Type*}

/-- A family `P : Set (Finset X)` is a *Pasch configuration* (`SteinerTriple.IsPaschConfig`, or
quadrilateral) if there exist six pairwise distinct points `a, b, c, d, e, f : X` and four blocks
`B₁, B₂, B₃, B₄` with underlying sets `{a, b, c}`, `{a, d, e}`, `{f, b, d}`, and `{f, c, e}` such
that `P = {B₁, B₂, B₃, B₄}`. -/
def IsPaschConfig (P : Set (Finset X)) : Prop :=
  ∃ a b c d e f : X, List.Pairwise (· ≠ ·) [a, b, c, d, e, f] ∧
    ∃ B₁ B₂ B₃ B₄ : Finset X,
      (B₁ : Set X) = {a, b, c} ∧ (B₂ : Set X) = {a, d, e} ∧
      (B₃ : Set X) = {f, b, d} ∧ (B₄ : Set X) = {f, c, e} ∧ P = {B₁, B₂, B₃, B₄}

/-- Explicit characterization of `SteinerTriple.IsPaschConfig`. -/
@[simp, grind =] lemma isPaschConfig_iff {P : Set (Finset X)} :
    IsPaschConfig P ↔
      ∃ a b c d e f : X, List.Pairwise (· ≠ ·) [a, b, c, d, e, f] ∧
        ∃ B₁ B₂ B₃ B₄ : Finset X,
          (B₁ : Set X) = {a, b, c} ∧ (B₂ : Set X) = {a, d, e} ∧
          (B₃ : Set X) = {f, b, d} ∧ (B₄ : Set X) = {f, c, e} ∧ P = {B₁, B₂, B₃, B₄} := Iff.rfl

/-- Finset-literal characterization of `SteinerTriple.IsPaschConfig` under `[DecidableEq X]`. -/
lemma isPaschConfig_iff_finset [DecidableEq X] {P : Set (Finset X)} :
    IsPaschConfig P ↔
      ∃ a b c d e f : X, List.Pairwise (· ≠ ·) [a, b, c, d, e, f] ∧
        P = {{a, b, c}, {a, d, e}, {f, b, d}, {f, c, e}} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, e, f, hpw, B₁, B₂, B₃, B₄, h₁, h₂, h₃, h₄, rfl⟩
    have e₁ : B₁ = {a, b, c} := coe_inj.mp (by simpa using h₁)
    have e₂ : B₂ = {a, d, e} := coe_inj.mp (by simpa using h₂)
    have e₃ : B₃ = {f, b, d} := coe_inj.mp (by simpa using h₃)
    have e₄ : B₄ = {f, c, e} := coe_inj.mp (by simpa using h₄)
    exact ⟨a, b, c, d, e, f, hpw, by rw [e₁, e₂, e₃, e₄]⟩
  · rintro ⟨a, b, c, d, e, f, hpw, rfl⟩
    exact ⟨a, b, c, d, e, f, hpw, {a, b, c}, {a, d, e}, {f, b, d}, {f, c, e},
      by simp, by simp, by simp, by simp, rfl⟩

private lemma pairwise_four_iff {B₁ B₂ B₃ B₄ : Finset X} :
    List.Pairwise (· ≠ ·) [B₁, B₂, B₃, B₄] ↔
      (B₁ ≠ B₂ ∧ B₁ ≠ B₃ ∧ B₁ ≠ B₄) ∧ (B₂ ≠ B₃ ∧ B₂ ≠ B₄) ∧ B₃ ≠ B₄ := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, List.Pairwise.nil, and_true]

private lemma pairwise_six_iff {a b c d e f : X} :
    List.Pairwise (· ≠ ·) [a, b, c, d, e, f] ↔
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧ (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧
      (c ≠ d ∧ c ≠ e ∧ c ≠ f) ∧ (d ≠ e ∧ d ≠ f) ∧ e ≠ f := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, false_imp_iff, implies_true, List.Pairwise.nil, and_true]

private lemma pairwise_ne_blocks_of_pasch {a b c d e f : X}
    (hpw : List.Pairwise (· ≠ ·) [a, b, c, d, e, f]) {B₁ B₂ B₃ B₄ : Finset X}
    (h₁ : (B₁ : Set X) = {a, b, c}) (h₂ : (B₂ : Set X) = {a, d, e})
    (h₃ : (B₃ : Set X) = {f, b, d}) (h₄ : (B₄ : Set X) = {f, c, e}) :
    List.Pairwise (· ≠ ·) [B₁, B₂, B₃, B₄] := by
  rcases pairwise_six_iff.mp hpw with ⟨⟨_, _, had, hae, haf⟩, ⟨hbc, _, hbe, hbf⟩, _, _, _⟩
  have hb₁ : b ∈ B₁ := mem_coe.mp (h₁ ▸ by simp)
  have hb₂ : b ∉ B₂ := fun h ↦ by
    have : b ∈ ({a, d, e} : Set X) := h₂ ▸ mem_coe.mpr h; simp_all [Ne.symm]
  have ha₁ : a ∈ B₁ := mem_coe.mp (h₁ ▸ by simp)
  have ha₂ : a ∈ B₂ := mem_coe.mp (h₂ ▸ by simp)
  have ha₃ : a ∉ B₃ := fun h ↦ by
    have : a ∈ ({f, b, d} : Set X) := h₃ ▸ mem_coe.mpr h; simp_all [Ne.symm]
  have ha₄ : a ∉ B₄ := fun h ↦ by
    have : a ∈ ({f, c, e} : Set X) := h₄ ▸ mem_coe.mpr h; simp_all [Ne.symm]
  have hb₃ : b ∈ B₃ := mem_coe.mp (h₃ ▸ by simp)
  have hb₄ : b ∉ B₄ := fun h ↦ by
    have : b ∈ ({f, c, e} : Set X) := h₄ ▸ mem_coe.mpr h; simp_all [Ne.symm]
  exact pairwise_four_iff.mpr ⟨⟨fun h ↦ hb₂ (h ▸ hb₁), fun h ↦ ha₃ (h ▸ ha₁),
    fun h ↦ ha₄ (h ▸ ha₁)⟩, ⟨fun h ↦ ha₃ (h ▸ ha₂), fun h ↦ ha₄ (h ▸ ha₂)⟩, fun h ↦ hb₄ (h ▸ hb₃)⟩

/-- Every Pasch configuration has `Nat.card P = 4`. -/
lemma IsPaschConfig.card_eq_four {P : Set (Finset X)} (hP : IsPaschConfig P) : Nat.card P = 4 := by
  classical
  rcases hP with ⟨a, b, c, d, e, f, hpw, B₁, B₂, B₃, B₄, h₁, h₂, h₃, h₄, rfl⟩
  rcases pairwise_four_iff.mp (pairwise_ne_blocks_of_pasch hpw h₁ h₂ h₃ h₄) with
    ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  have hcoe : (({B₁, B₂, B₃, B₄} : Finset (Finset X)) : Set (Finset X)) = {B₁, B₂, B₃, B₄} := by
    simp
  rw [← hcoe]
  refine (Nat.card_eq_finsetCard ({B₁, B₂, B₃, B₄} : Finset (Finset X))).trans ?_
  rw [card_insert_of_notMem (by simp [h12, h13, h14]),
    card_insert_of_notMem (by simp [h23, h24]), card_insert_of_notMem (by simp [h34]),
    card_singleton]

/-- If `X` admits a Pasch configuration, then `6 ≤ Fintype.card X`. -/
lemma IsPaschConfig.six_le_card [Fintype X] {P : Set (Finset X)} (hP : IsPaschConfig P) :
    6 ≤ Fintype.card X := by
  classical
  rcases hP with ⟨a, b, c, d, e, f, hpw, _⟩
  have hc : #([a, b, c, d, e, f] : List X).toFinset = 6 := List.toFinset_card_of_nodup hpw
  rw [← hc]; exact card_le_univ _

/-- Symmetry of a Pasch configuration placing any `B ∈ P` in fourth position `{f, c, e}`. -/
lemma IsPaschConfig.exists_of_mem {P : Set (Finset X)} (hP : IsPaschConfig P)
    {B : Finset X} (hB : B ∈ P) :
    ∃ a b c d e f : X, List.Pairwise (· ≠ ·) [a, b, c, d, e, f] ∧
      ∃ B₁ B₂ B₃ : Finset X,
        B₁ ≠ B ∧ B₂ ≠ B ∧ B₃ ≠ B ∧
        (B₁ : Set X) = {a, b, c} ∧ (B₂ : Set X) = {a, d, e} ∧
        (B₃ : Set X) = {f, b, d} ∧ (B : Set X) = {f, c, e} ∧ P = {B₁, B₂, B₃, B} := by
  have hraw : ∃ a b c d e f : X, List.Pairwise (· ≠ ·) [a, b, c, d, e, f] ∧
      ∃ B₁ B₂ B₃ : Finset X,
        (B₁ : Set X) = {a, b, c} ∧ (B₂ : Set X) = {a, d, e} ∧
        (B₃ : Set X) = {f, b, d} ∧ (B : Set X) = {f, c, e} ∧ P = {B₁, B₂, B₃, B} := by
    rcases hP with ⟨a, b, c, d, e, f, hpw, B₁, B₂, B₃, B₄, h₁, h₂, h₃, h₄, rfl⟩
    have hpw' := hpw
    rcases pairwise_six_iff.mp hpw with ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩,
      ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩
    rcases hB with rfl | rfl | rfl | rfl
    · exact ⟨f, e, c, d, b, a, pairwise_six_iff.mpr
        ⟨⟨hef.symm, hcf.symm, hdf.symm, hbf.symm, haf.symm⟩,
          ⟨hce.symm, hde.symm, hbe.symm, hae.symm⟩,
          ⟨hcd, hbc.symm, hac.symm⟩, ⟨hbd.symm, had.symm⟩, hab.symm⟩,
        B₄, B₃, B₂, by rw [h₄]; ext; simp; tauto, by rw [h₃]; ext; simp; tauto,
        by rw [h₂]; ext; simp; tauto, by rw [h₁]; ext; simp; tauto,
        by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
    · exact ⟨f, c, e, b, d, a, pairwise_six_iff.mpr
        ⟨⟨hcf.symm, hef.symm, hbf.symm, hdf.symm, haf.symm⟩,
          ⟨hce, hbc.symm, hcd, hac.symm⟩,
          ⟨hbe.symm, hde.symm, hae.symm⟩, ⟨hbd, hab.symm⟩, had.symm⟩,
        B₄, B₃, B₁, h₄, h₃, by rw [h₁]; ext; simp; tauto, by rw [h₂]; ext; simp; tauto,
        by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
    · exact ⟨a, c, b, e, d, f, pairwise_six_iff.mpr
        ⟨⟨hac, hab, hae, had, haf⟩, ⟨hbc.symm, hce, hcd, hcf⟩,
          ⟨hbe, hbd, hbf⟩, ⟨hde.symm, hef⟩, hdf⟩,
        B₁, B₂, B₄, by rw [h₁]; ext; simp; tauto, by rw [h₂]; ext; simp; tauto, h₄, h₃,
        by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
    · exact ⟨a, b, c, d, e, f, hpw', B₁, B₂, B₃, h₁, h₂, h₃, h₄, rfl⟩
  obtain ⟨a, b, c, d, e, f, hpw, B₁, B₂, B₃, h₁, h₂, h₃, h₄, hP'⟩ := hraw
  have hne := pairwise_four_iff.mp (pairwise_ne_blocks_of_pasch hpw h₁ h₂ h₃ h₄)
  exact ⟨a, b, c, d, e, f, hpw, B₁, B₂, B₃, hne.1.2.2, hne.2.1.2, hne.2.2, h₁, h₂, h₃, h₄, hP'⟩

variable [DecidableEq X] {blocks : Finset (Finset X)} [IsSteinerTriple blocks]

/-- For pairwise distinct non-collinear `a, b, c`, the six points `a, b, third blocks a b, c,
third blocks c a, third blocks b c` are pairwise distinct. -/
lemma pairwise_six_of_third_ne {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hop : third blocks a b ≠ c) :
    List.Pairwise (· ≠ ·)
      [a, b, third blocks a b, c, third blocks c a, third blocks b c] := by
  rw [pairwise_six_iff]
  refine ⟨⟨hab, (SteinerQuasigroup.op_ne_left_of_ne (third blocks) hab).symm, hca.symm,
    (SteinerQuasigroup.op_ne_right_of_ne (third blocks) hca).symm,
    fun h ↦ hop ((SteinerQuasigroup.op_eq_iff_cyclic (third blocks)).mpr h.symm)⟩,
    ⟨(SteinerQuasigroup.op_ne_right_of_ne (third blocks) hab).symm, hbc, fun h ↦ hop (by
      rw [third_comm blocks a b, SteinerQuasigroup.op_eq_iff_cyclic (third blocks),
        third_comm blocks a c]; exact h.symm),
    (SteinerQuasigroup.op_ne_left_of_ne (third blocks) hbc).symm⟩,
    ⟨hop, (SteinerQuasigroup.op_ne_op_right_left (third blocks) hbc.symm).symm,
      SteinerQuasigroup.op_ne_op_right_left (third blocks) hca.symm⟩,
    ⟨(SteinerQuasigroup.op_ne_left_of_ne (third blocks) hca).symm,
      (SteinerQuasigroup.op_ne_right_of_ne (third blocks) hbc).symm⟩,
    (SteinerQuasigroup.op_ne_op_right_left (third blocks) hab.symm).symm⟩

/-- Forward Pasch construction from a non-collinear triple `a, b, c`. -/
lemma exists_paschConfig_of_third_ne {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hop : third blocks a b ≠ c) {B : Finset X}
    (hB : (B : Set X) = {third blocks a b, third blocks b c, third blocks c a}) :
    ∃ P : Set (Finset X), IsPaschConfig P ∧ P ⊆ insert B (blocks : Set (Finset X)) ∧ B ∈ P := by
  refine ⟨{blockOfPair blocks hab, blockOfPair blocks hca.symm, blockOfPair blocks hbc, B},
    ⟨a, b, third blocks a b, c, third blocks c a, third blocks b c,
      pairwise_six_of_third_ne hab hbc hca hop, blockOfPair blocks hab,
      blockOfPair blocks hca.symm, blockOfPair blocks hbc, B,
      coe_blockOfPair_eq_insert_third blocks hab,
      by rw [coe_blockOfPair_eq_insert_third blocks hca.symm, third_comm blocks a c],
      by rw [coe_blockOfPair_eq_insert_third blocks hbc]; ext x; simp; tauto,
      by rw [hB]; ext x; simp; tauto, rfl⟩, ?_, by simp⟩
  rintro B' (rfl | rfl | rfl | rfl)
  exacts [Or.inr (blockOfPair_mem blocks hab), Or.inr (blockOfPair_mem blocks hca.symm),
    Or.inr (blockOfPair_mem blocks hbc), Or.inl rfl]

/-- Converse extraction of a non-collinear triple from a Pasch configuration in `blocks ∪ {B}`. -/
lemma exists_third_triple_of_isPaschConfig_subset_insert {B : Finset X} {P : Set (Finset X)}
    (hP : IsPaschConfig P) (hsub : P ⊆ insert B (blocks : Set (Finset X))) (hBP : B ∈ P) :
    ∃ a b c : X, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ third blocks a b ≠ c ∧
      (B : Set X) = {third blocks a b, third blocks b c, third blocks c a} := by
  obtain ⟨a, b, c', d, e, f, hpw, B₁, B₂, B₃, hB₁ne, hB₂ne, hB₃ne, h₁, h₂, h₃, h₄, rfl⟩ :=
    hP.exists_of_mem hBP
  rcases pairwise_six_iff.mp hpw with ⟨⟨hab, _, had, _, _⟩, ⟨_, hbd, _, _⟩, ⟨hc'd, _, _⟩, _, _⟩
  have hc' : third blocks a b = c' :=
    (mem_iff_third_eq_of_coe_eq hab h₁).mp ((hsub (by simp)).resolve_left hB₁ne)
  have he : third blocks d a = e :=
    (mem_iff_third_eq_of_coe_eq had.symm (by rw [h₂]; ext x; simp; tauto)).mp
      ((hsub (by simp)).resolve_left hB₂ne)
  have hf : third blocks b d = f :=
    (mem_iff_third_eq_of_coe_eq hbd (by rw [h₃]; ext x; simp; tauto)).mp
      ((hsub (by simp)).resolve_left hB₃ne)
  exact ⟨a, b, d, hab, hbd, had.symm, hc' ▸ hc'd, by rw [h₄, hc', he, hf]; ext x; simp; tauto⟩

/-- **Algebraic characterization of Pasch configurations**: `B` lies in a Pasch configuration inside
`blocks ∪ {B}` iff `B = {third blocks a b, third blocks b c, third blocks c a}` for pairwise
distinct non-collinear `a, b, c`. -/
theorem exists_paschConfig_subset_insert_iff {B : Finset X} :
    (∃ P : Set (Finset X), IsPaschConfig P ∧ P ⊆ insert B (blocks : Set (Finset X)) ∧ B ∈ P) ↔
      ∃ a b c : X, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ {a, b, c} ∉ blocks ∧
        B = {third blocks a b, third blocks b c, third blocks c a} := by
  constructor
  · rintro ⟨P, hP, hsub, hBP⟩
    obtain ⟨a, b, c, hab, hbc, hca, hop, hcoe⟩ :=
      exists_third_triple_of_isPaschConfig_subset_insert (blocks := blocks) hP hsub hBP
    exact ⟨a, b, c, hab, hbc, hca, mt (triple_mem_iff_third_eq hab).mp hop,
      coe_inj.mp (by simpa using hcoe)⟩
  · rintro ⟨a, b, c, hab, hbc, hca, hnot, rfl⟩
    exact exists_paschConfig_of_third_ne hab hbc hca
      (mt (triple_mem_iff_third_eq hab).mpr hnot) (by simp)

/-- **Six-point exclusion**: `third blocks a (third blocks b c) ∉ {a, b, c, third blocks a b,
third blocks b c, third blocks c a}` for pairwise distinct non-collinear `a, b, c`. -/
theorem third_third_notMem_six {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hop : third blocks a b ≠ c) :
    third blocks a (third blocks b c) ∉
      ({a, b, c, third blocks a b, third blocks b c, third blocks c a} : Finset X) := by
  simp only [mem_insert, mem_singleton, not_or]
  refine ⟨fun h ↦ hop ((SteinerQuasigroup.op_eq_iff_cyclic (third blocks)).mpr
      ((SteinerQuasigroup.op_eq_left_iff (third blocks)).mp h).symm),
    fun h ↦ SteinerQuasigroup.op_ne_op_right_left (third blocks) hca.symm
      ((SteinerQuasigroup.op_eq_iff (third blocks)).mp h),
    fun h ↦ SteinerQuasigroup.op_ne_op_right_left (third blocks) hab
      (((SteinerQuasigroup.op_eq_iff (third blocks)).mp h).trans (third_comm blocks b c)),
    fun h ↦ hbc ((SteinerQuasigroup.op_eq_left_iff (third blocks)).mp
      ((SteinerQuasigroup.op_left_inj (third blocks)).mp h)),
    fun h ↦ hop ((SteinerQuasigroup.op_eq_iff_cyclic (third blocks)).mpr
      ((SteinerQuasigroup.op_eq_right_iff (third blocks)).mp h).symm),
    fun h ↦ hbc ((SteinerQuasigroup.op_eq_right_iff (third blocks)).mp
      ((SteinerQuasigroup.op_left_inj (third blocks)).mp (third_comm blocks c a ▸ h)))⟩

/-- A block family `blocks` is *anti-Pasch* (`SteinerTriple.IsAntiPasch`) if it contains no Pasch
configuration. -/
def IsAntiPasch (blocks : Finset (Finset X)) : Prop :=
  ∀ P : Set (Finset X), IsPaschConfig P → ¬(P ⊆ (blocks : Set (Finset X)))

omit [DecidableEq X] in
/-- Explicit characterization of `SteinerTriple.IsAntiPasch`. -/
@[simp, grind =] lemma isAntiPasch_iff {blocks : Finset (Finset X)} :
    IsAntiPasch blocks ↔ ∀ P : Set (Finset X), IsPaschConfig P → ¬(P ⊆ (blocks : Set (Finset X))) :=
  Iff.rfl

omit [DecidableEq X] in
private lemma IsPaschConfig.image_map {P : Set (Finset X)} (hP : IsPaschConfig P) (e : X ≃ Y) :
    IsPaschConfig ((Finset.map e.toEmbedding) '' P) := by
  rcases hP with ⟨a, b, c, d, e', f, hpw, B₁, B₂, B₃, B₄, h₁, h₂, h₃, h₄, rfl⟩
  refine ⟨e a, e b, e c, e d, e e', e f, ?_, B₁.map e.toEmbedding, B₂.map e.toEmbedding,
    B₃.map e.toEmbedding, B₄.map e.toEmbedding, by ext y; simp [h₁], by ext y; simp [h₂],
    by ext y; simp [h₃], by ext y; simp [h₄], by simp [Set.image_insert_eq]⟩
  simpa using (List.pairwise_map (f := e)).mpr (hpw.imp e.injective.ne)

omit [DecidableEq X] in
/-- `SteinerTriple.IsAntiPasch` is invariant under `SteinerTriple.Iso`. -/
lemma Iso.isAntiPasch_iff {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : Iso blocks₁ blocks₂) : IsAntiPasch blocks₁ ↔ IsAntiPasch blocks₂ :=
  ⟨fun h₁ P hP hsub ↦ h₁ _ (hP.image_map f.toEquiv.symm)
    (by rintro _ ⟨B, hB, rfl⟩; exact f.symm_map_mem.mpr (hsub hB)),
   fun h₂ P hP hsub ↦ h₂ _ (hP.image_map f.toEquiv)
    (by rintro _ ⟨B, hB, rfl⟩; exact f.map_mem.mpr (hsub hB))⟩

omit [DecidableEq X] in
/-- Any block family on a finite type of cardinality `< 6` is anti-Pasch. -/
lemma isAntiPasch_of_card_lt_six [Fintype X] (blocks : Finset (Finset X))
    (h : Fintype.card X < 6) : IsAntiPasch blocks :=
  fun _ hP _ ↦ Nat.not_lt.mpr hP.six_le_card h

/-- `SteinerTriple.fanoBlocks` contains a Pasch configuration. -/
theorem exists_paschConfig_subset_fanoBlocks :
    ∃ P : Set (Finset (Fin 7)), IsPaschConfig P ∧ P ⊆ (fanoBlocks : Set (Finset (Fin 7))) := by
  refine ⟨{{0, 1, 3}, {0, 2, 6}, {4, 1, 2}, {4, 3, 6}},
    isPaschConfig_iff_finset.mpr ⟨0, 1, 3, 2, 6, 4, by decide, rfl⟩, ?_⟩
  rintro B (rfl | rfl | rfl | rfl) <;> exact mem_coe.mpr (by rw [fanoBlocks_def]; decide)

/-- The Fano STS `SteinerTriple.fanoBlocks` is NOT anti-Pasch. -/
theorem not_isAntiPasch_fanoBlocks : ¬ IsAntiPasch fanoBlocks :=
  let ⟨P, hP, hsub⟩ := exists_paschConfig_subset_fanoBlocks; fun h ↦ h P hP hsub

/-- The order-`9` affine STS `prodBlocks finThreeBlocks finThreeBlocks` on `Fin 3 × Fin 3` is
anti-Pasch. -/
theorem isAntiPasch_prod_finThreeBlocks :
    IsAntiPasch (prodBlocks finThreeBlocks finThreeBlocks) := by
  let S := prodBlocks finThreeBlocks finThreeBlocks
  have hfin3 : ∀ x y z : Fin 3, -(-(x + y) + -(y + z)) = -(z + x) → -(x + y) = z := by decide
  intro P hP hsub
  have hP' := hP
  obtain ⟨_, _, _, _, _, _, _, B₁, B₂, B₃, B₄, _, _, _, _, hPeq⟩ := hP'
  have hB₁P : B₁ ∈ P := by rw [hPeq]; simp
  obtain ⟨a, b, c, _, _, hca, hop, hcoe⟩ :=
    exists_third_triple_of_isPaschConfig_subset_insert (blocks := S) hP
      (hsub.trans (Set.subset_insert B₁ _)) hB₁P
  have heq : third S (third S a b) (third S b c) = third S c a :=
    (mem_iff_third_eq_of_coe_eq (SteinerQuasigroup.op_ne_op_right_left (third S) hca.symm)
      hcoe).mp (hsub hB₁P)
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  simp only [S, third_prodBlocks, third_finThreeBlocks] at h1 h2
  refine hop ?_
  rw [show S = prodBlocks finThreeBlocks finThreeBlocks from rfl, third_prodBlocks,
    third_finThreeBlocks, third_finThreeBlocks]
  exact Prod.ext (hfin3 a.1 b.1 c.1 h1) (hfin3 a.2 b.2 c.2 h2)

/-- The order-`9` affine STS `affineMidpointBlocks (ZMod 3 × ZMod 3)` is anti-Pasch. -/
theorem isAntiPasch_affineMidpointBlocks_zmodThreeProd :
    IsAntiPasch (affineMidpointBlocks (ZMod 3 × ZMod 3)) := by
  let e1 : ZMod 3 ≃ Fin 3 := (ZMod.finEquiv 3).toEquiv.symm
  let f : Iso (affineMidpointBlocks (ZMod 3 × ZMod 3))
      (prodBlocks finThreeBlocks finThreeBlocks) :=
    Iso.ofQuasigroupIso
      { toEquiv := e1.prodCongr e1
        map_op := fun p q ↦ by
          have hm : ∀ x y : ZMod 3, e1 (-x - y) = -(e1 x + e1 y) := by decide
          rw [third_affineMidpointBlocks, third_prodBlocks]
          exact Prod.ext
            ((hm p.1 q.1).trans (third_finThreeBlocks (e1 p.1) (e1 q.1)).symm)
            ((hm p.2 q.2).trans (third_finThreeBlocks (e1 p.2) (e1 q.2)).symm) }
  exact f.isAntiPasch_iff.mpr isAntiPasch_prod_finThreeBlocks

end SteinerTriple

end PaschAndAntiPasch

section VeblenYoungAndOrderSeven

namespace SteinerTriple

/-- Point carrier `{v : Fin (k + 1) → ZMod 2 // v ≠ 0}` of binary projective geometry `PG(k, 2)`.
-/
abbrev PGPoint (k : ℕ) : Type := {v : Fin (k + 1) → ZMod 2 // v ≠ 0}

/-- `PGPoint k` is nonempty. -/
instance instNonemptyPGPoint (k : ℕ) : Nonempty (PGPoint k) :=
  ⟨⟨fun _ ↦ 1, fun h ↦ by have h0 : (1 : ZMod 2) = 0 := congrFun h 0; revert h0; decide⟩⟩

/-- Sum of two distinct nonzero vectors over `ZMod 2` is nonzero. -/
lemma pgPoint_add_ne_zero {k : ℕ} {u v : PGPoint k} (h : u ≠ v) : u.val + v.val ≠ 0 :=
  fun h0 ↦ h (Subtype.ext (funext fun i ↦ CharTwo.add_eq_zero.mp (congrFun h0 i)))

/-- Binary operation on `PGPoint k`: `u` when `u = v`, and `u + v` when `u ≠ v`. -/
def pgOp (k : ℕ) (u v : PGPoint k) : PGPoint k :=
  if h : u = v then u else ⟨u.val + v.val, pgPoint_add_ne_zero h⟩

/-- Definitional unfolding of `SteinerTriple.pgOp`. -/
lemma pgOp_def (k : ℕ) (u v : PGPoint k) :
    pgOp k u v = if h : u = v then u else ⟨u.val + v.val, pgPoint_add_ne_zero h⟩ := rfl

/-- For distinct `u ≠ v` in `PGPoint k`, `pgOp k u v` acts as vector addition `u.val + v.val`. -/
lemma coe_pgOp_of_ne {k : ℕ} {u v : PGPoint k} (h : u ≠ v) :
    (pgOp k u v).val = u.val + v.val := by
  simp [pgOp, h]

/-- `pgOp k` is a Steiner quasigroup operation on `PGPoint k`. -/
instance instIsSteinerQuasigroupOpPgOp (k : ℕ) : IsSteinerQuasigroupOp (pgOp k) where
  idem u := by simp [pgOp]
  comm u v := by
    by_cases huv : u = v
    · subst huv; rfl
    · apply Subtype.ext; ext i; simp [pgOp, huv, Ne.symm huv, add_comm]
  left_cancel u v := by
    by_cases huv : u = v
    · subst huv; simp [pgOp]
    · have hne : u ≠ pgOp k u v := fun h ↦ v.property (funext fun i ↦ by
        have hi : u.val i = u.val i + v.val i := by
          simpa [pgOp, huv] using congrFun (congrArg Subtype.val h) i
        simpa [CharTwo.add_cancel_left, CharTwo.add_self_eq_zero] using
          (congrArg (u.val i + ·) hi).symm)
      apply Subtype.ext
      rw [coe_pgOp_of_ne hne, coe_pgOp_of_ne huv]
      exact funext fun i ↦ CharTwo.add_cancel_left (u.val i) (v.val i)

/-- Binary projective Steiner triple design `SteinerTriple.projectiveBlocks k` on `PGPoint k`. -/
def projectiveBlocks (k : ℕ) : Finset (Finset (PGPoint k)) := SteinerQuasigroup.toBlocks (pgOp k)

/-- Definitional unfolding of `SteinerTriple.projectiveBlocks`. -/
lemma projectiveBlocks_def (k : ℕ) : projectiveBlocks k = SteinerQuasigroup.toBlocks (pgOp k) := rfl

/-- `projectiveBlocks k` is a Steiner triple design on `PGPoint k`. -/
instance instIsSteinerTripleProjectiveBlocks (k : ℕ) : IsSteinerTriple (projectiveBlocks k) := by
  rw [projectiveBlocks_def]; infer_instance

/-- The `third` operation of `projectiveBlocks k` agrees with `pgOp k`. -/
@[simp, grind =] lemma third_projectiveBlocks (k : ℕ) (u v : PGPoint k) :
    third (projectiveBlocks k) u v = pgOp k u v := by
  rw [projectiveBlocks_def, SteinerQuasigroup.third_toBlocks]

/-- `PGPoint k` has cardinality `2 ^ (k + 1) - 1`. -/
theorem card_pgPoint (k : ℕ) : Fintype.card (PGPoint k) = 2 ^ (k + 1) - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_unique]

private lemma pgOp_pgOp_eq {k : ℕ} {a b c : PGPoint k} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    pgOp k (pgOp k a b) (pgOp k b c) = pgOp k c a := by
  have hne : pgOp k a b ≠ pgOp k b c := SteinerQuasigroup.op_ne_op_right_left (pgOp k) hca.symm
  apply Subtype.ext
  rw [coe_pgOp_of_ne hne, coe_pgOp_of_ne hab, coe_pgOp_of_ne hbc, coe_pgOp_of_ne hca]
  ext i
  calc (a.val i + b.val i) + (b.val i + c.val i) = a.val i + (b.val i + b.val i) + c.val i := by
        ring
    _ = c.val i + a.val i := by rw [CharTwo.add_self_eq_zero, add_zero, add_comm]

end SteinerTriple

/-- Associative Steiner law (`IsAssociativeSteiner`) on non-collinear triples. -/
class IsAssociativeSteiner {X : Type*} [DecidableEq X] (blocks : Finset (Finset X)) : Prop extends
    IsSteinerTriple blocks where
  /-- Associativity of `SteinerTriple.third` on non-collinear triples. -/
  third_assoc : ∀ ⦃u v w : X⦄, u ≠ v → v ≠ w → w ≠ u → SteinerTriple.third blocks u v ≠ w →
    SteinerTriple.third blocks (SteinerTriple.third blocks u v) w =
      SteinerTriple.third blocks u (SteinerTriple.third blocks v w)

/-- Explicit characterization of `IsAssociativeSteiner`. -/
@[simp, grind =] lemma isAssociativeSteiner_iff {X : Type*} [DecidableEq X]
    (blocks : Finset (Finset X)) :
    IsAssociativeSteiner blocks ↔
      IsSteinerTriple blocks ∧
        ∀ ⦃u v w : X⦄, u ≠ v → v ≠ w → w ≠ u → SteinerTriple.third blocks u v ≠ w →
          SteinerTriple.third blocks (SteinerTriple.third blocks u v) w =
            SteinerTriple.third blocks u (SteinerTriple.third blocks v w) :=
  ⟨fun h ↦ ⟨h.toIsSteinerTriple, h.third_assoc⟩, fun ⟨h₁, h₂⟩ ↦ { h₁ with third_assoc := h₂ }⟩

/-- Projective Steiner triple design (`IsProjectiveSteiner`): isomorphic to `projectiveBlocks k`
for some `k ≥ 2`. -/
class IsProjectiveSteiner {X : Type*} (blocks : Finset (Finset X)) : Prop extends
    IsSteinerTriple blocks where
  /-- Existence of an isomorphism to `projectiveBlocks k` with `k ≥ 2`. -/
  exists_iso_projectiveBlocks :
    ∃ k ≥ 2, Nonempty (SteinerTriple.Iso blocks (SteinerTriple.projectiveBlocks k))

/-- Explicit characterization of `IsProjectiveSteiner`. -/
@[simp, grind =] lemma isProjectiveSteiner_iff {X : Type*} (blocks : Finset (Finset X)) :
    IsProjectiveSteiner blocks ↔
      IsSteinerTriple blocks ∧
        ∃ k ≥ 2, Nonempty (SteinerTriple.Iso blocks (SteinerTriple.projectiveBlocks k)) :=
  ⟨fun h ↦ ⟨h.toIsSteinerTriple, h.exists_iso_projectiveBlocks⟩,
    fun ⟨h₁, h₂⟩ ↦ { h₁ with exists_iso_projectiveBlocks := h₂ }⟩

namespace SteinerTriple

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

private lemma Iso.isAssociativeSteiner_imp {blocks₁ : Finset (Finset X)}
    {blocks₂ : Finset (Finset Y)} (f : Iso blocks₁ blocks₂) (hS : IsAssociativeSteiner blocks₁) :
    IsAssociativeSteiner blocks₂ := by
  have := hS.toIsSteinerTriple
  have : IsSteinerTriple blocks₂ := f.isSteinerTriple_iff.mp inferInstance
  refine { toIsSteinerTriple := inferInstance, third_assoc := fun {u v w} huv hvw hwu hop ↦ ?_ }
  have hop' : third blocks₁ (f.toEquiv.symm u) (f.toEquiv.symm v) ≠ f.toEquiv.symm w := fun h ↦
    hop (by
      have h1 := congrArg f.toEquiv h
      rwa [f.map_third, f.toEquiv.apply_symm_apply, f.toEquiv.apply_symm_apply,
        f.toEquiv.apply_symm_apply] at h1)
  simpa only [f.map_third, f.toEquiv.apply_symm_apply] using
    congrArg f.toEquiv (hS.third_assoc (f.toEquiv.symm.injective.ne huv)
      (f.toEquiv.symm.injective.ne hvw) (f.toEquiv.symm.injective.ne hwu) hop')

/-- `IsAssociativeSteiner` is invariant under `SteinerTriple.Iso`. -/
theorem Iso.isAssociativeSteiner_iff {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : Iso blocks₁ blocks₂) : IsAssociativeSteiner blocks₁ ↔ IsAssociativeSteiner blocks₂ :=
  ⟨f.isAssociativeSteiner_imp, f.symm.isAssociativeSteiner_imp⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- `IsProjectiveSteiner` is invariant under `SteinerTriple.Iso`. -/
theorem Iso.isProjectiveSteiner_iff {blocks₁ : Finset (Finset X)} {blocks₂ : Finset (Finset Y)}
    (f : Iso blocks₁ blocks₂) : IsProjectiveSteiner blocks₁ ↔ IsProjectiveSteiner blocks₂ := by
  rw [_root_.isProjectiveSteiner_iff, _root_.isProjectiveSteiner_iff, f.isSteinerTriple_iff]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨g⟩ ↦ ⟨f.symm.trans g⟩, fun ⟨g⟩ ↦ ⟨f.trans g⟩⟩

private lemma isAssociativeSteiner_of_third_third_eq {blocks : Finset (Finset X)}
    [IsSteinerTriple blocks]
    (h : ∀ ⦃a b c : X⦄, a ≠ b → b ≠ c → c ≠ a → third blocks a b ≠ c →
      third blocks (third blocks a b) (third blocks b c) = third blocks c a) :
    IsAssociativeSteiner blocks where
  third_assoc {u v w} huv hvw hwu hop := by
    have hab := SteinerQuasigroup.op_ne_right_of_ne (third blocks) huv
    have hop' : third blocks (third blocks u v) v ≠ w := by rw [third_third_right]; exact hwu.symm
    have h1 := h hab hvw hop.symm hop'
    rw [third_third_right, third_comm blocks w (third blocks u v)] at h1; exact h1.symm

/-- Every `projectiveBlocks k` satisfies `IsAssociativeSteiner`. -/
instance isAssociativeSteiner_projectiveBlocks (k : ℕ) :
    IsAssociativeSteiner (projectiveBlocks k) :=
  isAssociativeSteiner_of_third_third_eq fun _ _ _ hab hbc hca _ ↦ by
    simpa [third_projectiveBlocks] using pgOp_pgOp_eq hab hbc hca

/-- For `k ≥ 2`, `projectiveBlocks k` satisfies `IsProjectiveSteiner`. -/
theorem isProjectiveSteiner_projectiveBlocks {k : ℕ} (hk : 2 ≤ k) :
    IsProjectiveSteiner (projectiveBlocks k) :=
  { toIsSteinerTriple := inferInstance
    exists_iso_projectiveBlocks := ⟨k, hk, ⟨Iso.refl _⟩⟩ }

/-- Every projective Steiner triple design satisfies `IsAssociativeSteiner`. -/
theorem IsProjectiveSteiner.isAssociativeSteiner {blocks : Finset (Finset X)}
    (h : IsProjectiveSteiner blocks) : IsAssociativeSteiner blocks := by
  rcases h.exists_iso_projectiveBlocks with ⟨k, _, ⟨f⟩⟩
  exact f.isAssociativeSteiner_iff.mpr (isAssociativeSteiner_projectiveBlocks k)

omit [DecidableEq X] in
/-- Auxiliary `Option X` carrier adjoining `0` to `X` for Veblen–Young. -/
structure SteinerSpace (blocks : Finset (Finset X)) where
  /-- Underlying `Option X` value. -/
  val : Option X

namespace SteinerSpace

omit [DecidableEq X] in
/-- Extensionality for `SteinerSpace`: two elements are equal if their `val` fields agree. -/
@[ext (iff := false)]
theorem ext {blocks : Finset (Finset X)} {x y : SteinerSpace blocks} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; congr

omit [DecidableEq X] in
/-- Two elements of `SteinerSpace` are equal iff their `val` fields are equal. -/
theorem ext_iff {blocks : Finset (Finset X)} {x y : SteinerSpace blocks} :
    x = y ↔ x.val = y.val :=
  ⟨congrArg val, ext⟩

end SteinerSpace

variable (blocks : Finset (Finset X))

namespace SteinerSpace

omit [DecidableEq X] in
/-- Bijection `SteinerSpace blocks ≃ Option X`. -/
def equivOption : SteinerSpace blocks ≃ Option X :=
  ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

omit [DecidableEq X] in
/-- `Fintype` instance on `SteinerSpace blocks`. -/
instance instFintype [Fintype X] : Fintype (SteinerSpace blocks) :=
  Fintype.ofEquiv (Option X) (equivOption blocks).symm

omit [DecidableEq X] in
/-- Zero element `none` on `SteinerSpace blocks`. -/
instance instZero : Zero (SteinerSpace blocks) := ⟨⟨none⟩⟩

omit [DecidableEq X] in
/-- The `none` element of `SteinerSpace blocks` is `0`. -/
@[simp] lemma mk_none : (⟨none⟩ : SteinerSpace blocks) = 0 := rfl

omit [DecidableEq X] in
/-- Negation on `SteinerSpace blocks` is `id`. -/
instance instNeg : Neg (SteinerSpace blocks) := ⟨id⟩

/-- Addition on `SteinerSpace blocks`. -/
def add (a b : SteinerSpace blocks) : SteinerSpace blocks :=
  match a.val, b.val with
  | none, v => ⟨v⟩
  | u, none => ⟨u⟩
  | some x, some y => if x = y then ⟨none⟩ else ⟨some (third blocks x y)⟩

/-- `Add` instance on `SteinerSpace blocks`. -/
instance instAdd : Add (SteinerSpace blocks) := ⟨add blocks⟩

/-- Definitional unfolding of addition on `SteinerSpace blocks`. -/
lemma add_def (a b : SteinerSpace blocks) : a + b = add blocks a b := rfl

private lemma mk_some_add_mk_some_of_ne {x y : X} (h : x ≠ y) :
    (⟨some x⟩ : SteinerSpace blocks) + ⟨some y⟩ = ⟨some (third blocks x y)⟩ := by
  rw [add_def]; simp [add, h]

private lemma add_zero (a : SteinerSpace blocks) : a + 0 = a := by
  rcases a with ⟨_ | x⟩ <;> rfl

private lemma zero_add (a : SteinerSpace blocks) : 0 + a = a := by
  rcases a with ⟨_ | x⟩ <;> rfl

/-- Every element `a : SteinerSpace blocks` has order dividing `2`: `a + a = 0`. -/
@[simp] lemma add_self (a : SteinerSpace blocks) : a + a = 0 := by
  rcases a with ⟨_ | x⟩
  · rfl
  · rw [add_def, ← mk_none]; simp [add]

private lemma add_comm [IsSteinerTriple blocks] (a b : SteinerSpace blocks) :
    a + b = b + a := by
  rcases a with ⟨_ | x⟩ <;> rcases b with ⟨_ | y⟩ <;> try rfl
  rw [add_def, add_def]
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp [add, hxy, Ne.symm hxy, third_comm blocks]

private lemma add_left_cancel_self [IsSteinerTriple blocks] (a b : SteinerSpace blocks) :
    a + (a + b) = b := by
  rcases a with ⟨_ | x⟩
  · exact zero_add blocks b
  · rcases b with ⟨_ | y⟩
    · exact add_self blocks ⟨some x⟩
    · rw [add_def, add_def]
      by_cases hxy : x = y
      · subst hxy; simp [add]
      · simp [add, hxy, (SteinerQuasigroup.op_ne_left_of_ne (third blocks) hxy).symm]

private lemma add_assoc [hassoc : IsAssociativeSteiner blocks] (a b c : SteinerSpace blocks) :
    a + b + c = a + (b + c) := by
  rcases a with ⟨_ | u⟩
  · rw [mk_none, zero_add, zero_add]
  · rcases b with ⟨_ | v⟩
    · rw [mk_none, add_zero, zero_add]
    · rcases c with ⟨_ | w⟩
      · rw [mk_none, add_zero, add_zero]
      · by_cases huv : u = v
        · subst huv
          rw [add_self, zero_add, add_left_cancel_self]
        · by_cases hvw : v = w
          · subst hvw
            rw [add_self, add_zero, add_comm blocks ⟨some u⟩ ⟨some v⟩,
              add_comm blocks _ ⟨some v⟩, add_left_cancel_self]
          · by_cases hwu : w = u
            · subst hwu
              rw [add_comm blocks _ ⟨some w⟩, add_left_cancel_self,
                add_comm blocks ⟨some v⟩ ⟨some w⟩, add_left_cancel_self]
            · rw [add_def, add_def, add_def, add_def]
              by_cases hop : third blocks u v = w
              · simp [add, huv, hvw, hop,
                  (SteinerQuasigroup.op_eq_iff_cyclic (third blocks)).mp hop]
              · have hop' : third blocks v w ≠ u := fun h ↦
                  hop ((SteinerQuasigroup.op_eq_iff_cyclic (third blocks)).mpr h)
                simp only [add, huv, hvw, hop, hop'.symm, ↓reduceIte]
                rw [hassoc.third_assoc huv hvw hwu hop]

/-- Under `IsAssociativeSteiner`, `SteinerSpace blocks` is an elementary abelian `2`-group. -/
instance instAddCommGroup [IsAssociativeSteiner blocks] :
    AddCommGroup (SteinerSpace blocks) where
  add := (· + ·)
  add_assoc := by exact add_assoc blocks
  zero := 0
  zero_add := by exact zero_add blocks
  add_zero := by exact add_zero blocks
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := Neg.neg
  sub a b := a + b
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := by exact add_self blocks
  add_comm := by exact add_comm blocks

omit [DecidableEq X] in
/-- Scalar multiplication by `ZMod 2` on `SteinerSpace blocks`. -/
instance instSMulZModTwo : SMul (ZMod 2) (SteinerSpace blocks) :=
  ⟨fun r a ↦ if r = 0 then 0 else a⟩

omit [DecidableEq X] in
/-- Definitional unfolding of `ZMod 2`-scalar multiplication on `SteinerSpace blocks`. -/
lemma zmodTwo_smul_def (r : ZMod 2) (a : SteinerSpace blocks) :
    r • a = if r = 0 then 0 else a := rfl

/-- Under `IsAssociativeSteiner`, `SteinerSpace blocks` is a `ZMod 2`-vector space. -/
instance instModuleZModTwo [IsAssociativeSteiner blocks] :
    Module (ZMod 2) (SteinerSpace blocks) where
  smul := (· • ·)
  one_smul a := by simp [zmodTwo_smul_def]
  mul_smul r s a := by
    rcases (by revert r; decide : r = 0 ∨ r = 1) with rfl | rfl <;>
      rcases (by revert s; decide : s = 0 ∨ s = 1) with rfl | rfl <;>
      simp [zmodTwo_smul_def]
  smul_zero r := by simp [zmodTwo_smul_def]
  smul_add r a b := by by_cases hr : r = 0 <;> simp [zmodTwo_smul_def, hr]
  add_smul r s a := by
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    rcases (by revert r; decide : r = 0 ∨ r = 1) with rfl | rfl <;>
      rcases (by revert s; decide : s = 0 ∨ s = 1) with rfl | rfl <;>
      simp [zmodTwo_smul_def, h11, add_self]
  zero_smul a := by simp [zmodTwo_smul_def]

end SteinerSpace

/-- Bijection `X ≃ PGPoint k` from `SteinerSpace blocks ≃+ (Fin (k + 1) → ZMod 2)`. -/
def equivPGPointOfAddEquiv [IsAssociativeSteiner blocks] {k : ℕ}
    (e : SteinerSpace blocks ≃+ (Fin (k + 1) → ZMod 2)) : X ≃ PGPoint k where
  toFun x := ⟨e ⟨some x⟩, fun h0 ↦ Option.some_ne_none x
    (congrArg SteinerSpace.val (e.injective (h0.trans e.map_zero.symm)))⟩
  invFun v := Option.get _ (Option.isSome_iff_ne_none.mpr fun hnone ↦ v.property (by
    rw [← e.apply_symm_apply v.val, (SteinerSpace.ext hnone : e.symm v.val = 0), e.map_zero]))
  left_inv x := Option.some.inj ((Option.some_get _).trans (by rw [e.symm_apply_apply]))
  right_inv v := Subtype.ext ((congrArg e (SteinerSpace.ext (Option.some_get _) :
    (⟨some _⟩ : SteinerSpace blocks) = e.symm v.val)).trans (e.apply_symm_apply v.val))

/-- Isomorphism `Iso blocks (projectiveBlocks k)` from `SteinerSpace blocks ≃+
(Fin (k + 1) → ZMod 2)`. -/
def isoProjectiveBlocksOfAddEquiv [IsAssociativeSteiner blocks] {k : ℕ}
    (e : SteinerSpace blocks ≃+ (Fin (k + 1) → ZMod 2)) : Iso blocks (projectiveBlocks k) :=
  Iso.ofQuasigroupIso
    { toEquiv := equivPGPointOfAddEquiv blocks e
      map_op := fun x y ↦ by
        rw [third_projectiveBlocks]
        by_cases hxy : x = y
        · subst hxy; simp [pgOp]
        · apply Subtype.ext
          rw [coe_pgOp_of_ne ((equivPGPointOfAddEquiv blocks e).injective.ne hxy)]
          exact (congrArg e (SteinerSpace.mk_some_add_mk_some_of_ne blocks hxy).symm).trans
            (e.map_add ⟨some x⟩ ⟨some y⟩) }

/-- If `3 < Fintype.card X` and `IsAssociativeSteiner blocks`, then `IsProjectiveSteiner blocks`.
-/
theorem isProjectiveSteiner_of_isAssociativeSteiner [Fintype X] (h : 3 < Fintype.card X)
    [IsAssociativeSteiner blocks] : IsProjectiveSteiner blocks := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod 2) (SteinerSpace blocks)
  let b := (Module.Basis.ofVectorSpace (ZMod 2) (SteinerSpace blocks)).reindex (Fintype.equivFin ι)
  set d := Fintype.card ι
  let e : SteinerSpace blocks ≃+ (Fin d → ZMod 2) := b.equivFun.toAddEquiv
  have hcard : Fintype.card X + 1 = 2 ^ d := by
    have h1 : Fintype.card (SteinerSpace blocks) = Fintype.card X + 1 := by
      rw [Fintype.card_congr (SteinerSpace.equivOption blocks), Fintype.card_option]
    have h2 : Fintype.card (SteinerSpace blocks) = 2 ^ d := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact h1.symm.trans h2
  have hd : 3 ≤ d := by
    by_contra hlt
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with h0 | h0 | h0 <;> rw [h0] at hcard <;> omega
  have hdk : Fintype.card ι = (d - 1) + 1 := by omega
  let b' := (Module.Basis.ofVectorSpace (ZMod 2) (SteinerSpace blocks)).reindex
    ((Fintype.equivFin ι).trans (finCongr hdk))
  exact { toIsSteinerTriple := inferInstance
          exists_iso_projectiveBlocks :=
            ⟨d - 1, by omega, ⟨isoProjectiveBlocksOfAddEquiv blocks b'.equivFun.toAddEquiv⟩⟩ }

/-- **Veblen–Young theorem**: for `3 < Fintype.card X`, `IsProjectiveSteiner blocks ↔
IsAssociativeSteiner blocks`. -/
theorem isProjectiveSteiner_iff_isAssociativeSteiner [Fintype X] (h : 3 < Fintype.card X) :
    IsProjectiveSteiner blocks ↔ IsAssociativeSteiner blocks :=
  ⟨IsProjectiveSteiner.isAssociativeSteiner,
    fun _ ↦ isProjectiveSteiner_of_isAssociativeSteiner blocks h⟩

private lemma third_third_eq_of_card_le_seven [Fintype X] [IsSteinerTriple blocks]
    (hcard : Fintype.card X ≤ 7) {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hop : third blocks a b ≠ c) :
    third blocks a (third blocks b c) = third blocks c (third blocks a b) := by
  by_contra hne
  let U₆ : Finset X := {a, b, c, third blocks a b, third blocks b c, third blocks c a}
  have hcard6 : #U₆ = 6 := by
    have heq :
        ([a, b, third blocks a b, c, third blocks c a, third blocks b c] : List X).toFinset =
          U₆ := by ext x; simp [U₆]; tauto
    rw [← heq]; exact List.toFinset_card_of_nodup (pairwise_six_of_third_ne hab hbc hca hop)
  have hnot1 : third blocks c (third blocks a b) ∉ U₆ := by
    have h := third_third_notMem_six (blocks := blocks) hca hab hbc
      (mt (SteinerQuasigroup.op_eq_iff_cyclic (third blocks)).mp hop)
    simp only [mem_insert, mem_singleton, not_or] at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [U₆, mem_insert, mem_singleton, not_or]
    exact ⟨h2, h3, h1, h5, h6, h4⟩
  have hnot2 : third blocks a (third blocks b c) ∉ insert (third blocks c (third blocks a b)) U₆ :=
    mem_insert.not.mpr (not_or.mpr ⟨hne, third_third_notMem_six hab hbc hca hop⟩)
  have hcard8 : #(insert (third blocks a (third blocks b c))
      (insert (third blocks c (third blocks a b)) U₆)) = 8 := by
    rw [card_insert_of_notMem hnot2, card_insert_of_notMem hnot1, hcard6]
  have hle := card_le_univ
    (insert (third blocks a (third blocks b c)) (insert (third blocks c (third blocks a b)) U₆))
  omega

/-- Every Steiner triple design with `Fintype.card X ≤ 7` satisfies `IsAssociativeSteiner`. -/
theorem isAssociativeSteiner_of_card_le_seven [Fintype X] [IsSteinerTriple blocks]
    (hcard : Fintype.card X ≤ 7) : IsAssociativeSteiner blocks :=
  isAssociativeSteiner_of_third_third_eq fun {a b c} hab hbc hca hop ↦ by
    have hop' : third blocks (third blocks a b) b ≠ c := by rw [third_third_right]; exact hca.symm
    have h := third_third_eq_of_card_le_seven blocks hcard
      (SteinerQuasigroup.op_ne_right_of_ne (third blocks) hab) hbc hop.symm hop'
    rwa [third_third_right] at h

omit [DecidableEq X] in
/-- Every Steiner triple design of order `7` satisfies `IsProjectiveSteiner`. -/
theorem isProjectiveSteiner_of_card_eq_seven [Fintype X] [IsSteinerTriple blocks]
    (hcard : Fintype.card X = 7) : IsProjectiveSteiner blocks := by
  classical
  have := isAssociativeSteiner_of_card_le_seven blocks hcard.le
  exact isProjectiveSteiner_of_isAssociativeSteiner blocks (by omega)

omit [DecidableEq X] in
/-- Every Steiner triple design of order `7` is isomorphic to `projectiveBlocks 2` (`PG(2, 2)`). -/
theorem nonempty_iso_projectiveBlocks_two_of_card_eq_seven [Fintype X]
    [IsSteinerTriple blocks] (hcard : Fintype.card X = 7) :
    Nonempty (Iso blocks (projectiveBlocks 2)) := by
  obtain ⟨k, _, ⟨f⟩⟩ :=
    (isProjectiveSteiner_of_card_eq_seven blocks hcard).exists_iso_projectiveBlocks
  have hc : 2 ^ (k + 1) - 1 = 7 := by
    rw [← card_pgPoint k, ← Fintype.card_congr f.toEquiv, hcard]
  have hk1 : k + 1 = 3 := Nat.pow_right_injective (by decide) (by omega : 2 ^ (k + 1) = 2 ^ 3)
  obtain rfl : k = 2 := by omega
  exact ⟨f⟩

omit [DecidableEq X] in
/-- Every Steiner triple design of order `7` is isomorphic to `SteinerTriple.fanoBlocks`. -/
theorem nonempty_iso_fanoBlocks_of_card_eq_seven [Fintype X] [IsSteinerTriple blocks]
    (hcard : Fintype.card X = 7) : Nonempty (Iso blocks fanoBlocks) :=
  let ⟨f⟩ := nonempty_iso_projectiveBlocks_two_of_card_eq_seven blocks hcard
  let ⟨g⟩ := nonempty_iso_projectiveBlocks_two_of_card_eq_seven fanoBlocks (Fintype.card_fin 7)
  ⟨f.trans g.symm⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- **Uniqueness of `STS(7)` up to isomorphism**: any two Steiner triple designs of order `7` are
isomorphic. -/
theorem nonempty_iso_of_card_eq_seven [Fintype X] [Fintype Y] (blocks₁ : Finset (Finset X))
    (blocks₂ : Finset (Finset Y)) [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂]
    (hX : Fintype.card X = 7) (hY : Fintype.card Y = 7) : Nonempty (Iso blocks₁ blocks₂) :=
  let ⟨f⟩ := nonempty_iso_fanoBlocks_of_card_eq_seven blocks₁ hX
  let ⟨g⟩ := nonempty_iso_fanoBlocks_of_card_eq_seven blocks₂ hY
  ⟨f.trans g.symm⟩

omit [DecidableEq X] in
/-- No block family on a `3`-element type `X` satisfies `IsProjectiveSteiner`. -/
theorem not_isProjectiveSteiner_of_card_eq_three [Fintype X]
    (blocks : Finset (Finset X)) (hcard : Fintype.card X = 3) :
    ¬ IsProjectiveSteiner blocks := by
  intro h
  rcases h.exists_iso_projectiveBlocks with ⟨k, hk, ⟨f⟩⟩
  have hc : 3 = 2 ^ (k + 1) - 1 := by
    rw [← hcard, ← card_pgPoint k]
    exact Fintype.card_congr f.toEquiv
  have hpow : 2 ^ 3 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Negative witness of order `3`: `finThreeBlocks` does NOT satisfy `IsProjectiveSteiner`. -/
theorem not_isProjectiveSteiner_finThreeBlocks : ¬ IsProjectiveSteiner finThreeBlocks :=
  not_isProjectiveSteiner_of_card_eq_three finThreeBlocks (Fintype.card_fin 3)

/-- Negative witness of order `9`: `affineMidpointBlocks (ZMod 3 × ZMod 3)` is NOT projective. -/
theorem not_isProjectiveSteiner_affineMidpointBlocks_zmodThreeProd :
    ¬ IsProjectiveSteiner (affineMidpointBlocks (ZMod 3 × ZMod 3)) := by
  intro h
  rcases h.exists_iso_projectiveBlocks with ⟨k, hk, ⟨f⟩⟩
  have hcard : 9 = 2 ^ (k + 1) - 1 := by
    rw [← (by decide : Fintype.card (ZMod 3 × ZMod 3) = 9), ← card_pgPoint k]
    exact Fintype.card_congr f.toEquiv
  rcases eq_or_lt_of_le hk with rfl | hgt
  · omega
  · have hpow : 2 ^ 4 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega

/-- Negative witness of order `9`: `prodBlocks finThreeBlocks finThreeBlocks` is NOT projective. -/
theorem not_isProjectiveSteiner_prod_finThreeBlocks :
    ¬ IsProjectiveSteiner (prodBlocks finThreeBlocks finThreeBlocks) := by
  intro h
  rcases h.exists_iso_projectiveBlocks with ⟨k, hk, ⟨f⟩⟩
  have hcard : 9 = 2 ^ (k + 1) - 1 := by
    rw [← (by decide : Fintype.card (Fin 3 × Fin 3) = 9), ← card_pgPoint]
    exact Fintype.card_congr f.toEquiv
  rcases eq_or_lt_of_le hk with rfl | hgt
  · omega
  · have hpow : 2 ^ 4 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega

/-- Negative witness of order `9`: `prodBlocks finThreeBlocks finThreeBlocks` does NOT satisfy
`IsAssociativeSteiner`. -/
theorem not_isAssociativeSteiner_prod_finThreeBlocks :
    ¬ IsAssociativeSteiner (prodBlocks finThreeBlocks finThreeBlocks) :=
  fun h ↦ not_isProjectiveSteiner_prod_finThreeBlocks
    ((isProjectiveSteiner_iff_isAssociativeSteiner _ (by decide)).mpr h)

/-- Positive `[Nontrivial]` witness for `IsProjectiveSteiner` on `Fin 7`. -/
theorem exists_nontrivial_isProjectiveSteiner :
    ∃ (X : Type) (_ : Nontrivial X) (_ : Fintype X) (blocks : Finset (Finset X)),
      IsProjectiveSteiner blocks :=
  ⟨Fin 7, inferInstance, inferInstance, fanoBlocks,
    isProjectiveSteiner_of_card_eq_seven fanoBlocks (Fintype.card_fin 7)⟩

/-- Negative `[Nontrivial]` witness separating `IsProjectiveSteiner` and `IsAssociativeSteiner`
from `IsSteinerTriple` on `Fin 3 × Fin 3`. -/
theorem exists_nontrivial_not_isProjectiveSteiner :
    ∃ (X : Type) (_ : Nontrivial X) (_ : Fintype X) (_ : DecidableEq X)
      (blocks : Finset (Finset X)),
        IsSteinerTriple blocks ∧ ¬ IsProjectiveSteiner blocks ∧ ¬ IsAssociativeSteiner blocks :=
  ⟨Fin 3 × Fin 3, inferInstance, inferInstance, inferInstance,
    prodBlocks finThreeBlocks finThreeBlocks, inferInstance,
    not_isProjectiveSteiner_prod_finThreeBlocks, not_isAssociativeSteiner_prod_finThreeBlocks⟩

end SteinerTriple

end VeblenYoungAndOrderSeven
