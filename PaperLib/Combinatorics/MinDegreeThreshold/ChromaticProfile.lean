module

public import PaperLib.Combinatorics.MinDegreeThreshold.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.ErdosStoneSimonovits
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Order.SuccPred.ENat

/-!
# Chromatic Profiles of Graphs and Graph Families

This module develops the Erdős–Simonovits chromatic profile `δ_χ(H, c)` for single forbidden
graphs, together with the family chromatic profile `δ_χ(ℱ, c)`, family chromatic threshold
`δ_χ(ℱ)`, and family chromatic number `χ(ℱ)` for families of finite graphs. Under standard Lean
axioms, we prove monotonicity, isomorphism invariance, characterization criteria for upper and
lower bounds, exact infimum identities relating chromatic thresholds to chromatic profiles,
universal comparison with homomorphism thresholds, the Erdős–Stone–Simonovits sub-chromatic
profile theorem (`δ_χ(ℱ, c) = 1 - 1 / r` when `χ(ℱ) = r + 1` and `c < r`), bipartite vanishing,
and concrete exact evaluations on cliques and odd-cycle families.

## Main declarations

- `SimpleGraph.IsColorableAtAdmissible`, `SimpleGraph.chromaticProfile` (`δ_χ(H, c)`),
  `SimpleGraph.chromaticThreshold_le_chromaticProfile`, and
  `SimpleGraph.chromaticThreshold_eq_iInf_chromaticProfile`.
- Upper- and lower-bound criteria (`SimpleGraph.chromaticProfile_le_of_isColorableAtAdmissible`,
  `SimpleGraph.chromaticProfile_le_of_forall_pos_add`,
  `SimpleGraph.le_chromaticProfile_of_not_isColorableAtAdmissible`,
  `SimpleGraph.le_chromaticProfile_of_forall_lt`,
  `SimpleGraph.le_chromaticProfile_of_frequently_not_colorable`).
- `SimpleGraph.IsFamilyColorableAtAdmissible`, `SimpleGraph.familyChromaticProfile`
  (`δ_χ(ℱ, c)`), `SimpleGraph.IsFamilyChromaticAdmissible`,
  `SimpleGraph.familyChromaticThreshold` (`δ_χ(ℱ)`), and
  `SimpleGraph.familyChromaticThreshold_le_familyHomThreshold`.
- `SimpleGraph.familyChromaticNumber` (`χ(ℱ)`), attainment lemmas on `ℕ∞`, the
  Erdős–Stone–Simonovits sub-chromatic profile theorems
  (`SimpleGraph.familyChromaticProfile_eq_one_sub_inv_of_lt`,
  `SimpleGraph.chromaticProfile_eq_one_sub_inv_of_lt`), bipartite vanishing
  (`SimpleGraph.chromaticProfile_eq_zero_of_colorable_two`), and exact evaluations on `K_2`,
  `K_{r+1}`, `K_3`, and `oddCycleFamily`.

## References

* Zilong Yan, Yuejian Peng, Xiaoli Yuan, *Chromatic profiles of odd cycles*, arXiv:2409.03407
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Single-Graph Chromatic Profile (`δ_χ(H, c)`) -/

section SingleGraphProfile

variable {W W' W₁ W₂ : Type*}

private lemma absurd_minDegree_ge_one_mul {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : (1 : ℝ) * (n : ℝ) ≤ (G.minDegree : ℝ)) : False := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlt : (G.minDegree : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by simpa using G.minDegree_lt_card)
  linarith

private lemma eq_zero_of_minDegree_ge_one_mul {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : (1 : ℝ) * (n : ℝ) ≤ (G.minDegree : ℝ)) : n = 0 := by
  by_contra hn
  exact absurd_minDegree_ge_one_mul (Nat.pos_of_ne_zero hn) G hdeg

private lemma sInf_nonneg_of_mem_nonneg (P : ℝ → Prop) : 0 ≤ sInf {α : ℝ | 0 ≤ α ∧ P α} := by
  by_cases hne : {α : ℝ | 0 ≤ α ∧ P α}.Nonempty
  · exact le_csInf hne fun _ h ↦ h.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- A real parameter `α` is *`c`-colorably admissible* for a simple graph `H` (in the sense of
the Erdős–Simonovits chromatic profile) if there exists a threshold order `n₀ : ℕ` such that
every finite `H`-free graph `G` on `Fin n` with `n₀ ≤ n` and `(G.minDegree : ℝ) ≥ α * n` is
`c`-colorable. -/
def IsColorableAtAdmissible (H : SimpleGraph W) (c : ℕ) (α : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable c

/-- Definitional unfolding of `SimpleGraph.IsColorableAtAdmissible`. -/
theorem isColorableAtAdmissible_def (H : SimpleGraph W) (c : ℕ) (α : ℝ) :
    IsColorableAtAdmissible H c α =
      (∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable c) := by
  rfl

@[simp, grind =]
theorem isColorableAtAdmissible_iff {H : SimpleGraph W} {c : ℕ} {α : ℝ} :
    IsColorableAtAdmissible H c α ↔
      ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable c :=
  Iff.rfl

/-- Equivalence of `IsColorableAtAdmissible` with the `chromaticNumber ≤ c` formulation. -/
theorem isColorableAtAdmissible_iff_chromaticNumber {H : SimpleGraph W} {c : ℕ} {α : ℝ} :
    IsColorableAtAdmissible H c α ↔
      ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.chromaticNumber ≤ c := by
  simp_rw [isColorableAtAdmissible_iff, chromaticNumber_le_iff_colorable]

/-- Upward monotonicity of `IsColorableAtAdmissible` in the degree density `α`. -/
theorem IsColorableAtAdmissible.mono {H : SimpleGraph W} {c : ℕ} {α β : ℝ} (hle : α ≤ β)
    (hα : IsColorableAtAdmissible H c α) : IsColorableAtAdmissible H c β := by
  obtain ⟨n₀, hn₀⟩ := hα
  exact ⟨n₀, fun n hn G _ hfree hdeg ↦
    hn₀ n hn G hfree ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- Upward monotonicity of `IsColorableAtAdmissible` in the color bound `c`. -/
theorem IsColorableAtAdmissible.mono_color {H : SimpleGraph W} {c₁ c₂ : ℕ} {α : ℝ}
    (hc : c₁ ≤ c₂) (h : IsColorableAtAdmissible H c₁ α) : IsColorableAtAdmissible H c₂ α := by
  obtain ⟨n₀, hn₀⟩ := h
  exact ⟨n₀, fun n hn G _ hfree hdeg ↦ (hn₀ n hn G hfree hdeg).mono hc⟩

/-- Contravariant subgraph monotonicity of `IsColorableAtAdmissible`: if `H₁ ⊑ H₂`, then every
`H₁`-free graph is `H₂`-free, so `c`-colorable admissibility for `H₂` implies `c`-colorable
admissibility for `H₁`. -/
theorem IsColorableAtAdmissible.anti_graph {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {c : ℕ} {α : ℝ} (hsub : H₁ ⊑ H₂) (h : IsColorableAtAdmissible H₂ c α) :
    IsColorableAtAdmissible H₁ c α := by
  obtain ⟨n₀, hn₀⟩ := h
  exact ⟨n₀, fun n hn G _ hfree hdeg ↦ hn₀ n hn G (fun h2 ↦ hfree (hsub.trans h2)) hdeg⟩

/-- `α = 1` is `c`-colorably admissible for every graph `H` and every color bound `c : ℕ`, since
no graph on `Fin n` with `1 ≤ n` has minimum degree at least `n`. -/
theorem isColorableAtAdmissible_one (H : SimpleGraph W) (c : ℕ) :
    IsColorableAtAdmissible H c 1 :=
  ⟨1, fun _ hn G _ _ hdeg ↦ (absurd_minDegree_ge_one_mul hn G hdeg).elim⟩

/-- Isomorphism invariance of `IsColorableAtAdmissible` in `H`. -/
theorem isColorableAtAdmissible_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H')
    {c : ℕ} {α : ℝ} : IsColorableAtAdmissible H c α ↔ IsColorableAtAdmissible H' c α := by
  simp_rw [isColorableAtAdmissible_iff, free_congr_left e]

/-- Every `c`-colorably admissible parameter for `H` is chromatically admissible for `H`,
absorbing graphs of order `n < n₀` into `max c n₀`. -/
theorem IsColorableAtAdmissible.isChromaticAdmissible {H : SimpleGraph W} {c : ℕ} {α : ℝ}
    (h : IsColorableAtAdmissible H c α) : IsChromaticAdmissible H α := by
  obtain ⟨n₀, hn₀⟩ := h
  rw [isChromaticAdmissible_iff]
  refine ⟨max c n₀, fun n G _ hfree hdeg ↦ ?_⟩
  by_cases hn : n₀ ≤ n
  · exact (hn₀ n hn G hfree hdeg).mono (le_max_left c n₀)
  · have hcol : G.Colorable n := by simpa using G.colorable_of_fintype
    exact hcol.mono ((Nat.le_of_lt_succ (by omega : n < n₀ + 1)).trans (le_max_right c n₀))

/-- Exact equivalence between chromatic admissibility and existence of a finite color bound `c`
at which `α` is `c`-colorably admissible. -/
theorem isChromaticAdmissible_iff_exists_isColorableAtAdmissible {H : SimpleGraph W} {α : ℝ} :
    IsChromaticAdmissible H α ↔ ∃ c : ℕ, IsColorableAtAdmissible H c α := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hc⟩ ↦ hc.isChromaticAdmissible⟩
  rw [isChromaticAdmissible_iff] at h
  obtain ⟨C, hC⟩ := h
  exact ⟨C, 0, fun n _ G _ hfree hdeg ↦ hC n G hfree hdeg⟩

/-- The *chromatic profile* `δ_χ(H, c)` of a simple graph `H` at color bound `c : ℕ`. -/
noncomputable def chromaticProfile (H : SimpleGraph W) (c : ℕ) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsColorableAtAdmissible H c α}

/-- Definitional unfolding of `SimpleGraph.chromaticProfile`. -/
theorem chromaticProfile_def (H : SimpleGraph W) (c : ℕ) :
    chromaticProfile H c = sInf {α : ℝ | 0 ≤ α ∧ IsColorableAtAdmissible H c α} := by
  rfl

/-- The admissible set for `chromaticProfile H c` is bounded below by `0`. -/
theorem bddBelow_colorableAtAdmissibleSet (H : SimpleGraph W) (c : ℕ) :
    BddBelow {α : ℝ | 0 ≤ α ∧ IsColorableAtAdmissible H c α} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- The admissible set for `chromaticProfile H c` is nonempty (contains `1`). -/
theorem nonempty_colorableAtAdmissibleSet (H : SimpleGraph W) (c : ℕ) :
    {α : ℝ | 0 ≤ α ∧ IsColorableAtAdmissible H c α}.Nonempty :=
  ⟨1, zero_le_one, isColorableAtAdmissible_one H c⟩

/-- Nonnegativity `0 ≤ chromaticProfile H c`. -/
theorem chromaticProfile_nonneg (H : SimpleGraph W) (c : ℕ) : 0 ≤ chromaticProfile H c :=
  sInf_nonneg_of_mem_nonneg _

/-- Upper bound `chromaticProfile H c ≤ 1`. -/
theorem chromaticProfile_le_one (H : SimpleGraph W) (c : ℕ) : chromaticProfile H c ≤ 1 :=
  csInf_le (bddBelow_colorableAtAdmissibleSet H c)
    ⟨zero_le_one, isColorableAtAdmissible_one H c⟩

/-- Isomorphism invariance of `chromaticProfile`. -/
theorem chromaticProfile_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') (c : ℕ) :
    chromaticProfile H c = chromaticProfile H' c := by
  simp_rw [chromaticProfile_def, isColorableAtAdmissible_congr e]

/-- Antitonicity of `chromaticProfile` in the color bound: `c₁ ≤ c₂ → δ_χ(H, c₂) ≤ δ_χ(H, c₁)`. -/
theorem chromaticProfile_anti_color (H : SimpleGraph W) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    chromaticProfile H c₂ ≤ chromaticProfile H c₁ :=
  csInf_le_csInf (bddBelow_colorableAtAdmissibleSet H c₂)
    (nonempty_colorableAtAdmissibleSet H c₁) fun _ ⟨h0, h⟩ ↦ ⟨h0, h.mono_color hc⟩

/-- Subgraph monotonicity of `chromaticProfile`: `H₁ ⊑ H₂ → δ_χ(H₁, c) ≤ δ_χ(H₂, c)`. -/
theorem chromaticProfile_mono {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hsub : H₁ ⊑ H₂)
    (c : ℕ) : chromaticProfile H₁ c ≤ chromaticProfile H₂ c :=
  csInf_le_csInf (bddBelow_colorableAtAdmissibleSet H₁ c)
    (nonempty_colorableAtAdmissibleSet H₂ c) fun _ ⟨h0, h⟩ ↦ ⟨h0, h.anti_graph hsub⟩

/-- Universal inequality `δ_χ(H) ≤ δ_χ(H, c)` relating the chromatic threshold to the chromatic
profile at every color bound `c : ℕ`. -/
theorem chromaticThreshold_le_chromaticProfile (H : SimpleGraph W) (c : ℕ) :
    chromaticThreshold H ≤ chromaticProfile H c := by
  rw [chromaticThreshold_def, chromaticProfile_def]
  exact csInf_le_csInf (bddBelow_chromaticAdmissibleSet H)
    (nonempty_colorableAtAdmissibleSet H c) fun _ ⟨h0, h⟩ ↦ ⟨h0, h.isChromaticAdmissible⟩

/-- Exact infimum identity `δ_χ(H) = ⨅ c : ℕ, δ_χ(H, c)` expressing the chromatic threshold as
the infimum of the chromatic profile over all finite color bounds. -/
theorem chromaticThreshold_eq_iInf_chromaticProfile (H : SimpleGraph W) :
    chromaticThreshold H = ⨅ c : ℕ, chromaticProfile H c := by
  apply le_antisymm
  · exact le_ciInf (chromaticThreshold_le_chromaticProfile H)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : sInf {α : ℝ | 0 ≤ α ∧ IsChromaticAdmissible H α} < chromaticThreshold H + ε := by
      rw [← chromaticThreshold_def]; linarith
    obtain ⟨α, ⟨hα0, hα⟩, hαlt⟩ :=
      exists_lt_of_csInf_lt (nonempty_chromaticAdmissibleSet H) hlt
    obtain ⟨c, hc⟩ := isChromaticAdmissible_iff_exists_isColorableAtAdmissible.mp hα
    have hbdd : BddBelow (Set.range (chromaticProfile H)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact chromaticProfile_nonneg H k
    have hle : chromaticProfile H c ≤ α :=
      csInf_le (bddBelow_colorableAtAdmissibleSet H c) ⟨hα0, hc⟩
    exact (ciInf_le hbdd c).trans (hle.trans hαlt.le)

/-- Direct upper bound on `chromaticProfile H c` from a nonnegative `c`-colorably admissible
parameter `α`. -/
theorem chromaticProfile_le_of_isColorableAtAdmissible {H : SimpleGraph W} {c : ℕ} {α : ℝ}
    (h0 : 0 ≤ α) (h : IsColorableAtAdmissible H c α) : chromaticProfile H c ≤ α :=
  csInf_le (bddBelow_colorableAtAdmissibleSet H c) ⟨h0, h⟩

/-- Asymptotic upper-bound criterion: if `β ≥ 0` and `β + ε` is `c`-colorably admissible for `H`
for every `ε > 0`, then `chromaticProfile H c ≤ β`. -/
theorem chromaticProfile_le_of_forall_pos_add {H : SimpleGraph W} {c : ℕ} {β : ℝ} (h0 : 0 ≤ β)
    (h : ∀ ε : ℝ, 0 < ε → IsColorableAtAdmissible H c (β + ε)) : chromaticProfile H c ≤ β :=
  le_of_forall_pos_le_add fun ε hε ↦
    chromaticProfile_le_of_isColorableAtAdmissible (by linarith) (h ε hε)

/-- Lower-bound criterion from non-admissibility at `β`: if `β` is not `c`-colorably admissible
for `H`, then `β ≤ chromaticProfile H c`. -/
theorem le_chromaticProfile_of_not_isColorableAtAdmissible {H : SimpleGraph W} {c : ℕ} {β : ℝ}
    (h : ¬ IsColorableAtAdmissible H c β) : β ≤ chromaticProfile H c := by
  refine le_csInf (nonempty_colorableAtAdmissibleSet H c) fun α ⟨_, hα⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  exact h (hα.mono hlt.le)

/-- Lower-bound criterion from non-admissibility strictly below `β`: if no `α ∈ [0, β)` is
`c`-colorably admissible for `H`, then `β ≤ chromaticProfile H c`. -/
theorem le_chromaticProfile_of_forall_lt {H : SimpleGraph W} {c : ℕ} {β : ℝ}
    (h : ∀ α : ℝ, 0 ≤ α → α < β → ¬ IsColorableAtAdmissible H c α) :
    β ≤ chromaticProfile H c := by
  refine le_csInf (nonempty_colorableAtAdmissibleSet H c) fun α ⟨hα0, hα⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  exact h α hα0 hlt hα

/-- Infinitely-many-orders witness refuting `IsColorableAtAdmissible H c α`. -/
theorem not_isColorableAtAdmissible_of_frequently {H : SimpleGraph W} {c : ℕ} {α : ℝ}
    (h : ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      H.Free G ∧ α * (n : ℝ) ≤ (G.minDegree : ℝ) ∧ ¬ G.Colorable c) :
    ¬ IsColorableAtAdmissible H c α := by
  rintro ⟨n₀, hn₀⟩
  obtain ⟨n, hn, G, _, hfree, hdeg, hncol⟩ := h n₀
  exact hncol (hn₀ n hn G hfree hdeg)

/-- Lower-bound witness criterion for `chromaticProfile H c` from `H`-free non-`c`-colorable
constructions at arbitrarily large orders for every `α ∈ [0, β)`. -/
theorem le_chromaticProfile_of_frequently_not_colorable {H : SimpleGraph W} {c : ℕ} {β : ℝ}
    (h : ∀ α : ℝ, 0 ≤ α → α < β → ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        H.Free G ∧ α * (n : ℝ) ≤ (G.minDegree : ℝ) ∧ ¬ G.Colorable c) :
    β ≤ chromaticProfile H c :=
  le_chromaticProfile_of_forall_lt fun α hα0 hlt ↦
    not_isColorableAtAdmissible_of_frequently (h α hα0 hlt)

end SingleGraphProfile

/-! ### 2. Family Chromatic Profile (`δ_χ(ℱ, c)`) and Family Chromatic Threshold (`δ_χ(ℱ)`) -/

section FamilyProfile

/-- A real parameter `α` is *family-`c`-colorably admissible* for a family `ℱ` of finite graphs
if there exists `n₀ : ℕ` such that every `ℱ`-free graph `G` on `Fin n` with `n₀ ≤ n` and
`(G.minDegree : ℝ) ≥ α * n` is `c`-colorable. -/
def IsFamilyColorableAtAdmissible (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (c : ℕ) (α : ℝ) :
    Prop :=
  ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    FamilyFree ℱ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable c

/-- Definitional unfolding of `SimpleGraph.IsFamilyColorableAtAdmissible`. -/
theorem isFamilyColorableAtAdmissible_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (c : ℕ)
    (α : ℝ) :
    IsFamilyColorableAtAdmissible ℱ c α =
      (∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        FamilyFree ℱ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable c) := by
  rfl

@[simp, grind =]
theorem isFamilyColorableAtAdmissible_iff {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {c : ℕ}
    {α : ℝ} :
    IsFamilyColorableAtAdmissible ℱ c α ↔
      ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        FamilyFree ℱ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable c :=
  Iff.rfl

/-- Equivalence of `IsFamilyColorableAtAdmissible` with `chromaticNumber ≤ c`. -/
theorem isFamilyColorableAtAdmissible_iff_chromaticNumber
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {c : ℕ} {α : ℝ} :
    IsFamilyColorableAtAdmissible ℱ c α ↔
      ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        FamilyFree ℱ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.chromaticNumber ≤ c := by
  simp_rw [isFamilyColorableAtAdmissible_iff, chromaticNumber_le_iff_colorable]

/-- Singleton equivalence between `IsFamilyColorableAtAdmissible {⟨m, H⟩}` and
`IsColorableAtAdmissible H`. -/
theorem isFamilyColorableAtAdmissible_singleton {m : ℕ} {H : SimpleGraph (Fin m)} {c : ℕ}
    {α : ℝ} :
    IsFamilyColorableAtAdmissible {⟨m, H⟩} c α ↔ IsColorableAtAdmissible H c α := by
  simp_rw [isFamilyColorableAtAdmissible_iff, isColorableAtAdmissible_iff, familyFree_singleton]

/-- Upward monotonicity of `IsFamilyColorableAtAdmissible` in `α`. -/
theorem IsFamilyColorableAtAdmissible.mono {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {c : ℕ}
    {α β : ℝ} (hle : α ≤ β) (hα : IsFamilyColorableAtAdmissible ℱ c α) :
    IsFamilyColorableAtAdmissible ℱ c β := by
  obtain ⟨n₀, hn₀⟩ := hα
  exact ⟨n₀, fun n hn G _ hfree hdeg ↦
    hn₀ n hn G hfree ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- Upward monotonicity of `IsFamilyColorableAtAdmissible` in `c`. -/
theorem IsFamilyColorableAtAdmissible.mono_color {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {c₁ c₂ : ℕ} {α : ℝ} (hc : c₁ ≤ c₂) (h : IsFamilyColorableAtAdmissible ℱ c₁ α) :
    IsFamilyColorableAtAdmissible ℱ c₂ α := by
  obtain ⟨n₀, hn₀⟩ := h
  exact ⟨n₀, fun n hn G _ hfree hdeg ↦ (hn₀ n hn G hfree hdeg).mono hc⟩

/-- Family-inclusion monotonicity of `IsFamilyColorableAtAdmissible`: enlarging the forbidden
family `ℱ₁ ⊆ ℱ₂` shrinks the class of forbidden-free graphs and preserves admissibility. -/
theorem IsFamilyColorableAtAdmissible.mono_family {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {c : ℕ} {α : ℝ} (hsub : ℱ₁ ⊆ ℱ₂) (h : IsFamilyColorableAtAdmissible ℱ₁ c α) :
    IsFamilyColorableAtAdmissible ℱ₂ c α := by
  obtain ⟨n₀, hn₀⟩ := h
  exact ⟨n₀, fun n hn G _ hfree hdeg ↦ hn₀ n hn G (familyFree_anti hsub hfree) hdeg⟩

/-- `α = 1` is family-`c`-colorably admissible for every family `ℱ` and every `c : ℕ`. -/
theorem isFamilyColorableAtAdmissible_one (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (c : ℕ) :
    IsFamilyColorableAtAdmissible ℱ c 1 :=
  ⟨1, fun _ hn G _ _ hdeg ↦ (absurd_minDegree_ge_one_mul hn G hdeg).elim⟩

/-- The *family chromatic profile* `δ_χ(ℱ, c)` of a family `ℱ` of finite graphs at color bound
`c : ℕ`. -/
noncomputable def familyChromaticProfile (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (c : ℕ) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsFamilyColorableAtAdmissible ℱ c α}

/-- Definitional unfolding of `SimpleGraph.familyChromaticProfile`. -/
theorem familyChromaticProfile_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (c : ℕ) :
    familyChromaticProfile ℱ c = sInf {α : ℝ | 0 ≤ α ∧ IsFamilyColorableAtAdmissible ℱ c α} := by
  rfl

/-- The admissible set for `familyChromaticProfile ℱ c` is bounded below by `0`. -/
theorem bddBelow_familyColorableAtAdmissibleSet (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (c : ℕ) : BddBelow {α : ℝ | 0 ≤ α ∧ IsFamilyColorableAtAdmissible ℱ c α} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- The admissible set for `familyChromaticProfile ℱ c` is nonempty (contains `1`). -/
theorem nonempty_familyColorableAtAdmissibleSet (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (c : ℕ) : {α : ℝ | 0 ≤ α ∧ IsFamilyColorableAtAdmissible ℱ c α}.Nonempty :=
  ⟨1, zero_le_one, isFamilyColorableAtAdmissible_one ℱ c⟩

/-- Nonnegativity `0 ≤ familyChromaticProfile ℱ c`. -/
theorem familyChromaticProfile_nonneg (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (c : ℕ) :
    0 ≤ familyChromaticProfile ℱ c :=
  sInf_nonneg_of_mem_nonneg _

/-- Upper bound `familyChromaticProfile ℱ c ≤ 1`. -/
theorem familyChromaticProfile_le_one (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (c : ℕ) :
    familyChromaticProfile ℱ c ≤ 1 :=
  csInf_le (bddBelow_familyColorableAtAdmissibleSet ℱ c)
    ⟨zero_le_one, isFamilyColorableAtAdmissible_one ℱ c⟩

/-- Singleton identity: `familyChromaticProfile {⟨m, H⟩} c = chromaticProfile H c`. -/
@[simp]
theorem familyChromaticProfile_singleton (m : ℕ) (H : SimpleGraph (Fin m)) (c : ℕ) :
    familyChromaticProfile {⟨m, H⟩} c = chromaticProfile H c := by
  simp_rw [familyChromaticProfile_def, chromaticProfile_def,
    isFamilyColorableAtAdmissible_singleton]

/-- Antitonicity of `familyChromaticProfile` in the color bound `c`. -/
theorem familyChromaticProfile_anti_color (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) {c₁ c₂ : ℕ}
    (hc : c₁ ≤ c₂) : familyChromaticProfile ℱ c₂ ≤ familyChromaticProfile ℱ c₁ :=
  csInf_le_csInf (bddBelow_familyColorableAtAdmissibleSet ℱ c₂)
    (nonempty_familyColorableAtAdmissibleSet ℱ c₁) fun _ ⟨h0, h⟩ ↦ ⟨h0, h.mono_color hc⟩

/-- Family-inclusion antitonicity of `familyChromaticProfile`: forbidding more graphs
(`ℱ₁ ⊆ ℱ₂`) cannot increase the minimum degree needed for `c`-colorability. -/
theorem familyChromaticProfile_anti {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hsub : ℱ₁ ⊆ ℱ₂) (c : ℕ) : familyChromaticProfile ℱ₂ c ≤ familyChromaticProfile ℱ₁ c :=
  csInf_le_csInf (bddBelow_familyColorableAtAdmissibleSet ℱ₂ c)
    (nonempty_familyColorableAtAdmissibleSet ℱ₁ c) fun _ ⟨h0, h⟩ ↦ ⟨h0, h.mono_family hsub⟩

/-- Member upper bound: if `⟨m, H⟩ ∈ ℱ`, then
`familyChromaticProfile ℱ c ≤ chromaticProfile H c`. -/
theorem familyChromaticProfile_le_chromaticProfile_of_mem
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : ⟨m, H⟩ ∈ ℱ) (c : ℕ) : familyChromaticProfile ℱ c ≤ chromaticProfile H c := by
  rw [← familyChromaticProfile_singleton m H c]
  exact familyChromaticProfile_anti (Set.singleton_subset_iff.mpr hH) c

/-- Direct upper bound on `familyChromaticProfile ℱ c` from an admissible parameter `α ≥ 0`. -/
theorem familyChromaticProfile_le_of_isFamilyColorableAtAdmissible
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {c : ℕ} {α : ℝ} (h0 : 0 ≤ α)
    (h : IsFamilyColorableAtAdmissible ℱ c α) : familyChromaticProfile ℱ c ≤ α :=
  csInf_le (bddBelow_familyColorableAtAdmissibleSet ℱ c) ⟨h0, h⟩

/-- Asymptotic upper-bound criterion for `familyChromaticProfile ℱ c`. -/
theorem familyChromaticProfile_le_of_forall_pos_add {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {c : ℕ} {β : ℝ} (h0 : 0 ≤ β)
    (h : ∀ ε : ℝ, 0 < ε → IsFamilyColorableAtAdmissible ℱ c (β + ε)) :
    familyChromaticProfile ℱ c ≤ β :=
  le_of_forall_pos_le_add fun ε hε ↦
    familyChromaticProfile_le_of_isFamilyColorableAtAdmissible (by linarith) (h ε hε)

/-- Lower-bound criterion for `familyChromaticProfile ℱ c` from non-admissibility at `β`. -/
theorem le_familyChromaticProfile_of_not_isFamilyColorableAtAdmissible
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {c : ℕ} {β : ℝ}
    (h : ¬ IsFamilyColorableAtAdmissible ℱ c β) : β ≤ familyChromaticProfile ℱ c := by
  refine le_csInf (nonempty_familyColorableAtAdmissibleSet ℱ c) fun α ⟨_, hα⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  exact h (hα.mono hlt.le)

/-- Lower-bound criterion for `familyChromaticProfile ℱ c` from non-admissibility on `[0, β)`. -/
theorem le_familyChromaticProfile_of_forall_lt {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {c : ℕ} {β : ℝ} (h : ∀ α : ℝ, 0 ≤ α → α < β → ¬ IsFamilyColorableAtAdmissible ℱ c α) :
    β ≤ familyChromaticProfile ℱ c := by
  refine le_csInf (nonempty_familyColorableAtAdmissibleSet ℱ c) fun α ⟨hα0, hα⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  exact h α hα0 hlt hα

/-- Infinitely-many-orders witness refuting `IsFamilyColorableAtAdmissible ℱ c α`. -/
theorem not_isFamilyColorableAtAdmissible_of_frequently
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {c : ℕ} {α : ℝ}
    (h : ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      FamilyFree ℱ G ∧ α * (n : ℝ) ≤ (G.minDegree : ℝ) ∧ ¬ G.Colorable c) :
    ¬ IsFamilyColorableAtAdmissible ℱ c α := by
  rintro ⟨n₀, hn₀⟩
  obtain ⟨n, hn, G, _, hfree, hdeg, hncol⟩ := h n₀
  exact hncol (hn₀ n hn G hfree hdeg)

/-- Lower-bound witness criterion for `familyChromaticProfile ℱ c` from `ℱ`-free non-`c`-colorable
constructions at arbitrarily large orders for every `α ∈ [0, β)`. -/
theorem le_familyChromaticProfile_of_frequently_not_colorable
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {c : ℕ} {β : ℝ}
    (h : ∀ α : ℝ, 0 ≤ α → α < β → ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        FamilyFree ℱ G ∧ α * (n : ℝ) ≤ (G.minDegree : ℝ) ∧ ¬ G.Colorable c) :
    β ≤ familyChromaticProfile ℱ c :=
  le_familyChromaticProfile_of_forall_lt fun α hα0 hlt ↦
    not_isFamilyColorableAtAdmissible_of_frequently (h α hα0 hlt)

/-- A real parameter `α` is *family-chromatically admissible* for a family `ℱ` of finite graphs
if there exists `C : ℕ` such that every `ℱ`-free graph `G` on `Fin n` with
`(G.minDegree : ℝ) ≥ α * n` is `C`-colorable. -/
def IsFamilyChromaticAdmissible (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (α : ℝ) : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    FamilyFree ℱ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable C

/-- Definitional unfolding of `SimpleGraph.IsFamilyChromaticAdmissible`. -/
theorem isFamilyChromaticAdmissible_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (α : ℝ) :
    IsFamilyChromaticAdmissible ℱ α =
      (∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        FamilyFree ℱ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable C) := by
  rfl

@[simp, grind =]
theorem isFamilyChromaticAdmissible_iff {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {α : ℝ} :
    IsFamilyChromaticAdmissible ℱ α ↔
      ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        FamilyFree ℱ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable C :=
  Iff.rfl

/-- Equivalence of `IsFamilyChromaticAdmissible` with `chromaticNumber ≤ C`. -/
theorem isFamilyChromaticAdmissible_iff_chromaticNumber
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {α : ℝ} :
    IsFamilyChromaticAdmissible ℱ α ↔
      ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        FamilyFree ℱ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.chromaticNumber ≤ C := by
  simp_rw [isFamilyChromaticAdmissible_iff, chromaticNumber_le_iff_colorable]

/-- Singleton equivalence between `IsFamilyChromaticAdmissible {⟨m, H⟩}` and
`IsChromaticAdmissible H`. -/
theorem isFamilyChromaticAdmissible_singleton {m : ℕ} {H : SimpleGraph (Fin m)} {α : ℝ} :
    IsFamilyChromaticAdmissible {⟨m, H⟩} α ↔ IsChromaticAdmissible H α := by
  simp_rw [isFamilyChromaticAdmissible_iff, isChromaticAdmissible_iff, familyFree_singleton]

/-- Upward monotonicity of `IsFamilyChromaticAdmissible` in `α`. -/
theorem IsFamilyChromaticAdmissible.mono {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {α β : ℝ}
    (hle : α ≤ β) (hα : IsFamilyChromaticAdmissible ℱ α) : IsFamilyChromaticAdmissible ℱ β := by
  obtain ⟨C, hC⟩ := hα
  exact ⟨C, fun n G _ hfree hdeg ↦
    hC n G hfree ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- Family-inclusion monotonicity of `IsFamilyChromaticAdmissible`. -/
theorem IsFamilyChromaticAdmissible.mono_family {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {α : ℝ} (hsub : ℱ₁ ⊆ ℱ₂) (h : IsFamilyChromaticAdmissible ℱ₁ α) :
    IsFamilyChromaticAdmissible ℱ₂ α := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun n G _ hfree hdeg ↦ hC n G (familyFree_anti hsub hfree) hdeg⟩

/-- `α = 1` is family-chromatically admissible for every family `ℱ`. -/
theorem isFamilyChromaticAdmissible_one (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    IsFamilyChromaticAdmissible ℱ 1 :=
  ⟨1, fun _ G _ _ hdeg ↦ by
    obtain rfl := eq_zero_of_minDegree_ge_one_mul G hdeg; exact Colorable.of_isEmpty 1⟩

/-- Every family-`c`-colorably admissible parameter is family-chromatically admissible. -/
theorem IsFamilyColorableAtAdmissible.isFamilyChromaticAdmissible
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {c : ℕ} {α : ℝ}
    (h : IsFamilyColorableAtAdmissible ℱ c α) : IsFamilyChromaticAdmissible ℱ α := by
  obtain ⟨n₀, hn₀⟩ := h
  refine ⟨max c n₀, fun n G _ hfree hdeg ↦ ?_⟩
  by_cases hn : n₀ ≤ n
  · exact (hn₀ n hn G hfree hdeg).mono (le_max_left c n₀)
  · have hcol : G.Colorable n := by simpa using G.colorable_of_fintype
    exact hcol.mono ((Nat.le_of_lt_succ (by omega : n < n₀ + 1)).trans (le_max_right c n₀))

/-- Exact equivalence between `IsFamilyChromaticAdmissible` and existence of `c : ℕ` with
`IsFamilyColorableAtAdmissible`. -/
theorem isFamilyChromaticAdmissible_iff_exists_isFamilyColorableAtAdmissible
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {α : ℝ} :
    IsFamilyChromaticAdmissible ℱ α ↔ ∃ c : ℕ, IsFamilyColorableAtAdmissible ℱ c α := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, 0, fun n _ G _ hfree hdeg ↦ hC n G hfree hdeg⟩,
    fun ⟨_, hc⟩ ↦ hc.isFamilyChromaticAdmissible⟩

/-- Every family-homomorphically admissible parameter is family-chromatically admissible. -/
theorem IsFamilyHomAdmissible.isFamilyChromaticAdmissible
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {α : ℝ} (h : IsFamilyHomAdmissible ℱ α) :
    IsFamilyChromaticAdmissible ℱ α := by
  rw [isFamilyHomAdmissible_iff] at h
  obtain ⟨m, Γ, _, hm⟩ := h
  refine ⟨m, fun n G _ hfree hdeg ↦ ?_⟩
  obtain ⟨φ⟩ := hm n G hfree hdeg
  exact ⟨Γ.selfColoring.comap φ⟩

/-- The *family chromatic threshold* `δ_χ(ℱ)` of a family `ℱ` of finite graphs. -/
noncomputable def familyChromaticThreshold (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsFamilyChromaticAdmissible ℱ α}

/-- Definitional unfolding of `SimpleGraph.familyChromaticThreshold`. -/
theorem familyChromaticThreshold_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyChromaticThreshold ℱ = sInf {α : ℝ | 0 ≤ α ∧ IsFamilyChromaticAdmissible ℱ α} := by
  rfl

/-- The admissible set for `familyChromaticThreshold ℱ` is bounded below by `0`. -/
theorem bddBelow_familyChromaticAdmissibleSet (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    BddBelow {α : ℝ | 0 ≤ α ∧ IsFamilyChromaticAdmissible ℱ α} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- The admissible set for `familyChromaticThreshold ℱ` is nonempty (contains `1`). -/
theorem nonempty_familyChromaticAdmissibleSet (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    {α : ℝ | 0 ≤ α ∧ IsFamilyChromaticAdmissible ℱ α}.Nonempty :=
  ⟨1, zero_le_one, isFamilyChromaticAdmissible_one ℱ⟩

/-- Nonnegativity `0 ≤ familyChromaticThreshold ℱ`. -/
theorem familyChromaticThreshold_nonneg (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    0 ≤ familyChromaticThreshold ℱ :=
  sInf_nonneg_of_mem_nonneg _

/-- Upper bound `familyChromaticThreshold ℱ ≤ 1`. -/
theorem familyChromaticThreshold_le_one (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyChromaticThreshold ℱ ≤ 1 :=
  csInf_le (bddBelow_familyChromaticAdmissibleSet ℱ)
    ⟨zero_le_one, isFamilyChromaticAdmissible_one ℱ⟩

/-- Singleton identity: `familyChromaticThreshold {⟨m, H⟩} = chromaticThreshold H`. -/
@[simp]
theorem familyChromaticThreshold_singleton (m : ℕ) (H : SimpleGraph (Fin m)) :
    familyChromaticThreshold {⟨m, H⟩} = chromaticThreshold H := by
  simp_rw [familyChromaticThreshold_def, chromaticThreshold_def,
    isFamilyChromaticAdmissible_singleton]

/-- Family-inclusion antitonicity of `familyChromaticThreshold`: `ℱ₁ ⊆ ℱ₂ → δ_χ(ℱ₂) ≤ δ_χ(ℱ₁)`. -/
theorem familyChromaticThreshold_anti {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hsub : ℱ₁ ⊆ ℱ₂) : familyChromaticThreshold ℱ₂ ≤ familyChromaticThreshold ℱ₁ :=
  csInf_le_csInf (bddBelow_familyChromaticAdmissibleSet ℱ₂)
    (nonempty_familyChromaticAdmissibleSet ℱ₁) fun _ ⟨h0, h⟩ ↦ ⟨h0, h.mono_family hsub⟩

/-- Universal inequality `δ_χ(ℱ) ≤ δ_χ(ℱ, c)` for every family `ℱ` and every color bound `c`. -/
theorem familyChromaticThreshold_le_familyChromaticProfile
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (c : ℕ) :
    familyChromaticThreshold ℱ ≤ familyChromaticProfile ℱ c :=
  csInf_le_csInf (bddBelow_familyChromaticAdmissibleSet ℱ)
    (nonempty_familyColorableAtAdmissibleSet ℱ c) fun _ ⟨h0, h⟩ ↦
      ⟨h0, h.isFamilyChromaticAdmissible⟩

/-- Exact infimum identity `δ_χ(ℱ) = ⨅ c : ℕ, δ_χ(ℱ, c)` for every family `ℱ` of finite graphs. -/
theorem familyChromaticThreshold_eq_iInf_familyChromaticProfile
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyChromaticThreshold ℱ = ⨅ c : ℕ, familyChromaticProfile ℱ c := by
  apply le_antisymm
  · exact le_ciInf (familyChromaticThreshold_le_familyChromaticProfile ℱ)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt :
        sInf {α : ℝ | 0 ≤ α ∧ IsFamilyChromaticAdmissible ℱ α} <
          familyChromaticThreshold ℱ + ε := by
      rw [← familyChromaticThreshold_def]; linarith
    obtain ⟨α, ⟨hα0, hα⟩, hαlt⟩ :=
      exists_lt_of_csInf_lt (nonempty_familyChromaticAdmissibleSet ℱ) hlt
    obtain ⟨c, hc⟩ := isFamilyChromaticAdmissible_iff_exists_isFamilyColorableAtAdmissible.mp hα
    have hbdd : BddBelow (Set.range (familyChromaticProfile ℱ)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact familyChromaticProfile_nonneg ℱ k
    have hle : familyChromaticProfile ℱ c ≤ α :=
      csInf_le (bddBelow_familyColorableAtAdmissibleSet ℱ c) ⟨hα0, hc⟩
    exact (ciInf_le hbdd c).trans (hle.trans hαlt.le)

/-- Universal inequality `δ_χ(ℱ) ≤ δ_hom(ℱ)` between the family chromatic threshold and the
family homomorphism threshold, valid unconditionally for every family `ℱ`. -/
theorem familyChromaticThreshold_le_familyHomThreshold
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyChromaticThreshold ℱ ≤ familyHomThreshold ℱ := by
  by_cases hℱ : ∀ H ∈ ℱ, 0 < H.1
  · rw [familyChromaticThreshold_def, familyHomThreshold_def]
    exact csInf_le_csInf (bddBelow_familyChromaticAdmissibleSet ℱ)
      ⟨1, zero_le_one, isFamilyHomAdmissible_one hℱ⟩ fun _ ⟨h0, h⟩ ↦
        ⟨h0, h.isFamilyChromaticAdmissible⟩
  · push Not at hℱ
    obtain ⟨⟨k, H⟩, hH, hk0⟩ := hℱ
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk0
    have hadm0 : IsFamilyChromaticAdmissible ℱ 0 :=
      ⟨0, fun _ G _ hfree _ ↦ by
        rw [familyFree_iff] at hfree
        exact (hfree ⟨0, H⟩ hH ⟨⟨⟨Fin.elim0, fun {x} ↦ Fin.elim0 x⟩,
          fun x ↦ Fin.elim0 x⟩⟩).elim⟩
    have hzero : familyChromaticThreshold ℱ ≤ 0 :=
      csInf_le (bddBelow_familyChromaticAdmissibleSet ℱ) ⟨le_rfl, hadm0⟩
    exact hzero.trans (familyHomThreshold_nonneg ℱ)

end FamilyProfile

/-! ### 3. Family Chromatic Number and Erdős–Stone–Simonovits Sub-Chromatic Profile -/

section ErdosStoneSimonovitsProfile

variable {W : Type*}

/-- The *family chromatic number* `χ(ℱ) = ⨅ H ∈ ℱ, χ(H)` in `ℕ∞` (with `χ(∅) = ⊤`). -/
noncomputable def familyChromaticNumber (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℕ∞ :=
  ⨅ H ∈ ℱ, H.2.chromaticNumber

/-- Definitional unfolding of `SimpleGraph.familyChromaticNumber`. -/
theorem familyChromaticNumber_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyChromaticNumber ℱ = ⨅ H ∈ ℱ, H.2.chromaticNumber := by
  rfl

@[simp]
theorem familyChromaticNumber_empty : familyChromaticNumber ∅ = ⊤ := by
  simp [familyChromaticNumber_def]

@[simp]
theorem familyChromaticNumber_singleton (m : ℕ) (H : SimpleGraph (Fin m)) :
    familyChromaticNumber {⟨m, H⟩} = H.chromaticNumber := by
  simp [familyChromaticNumber_def]

/-- Family-inclusion antitonicity of `familyChromaticNumber`: `ℱ₁ ⊆ ℱ₂ → χ(ℱ₂) ≤ χ(ℱ₁)`. -/
theorem familyChromaticNumber_anti {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hsub : ℱ₁ ⊆ ℱ₂) : familyChromaticNumber ℱ₂ ≤ familyChromaticNumber ℱ₁ :=
  biInf_mono hsub

/-- Every member `H ∈ ℱ` satisfies `familyChromaticNumber ℱ ≤ H.2.chromaticNumber`. -/
theorem familyChromaticNumber_le_of_mem {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {H : Σ m : ℕ, SimpleGraph (Fin m)} (hH : H ∈ ℱ) :
    familyChromaticNumber ℱ ≤ H.2.chromaticNumber :=
  biInf_le (fun P : Σ m : ℕ, SimpleGraph (Fin m) ↦ P.2.chromaticNumber) hH

/-- If `familyChromaticNumber ℱ ≤ (k : ℕ)`, some member `H ∈ ℱ` satisfies
`H.2.chromaticNumber ≤ (k : ℕ)`. -/
theorem exists_mem_chromaticNumber_le_of_familyChromaticNumber_le_coe
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hχ : familyChromaticNumber ℱ ≤ (k : ℕ)) :
    ∃ H ∈ ℱ, H.2.chromaticNumber ≤ (k : ℕ) := by
  by_contra h
  push Not at h
  have hle : ((k : ℕ∞) + 1) ≤ familyChromaticNumber ℱ := by
    rw [familyChromaticNumber_def]
    exact le_iInf₂ fun H hH ↦ (ENat.add_one_le_iff (ENat.natCast_ne_top k)).mpr (h H hH)
  have hlt : ¬ (((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ)) := by norm_cast; omega
  exact hlt (by simpa using hle.trans hχ)

/-- Attainment of finite `familyChromaticNumber`: if `familyChromaticNumber ℱ = (k : ℕ)`, then
there exists `H ∈ ℱ` with `H.2.chromaticNumber = (k : ℕ)`. -/
theorem exists_mem_chromaticNumber_eq_of_familyChromaticNumber_eq_coe
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hχ : familyChromaticNumber ℱ = (k : ℕ)) :
    ∃ H ∈ ℱ, H.2.chromaticNumber = (k : ℕ) := by
  obtain ⟨H, hH, hle⟩ := exists_mem_chromaticNumber_le_of_familyChromaticNumber_le_coe hχ.le
  exact ⟨H, hH, le_antisymm hle (hχ ▸ familyChromaticNumber_le_of_mem hH)⟩

/-- Erdős–Stone–Simonovits admissibility: for any finite `(r + 1)`-colorable graph `H`, every
color bound `c : ℕ`, and every `ε > 0`, `1 - 1 / r + ε` is `c`-colorably admissible for `H`
(vacuously for sufficiently large orders, since every dense graph contains `H`). -/
theorem isColorableAtAdmissible_one_sub_inv_add_of_colorable [Finite W] {H : SimpleGraph W}
    {r : ℕ} (hcol : H.Colorable (r + 1)) (c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsColorableAtAdmissible H c (1 - 1 / (r : ℝ) + ε) := by
  cases nonempty_fintype W
  obtain ⟨col⟩ := hcol
  have hsub : H ⊑ completeEquipartiteGraph (r + 1) (Fintype.card W) :=
    isContained_completeEquipartiteGraph_of_colorable col (Fintype.card W) fun i ↦ by
      classical
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (eventually_completeEquipartiteGraph_isContained_of_minDegree hε r (Fintype.card W))
  exact ⟨n₀, fun n hn G _ hfree hdeg ↦ (hfree (hsub.trans (hn₀ n hn hdeg))).elim⟩

private lemma nonneg_one_sub_inv_of_one_le {r : ℕ} (hr : 1 ≤ r) : 0 ≤ 1 - 1 / (r : ℝ) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hle : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hrR (by positivity)
  linarith

/-- Erdős–Stone–Simonovits upper bound on `chromaticProfile`: for every finite graph `H` with
`H.chromaticNumber ≤ r + 1` (`1 ≤ r`) and every `c : ℕ`, `δ_χ(H, c) ≤ 1 - 1 / r`. -/
theorem chromaticProfile_le_one_sub_inv [Finite W] {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber ≤ (r + 1 : ℕ)) (c : ℕ) :
    chromaticProfile H c ≤ 1 - 1 / (r : ℝ) :=
  chromaticProfile_le_of_forall_pos_add (nonneg_one_sub_inv_of_one_le hr) fun _ hε ↦
    isColorableAtAdmissible_one_sub_inv_add_of_colorable
      (chromaticNumber_le_iff_colorable.mp hχ) c hε

/-- Erdős–Stone–Simonovits upper bound on `chromaticThreshold`: for every finite graph `H` with
`H.chromaticNumber ≤ r + 1` (`1 ≤ r`), `δ_χ(H) ≤ 1 - 1 / r`. -/
theorem chromaticThreshold_le_one_sub_inv [Finite W] {H : SimpleGraph W} {r : ℕ} (hr : 1 ≤ r)
    (hχ : H.chromaticNumber ≤ (r + 1 : ℕ)) :
    chromaticThreshold H ≤ 1 - 1 / (r : ℝ) :=
  (chromaticThreshold_le_chromaticProfile H 0).trans (chromaticProfile_le_one_sub_inv hr hχ 0)

/-- Erdős–Stone–Simonovits upper bound on `familyChromaticProfile`: if `1 ≤ r` and
`familyChromaticNumber ℱ ≤ r + 1`, then `δ_χ(ℱ, c) ≤ 1 - 1 / r` for every `c : ℕ`. -/
theorem familyChromaticProfile_le_one_sub_inv {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {r : ℕ}
    (hr : 1 ≤ r) (hχ : familyChromaticNumber ℱ ≤ (r + 1 : ℕ)) (c : ℕ) :
    familyChromaticProfile ℱ c ≤ 1 - 1 / (r : ℝ) := by
  obtain ⟨⟨m, H⟩, hH, hHχ⟩ := exists_mem_chromaticNumber_le_of_familyChromaticNumber_le_coe hχ
  exact (familyChromaticProfile_le_chromaticProfile_of_mem hH c).trans
    (chromaticProfile_le_one_sub_inv hr hHχ c)

/-- Erdős–Stone–Simonovits upper bound on `familyChromaticThreshold`: if `1 ≤ r` and
`familyChromaticNumber ℱ ≤ r + 1`, then `δ_χ(ℱ) ≤ 1 - 1 / r`. -/
theorem familyChromaticThreshold_le_one_sub_inv {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {r : ℕ}
    (hr : 1 ≤ r) (hχ : familyChromaticNumber ℱ ≤ (r + 1 : ℕ)) :
    familyChromaticThreshold ℱ ≤ 1 - 1 / (r : ℝ) :=
  (familyChromaticThreshold_le_familyChromaticProfile ℱ 0).trans
    (familyChromaticProfile_le_one_sub_inv hr hχ 0)

private lemma minDegree_turanGraph_mul {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (turanGraph (r * t) r).minDegree = (r - 1) * t := by
  have _ : Nonempty (Fin r × Fin t) := ⟨(⟨0, hr⟩, ⟨0, ht⟩)⟩
  have hreg : (completeEquipartiteGraph r t).IsRegularOfDegree ((r - 1) * t) :=
    degree_completeEquipartiteGraph
  rw [← completeEquipartiteGraph.turanGraph.minDegree_eq, hreg.minDegree_eq]

private lemma one_sub_inv_mul_eq_minDegree_turanGraph {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (1 - 1 / (r : ℝ)) * ((r * t : ℕ) : ℝ) = ((turanGraph (r * t) r).minDegree : ℝ) := by
  rw [minDegree_turanGraph_mul hr ht, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr]
  push_cast
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  field_simp [hr0]

private lemma not_colorable_turanGraph_mul_of_lt {r t c : ℕ} (ht : 1 ≤ t) (hc : c < r) :
    ¬ (turanGraph (r * t) r).Colorable c := by
  intro hcol
  let f : Fin r → Fin (r * t) :=
      fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right r ht)⟩
  have hpair : Pairwise fun i j : Fin r ↦ (turanGraph (r * t) r).Adj (f i) (f j) := by
    intro i j hij
    rw [turanGraph_adj]
    simp only [f, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
    exact Fin.val_ne_of_ne hij
  have hle := hcol.card_le_of_pairwise_adj f hpair
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

private lemma free_turanGraph_of_chromaticNumber_ge {U : Type*} {F : SimpleGraph U} {n r : ℕ}
    (hr : 1 ≤ r) (hχ : ((r + 1 : ℕ) : ℕ∞) ≤ F.chromaticNumber) :
    F.Free (turanGraph n r) := by
  have _ : NeZero r := ⟨by omega⟩
  rintro ⟨φ⟩
  have hcol : F.Colorable r := (Colorable.turanGraph n r).of_hom φ.toHom
  have hle : F.chromaticNumber ≤ (r : ℕ) := hcol.chromaticNumber_le
  have hlt : ¬ (((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ)) := by norm_cast; omega
  exact hlt (hχ.trans hle)

/-- Turán-graph non-admissibility: when `c < r` and `r + 1 ≤ H.chromaticNumber`, balanced Turán
graphs `T(r t, r)` refute `c`-colorable admissibility at `1 - 1 / r` itself. -/
theorem not_isColorableAtAdmissible_one_sub_inv {H : SimpleGraph W} {r c : ℕ} (hc : c < r)
    (hχ : ((r + 1 : ℕ) : ℕ∞) ≤ H.chromaticNumber) :
    ¬ IsColorableAtAdmissible H c (1 - 1 / (r : ℝ)) := by
  have hr : 1 ≤ r := by omega
  refine not_isColorableAtAdmissible_of_frequently fun n₀ ↦ ?_
  let t := n₀ + 1
  have ht : 1 ≤ t := by omega
  refine ⟨r * t, le_trans (by omega : n₀ ≤ t) (Nat.le_mul_of_pos_left t hr),
    turanGraph (r * t) r, inferInstance, free_turanGraph_of_chromaticNumber_ge hr hχ,
    (one_sub_inv_mul_eq_minDegree_turanGraph hr ht).le,
    not_colorable_turanGraph_mul_of_lt ht hc⟩

/-- Turán-graph lower bound on `chromaticProfile`: if `c < r` and `r + 1 ≤ H.chromaticNumber`,
then `1 - 1 / r ≤ δ_χ(H, c)`. -/
theorem one_sub_inv_le_chromaticProfile {H : SimpleGraph W} {r c : ℕ} (hc : c < r)
    (hχ : ((r + 1 : ℕ) : ℕ∞) ≤ H.chromaticNumber) :
    1 - 1 / (r : ℝ) ≤ chromaticProfile H c :=
  le_chromaticProfile_of_not_isColorableAtAdmissible
    (not_isColorableAtAdmissible_one_sub_inv hc hχ)

/-- Turán-graph non-admissibility for families: when `c < r` and
`r + 1 ≤ familyChromaticNumber ℱ`, balanced Turán graphs refute `IsFamilyColorableAtAdmissible`
at `1 - 1 / r`. -/
theorem not_isFamilyColorableAtAdmissible_one_sub_inv
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {r c : ℕ} (hc : c < r)
    (hχ : ((r + 1 : ℕ) : ℕ∞) ≤ familyChromaticNumber ℱ) :
    ¬ IsFamilyColorableAtAdmissible ℱ c (1 - 1 / (r : ℝ)) := by
  have hr : 1 ≤ r := by omega
  refine not_isFamilyColorableAtAdmissible_of_frequently fun n₀ ↦ ?_
  let t := n₀ + 1
  have ht : 1 ≤ t := by omega
  refine ⟨r * t, le_trans (by omega : n₀ ≤ t) (Nat.le_mul_of_pos_left t hr),
    turanGraph (r * t) r, inferInstance, ?_,
    (one_sub_inv_mul_eq_minDegree_turanGraph hr ht).le,
    not_colorable_turanGraph_mul_of_lt ht hc⟩
  rw [familyFree_iff]
  exact fun F hF ↦
    free_turanGraph_of_chromaticNumber_ge hr (hχ.trans (familyChromaticNumber_le_of_mem hF))

/-- Turán-graph lower bound on `familyChromaticProfile`: if `c < r` and
`r + 1 ≤ familyChromaticNumber ℱ`, then `1 - 1 / r ≤ δ_χ(ℱ, c)`. -/
theorem one_sub_inv_le_familyChromaticProfile {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {r c : ℕ} (hc : c < r) (hχ : ((r + 1 : ℕ) : ℕ∞) ≤ familyChromaticNumber ℱ) :
    1 - 1 / (r : ℝ) ≤ familyChromaticProfile ℱ c :=
  le_familyChromaticProfile_of_not_isFamilyColorableAtAdmissible
    (not_isFamilyColorableAtAdmissible_one_sub_inv hc hχ)

/-- **Erdős–Stone–Simonovits sub-chromatic profile theorem (family form)**: for every family `ℱ`
of finite graphs with `familyChromaticNumber ℱ = r + 1` and every sub-Turán color bound `c < r`,
`δ_χ(ℱ, c) = 1 - 1 / r`. -/
theorem familyChromaticProfile_eq_one_sub_inv_of_lt {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {r c : ℕ} (hc : c < r) (hχ : familyChromaticNumber ℱ = (r + 1 : ℕ)) :
    familyChromaticProfile ℱ c = 1 - 1 / (r : ℝ) :=
  le_antisymm (familyChromaticProfile_le_one_sub_inv (by omega) hχ.le c)
    (one_sub_inv_le_familyChromaticProfile hc hχ.ge)

/-- **Erdős–Stone–Simonovits sub-chromatic profile theorem (single-graph form)**: for every
finite graph `H` with `H.chromaticNumber = r + 1` and every color bound `c < r`,
`δ_χ(H, c) = 1 - 1 / r`. -/
theorem chromaticProfile_eq_one_sub_inv_of_lt [Finite W] {H : SimpleGraph W} {r c : ℕ}
    (hc : c < r) (hχ : H.chromaticNumber = (r + 1 : ℕ)) :
    chromaticProfile H c = 1 - 1 / (r : ℝ) :=
  le_antisymm (chromaticProfile_le_one_sub_inv (by omega) hχ.le c)
    (one_sub_inv_le_chromaticProfile hc hχ.ge)

/-- Degenerate vanishing of `chromaticProfile` for finite bipartite (`2`-colorable) graphs:
for every finite `2`-colorable graph `H` and every `c : ℕ`, `δ_χ(H, c) = 0`. -/
theorem chromaticProfile_eq_zero_of_colorable_two [Finite W] {H : SimpleGraph W}
    (hcol : H.Colorable 2) (c : ℕ) : chromaticProfile H c = 0 := by
  have hle := chromaticProfile_le_one_sub_inv (r := 1) le_rfl hcol.chromaticNumber_le c
  norm_num at hle
  exact le_antisymm hle (chromaticProfile_nonneg H c)

/-- Degenerate vanishing of `chromaticThreshold` for finite bipartite (`2`-colorable) graphs:
for every finite `2`-colorable graph `H`, `δ_χ(H) = 0`. -/
theorem chromaticThreshold_eq_zero_of_colorable_two [Finite W] {H : SimpleGraph W}
    (hcol : H.Colorable 2) : chromaticThreshold H = 0 :=
  le_antisymm
    ((chromaticThreshold_le_chromaticProfile H 0).trans
      (chromaticProfile_eq_zero_of_colorable_two hcol 0).le)
    (chromaticThreshold_nonneg H)

/-- Positive non-vacuity witness: for `1 ≤ c`, `0` is `c`-colorably admissible for `K_2`
(`⊤ : SimpleGraph (Fin 2)`), since every `K_2`-free graph is empty and hence `1`-colorable. -/
theorem isColorableAtAdmissible_zero_top_fin_two {c : ℕ} (hc : 1 ≤ c) :
    IsColorableAtAdmissible (⊤ : SimpleGraph (Fin 2)) c 0 :=
  ⟨0, fun _ _ G _ hfree _ ↦ by
    obtain rfl := eq_bot_of_top_fin_two_free hfree
    exact (colorable_one_iff.mpr rfl).mono hc⟩

/-- Sharpness witness for infimum attainment: `0` is not `0`-colorably admissible for `K_2`,
even though `δ_χ(K_2, 0) = 0`, because nonempty edgeless graphs `(⊥ : SimpleGraph (Fin n))` are
`K_2`-free with minimum degree `0` and not `0`-colorable. -/
theorem not_isColorableAtAdmissible_zero_top_fin_two_zero :
    ¬ IsColorableAtAdmissible (⊤ : SimpleGraph (Fin 2)) 0 0 := by
  refine not_isColorableAtAdmissible_of_frequently fun n₀ ↦ ?_
  refine ⟨n₀ + 1, Nat.le_succ n₀, ⊥, inferInstance, ?_, by simp, ?_⟩
  · rintro ⟨φ⟩
    exact φ.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
  · rw [colorable_zero_iff]
    exact not_isEmpty_of_nonempty (Fin (n₀ + 1))

/-- Exact chromatic profile of `K_2`: `chromaticProfile (⊤ : SimpleGraph (Fin 2)) c = 0` for all
`c : ℕ`. -/
@[simp]
theorem chromaticProfile_top_fin_two (c : ℕ) :
    chromaticProfile (⊤ : SimpleGraph (Fin 2)) c = 0 :=
  chromaticProfile_eq_zero_of_colorable_two
    (by simpa using (⊤ : SimpleGraph (Fin 2)).colorable_of_fintype) c

/-- Sub-chromatic profile of cliques `K_{r+1}`: for `c < r`,
`chromaticProfile (⊤ : SimpleGraph (Fin (r + 1))) c = 1 - 1 / r`. -/
theorem chromaticProfile_top_fin_of_lt {r c : ℕ} (hc : c < r) :
    chromaticProfile (⊤ : SimpleGraph (Fin (r + 1))) c = 1 - 1 / (r : ℝ) := by
  refine chromaticProfile_eq_one_sub_inv_of_lt hc ?_
  rw [chromaticNumber_top, Fintype.card_fin]

/-- Non-attainment witness at `K_3` and `c = 1`: `1 / 2` is not `1`-colorably admissible for
`K_3` (witnessed by balanced complete bipartite graphs `K_{t, t}`). -/
theorem not_isColorableAtAdmissible_top_fin_three_one_half :
    ¬ IsColorableAtAdmissible (⊤ : SimpleGraph (Fin 3)) 1 (1 / 2) := by
  rw [show (1 / 2 : ℝ) = 1 - 1 / (2 : ℝ) by norm_num]
  refine not_isColorableAtAdmissible_one_sub_inv (r := 2) (c := 1) (by omega) ?_
  rw [chromaticNumber_top, Fintype.card_fin]

/-- Exact evaluation `δ_χ(K_3, 1) = 1 / 2`. -/
@[simp]
theorem chromaticProfile_top_fin_three_one :
    chromaticProfile (⊤ : SimpleGraph (Fin 3)) 1 = 1 / 2 := by
  rw [chromaticProfile_top_fin_of_lt (r := 2) (c := 1) (by omega)]
  norm_num

/-- Exact family chromatic number of the odd-cycle family `oddCycleFamily m` for `3 ≤ m`:
every odd cycle of length at least `3` has chromatic number `3`. -/
theorem familyChromaticNumber_oddCycleFamily {m : ℕ} (hm : 3 ≤ m) :
    familyChromaticNumber (oddCycleFamily m) = 3 := by
  apply le_antisymm
  · have hmem : (⟨3, cycleGraph 3⟩ : Σ n : ℕ, SimpleGraph (Fin n)) ∈ oddCycleFamily m :=
      mem_oddCycleFamily_iff.mpr ⟨1, le_rfl, hm, rfl⟩
    have hchi3 : (cycleGraph 3).chromaticNumber = 3 :=
      chromaticNumber_cycleGraph_of_odd 3 (by omega) ⟨1, rfl⟩
    exact (familyChromaticNumber_le_of_mem hmem).trans_eq hchi3
  · rw [familyChromaticNumber_def]
    refine le_iInf₂ fun P hP ↦ ?_
    obtain ⟨j, hj, _, rfl⟩ := mem_oddCycleFamily_iff.mp hP
    exact (chromaticNumber_cycleGraph_of_odd (2 * j + 1) (by omega) ⟨j, rfl⟩).ge

/-- Exact evaluation `δ_χ(oddCycleFamily m, 1) = 1 / 2` for `3 ≤ m`. -/
theorem familyChromaticProfile_oddCycleFamily_one {m : ℕ} (hm : 3 ≤ m) :
    familyChromaticProfile (oddCycleFamily m) 1 = 1 / 2 := by
  rw [familyChromaticProfile_eq_one_sub_inv_of_lt (ℱ := oddCycleFamily m) (r := 2) (c := 1)
    (by omega) (by simpa using familyChromaticNumber_oddCycleFamily hm)]
  norm_num

end ErdosStoneSimonovitsProfile

end SimpleGraph
