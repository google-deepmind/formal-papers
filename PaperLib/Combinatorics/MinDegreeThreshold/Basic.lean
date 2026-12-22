module

public import PaperLib.Combinatorics.MinDegreeThreshold.NeighborhoodVC
public import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# Minimum-Degree Thresholds Beyond Bounded Colourability: Canonical Thresholds and Inequalities

This module defines the nine canonical minimum-degree threshold parameters for `H`-free graphs and
proves their universal (under standard Lean axioms) inequalities, monotonicity laws, diagonal
identities, threshold
spectra, accumulation-point equivalence, exact `K_2` evaluations, and Andrásfai-graph lower-bound
witnesses.

## Main declarations

- `SimpleGraph.IsChromaticAdmissible`, `SimpleGraph.chromaticThreshold` (`δ_χ(H)`), and
  `SimpleGraph.isChromaticAdmissible_iff_chromaticNumber`.
- `SimpleGraph.IsHomAdmissible`, `SimpleGraph.homThreshold` (`δ_hom(H)`), and
  `SimpleGraph.homThreshold_eq_sInf_pos` (`sInf {α ≥ 0 | ...} = sInf {α > 0 | ...}`).
- `SimpleGraph.IsFamilyHomAdmissible`, `SimpleGraph.familyHomThreshold` (`δ_hom(ℱ)`).
- `SimpleGraph.IsAsymHomAdmissible`, `SimpleGraph.asymHomThreshold` (`δ_hom(ℱ₁; ℱ₂)`).
- `SimpleGraph.IsVCChromaticAdmissible`, `SimpleGraph.vcChromaticThreshold` (`δ_χ^VC(H)`).
- `SimpleGraph.IsVCHomAdmissible`, `SimpleGraph.vcHomThreshold` (`δ_hom^VC(H)`).
- `SimpleGraph.IsVCAsymHomAdmissible`, `SimpleGraph.vcAsymHomThreshold` (`δ_hom^VC(ℱ₁; ℱ₂)`).
- `SimpleGraph.IsVCAdmissible`, `SimpleGraph.vcThreshold` (`δ_VC(H)`).
- `SimpleGraph.IsBlowupAdmissible`, `SimpleGraph.blowupThreshold` (`δ_B(H)`).
- Universal inequalities (`chromaticThreshold_le_homThreshold`,
  `homThreshold_le_blowupThreshold`, `vcThreshold_le_blowupThreshold`,
  `vcChromaticThreshold_le_chromaticThreshold`, `vcHomThreshold_le_homThreshold`,
  `vcChromaticThreshold_le_vcHomThreshold`,
  `chromaticThreshold_le_max_vcThreshold_vcChromaticThreshold`,
  `homThreshold_le_max_vcThreshold_vcHomThreshold`), subgraph monotonicity
  (`chromaticThreshold_mono`, `vcChromaticThreshold_mono`), diagonal identities
  (`familyHomThreshold_singleton`, `asymHomThreshold_self`, `vcAsymHomThreshold_singleton_self`,
  `vcAsymHomThreshold_anti_right`), spectra (`thresholdSpectrum`, `thresholdSpectrumAt`,
  `IsSpectrumAccumPoint`, `isSpectrumAccumPoint_iff_accPt`), exact `K_2` evaluations, and
  Andrásfai-graph witnesses (`not_isBlowupAdmissible_top_fin_three_one_third`,
  `one_third_le_blowupThreshold_top_fin_three`).

## References

* Maya Sankar, *Homotopy and the Homomorphism Threshold of Odd Cycles*, arXiv:2206.07525 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Canonical Minimum-Degree Threshold Definitions -/

section ThresholdDefs

variable {W W' : Type*}

private lemma not_minDegree_ge_one_mul {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : (1 : ℝ) * (n : ℝ) ≤ (G.minDegree : ℝ)) : n = 0 := by
  by_contra hn
  have _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hlt : (G.minDegree : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by simpa using G.minDegree_lt_card)
  linarith

private lemma free_bot_fin_zero {U : Type*} (H : SimpleGraph U) (hH : Nonempty U) :
    H.Free (⊥ : SimpleGraph (Fin 0)) := by
  obtain ⟨w⟩ := hH; exact fun ⟨φ⟩ ↦ Fin.elim0 (φ w)

private lemma not_free_of_isEmpty {U V : Type*} [IsEmpty U] (H : SimpleGraph U)
    (G : SimpleGraph V) : ¬ H.Free G :=
  fun h ↦ h ⟨⟨⟨isEmptyElim, fun {x} ↦ isEmptyElim x⟩, fun x ↦ isEmptyElim x⟩⟩

private lemma sInf_nonneg_of_ge_zero (P : ℝ → Prop) : 0 ≤ sInf {α : ℝ | 0 ≤ α ∧ P α} := by
  by_cases hne : {α : ℝ | 0 ≤ α ∧ P α}.Nonempty
  · exact le_csInf hne fun _ h ↦ h.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- A real parameter `α` is *chromatically admissible* for `H` if there exists `C : ℕ` such that
every finite `H`-free graph `G` on `Fin n` with `(G.minDegree : ℝ) ≥ α * n` is `C`-colorable. -/
def IsChromaticAdmissible (H : SimpleGraph W) (α : ℝ) : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable C

/-- Definitional unfolding of `SimpleGraph.IsChromaticAdmissible`. -/
theorem isChromaticAdmissible_def (H : SimpleGraph W) (α : ℝ) :
    IsChromaticAdmissible H α =
      (∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable C) :=
  rfl

@[simp, grind =]
theorem isChromaticAdmissible_iff {H : SimpleGraph W} {α : ℝ} :
    IsChromaticAdmissible H α ↔
      ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable C :=
  Iff.rfl

/-- Equivalence of `IsChromaticAdmissible` with the `chromaticNumber ≤ C` formulation. -/
theorem isChromaticAdmissible_iff_chromaticNumber {H : SimpleGraph W} {α : ℝ} :
    IsChromaticAdmissible H α ↔
      ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.chromaticNumber ≤ C := by
  simp_rw [isChromaticAdmissible_iff, chromaticNumber_le_iff_colorable]

/-- Upward monotonicity of `IsChromaticAdmissible` in `α`. -/
theorem IsChromaticAdmissible.mono {H : SimpleGraph W} {α β : ℝ} (hle : α ≤ β)
    (hα : IsChromaticAdmissible H α) : IsChromaticAdmissible H β := by
  obtain ⟨C, hC⟩ := hα
  exact ⟨C, fun n G _ hfree hdeg ↦
    hC n G hfree ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- `α = 1` is always chromatically admissible for any graph `H`. -/
theorem isChromaticAdmissible_one (H : SimpleGraph W) : IsChromaticAdmissible H 1 :=
  ⟨1, fun _ G _ _ hdeg ↦ by
    obtain rfl := not_minDegree_ge_one_mul G hdeg; exact Colorable.of_isEmpty 1⟩

/-- Isomorphism invariance of `IsChromaticAdmissible` in `H`. -/
theorem isChromaticAdmissible_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H')
    {α : ℝ} : IsChromaticAdmissible H α ↔ IsChromaticAdmissible H' α := by
  simp_rw [isChromaticAdmissible_iff, free_congr_left e]

/-- The *chromatic threshold* `δ_χ(H)` of a simple graph `H`. -/
noncomputable def chromaticThreshold (H : SimpleGraph W) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsChromaticAdmissible H α}

/-- Definitional unfolding of `SimpleGraph.chromaticThreshold`. -/
theorem chromaticThreshold_def (H : SimpleGraph W) :
    chromaticThreshold H = sInf {α : ℝ | 0 ≤ α ∧ IsChromaticAdmissible H α} :=
  rfl

/-- The admissible set for `chromaticThreshold H` is bounded below by `0`. -/
theorem bddBelow_chromaticAdmissibleSet (H : SimpleGraph W) :
    BddBelow {α : ℝ | 0 ≤ α ∧ IsChromaticAdmissible H α} := ⟨0, fun _ h ↦ h.1⟩

/-- The admissible set for `chromaticThreshold H` is nonempty (contains `1`). -/
theorem nonempty_chromaticAdmissibleSet (H : SimpleGraph W) :
    {α : ℝ | 0 ≤ α ∧ IsChromaticAdmissible H α}.Nonempty :=
  ⟨1, zero_le_one, isChromaticAdmissible_one H⟩

/-- Nonnegativity `0 ≤ chromaticThreshold H`. -/
theorem chromaticThreshold_nonneg (H : SimpleGraph W) : 0 ≤ chromaticThreshold H :=
  sInf_nonneg_of_ge_zero _

/-- Upper bound `chromaticThreshold H ≤ 1`. -/
theorem chromaticThreshold_le_one (H : SimpleGraph W) : chromaticThreshold H ≤ 1 :=
  csInf_le (bddBelow_chromaticAdmissibleSet H) ⟨zero_le_one, isChromaticAdmissible_one H⟩

/-- Isomorphism invariance of `chromaticThreshold`. -/
theorem chromaticThreshold_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') :
    chromaticThreshold H = chromaticThreshold H' := by
  simp_rw [chromaticThreshold_def, isChromaticAdmissible_congr e]

/-- A real parameter `α` is *homomorphically admissible* for `H` if there exists a finite `H`-free
graph `F` on `Fin m` such that every finite `H`-free graph `G` on `Fin n` with
`(G.minDegree : ℝ) ≥ α * n` admits a homomorphism `G →g F`. -/
def IsHomAdmissible (H : SimpleGraph W) (α : ℝ) : Prop :=
  ∃ (m : ℕ) (F : SimpleGraph (Fin m)), H.Free F ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g F)

/-- Definitional unfolding of `SimpleGraph.IsHomAdmissible`. -/
theorem isHomAdmissible_def (H : SimpleGraph W) (α : ℝ) :
    IsHomAdmissible H α =
      (∃ (m : ℕ) (F : SimpleGraph (Fin m)), H.Free F ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g F)) :=
  rfl

@[simp, grind =]
theorem isHomAdmissible_iff {H : SimpleGraph W} {α : ℝ} :
    IsHomAdmissible H α ↔
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), H.Free F ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          H.Free G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g F) :=
  Iff.rfl

/-- Upward monotonicity of `IsHomAdmissible` in `α`. -/
theorem IsHomAdmissible.mono {H : SimpleGraph W} {α β : ℝ} (hle : α ≤ β)
    (hα : IsHomAdmissible H α) : IsHomAdmissible H β := by
  obtain ⟨m, F, hF, hm⟩ := hα
  exact ⟨m, F, hF, fun n G _ hfree hdeg ↦
    hm n G hfree ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- `α = 1` is homomorphically admissible for any graph `H` on a nonempty vertex type. -/
theorem isHomAdmissible_one (H : SimpleGraph W) [Nonempty W] : IsHomAdmissible H 1 :=
  ⟨0, ⊥, free_bot_fin_zero H ‹Nonempty W›, fun _ G _ _ hdeg ↦ by
    obtain rfl := not_minDegree_ge_one_mul G hdeg; exact ⟨⟨Fin.elim0, fun {a} ↦ Fin.elim0 a⟩⟩⟩

/-- Isomorphism invariance of `IsHomAdmissible` in `H`. -/
theorem isHomAdmissible_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') {α : ℝ} :
    IsHomAdmissible H α ↔ IsHomAdmissible H' α := by
  simp_rw [isHomAdmissible_iff, free_congr_left e]

/-- The *homomorphism threshold* `δ_hom(H)` of a simple graph `H`. -/
noncomputable def homThreshold (H : SimpleGraph W) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsHomAdmissible H α}

/-- Definitional unfolding of `SimpleGraph.homThreshold`. -/
theorem homThreshold_def (H : SimpleGraph W) :
    homThreshold H = sInf {α : ℝ | 0 ≤ α ∧ IsHomAdmissible H α} :=
  rfl

/-- The admissible set for `homThreshold H` is bounded below by `0`. -/
theorem bddBelow_homAdmissibleSet (H : SimpleGraph W) :
    BddBelow {α : ℝ | 0 ≤ α ∧ IsHomAdmissible H α} := ⟨0, fun _ h ↦ h.1⟩

/-- The admissible set for `homThreshold H` is nonempty when `W` is nonempty. -/
theorem nonempty_homAdmissibleSet (H : SimpleGraph W) [Nonempty W] :
    {α : ℝ | 0 ≤ α ∧ IsHomAdmissible H α}.Nonempty :=
  ⟨1, zero_le_one, isHomAdmissible_one H⟩

/-- Nonnegativity `0 ≤ homThreshold H`. -/
theorem homThreshold_nonneg (H : SimpleGraph W) : 0 ≤ homThreshold H :=
  sInf_nonneg_of_ge_zero _

/-- Upper bound `homThreshold H ≤ 1`. -/
theorem homThreshold_le_one (H : SimpleGraph W) : homThreshold H ≤ 1 := by
  cases isEmpty_or_nonempty W
  · have hemp : {α : ℝ | 0 ≤ α ∧ IsHomAdmissible H α} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, _, F, hF, _⟩ ↦ not_free_of_isEmpty H F hF
    rw [homThreshold_def, hemp, Real.sInf_empty]; exact zero_le_one
  · exact csInf_le (bddBelow_homAdmissibleSet H) ⟨zero_le_one, isHomAdmissible_one H⟩

/-- Isomorphism invariance of `homThreshold`. -/
theorem homThreshold_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') :
    homThreshold H = homThreshold H' := by
  simp_rw [homThreshold_def, isHomAdmissible_congr e]

/-- Equivalence of `homThreshold H` with the strict-positivity infimum `sInf {α > 0 | ...}`:
because `IsHomAdmissible H` is upward-closed in `α`, taking the infimum over `α ≥ 0` or over
`α > 0` yields the exact same real number for every `H`. -/
theorem homThreshold_eq_sInf_pos (H : SimpleGraph W) :
    homThreshold H = sInf {α : ℝ | 0 < α ∧ IsHomAdmissible H α} := by
  let S₀ := {α : ℝ | 0 ≤ α ∧ IsHomAdmissible H α}
  let S₁ := {α : ℝ | 0 < α ∧ IsHomAdmissible H α}
  change sInf S₀ = sInf S₁
  have hsub : S₁ ⊆ S₀ := fun _ h ↦ ⟨h.1.le, h.2⟩
  by_cases hne₀ : S₀.Nonempty
  · have hne₁ : S₁.Nonempty := by
      obtain ⟨α, hα0, hα⟩ := hne₀; exact ⟨α + 1, by linarith, hα.mono (by linarith)⟩
    apply le_antisymm
    · exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ hne₁ hsub
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨α, ⟨hα0, hα⟩, hαlt⟩ := exists_lt_of_csInf_lt hne₀ (lt_add_of_pos_right (sInf S₀) hε)
      rcases eq_or_lt_of_le hα0 with rfl | hpos
      · have hle : sInf S₁ ≤ ε :=
          csInf_le ⟨0, fun (_ : ℝ) (h : _ ∈ S₁) ↦ h.1.le⟩ ⟨hε, hα.mono hε.le⟩
        have hs0 : 0 ≤ sInf S₀ := le_csInf hne₀ fun _ h ↦ h.1
        linarith
      · exact (csInf_le ⟨0, fun (_ : ℝ) (h : _ ∈ S₁) ↦ h.1.le⟩ ⟨hpos, hα⟩).trans hαlt.le
  · have hne₁ : ¬ S₁.Nonempty := fun h ↦ hne₀ (h.mono hsub)
    rw [Set.not_nonempty_iff_eq_empty.mp hne₀, Set.not_nonempty_iff_eq_empty.mp hne₁]

/-- A real parameter `α` is *family-homomorphically admissible* for a family `ℱ` of finite graphs
if there exists a finite `ℱ`-free graph `Γ` on `Fin m` such that every finite `ℱ`-free graph `G`
on `Fin n` with `(G.minDegree : ℝ) ≥ α * n` admits a homomorphism `G →g Γ`. -/
def IsFamilyHomAdmissible (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))) (α : ℝ) : Prop :=
  ∃ (m : ℕ) (Γ : SimpleGraph (Fin m)), FamilyFree ℱ Γ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      FamilyFree ℱ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g Γ)

/-- Definitional unfolding of `SimpleGraph.IsFamilyHomAdmissible`. -/
theorem isFamilyHomAdmissible_def (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))) (α : ℝ) :
    IsFamilyHomAdmissible ℱ α =
      (∃ (m : ℕ) (Γ : SimpleGraph (Fin m)), FamilyFree ℱ Γ ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          FamilyFree ℱ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g Γ)) :=
  rfl

@[simp, grind =]
theorem isFamilyHomAdmissible_iff {ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))} {α : ℝ} :
    IsFamilyHomAdmissible ℱ α ↔
      ∃ (m : ℕ) (Γ : SimpleGraph (Fin m)), FamilyFree ℱ Γ ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          FamilyFree ℱ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g Γ) :=
  Iff.rfl

/-- Upward monotonicity of `IsFamilyHomAdmissible` in `α`. -/
theorem IsFamilyHomAdmissible.mono {ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))} {α β : ℝ}
    (hle : α ≤ β) (hα : IsFamilyHomAdmissible ℱ α) : IsFamilyHomAdmissible ℱ β := by
  obtain ⟨m, Γ, hΓ, hm⟩ := hα
  exact ⟨m, Γ, hΓ, fun n G _ hfree hdeg ↦
    hm n G hfree ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- `α = 1` is family-homomorphically admissible whenever every member of `ℱ` has a vertex. -/
theorem isFamilyHomAdmissible_one {ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))}
    (hℱ : ∀ H ∈ ℱ, 0 < H.1) : IsFamilyHomAdmissible ℱ 1 :=
  ⟨0, ⊥, fun H hH ↦ free_bot_fin_zero H.2 ⟨⟨0, hℱ H hH⟩⟩, fun _ G _ _ hdeg ↦ by
    obtain rfl := not_minDegree_ge_one_mul G hdeg; exact ⟨⟨Fin.elim0, fun {a} ↦ Fin.elim0 a⟩⟩⟩

/-- The *family homomorphism threshold* `δ_hom(ℱ)` of a family `ℱ` of finite graphs. -/
noncomputable def familyHomThreshold (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsFamilyHomAdmissible ℱ α}

/-- Definitional unfolding of `SimpleGraph.familyHomThreshold`. -/
theorem familyHomThreshold_def (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    familyHomThreshold ℱ = sInf {α : ℝ | 0 ≤ α ∧ IsFamilyHomAdmissible ℱ α} :=
  rfl

/-- The admissible set for `familyHomThreshold ℱ` is bounded below by `0`. -/
theorem bddBelow_familyHomAdmissibleSet (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    BddBelow {α : ℝ | 0 ≤ α ∧ IsFamilyHomAdmissible ℱ α} := ⟨0, fun _ h ↦ h.1⟩

/-- Nonnegativity `0 ≤ familyHomThreshold ℱ`. -/
theorem familyHomThreshold_nonneg (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    0 ≤ familyHomThreshold ℱ :=
  sInf_nonneg_of_ge_zero _

/-- Upper bound `familyHomThreshold ℱ ≤ 1`. -/
theorem familyHomThreshold_le_one (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    familyHomThreshold ℱ ≤ 1 := by
  by_cases hℱ : ∀ H ∈ ℱ, 0 < H.1
  · exact csInf_le (bddBelow_familyHomAdmissibleSet ℱ) ⟨zero_le_one, isFamilyHomAdmissible_one hℱ⟩
  · push Not at hℱ
    obtain ⟨⟨k, H⟩, hH, hk0⟩ := hℱ
    have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst hk
    have hemp : {α : ℝ | 0 ≤ α ∧ IsFamilyHomAdmissible ℱ α} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, _, Γ, hΓ, _⟩ ↦
        not_free_of_isEmpty H Γ (hΓ ⟨0, H⟩ hH)
    rw [familyHomThreshold_def, hemp, Real.sInf_empty]; exact zero_le_one

/-- A real parameter `α` is *asymmetrically homomorphically admissible* for `(ℱ₁; ℱ₂)` if there
exists a finite `ℱ₂`-free graph `Γ` on `Fin m` such that every finite `ℱ₁`-free graph `G` on
`Fin n` with `(G.minDegree : ℝ) ≥ α * n` admits a homomorphism `G →g Γ`. -/
def IsAsymHomAdmissible (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) (α : ℝ) : Prop :=
  ∃ (m : ℕ) (Γ : SimpleGraph (Fin m)), FamilyFree ℱ₂ Γ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      FamilyFree ℱ₁ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g Γ)

/-- Definitional unfolding of `SimpleGraph.IsAsymHomAdmissible`. -/
theorem isAsymHomAdmissible_def (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) (α : ℝ) :
    IsAsymHomAdmissible ℱ₁ ℱ₂ α =
      (∃ (m : ℕ) (Γ : SimpleGraph (Fin m)), FamilyFree ℱ₂ Γ ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          FamilyFree ℱ₁ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g Γ)) :=
  rfl

@[simp, grind =]
theorem isAsymHomAdmissible_iff {ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))} {α : ℝ} :
    IsAsymHomAdmissible ℱ₁ ℱ₂ α ↔
      ∃ (m : ℕ) (Γ : SimpleGraph (Fin m)), FamilyFree ℱ₂ Γ ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          FamilyFree ℱ₁ G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g Γ) :=
  Iff.rfl

/-- Upward monotonicity of `IsAsymHomAdmissible` in `α`. -/
theorem IsAsymHomAdmissible.mono {ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))} {α β : ℝ}
    (hle : α ≤ β) (hα : IsAsymHomAdmissible ℱ₁ ℱ₂ α) : IsAsymHomAdmissible ℱ₁ ℱ₂ β := by
  obtain ⟨m, Γ, hΓ, hm⟩ := hα
  exact ⟨m, Γ, hΓ, fun n G _ hfree hdeg ↦
    hm n G hfree ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- `α = 1` is asymmetrically homomorphically admissible whenever every member of `ℱ₂` is
nonempty. -/
theorem isAsymHomAdmissible_one {ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))}
    (hℱ₂ : ∀ H ∈ ℱ₂, 0 < H.1) : IsAsymHomAdmissible ℱ₁ ℱ₂ 1 :=
  ⟨0, ⊥, fun H hH ↦ free_bot_fin_zero H.2 ⟨⟨0, hℱ₂ H hH⟩⟩, fun _ G _ _ hdeg ↦ by
    obtain rfl := not_minDegree_ge_one_mul G hdeg; exact ⟨⟨Fin.elim0, fun {a} ↦ Fin.elim0 a⟩⟩⟩

/-- The *asymmetric homomorphism threshold* `δ_hom(ℱ₁; ℱ₂)` for pairs of graph families. -/
noncomputable def asymHomThreshold (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsAsymHomAdmissible ℱ₁ ℱ₂ α}

/-- Definitional unfolding of `SimpleGraph.asymHomThreshold`. -/
theorem asymHomThreshold_def (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    asymHomThreshold ℱ₁ ℱ₂ = sInf {α : ℝ | 0 ≤ α ∧ IsAsymHomAdmissible ℱ₁ ℱ₂ α} :=
  rfl

/-- The admissible set for `asymHomThreshold ℱ₁ ℱ₂` is bounded below by `0`. -/
theorem bddBelow_asymHomAdmissibleSet (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    BddBelow {α : ℝ | 0 ≤ α ∧ IsAsymHomAdmissible ℱ₁ ℱ₂ α} := ⟨0, fun _ h ↦ h.1⟩

/-- Nonnegativity `0 ≤ asymHomThreshold ℱ₁ ℱ₂`. -/
theorem asymHomThreshold_nonneg (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    0 ≤ asymHomThreshold ℱ₁ ℱ₂ :=
  sInf_nonneg_of_ge_zero _

/-- Upper bound `asymHomThreshold ℱ₁ ℱ₂ ≤ 1`. -/
theorem asymHomThreshold_le_one (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    asymHomThreshold ℱ₁ ℱ₂ ≤ 1 := by
  by_cases hℱ₂ : ∀ H ∈ ℱ₂, 0 < H.1
  · exact csInf_le (bddBelow_asymHomAdmissibleSet ℱ₁ ℱ₂)
      ⟨zero_le_one, isAsymHomAdmissible_one hℱ₂⟩
  · push Not at hℱ₂
    obtain ⟨⟨k, H⟩, hH, hk0⟩ := hℱ₂
    have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst hk
    have hemp : {α : ℝ | 0 ≤ α ∧ IsAsymHomAdmissible ℱ₁ ℱ₂ α} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, _, Γ, hΓ, _⟩ ↦
        not_free_of_isEmpty H Γ (hΓ ⟨0, H⟩ hH)
    rw [asymHomThreshold_def, hemp, Real.sInf_empty]; exact zero_le_one

/-- A real parameter `α` is *VC-chromatically admissible* for `H` if for every `d : ℕ` there
exists `C : ℕ` such that every finite `H`-free graph `G` on `Fin n` with `G.vcDim ≤ d` and
`(G.minDegree : ℝ) ≥ α * n` is `C`-colorable. -/
def IsVCChromaticAdmissible (H : SimpleGraph W) (α : ℝ) : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    H.Free G → G.vcDim ≤ d → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable C

/-- Definitional unfolding of `SimpleGraph.IsVCChromaticAdmissible`. -/
theorem isVCChromaticAdmissible_def (H : SimpleGraph W) (α : ℝ) :
    IsVCChromaticAdmissible H α =
      (∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        H.Free G → G.vcDim ≤ d → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable C) :=
  rfl

@[simp, grind =]
theorem isVCChromaticAdmissible_iff {H : SimpleGraph W} {α : ℝ} :
    IsVCChromaticAdmissible H α ↔
      ∀ d : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        H.Free G → G.vcDim ≤ d → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.Colorable C :=
  Iff.rfl

/-- Upward monotonicity of `IsVCChromaticAdmissible` in `α`. -/
theorem IsVCChromaticAdmissible.mono {H : SimpleGraph W} {α β : ℝ} (hle : α ≤ β)
    (hα : IsVCChromaticAdmissible H α) : IsVCChromaticAdmissible H β := fun d ↦ by
  obtain ⟨C, hC⟩ := hα d
  exact ⟨C, fun n G _ hfree hvc hdeg ↦
    hC n G hfree hvc ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- `α = 1` is always VC-chromatically admissible for any graph `H`. -/
theorem isVCChromaticAdmissible_one (H : SimpleGraph W) : IsVCChromaticAdmissible H 1 := fun _ ↦
  ⟨1, fun _ G _ _ _ hdeg ↦ by
    obtain rfl := not_minDegree_ge_one_mul G hdeg; exact Colorable.of_isEmpty 1⟩

/-- Isomorphism invariance of `IsVCChromaticAdmissible` in `H`. -/
theorem isVCChromaticAdmissible_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H')
    {α : ℝ} : IsVCChromaticAdmissible H α ↔ IsVCChromaticAdmissible H' α := by
  simp_rw [isVCChromaticAdmissible_iff, free_congr_left e]

/-- The *VC-bounded chromatic threshold* `δ_χ^VC(H)` of a simple graph `H`. -/
noncomputable def vcChromaticThreshold (H : SimpleGraph W) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsVCChromaticAdmissible H α}

/-- Definitional unfolding of `SimpleGraph.vcChromaticThreshold`. -/
theorem vcChromaticThreshold_def (H : SimpleGraph W) :
    vcChromaticThreshold H = sInf {α : ℝ | 0 ≤ α ∧ IsVCChromaticAdmissible H α} :=
  rfl

/-- The admissible set for `vcChromaticThreshold H` is bounded below by `0`. -/
theorem bddBelow_vcChromaticAdmissibleSet (H : SimpleGraph W) :
    BddBelow {α : ℝ | 0 ≤ α ∧ IsVCChromaticAdmissible H α} := ⟨0, fun _ h ↦ h.1⟩

/-- The admissible set for `vcChromaticThreshold H` is nonempty (contains `1`). -/
theorem nonempty_vcChromaticAdmissibleSet (H : SimpleGraph W) :
    {α : ℝ | 0 ≤ α ∧ IsVCChromaticAdmissible H α}.Nonempty :=
  ⟨1, zero_le_one, isVCChromaticAdmissible_one H⟩

/-- Nonnegativity `0 ≤ vcChromaticThreshold H`. -/
theorem vcChromaticThreshold_nonneg (H : SimpleGraph W) : 0 ≤ vcChromaticThreshold H :=
  sInf_nonneg_of_ge_zero _

/-- Upper bound `vcChromaticThreshold H ≤ 1`. -/
theorem vcChromaticThreshold_le_one (H : SimpleGraph W) : vcChromaticThreshold H ≤ 1 :=
  csInf_le (bddBelow_vcChromaticAdmissibleSet H) ⟨zero_le_one, isVCChromaticAdmissible_one H⟩

/-- Isomorphism invariance of `vcChromaticThreshold`. -/
theorem vcChromaticThreshold_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') :
    vcChromaticThreshold H = vcChromaticThreshold H' := by
  simp_rw [vcChromaticThreshold_def, isVCChromaticAdmissible_congr e]

/-- A real parameter `α` is *VC-homomorphically admissible* for `H` if for every `d : ℕ` there
exists a finite `H`-free graph `F` on `Fin m` such that every finite `H`-free graph `G` on `Fin n`
with `G.vcDim ≤ d` and `(G.minDegree : ℝ) ≥ α * n` admits a homomorphism `G →g F`. -/
def IsVCHomAdmissible (H : SimpleGraph W) (α : ℝ) : Prop :=
  ∀ d : ℕ, ∃ (m : ℕ) (F : SimpleGraph (Fin m)), H.Free F ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      H.Free G → G.vcDim ≤ d → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g F)

/-- Definitional unfolding of `SimpleGraph.IsVCHomAdmissible`. -/
theorem isVCHomAdmissible_def (H : SimpleGraph W) (α : ℝ) :
    IsVCHomAdmissible H α =
      (∀ d : ℕ, ∃ (m : ℕ) (F : SimpleGraph (Fin m)), H.Free F ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          H.Free G → G.vcDim ≤ d → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g F)) :=
  rfl

@[simp, grind =]
theorem isVCHomAdmissible_iff {H : SimpleGraph W} {α : ℝ} :
    IsVCHomAdmissible H α ↔
      ∀ d : ℕ, ∃ (m : ℕ) (F : SimpleGraph (Fin m)), H.Free F ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          H.Free G → G.vcDim ≤ d → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g F) :=
  Iff.rfl

/-- Upward monotonicity of `IsVCHomAdmissible` in `α`. -/
theorem IsVCHomAdmissible.mono {H : SimpleGraph W} {α β : ℝ} (hle : α ≤ β)
    (hα : IsVCHomAdmissible H α) : IsVCHomAdmissible H β := fun d ↦ by
  obtain ⟨m, F, hF, hm⟩ := hα d
  exact ⟨m, F, hF, fun n G _ hfree hvc hdeg ↦
    hm n G hfree hvc ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- `α = 1` is VC-homomorphically admissible for any graph `H` on a nonempty vertex type. -/
theorem isVCHomAdmissible_one (H : SimpleGraph W) [Nonempty W] : IsVCHomAdmissible H 1 := fun _ ↦
  ⟨0, ⊥, free_bot_fin_zero H ‹Nonempty W›, fun _ G _ _ _ hdeg ↦ by
    obtain rfl := not_minDegree_ge_one_mul G hdeg; exact ⟨⟨Fin.elim0, fun {a} ↦ Fin.elim0 a⟩⟩⟩

/-- Isomorphism invariance of `IsVCHomAdmissible` in `H`. -/
theorem isVCHomAdmissible_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') {α : ℝ} :
    IsVCHomAdmissible H α ↔ IsVCHomAdmissible H' α := by
  simp_rw [isVCHomAdmissible_iff, free_congr_left e]

/-- The *VC-bounded homomorphism threshold* `δ_hom^VC(H)` of a simple graph `H`. -/
noncomputable def vcHomThreshold (H : SimpleGraph W) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsVCHomAdmissible H α}

/-- Definitional unfolding of `SimpleGraph.vcHomThreshold`. -/
theorem vcHomThreshold_def (H : SimpleGraph W) :
    vcHomThreshold H = sInf {α : ℝ | 0 ≤ α ∧ IsVCHomAdmissible H α} :=
  rfl

/-- The admissible set for `vcHomThreshold H` is bounded below by `0`. -/
theorem bddBelow_vcHomAdmissibleSet (H : SimpleGraph W) :
    BddBelow {α : ℝ | 0 ≤ α ∧ IsVCHomAdmissible H α} := ⟨0, fun _ h ↦ h.1⟩

/-- The admissible set for `vcHomThreshold H` is nonempty when `W` is nonempty. -/
theorem nonempty_vcHomAdmissibleSet (H : SimpleGraph W) [Nonempty W] :
    {α : ℝ | 0 ≤ α ∧ IsVCHomAdmissible H α}.Nonempty :=
  ⟨1, zero_le_one, isVCHomAdmissible_one H⟩

/-- Nonnegativity `0 ≤ vcHomThreshold H`. -/
theorem vcHomThreshold_nonneg (H : SimpleGraph W) : 0 ≤ vcHomThreshold H :=
  sInf_nonneg_of_ge_zero _

/-- Upper bound `vcHomThreshold H ≤ 1`. -/
theorem vcHomThreshold_le_one (H : SimpleGraph W) : vcHomThreshold H ≤ 1 := by
  cases isEmpty_or_nonempty W
  · have hemp : {α : ℝ | 0 ≤ α ∧ IsVCHomAdmissible H α} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, h⟩ ↦ by
        obtain ⟨_, F, hF, _⟩ := h 0; exact not_free_of_isEmpty H F hF
    rw [vcHomThreshold_def, hemp, Real.sInf_empty]; exact zero_le_one
  · exact csInf_le (bddBelow_vcHomAdmissibleSet H) ⟨zero_le_one, isVCHomAdmissible_one H⟩

/-- Isomorphism invariance of `vcHomThreshold`. -/
theorem vcHomThreshold_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') :
    vcHomThreshold H = vcHomThreshold H' := by
  simp_rw [vcHomThreshold_def, isVCHomAdmissible_congr e]

/-- A real parameter `α` is *VC-asymmetrically admissible* for `(ℱ₁; ℱ₂)` if for every `d : ℕ`
there exists a finite `ℱ₂`-free graph `Γ` on `Fin m` such that every finite `ℱ₁`-free graph `G` on
`Fin n` with `G.vcDim ≤ d` and `(G.minDegree : ℝ) ≥ α * n` admits a homomorphism `G →g Γ`. -/
def IsVCAsymHomAdmissible (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) (α : ℝ) : Prop :=
  ∀ d : ℕ, ∃ (m : ℕ) (Γ : SimpleGraph (Fin m)), FamilyFree ℱ₂ Γ ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      FamilyFree ℱ₁ G → G.vcDim ≤ d → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g Γ)

/-- Definitional unfolding of `SimpleGraph.IsVCAsymHomAdmissible`. -/
theorem isVCAsymHomAdmissible_def (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) (α : ℝ) :
    IsVCAsymHomAdmissible ℱ₁ ℱ₂ α =
      (∀ d : ℕ, ∃ (m : ℕ) (Γ : SimpleGraph (Fin m)), FamilyFree ℱ₂ Γ ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          FamilyFree ℱ₁ G → G.vcDim ≤ d → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g Γ)) :=
  rfl

@[simp, grind =]
theorem isVCAsymHomAdmissible_iff {ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))} {α : ℝ} :
    IsVCAsymHomAdmissible ℱ₁ ℱ₂ α ↔
      ∀ d : ℕ, ∃ (m : ℕ) (Γ : SimpleGraph (Fin m)), FamilyFree ℱ₂ Γ ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          FamilyFree ℱ₁ G → G.vcDim ≤ d → α * (n : ℝ) ≤ (G.minDegree : ℝ) → Nonempty (G →g Γ) :=
  Iff.rfl

/-- Upward monotonicity of `IsVCAsymHomAdmissible` in `α`. -/
theorem IsVCAsymHomAdmissible.mono {ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))} {α β : ℝ}
    (hle : α ≤ β) (hα : IsVCAsymHomAdmissible ℱ₁ ℱ₂ α) : IsVCAsymHomAdmissible ℱ₁ ℱ₂ β :=
  fun d ↦ by
    obtain ⟨m, Γ, hΓ, hm⟩ := hα d
    exact ⟨m, Γ, hΓ, fun n G _ hfree hvc hdeg ↦
      hm n G hfree hvc ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- `α = 1` is VC-asymmetrically admissible whenever every member of `ℱ₂` is nonempty. -/
theorem isVCAsymHomAdmissible_one {ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))}
    (hℱ₂ : ∀ H ∈ ℱ₂, 0 < H.1) : IsVCAsymHomAdmissible ℱ₁ ℱ₂ 1 := fun _ ↦
  ⟨0, ⊥, fun H hH ↦ free_bot_fin_zero H.2 ⟨⟨0, hℱ₂ H hH⟩⟩, fun _ G _ _ _ hdeg ↦ by
    obtain rfl := not_minDegree_ge_one_mul G hdeg; exact ⟨⟨Fin.elim0, fun {a} ↦ Fin.elim0 a⟩⟩⟩

/-- The *VC-bounded asymmetric homomorphism threshold* `δ_hom^VC(ℱ₁; ℱ₂)`. -/
noncomputable def vcAsymHomThreshold (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsVCAsymHomAdmissible ℱ₁ ℱ₂ α}

/-- Definitional unfolding of `SimpleGraph.vcAsymHomThreshold`. -/
theorem vcAsymHomThreshold_def (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    vcAsymHomThreshold ℱ₁ ℱ₂ = sInf {α : ℝ | 0 ≤ α ∧ IsVCAsymHomAdmissible ℱ₁ ℱ₂ α} :=
  rfl

/-- The admissible set for `vcAsymHomThreshold ℱ₁ ℱ₂` is bounded below by `0`. -/
theorem bddBelow_vcAsymHomAdmissibleSet (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    BddBelow {α : ℝ | 0 ≤ α ∧ IsVCAsymHomAdmissible ℱ₁ ℱ₂ α} := ⟨0, fun _ h ↦ h.1⟩

/-- Nonnegativity `0 ≤ vcAsymHomThreshold ℱ₁ ℱ₂`. -/
theorem vcAsymHomThreshold_nonneg (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    0 ≤ vcAsymHomThreshold ℱ₁ ℱ₂ :=
  sInf_nonneg_of_ge_zero _

/-- Upper bound `vcAsymHomThreshold ℱ₁ ℱ₂ ≤ 1`. -/
theorem vcAsymHomThreshold_le_one (ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    vcAsymHomThreshold ℱ₁ ℱ₂ ≤ 1 := by
  by_cases hℱ₂ : ∀ H ∈ ℱ₂, 0 < H.1
  · exact csInf_le (bddBelow_vcAsymHomAdmissibleSet ℱ₁ ℱ₂)
      ⟨zero_le_one, isVCAsymHomAdmissible_one hℱ₂⟩
  · push Not at hℱ₂
    obtain ⟨⟨k, H⟩, hH, hk0⟩ := hℱ₂
    have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst hk
    have hemp : {α : ℝ | 0 ≤ α ∧ IsVCAsymHomAdmissible ℱ₁ ℱ₂ α} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, h⟩ ↦ by
        obtain ⟨_, Γ, hΓ, _⟩ := h 0; exact not_free_of_isEmpty H Γ (hΓ ⟨0, H⟩ hH)
    rw [vcAsymHomThreshold_def, hemp, Real.sInf_empty]; exact zero_le_one

/-- A real parameter `α` is *VC-admissible* for `H` if there exists `d : ℕ` such that every finite
maximal `H`-free graph `G` on `Fin n` with `(G.minDegree : ℝ) ≥ α * n` satisfies `G.vcDim ≤ d`. -/
def IsVCAdmissible (H : SimpleGraph W) (α : ℝ) : Prop :=
  ∃ d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    H.IsMaximalFree G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.vcDim ≤ d

/-- Definitional unfolding of `SimpleGraph.IsVCAdmissible`. -/
theorem isVCAdmissible_def (H : SimpleGraph W) (α : ℝ) :
    IsVCAdmissible H α =
      (∃ d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        H.IsMaximalFree G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.vcDim ≤ d) :=
  rfl

@[simp, grind =]
theorem isVCAdmissible_iff {H : SimpleGraph W} {α : ℝ} :
    IsVCAdmissible H α ↔
      ∃ d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        H.IsMaximalFree G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → G.vcDim ≤ d :=
  Iff.rfl

/-- Upward monotonicity of `IsVCAdmissible` in `α`. -/
theorem IsVCAdmissible.mono {H : SimpleGraph W} {α β : ℝ} (hle : α ≤ β)
    (hα : IsVCAdmissible H α) : IsVCAdmissible H β := by
  obtain ⟨d, hd⟩ := hα
  exact ⟨d, fun n G _ hmax hdeg ↦
    hd n G hmax ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- `α = 1` is always VC-admissible for any graph `H`. -/
theorem isVCAdmissible_one (H : SimpleGraph W) : IsVCAdmissible H 1 :=
  ⟨0, fun _ G _ _ hdeg ↦ by obtain rfl := not_minDegree_ge_one_mul G hdeg; simp⟩

/-- Isomorphism invariance of `IsVCAdmissible` in `H`. -/
theorem isVCAdmissible_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') {α : ℝ} :
    IsVCAdmissible H α ↔ IsVCAdmissible H' α := by
  simp_rw [isVCAdmissible_iff, isMaximalFree_congr e Iso.refl]

/-- The *VC threshold* `δ_VC(H)` of a simple graph `H`. -/
noncomputable def vcThreshold (H : SimpleGraph W) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsVCAdmissible H α}

/-- Definitional unfolding of `SimpleGraph.vcThreshold`. -/
theorem vcThreshold_def (H : SimpleGraph W) :
    vcThreshold H = sInf {α : ℝ | 0 ≤ α ∧ IsVCAdmissible H α} :=
  rfl

/-- The admissible set for `vcThreshold H` is bounded below by `0`. -/
theorem bddBelow_vcAdmissibleSet (H : SimpleGraph W) :
    BddBelow {α : ℝ | 0 ≤ α ∧ IsVCAdmissible H α} := ⟨0, fun _ h ↦ h.1⟩

/-- The admissible set for `vcThreshold H` is nonempty (contains `1`). -/
theorem nonempty_vcAdmissibleSet (H : SimpleGraph W) :
    {α : ℝ | 0 ≤ α ∧ IsVCAdmissible H α}.Nonempty :=
  ⟨1, zero_le_one, isVCAdmissible_one H⟩

/-- Nonnegativity `0 ≤ vcThreshold H`. -/
theorem vcThreshold_nonneg (H : SimpleGraph W) : 0 ≤ vcThreshold H :=
  sInf_nonneg_of_ge_zero _

/-- Upper bound `vcThreshold H ≤ 1`. -/
theorem vcThreshold_le_one (H : SimpleGraph W) : vcThreshold H ≤ 1 :=
  csInf_le (bddBelow_vcAdmissibleSet H) ⟨zero_le_one, isVCAdmissible_one H⟩

/-- Isomorphism invariance of `vcThreshold`. -/
theorem vcThreshold_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') :
    vcThreshold H = vcThreshold H' := by
  simp_rw [vcThreshold_def, isVCAdmissible_congr e]

/-- A real parameter `α` is *blowup-admissible* for `H` if there exists a finite `H`-free graph
`F` on `Fin m` such that every finite maximal `H`-free graph `G` on `Fin n` with
`(G.minDegree : ℝ) ≥ α * n` is a blow-up of `F` (`G.IsBlowup F`). -/
def IsBlowupAdmissible (H : SimpleGraph W) (α : ℝ) : Prop :=
  ∃ (m : ℕ) (F : SimpleGraph (Fin m)), H.Free F ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      H.IsMaximalFree G → α * (n : ℝ) ≤ (G.minDegree : ℝ) → PaperLib.SimpleGraph.IsBlowup G F

/-- Definitional unfolding of `SimpleGraph.IsBlowupAdmissible`. -/
theorem isBlowupAdmissible_def (H : SimpleGraph W) (α : ℝ) :
    IsBlowupAdmissible H α =
      (∃ (m : ℕ) (F : SimpleGraph (Fin m)), H.Free F ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          H.IsMaximalFree G → α * (n : ℝ) ≤ (G.minDegree : ℝ) →
            PaperLib.SimpleGraph.IsBlowup G F) :=
  rfl

@[simp, grind =]
theorem isBlowupAdmissible_iff {H : SimpleGraph W} {α : ℝ} :
    IsBlowupAdmissible H α ↔
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), H.Free F ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          H.IsMaximalFree G → α * (n : ℝ) ≤ (G.minDegree : ℝ) →
            PaperLib.SimpleGraph.IsBlowup G F :=
  Iff.rfl

/-- Upward monotonicity of `IsBlowupAdmissible` in `α`. -/
theorem IsBlowupAdmissible.mono {H : SimpleGraph W} {α β : ℝ} (hle : α ≤ β)
    (hα : IsBlowupAdmissible H α) : IsBlowupAdmissible H β := by
  obtain ⟨m, F, hF, hm⟩ := hα
  exact ⟨m, F, hF, fun n G _ hmax hdeg ↦
    hm n G hmax ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

/-- `α = 1` is blowup-admissible for any graph `H` on a nonempty vertex type. -/
theorem isBlowupAdmissible_one (H : SimpleGraph W) [Nonempty W] : IsBlowupAdmissible H 1 :=
  ⟨0, ⊥, free_bot_fin_zero H ‹Nonempty W›, fun _ G _ _ hdeg ↦ by
    obtain rfl := not_minDegree_ge_one_mul G hdeg
    exact PaperLib.SimpleGraph.isBlowup_iff.mpr
      ⟨Fin.elim0, PaperLib.SimpleGraph.isBlowupOf_iff.mpr fun u ↦ Fin.elim0 u⟩⟩

/-- Isomorphism invariance of `IsBlowupAdmissible` in `H`. -/
theorem isBlowupAdmissible_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') {α : ℝ} :
    IsBlowupAdmissible H α ↔ IsBlowupAdmissible H' α := by
  simp_rw [isBlowupAdmissible_iff, free_congr_left e, isMaximalFree_congr e Iso.refl]

/-- The *blowup threshold* `δ_B(H)` of a simple graph `H`. -/
noncomputable def blowupThreshold (H : SimpleGraph W) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsBlowupAdmissible H α}

/-- Definitional unfolding of `SimpleGraph.blowupThreshold`. -/
theorem blowupThreshold_def (H : SimpleGraph W) :
    blowupThreshold H = sInf {α : ℝ | 0 ≤ α ∧ IsBlowupAdmissible H α} :=
  rfl

/-- The admissible set for `blowupThreshold H` is bounded below by `0`. -/
theorem bddBelow_blowupAdmissibleSet (H : SimpleGraph W) :
    BddBelow {α : ℝ | 0 ≤ α ∧ IsBlowupAdmissible H α} := ⟨0, fun _ h ↦ h.1⟩

/-- The admissible set for `blowupThreshold H` is nonempty when `W` is nonempty. -/
theorem nonempty_blowupAdmissibleSet (H : SimpleGraph W) [Nonempty W] :
    {α : ℝ | 0 ≤ α ∧ IsBlowupAdmissible H α}.Nonempty :=
  ⟨1, zero_le_one, isBlowupAdmissible_one H⟩

/-- Nonnegativity `0 ≤ blowupThreshold H`. -/
theorem blowupThreshold_nonneg (H : SimpleGraph W) : 0 ≤ blowupThreshold H :=
  sInf_nonneg_of_ge_zero _

/-- Upper bound `blowupThreshold H ≤ 1`. -/
theorem blowupThreshold_le_one (H : SimpleGraph W) : blowupThreshold H ≤ 1 := by
  cases isEmpty_or_nonempty W
  · have hemp : {α : ℝ | 0 ≤ α ∧ IsBlowupAdmissible H α} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, _, F, hF, _⟩ ↦ not_free_of_isEmpty H F hF
    rw [blowupThreshold_def, hemp, Real.sInf_empty]; exact zero_le_one
  · exact csInf_le (bddBelow_blowupAdmissibleSet H) ⟨zero_le_one, isBlowupAdmissible_one H⟩

/-- Isomorphism invariance of `blowupThreshold`. -/
theorem blowupThreshold_congr {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') :
    blowupThreshold H = blowupThreshold H' := by
  simp_rw [blowupThreshold_def, isBlowupAdmissible_congr e]

end ThresholdDefs

/-! ### 2. Universal standard Lean axioms Inequalities, Diagonal Identities, Spectra, and
Witnesses -/

section InequalitiesAndSpectra

variable {W W₁ W₂ : Type*}

private lemma threshold_eq_zero_of_isEmpty [IsEmpty W] (H : SimpleGraph W) :
    chromaticThreshold H = 0 ∧ homThreshold H = 0 ∧ blowupThreshold H = 0 ∧
      vcThreshold H = 0 ∧ vcChromaticThreshold H = 0 ∧ vcHomThreshold H = 0 := by
  have hchi0 : IsChromaticAdmissible H 0 :=
    ⟨0, fun _ G _ hfree _ ↦ (not_free_of_isEmpty H G hfree).elim⟩
  have hvc0 : IsVCAdmissible H 0 :=
    ⟨0, fun _ G _ hmax _ ↦ (not_free_of_isEmpty H G hmax.1).elim⟩
  have hvcc0 : IsVCChromaticAdmissible H 0 := fun _ ↦
    ⟨0, fun _ G _ hfree _ _ ↦ (not_free_of_isEmpty H G hfree).elim⟩
  refine ⟨le_antisymm (csInf_le (bddBelow_chromaticAdmissibleSet H) ⟨le_rfl, hchi0⟩)
      (chromaticThreshold_nonneg H), ?_, ?_,
    le_antisymm (csInf_le (bddBelow_vcAdmissibleSet H) ⟨le_rfl, hvc0⟩) (vcThreshold_nonneg H),
    le_antisymm (csInf_le (bddBelow_vcChromaticAdmissibleSet H) ⟨le_rfl, hvcc0⟩)
      (vcChromaticThreshold_nonneg H), ?_⟩
  · have hemp : {α : ℝ | 0 ≤ α ∧ IsHomAdmissible H α} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, _, F, hF, _⟩ ↦ not_free_of_isEmpty H F hF
    rw [homThreshold_def, hemp, Real.sInf_empty]
  · have hemp : {α : ℝ | 0 ≤ α ∧ IsBlowupAdmissible H α} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, _, F, hF, _⟩ ↦ not_free_of_isEmpty H F hF
    rw [blowupThreshold_def, hemp, Real.sInf_empty]
  · have hemp : {α : ℝ | 0 ≤ α ∧ IsVCHomAdmissible H α} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, h⟩ ↦ by
        obtain ⟨_, F, hF, _⟩ := h 0; exact not_free_of_isEmpty H F hF
    rw [vcHomThreshold_def, hemp, Real.sInf_empty]

/-- Every homomorphically admissible parameter for `H` is chromatically admissible for `H`. -/
theorem IsHomAdmissible.isChromaticAdmissible {H : SimpleGraph W} {α : ℝ}
    (h : IsHomAdmissible H α) : IsChromaticAdmissible H α := by
  obtain ⟨m, F, _, hm⟩ := h
  refine ⟨m, fun n G _ hfree hdeg ↦ ?_⟩
  obtain ⟨φ⟩ := hm n G hfree hdeg
  exact ⟨F.selfColoring.comap φ⟩

/-- Universal inequality `δ_χ(H) ≤ δ_hom(H)` for every simple graph `H`. -/
theorem chromaticThreshold_le_homThreshold (H : SimpleGraph W) :
    chromaticThreshold H ≤ homThreshold H := by
  cases isEmpty_or_nonempty W
  · obtain ⟨h1, h2, _⟩ := threshold_eq_zero_of_isEmpty H; rw [h1, h2]
  · exact csInf_le_csInf (bddBelow_chromaticAdmissibleSet H) (nonempty_homAdmissibleSet H)
      fun _ ⟨h0, h⟩ ↦ ⟨h0, h.isChromaticAdmissible⟩

/-- Every blowup-admissible parameter for `H` is homomorphically admissible for `H` (via extending
any finite `H`-free graph `G` to a spanning maximal `H`-free graph `G' ≥ G`). -/
theorem IsBlowupAdmissible.isHomAdmissible {H : SimpleGraph W} {α : ℝ}
    (h : IsBlowupAdmissible H α) : IsHomAdmissible H α := by
  classical
  obtain ⟨m, F, hF, hm⟩ := h
  refine ⟨m, F, hF, fun n G _ hfree hdeg ↦ ?_⟩
  obtain ⟨G', hle, hmax⟩ := exists_le_isMaximalFree hfree
  obtain ⟨φ⟩ :=
    (hm n G' hmax (hdeg.trans (Nat.cast_le.mpr (minDegree_le_minDegree hle)))).nonempty_hom
  exact ⟨φ.comp (Hom.ofLE hle)⟩

/-- Universal inequality `δ_hom(H) ≤ δ_B(H)` for every simple graph `H`. -/
theorem homThreshold_le_blowupThreshold (H : SimpleGraph W) :
    homThreshold H ≤ blowupThreshold H := by
  cases isEmpty_or_nonempty W
  · obtain ⟨_, h2, h3, _⟩ := threshold_eq_zero_of_isEmpty H; rw [h2, h3]
  · exact csInf_le_csInf (bddBelow_homAdmissibleSet H) (nonempty_blowupAdmissibleSet H)
      fun _ ⟨h0, h⟩ ↦ ⟨h0, h.isHomAdmissible⟩

/-- Every blowup-admissible parameter for `H` is VC-admissible for `H`. -/
theorem IsBlowupAdmissible.isVCAdmissible {H : SimpleGraph W} {α : ℝ}
    (h : IsBlowupAdmissible H α) : IsVCAdmissible H α := by
  obtain ⟨m, F, _, hm⟩ := h
  exact ⟨m, fun n G _ hmax hdeg ↦ by simpa using IsBlowup.vcDim_le_card (hm n G hmax hdeg)⟩

/-- Universal inequality `δ_VC(H) ≤ δ_B(H)` for every simple graph `H`. -/
theorem vcThreshold_le_blowupThreshold (H : SimpleGraph W) :
    vcThreshold H ≤ blowupThreshold H := by
  cases isEmpty_or_nonempty W
  · obtain ⟨_, _, h3, h4, _⟩ := threshold_eq_zero_of_isEmpty H; rw [h4, h3]
  · exact csInf_le_csInf (bddBelow_vcAdmissibleSet H) (nonempty_blowupAdmissibleSet H)
      fun _ ⟨h0, h⟩ ↦ ⟨h0, h.isVCAdmissible⟩

/-- Every chromatically admissible parameter for `H` is VC-chromatically admissible for `H`. -/
theorem IsChromaticAdmissible.isVCChromaticAdmissible {H : SimpleGraph W} {α : ℝ}
    (h : IsChromaticAdmissible H α) : IsVCChromaticAdmissible H α := by
  obtain ⟨C, hC⟩ := h; exact fun _ ↦ ⟨C, fun n G _ hfree _ hdeg ↦ hC n G hfree hdeg⟩

/-- Universal inequality `δ_χ^VC(H) ≤ δ_χ(H)` for every simple graph `H`. -/
theorem vcChromaticThreshold_le_chromaticThreshold (H : SimpleGraph W) :
    vcChromaticThreshold H ≤ chromaticThreshold H :=
  csInf_le_csInf (bddBelow_vcChromaticAdmissibleSet H) (nonempty_chromaticAdmissibleSet H)
    fun _ ⟨h0, h⟩ ↦ ⟨h0, h.isVCChromaticAdmissible⟩

/-- Every homomorphically admissible parameter for `H` is VC-homomorphically admissible for `H`. -/
theorem IsHomAdmissible.isVCHomAdmissible {H : SimpleGraph W} {α : ℝ}
    (h : IsHomAdmissible H α) : IsVCHomAdmissible H α := by
  obtain ⟨m, F, hF, hm⟩ := h; exact fun _ ↦ ⟨m, F, hF, fun n G _ hfree _ hdeg ↦ hm n G hfree hdeg⟩

/-- Universal inequality `δ_hom^VC(H) ≤ δ_hom(H)` for every simple graph `H`. -/
theorem vcHomThreshold_le_homThreshold (H : SimpleGraph W) :
    vcHomThreshold H ≤ homThreshold H := by
  cases isEmpty_or_nonempty W
  · obtain ⟨_, h2, _, _, _, h6⟩ := threshold_eq_zero_of_isEmpty H; rw [h6, h2]
  · exact csInf_le_csInf (bddBelow_vcHomAdmissibleSet H) (nonempty_homAdmissibleSet H)
      fun _ ⟨h0, h⟩ ↦ ⟨h0, h.isVCHomAdmissible⟩

/-- Every VC-homomorphically admissible parameter for `H` is VC-chromatically admissible for `H`. -/
theorem IsVCHomAdmissible.isVCChromaticAdmissible {H : SimpleGraph W} {α : ℝ}
    (h : IsVCHomAdmissible H α) : IsVCChromaticAdmissible H α := fun d ↦ by
  obtain ⟨m, F, _, hm⟩ := h d
  exact ⟨m, fun n G _ hfree hvc hdeg ↦ by
    obtain ⟨φ⟩ := hm n G hfree hvc hdeg; exact ⟨F.selfColoring.comap φ⟩⟩

/-- Universal inequality `δ_χ^VC(H) ≤ δ_hom^VC(H)` for every simple graph `H`. -/
theorem vcChromaticThreshold_le_vcHomThreshold (H : SimpleGraph W) :
    vcChromaticThreshold H ≤ vcHomThreshold H := by
  cases isEmpty_or_nonempty W
  · obtain ⟨_, _, _, _, h5, h6⟩ := threshold_eq_zero_of_isEmpty H; rw [h5, h6]
  · exact csInf_le_csInf (bddBelow_vcChromaticAdmissibleSet H) (nonempty_vcHomAdmissibleSet H)
      fun _ ⟨h0, h⟩ ↦ ⟨h0, h.isVCChromaticAdmissible⟩

private lemma sInf_le_max_of_combine {P Q R : ℝ → Prop}
    (hPmono : ∀ {a b}, a ≤ b → P a → P b) (hQmono : ∀ {a b}, a ≤ b → Q a → Q b)
    (hcomb : ∀ {a}, P a → Q a → R a)
    (hPne : {α : ℝ | 0 ≤ α ∧ P α}.Nonempty) (hQne : {α : ℝ | 0 ≤ α ∧ Q α}.Nonempty) :
    sInf {α : ℝ | 0 ≤ α ∧ R α} ≤
      max (sInf {α : ℝ | 0 ≤ α ∧ P α}) (sInf {α : ℝ | 0 ≤ α ∧ Q α}) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨α₁, ⟨hα₁0, hα₁⟩, hα₁lt⟩ := exists_lt_of_csInf_lt hPne (lt_add_of_pos_right _ hhalf)
  obtain ⟨α₂, ⟨_, hα₂⟩, hα₂lt⟩ := exists_lt_of_csInf_lt hQne (lt_add_of_pos_right _ hhalf)
  let M := max (sInf {α : ℝ | 0 ≤ α ∧ P α}) (sInf {α : ℝ | 0 ≤ α ∧ Q α})
  let β := M + ε
  have h1 : α₁ ≤ β := by have : sInf {α | 0 ≤ α ∧ P α} ≤ M := le_max_left _ _; linarith
  have h2 : α₂ ≤ β := by have : sInf {α | 0 ≤ α ∧ Q α} ≤ M := le_max_right _ _; linarith
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hα₁0.trans h1, hcomb (hPmono h1 hα₁) (hQmono h2 hα₂)⟩

/-- If `α` is both VC-admissible and VC-chromatically admissible for `H`, then `α` is
chromatically admissible for `H`. -/
theorem IsChromaticAdmissible.of_vcAdmissible_of_vcChromaticAdmissible {H : SimpleGraph W}
    {α : ℝ} (hvc : IsVCAdmissible H α) (hchi : IsVCChromaticAdmissible H α) :
    IsChromaticAdmissible H α := by
  classical
  obtain ⟨d, hd⟩ := hvc
  obtain ⟨C, hC⟩ := hchi d
  refine ⟨C, fun n G _ hfree hdeg ↦ ?_⟩
  obtain ⟨G', hle, hmax⟩ := exists_le_isMaximalFree hfree
  have hdeg' : α * (n : ℝ) ≤ (G'.minDegree : ℝ) :=
    hdeg.trans (Nat.cast_le.mpr (minDegree_le_minDegree hle))
  obtain ⟨col⟩ := hC n G' hmax.1 (hd n G' hmax hdeg') hdeg'
  exact ⟨col.comap (Hom.ofLE hle)⟩

/-- Universal inequality `δ_χ(H) ≤ max (δ_VC(H)) (δ_χ^VC(H))` for every simple graph `H`. -/
theorem chromaticThreshold_le_max_vcThreshold_vcChromaticThreshold (H : SimpleGraph W) :
    chromaticThreshold H ≤ max (vcThreshold H) (vcChromaticThreshold H) :=
  sInf_le_max_of_combine IsVCAdmissible.mono IsVCChromaticAdmissible.mono
    IsChromaticAdmissible.of_vcAdmissible_of_vcChromaticAdmissible
    (nonempty_vcAdmissibleSet H) (nonempty_vcChromaticAdmissibleSet H)

/-- If `α` is both VC-admissible and VC-homomorphically admissible for `H`, then `α` is
homomorphically admissible for `H`. -/
theorem IsHomAdmissible.of_vcAdmissible_of_vcHomAdmissible {H : SimpleGraph W}
    {α : ℝ} (hvc : IsVCAdmissible H α) (hhom : IsVCHomAdmissible H α) :
    IsHomAdmissible H α := by
  classical
  obtain ⟨d, hd⟩ := hvc
  obtain ⟨m, F, hF, hm⟩ := hhom d
  refine ⟨m, F, hF, fun n G _ hfree hdeg ↦ ?_⟩
  obtain ⟨G', hle, hmax⟩ := exists_le_isMaximalFree hfree
  have hdeg' : α * (n : ℝ) ≤ (G'.minDegree : ℝ) :=
    hdeg.trans (Nat.cast_le.mpr (minDegree_le_minDegree hle))
  obtain ⟨φ⟩ := hm n G' hmax.1 (hd n G' hmax hdeg') hdeg'
  exact ⟨φ.comp (Hom.ofLE hle)⟩

/-- Universal inequality `δ_hom(H) ≤ max (δ_VC(H)) (δ_hom^VC(H))` for every simple graph `H`. -/
theorem homThreshold_le_max_vcThreshold_vcHomThreshold (H : SimpleGraph W) :
    homThreshold H ≤ max (vcThreshold H) (vcHomThreshold H) := by
  cases isEmpty_or_nonempty W
  · obtain ⟨_, h2, _, h4, _, h6⟩ := threshold_eq_zero_of_isEmpty H; rw [h2, h4, h6, max_self]
  · exact sInf_le_max_of_combine IsVCAdmissible.mono IsVCHomAdmissible.mono
      IsHomAdmissible.of_vcAdmissible_of_vcHomAdmissible
      (nonempty_vcAdmissibleSet H) (nonempty_vcHomAdmissibleSet H)

/-- Subgraph monotonicity of `chromaticThreshold`: `H₁ ⊑ H₂ → δ_χ(H₁) ≤ δ_χ(H₂)`. -/
theorem chromaticThreshold_mono {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hsub : H₁ ⊑ H₂) :
    chromaticThreshold H₁ ≤ chromaticThreshold H₂ :=
  csInf_le_csInf (bddBelow_chromaticAdmissibleSet H₁) (nonempty_chromaticAdmissibleSet H₂)
    fun _ ⟨h0, C, hC⟩ ↦
      ⟨h0, C, fun n G _ hfree hdeg ↦ hC n G (fun h2 ↦ hfree (hsub.trans h2)) hdeg⟩

/-- Subgraph monotonicity of `vcChromaticThreshold`: `H₁ ⊑ H₂ → δ_χ^VC(H₁) ≤ δ_χ^VC(H₂)`. -/
theorem vcChromaticThreshold_mono {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hsub : H₁ ⊑ H₂) :
    vcChromaticThreshold H₁ ≤ vcChromaticThreshold H₂ :=
  csInf_le_csInf (bddBelow_vcChromaticAdmissibleSet H₁) (nonempty_vcChromaticAdmissibleSet H₂)
    fun _ ⟨h0, h⟩ ↦ ⟨h0, fun d ↦ by
      obtain ⟨C, hC⟩ := h d
      exact ⟨C, fun n G _ hfree hvc hdeg ↦ hC n G (fun h2 ↦ hfree (hsub.trans h2)) hvc hdeg⟩⟩

/-- Singleton identity: `familyHomThreshold {⟨k, H⟩} = homThreshold H`. -/
@[simp]
theorem familyHomThreshold_singleton (k : ℕ) (H : SimpleGraph (Fin k)) :
    familyHomThreshold {⟨k, H⟩} = homThreshold H := by
  simp_rw [familyHomThreshold_def, homThreshold_def, isFamilyHomAdmissible_iff, isHomAdmissible_iff,
    familyFree_singleton]

/-- Diagonal identity: `asymHomThreshold ℱ ℱ = familyHomThreshold ℱ`. -/
@[simp]
theorem asymHomThreshold_self (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    asymHomThreshold ℱ ℱ = familyHomThreshold ℱ :=
  rfl

/-- Diagonal singleton identity: `vcAsymHomThreshold {⟨k, H⟩} {⟨k, H⟩} = vcHomThreshold H`. -/
@[simp]
theorem vcAsymHomThreshold_singleton_self (k : ℕ) (H : SimpleGraph (Fin k)) :
    vcAsymHomThreshold {⟨k, H⟩} {⟨k, H⟩} = vcHomThreshold H := by
  simp_rw [vcAsymHomThreshold_def, vcHomThreshold_def, isVCAsymHomAdmissible_iff,
    isVCHomAdmissible_iff, familyFree_singleton]

/-- Target-inclusion monotonicity of `vcAsymHomThreshold`: relaxing the target forbidden family
from `ℱ₂'` to a subset `ℱ₂ ⊆ ℱ₂'` cannot increase the threshold (when every member of `ℱ₂'` is
nonempty). -/
theorem vcAsymHomThreshold_mono_right {ℱ₁ ℱ₂ ℱ₂' : Set (Σ k : ℕ, SimpleGraph (Fin k))}
    (hsub : ℱ₂ ⊆ ℱ₂') (hne : ∀ H ∈ ℱ₂', 0 < H.1) :
    vcAsymHomThreshold ℱ₁ ℱ₂ ≤ vcAsymHomThreshold ℱ₁ ℱ₂' :=
  csInf_le_csInf (bddBelow_vcAsymHomAdmissibleSet ℱ₁ ℱ₂)
    ⟨1, zero_le_one, isVCAsymHomAdmissible_one hne⟩ fun _ ⟨h0, h⟩ ↦
      ⟨h0, fun d ↦ by obtain ⟨m, Γ, hΓ, hm⟩ := h d; exact ⟨m, Γ, familyFree_anti hsub hΓ, hm⟩⟩

/-- Target-containment antitonicity of `vcAsymHomThreshold`: if every graph in `ℱ₂'` contains a
copy of some graph in `ℱ₂` (so every `ℱ₂`-free target is `ℱ₂'`-free, e.g., `K_s ⊑ K_t` for
`s ≤ t`), then `vcAsymHomThreshold ℱ₁ ℱ₂' ≤ vcAsymHomThreshold ℱ₁ ℱ₂`. -/
theorem vcAsymHomThreshold_anti_right {ℱ₁ ℱ₂ ℱ₂' : Set (Σ k : ℕ, SimpleGraph (Fin k))}
    (hcont : ∀ H' ∈ ℱ₂', ∃ H ∈ ℱ₂, H.2 ⊑ H'.2) (hne : ∀ H ∈ ℱ₂, 0 < H.1) :
    vcAsymHomThreshold ℱ₁ ℱ₂' ≤ vcAsymHomThreshold ℱ₁ ℱ₂ :=
  csInf_le_csInf (bddBelow_vcAsymHomAdmissibleSet ℱ₁ ℱ₂')
    ⟨1, zero_le_one, isVCAsymHomAdmissible_one hne⟩ fun _ ⟨h0, h⟩ ↦
      ⟨h0, fun d ↦ by
        obtain ⟨m, Γ, hΓ, hm⟩ := h d
        exact ⟨m, Γ, fun H' hH' hc' ↦ by
          obtain ⟨H, hH, hHH'⟩ := hcont H' hH'; exact hΓ H hH (hHH'.trans hc'), hm⟩⟩

/-- The non-bipartite spectrum `Δ_f = {f ⟨n, H⟩ | 3 ≤ H.chromaticNumber}` of a finite-graph
parameter `f : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ`. -/
def thresholdSpectrum (f : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ) : Set ℝ :=
  {x : ℝ | ∃ P : Σ n : ℕ, SimpleGraph (Fin n), 3 ≤ P.2.chromaticNumber ∧ f P = x}

/-- Definitional unfolding of `SimpleGraph.thresholdSpectrum`. -/
theorem thresholdSpectrum_def (f : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ) :
    thresholdSpectrum f =
      {x : ℝ | ∃ P : Σ n : ℕ, SimpleGraph (Fin n), 3 ≤ P.2.chromaticNumber ∧ f P = x} :=
  rfl

@[simp, grind =]
theorem mem_thresholdSpectrum_iff {f : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ} {x : ℝ} :
    x ∈ thresholdSpectrum f ↔
      ∃ P : Σ n : ℕ, SimpleGraph (Fin n), 3 ≤ P.2.chromaticNumber ∧ f P = x :=
  Iff.rfl

/-- The `r`-chromatic slice `Δ_f^(r) = {f ⟨n, H⟩ | H.chromaticNumber = r}` of a finite-graph
parameter `f : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ`. -/
def thresholdSpectrumAt (f : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ) (r : ℕ) : Set ℝ :=
  {x : ℝ | ∃ P : Σ n : ℕ, SimpleGraph (Fin n), P.2.chromaticNumber = r ∧ f P = x}

/-- Definitional unfolding of `SimpleGraph.thresholdSpectrumAt`. -/
theorem thresholdSpectrumAt_def (f : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ) (r : ℕ) :
    thresholdSpectrumAt f r =
      {x : ℝ | ∃ P : Σ n : ℕ, SimpleGraph (Fin n), P.2.chromaticNumber = r ∧ f P = x} :=
  rfl

@[simp, grind =]
theorem mem_thresholdSpectrumAt_iff {f : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ} {r : ℕ} {x : ℝ} :
    x ∈ thresholdSpectrumAt f r ↔
      ∃ P : Σ n : ℕ, SimpleGraph (Fin n), P.2.chromaticNumber = r ∧ f P = x :=
  Iff.rfl

/-- Every `r`-chromatic slice with `3 ≤ r` is contained in the full non-bipartite spectrum. -/
theorem thresholdSpectrumAt_subset_thresholdSpectrum (f : (Σ n : ℕ, SimpleGraph (Fin n)) → ℝ)
    {r : ℕ} (hr : 3 ≤ r) : thresholdSpectrumAt f r ⊆ thresholdSpectrum f := by
  rintro _ ⟨P, hchi, rfl⟩
  exact ⟨P, (Nat.cast_le.mpr hr : (3 : ℕ∞) ≤ (r : ℕ∞)).trans hchi.symm.le, rfl⟩

/-- Sequential definition of an accumulation point of `S : Set ℝ`: existence of an injective
sequence in `S` converging to `α`. -/
def IsSpectrumAccumPoint (S : Set ℝ) (α : ℝ) : Prop :=
  ∃ x : ℕ → ℝ, (∀ k, x k ∈ S) ∧ Function.Injective x ∧ Filter.Tendsto x Filter.atTop (nhds α)

/-- Definitional unfolding of `SimpleGraph.IsSpectrumAccumPoint`. -/
theorem isSpectrumAccumPoint_def (S : Set ℝ) (α : ℝ) :
    IsSpectrumAccumPoint S α =
      (∃ x : ℕ → ℝ,
        (∀ k, x k ∈ S) ∧ Function.Injective x ∧ Filter.Tendsto x Filter.atTop (nhds α)) :=
  rfl

@[simp, grind =]
theorem isSpectrumAccumPoint_iff {S : Set ℝ} {α : ℝ} :
    IsSpectrumAccumPoint S α ↔
      ∃ x : ℕ → ℝ,
        (∀ k, x k ∈ S) ∧ Function.Injective x ∧ Filter.Tendsto x Filter.atTop (nhds α) :=
  Iff.rfl

/-- Equivalence between `IsSpectrumAccumPoint S α` and Mathlib's topological accumulation point
`AccPt α (Filter.principal S)`. -/
theorem isSpectrumAccumPoint_iff_accPt {S : Set ℝ} {α : ℝ} :
    IsSpectrumAccumPoint S α ↔ AccPt α (Filter.principal S) := by
  constructor
  · rintro ⟨x, hxS, hinj, htend⟩
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually hU)
    by_cases hNα : x N = α
    · refine ⟨x (N + 1), ⟨hN (N + 1) (Nat.le_succ N), hxS (N + 1)⟩, fun hEq ↦ ?_⟩
      exact absurd (hinj (hEq.trans hNα.symm)) (Nat.succ_ne_self N)
    · exact ⟨x N, ⟨hN N le_rfl, hxS N⟩, hNα⟩
  · intro hacc
    rw [accPt_iff_nhds] at hacc
    have hex : ∀ δ : ℝ, 0 < δ → ∃ y ∈ S, y ≠ α ∧ |y - α| < δ := fun δ hδ ↦ by
      obtain ⟨y, ⟨hyB, hyS⟩, hyne⟩ := hacc (Metric.ball α δ) (Metric.ball_mem_nhds α hδ)
      exact ⟨y, hyS, hyne, by simpa [Real.dist_eq] using hyB⟩
    obtain ⟨y₀, hy₀S, hy₀ne, _⟩ := hex 1 one_pos
    let step : {y : ℝ // y ∈ S ∧ y ≠ α} → ℕ → {y : ℝ // y ∈ S ∧ y ≠ α} := fun prev k ↦
      have hpos : 0 < min (1 / ((k : ℝ) + 2)) |prev.val - α| :=
        lt_min (by positivity) (abs_pos.mpr (sub_ne_zero.mpr prev.property.2))
      ⟨Classical.choose (hex _ hpos), (Classical.choose_spec (hex _ hpos)).1,
        (Classical.choose_spec (hex _ hpos)).2.1⟩
    let seq : ℕ → {y : ℝ // y ∈ S ∧ y ≠ α} := Nat.rec ⟨y₀, hy₀S, hy₀ne⟩ (fun k prev ↦ step prev k)
    have hstep_lt : ∀ k : ℕ,
        |(seq (k + 1)).val - α| < min (1 / ((k : ℝ) + 2)) |(seq k).val - α| := fun k ↦
      (Classical.choose_spec (hex _ (lt_min (by positivity)
        (abs_pos.mpr (sub_ne_zero.mpr (seq k).property.2))))).2.2
    have hanti : StrictAnti (fun k ↦ |(seq k).val - α|) :=
      strictAnti_nat_of_succ_lt fun k ↦ (hstep_lt k).trans_le (min_le_right _ _)
    refine ⟨fun k ↦ (seq k).val, fun k ↦ (seq k).property.1, fun i j hij ↦ ?_, ?_⟩
    · change (seq i).val = (seq j).val at hij
      by_contra hne
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hd : |(seq j).val - α| < |(seq i).val - α| := hanti hlt
        rw [hij] at hd; exact lt_irrefl _ hd
      · exact hne rfl
      · have hd : |(seq i).val - α| < |(seq j).val - α| := hanti hgt
        rw [hij] at hd; exact lt_irrefl _ hd
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K + 1, fun n hn ↦ ?_⟩
      rcases n with _ | m
      · omega
      · rw [Real.dist_eq]
        have hle : 1 / ((m : ℝ) + 2) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ m + 2))
        exact (hstep_lt m).trans_le ((min_le_left _ _).trans (hle.trans hK.le))

/-- Any `(⊤ : SimpleGraph (Fin 2))`-free (`K_2`-free) graph is the empty graph `⊥`. -/
theorem eq_bot_of_top_fin_two_free {V : Type*} {G : SimpleGraph V}
    (hfree : (⊤ : SimpleGraph (Fin 2)).Free G) : G = ⊥ := by
  rw [eq_bot_iff_forall_not_adj]
  intro u v hadj
  let f : Fin 2 → V := fun i ↦ if i = 0 then u else v
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
    all_goals first | rfl | exact (hadj.ne hij).elim | exact (hadj.ne hij.symm).elim
  refine hfree ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩⟩
  fin_cases x <;> fin_cases y
  all_goals first | exact (hxy rfl).elim | exact hadj | exact hadj.symm

/-- Positive non-vacuity witness: `0` is blowup-admissible for `K_2` (`⊤ : SimpleGraph (Fin 2)`). -/
theorem isBlowupAdmissible_zero_top_fin_two :
    IsBlowupAdmissible (⊤ : SimpleGraph (Fin 2)) 0 := by
  refine ⟨1, ⊥, fun ⟨φ⟩ ↦ ?_, fun _ G _ hmax _ ↦ ?_⟩
  · have hcard := Fintype.card_le_of_injective φ φ.injective
    simp only [Fintype.card_fin] at hcard; omega
  · obtain rfl := eq_bot_of_top_fin_two_free hmax.1
    exact PaperLib.SimpleGraph.isBlowup_iff.mpr
      ⟨fun _ ↦ 0, PaperLib.SimpleGraph.isBlowupOf_iff.mpr fun _ _ ↦ Iff.rfl⟩

/-- Exact blowup threshold of `K_2`: `blowupThreshold (⊤ : SimpleGraph (Fin 2)) = 0`. -/
@[simp]
theorem blowupThreshold_top_fin_two : blowupThreshold (⊤ : SimpleGraph (Fin 2)) = 0 :=
  le_antisymm
    (csInf_le (bddBelow_blowupAdmissibleSet _) ⟨le_rfl, isBlowupAdmissible_zero_top_fin_two⟩)
    (blowupThreshold_nonneg _)

/-- Exact homomorphism threshold of `K_2`: `homThreshold (⊤ : SimpleGraph (Fin 2)) = 0`. -/
@[simp]
theorem homThreshold_top_fin_two : homThreshold (⊤ : SimpleGraph (Fin 2)) = 0 :=
  le_antisymm ((homThreshold_le_blowupThreshold _).trans_eq blowupThreshold_top_fin_two)
    (homThreshold_nonneg _)

/-- Exact chromatic threshold of `K_2`: `chromaticThreshold (⊤ : SimpleGraph (Fin 2)) = 0`. -/
@[simp]
theorem chromaticThreshold_top_fin_two : chromaticThreshold (⊤ : SimpleGraph (Fin 2)) = 0 :=
  le_antisymm ((chromaticThreshold_le_homThreshold _).trans_eq homThreshold_top_fin_two)
    (chromaticThreshold_nonneg _)

/-- Exact VC threshold of `K_2`: `vcThreshold (⊤ : SimpleGraph (Fin 2)) = 0`. -/
@[simp]
theorem vcThreshold_top_fin_two : vcThreshold (⊤ : SimpleGraph (Fin 2)) = 0 :=
  le_antisymm ((vcThreshold_le_blowupThreshold _).trans_eq blowupThreshold_top_fin_two)
    (vcThreshold_nonneg _)

/-- Exact VC-bounded homomorphism threshold of `K_2`:
`vcHomThreshold (⊤ : SimpleGraph (Fin 2)) = 0`. -/
@[simp]
theorem vcHomThreshold_top_fin_two : vcHomThreshold (⊤ : SimpleGraph (Fin 2)) = 0 :=
  le_antisymm ((vcHomThreshold_le_homThreshold _).trans_eq homThreshold_top_fin_two)
    (vcHomThreshold_nonneg _)

/-- Exact VC-bounded chromatic threshold of `K_2`:
`vcChromaticThreshold (⊤ : SimpleGraph (Fin 2)) = 0`. -/
@[simp]
theorem vcChromaticThreshold_top_fin_two : vcChromaticThreshold (⊤ : SimpleGraph (Fin 2)) = 0 :=
  le_antisymm
    ((vcChromaticThreshold_le_chromaticThreshold _).trans_eq chromaticThreshold_top_fin_two)
    (vcChromaticThreshold_nonneg _)

/-- Negative non-vacuity witness: `1 / 3` is not blowup-admissible for `K_3`, witnessed by the
Andrásfai graphs `Γ_d` (`d ≥ 2`), which are maximal `K_3`-free with `δ(Γ_d) = d > (3d - 1) / 3`
and `3d - 1` distinct vertex neighborhoods. -/
theorem not_isBlowupAdmissible_top_fin_three_one_third :
    ¬ IsBlowupAdmissible (⊤ : SimpleGraph (Fin 3)) (1 / 3) := by
  rintro ⟨m, F, _, hm⟩
  let d := m + 2
  have hd2 : 2 ≤ d := by omega
  have hdeg : (1 / 3 : ℝ) * ((3 * d - 1 : ℕ) : ℝ) ≤
      ((PaperLib.SimpleGraph.andrasfaiGraph d).minDegree : ℝ) := by
    rw [PaperLib.SimpleGraph.minDegree_andrasfaiGraph (by omega : 1 ≤ d)]
    have hnat : 3 * d - 1 ≤ 3 * d := Nat.sub_le _ _
    have hR : ((3 * d - 1 : ℕ) : ℝ) ≤ (3 * d : ℝ) := by exact_mod_cast hnat
    linarith
  have hbl : PaperLib.SimpleGraph.IsBlowup (PaperLib.SimpleGraph.andrasfaiGraph d) F :=
    hm (3 * d - 1) (PaperLib.SimpleGraph.andrasfaiGraph d)
      (isMaximalFree_top_fin_three_andrasfaiGraph (by omega)) hdeg
  have hle : #(PaperLib.SimpleGraph.andrasfaiGraph d).neighborFamily ≤ m := by
    simpa [Fintype.card_fin] using IsBlowup.card_neighborFamily_le hbl
  rw [card_neighborFamily_andrasfaiGraph hd2] at hle
  omega

/-- Negative non-vacuity witness: `0` is not blowup-admissible for `K_3`. -/
theorem not_isBlowupAdmissible_top_fin_three_zero :
    ¬ IsBlowupAdmissible (⊤ : SimpleGraph (Fin 3)) 0 :=
  fun h0 ↦ not_isBlowupAdmissible_top_fin_three_one_third (h0.mono (by norm_num))

/-- Under standard Lean axioms, lower bound `1 / 3 ≤ blowupThreshold (⊤ : SimpleGraph (Fin 3))`
from the Andrásfai
graph family. -/
theorem one_third_le_blowupThreshold_top_fin_three :
    (1 : ℝ) / 3 ≤ blowupThreshold (⊤ : SimpleGraph (Fin 3)) := by
  refine le_csInf (nonempty_blowupAdmissibleSet _) fun α ⟨_, hα⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  exact not_isBlowupAdmissible_top_fin_three_one_third (hα.mono hlt.le)

end InequalitiesAndSpectra

end SimpleGraph
