module

public import PaperLib.Combinatorics.OrigamiFlatFold.Basic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Face-Flip Markov Chains on Origami MV Assignments and Lazy Hypercube Mixing

This module develops the face-flip involution, flippable faces, the origami flip graph, and the
lazy face-flip Markov chain on constrained mountain--valley (MV) assignments, together with the
coordinate-flip lazy random walk on the Boolean hypercube `{0, 1}^d` and an explicit
coupon-collector Hamming-distance coupling bound:

1. **Face-flip involution, flip graph, and face-flip Markov chain (`OrigamiFlatFold`)**:
   * `OrigamiFlatFold.faceFlip`: sign-reversing involution on `MVAssignment E` supported on the
     boundary crease finset `boundary F₀` of a face `F₀ : F`.
   * `OrigamiFlatFold.IsFlippableFace`, `OrigamiFlatFold.origamiFlipGraph`: flippability predicate
     and simple graph of valid MV assignments `Subtype P` connected by single face flips.
   * `OrigamiFlatFold.faceFlipStep`, `OrigamiFlatFold.faceFlipMatrix`: involutive proposal step on
     `Subtype P` and lazy face-flip transition matrix, with symmetry, row-stochasticity, diagonal
     laziness `1 / 2 ≤ faceFlipMatrix P boundary σ σ`, detailed balance and stationarity for
     `uniformDist (Subtype P)`, off-diagonal formulas, and a concrete two-crease witness
     `OrigamiFlatFold.witness_origamiFlipGraph_two_creases`.

2. **Coordinate-flip lazy hypercube walk and coupling bound (`ProbabilityTheory`)**:
   * `ProbabilityTheory.flipBoolAt`, `ProbabilityTheory.coordFlipLazyMatrix`: single-coordinate
     Boolean flip and lazy hypercube transition matrix on `Fin d → Bool` with parameter `n`
     (staying put with probability `1 - d / (2 * n)` and flipping each coordinate with probability
     `1 / (2 * n)`).
   * Symmetry, row-stochasticity, detailed balance, stationarity for `uniformDist (Fin d → Bool)`,
     diagonal laziness `1 / 2 ≤ M u u`, and primitivity for `0 < n` and `d ≤ n`.
   * `ProbabilityTheory.coordFlipCouplingMatrix`: explicit synchronous/anti-synchronous coupling
     on `(Fin d → Bool) × (Fin d → Bool)` contracting expected Hamming distance by `(1 - 1 / n)`
     per step, yielding `tvDistVec_coordFlipLazyMatrix_pow_le`,
     `maxTvDist_coordFlipLazyMatrix_pow_le`, `mixingTime_coordFlipLazyMatrix_le_of_le`,
     `mixingTime_coordFlipLazyMatrix_quarter_le` (`≤ 5 * n * Real.log n` for `2 ≤ n`), and the
     concrete witness `ProbabilityTheory.witness_coordFlipLazyMatrix_two_four` for `n = 4, d = 2`.

## References

* Thomas C. Hull, Marcus Michelen, Corrine Yap, *On random locally flat-foldable origami*,
  arXiv:2502.04279 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace OrigamiFlatFold

/-! ### 1. Face-flip involution, flippability, flip graph, and face-flip Markov chain -/

section FaceFlip

variable {E F : Type*} [DecidableEq E]

/-- The face-flip involution on `MVAssignment E` associated with a face `F₀ : F` having boundary
crease finset `boundary F₀`: flips signs on `e ∈ boundary F₀` and leaves `e ∉ boundary F₀` fixed. -/
def faceFlip (boundary : F → Finset E) (F₀ : F) : MVAssignment E ≃ MVAssignment E where
  toFun σ e := if e ∈ boundary F₀ then (σ e).flip else σ e
  invFun σ e := if e ∈ boundary F₀ then (σ e).flip else σ e
  left_inv σ := funext fun e ↦ by by_cases h : e ∈ boundary F₀ <;> simp [h]
  right_inv σ := funext fun e ↦ by by_cases h : e ∈ boundary F₀ <;> simp [h]

/-- Definitional expansion of `OrigamiFlatFold.faceFlip`. -/
lemma faceFlip_def (boundary : F → Finset E) (F₀ : F) :
    faceFlip boundary F₀ =
      { toFun := fun σ e ↦ if e ∈ boundary F₀ then (σ e).flip else σ e
        invFun := fun σ e ↦ if e ∈ boundary F₀ then (σ e).flip else σ e
        left_inv := fun σ ↦ funext fun e ↦ by by_cases h : e ∈ boundary F₀ <;> simp [h]
        right_inv := fun σ ↦ funext fun e ↦ by by_cases h : e ∈ boundary F₀ <;> simp [h] } :=
  rfl

/-- Pointwise evaluation of `OrigamiFlatFold.faceFlip`. -/
@[simp, grind =]
lemma faceFlip_apply (boundary : F → Finset E) (F₀ : F) (σ : MVAssignment E) (e : E) :
    faceFlip boundary F₀ σ e = if e ∈ boundary F₀ then (σ e).flip else σ e := rfl

/-- On a boundary crease `e ∈ boundary F₀`, `faceFlip` reverses the crease sign. -/
lemma faceFlip_apply_mem (boundary : F → Finset E) (F₀ : F) (σ : MVAssignment E) {e : E}
    (he : e ∈ boundary F₀) :
    faceFlip boundary F₀ σ e = (σ e).flip := by
  simp [he]

/-- Off the boundary `e ∉ boundary F₀`, `faceFlip` preserves the crease sign. -/
lemma faceFlip_apply_notMem (boundary : F → Finset E) (F₀ : F) (σ : MVAssignment E) {e : E}
    (he : e ∉ boundary F₀) :
    faceFlip boundary F₀ σ e = σ e := by
  simp [he]

/-- `faceFlip boundary F₀` is self-inverse as an equivalence. -/
@[simp]
lemma faceFlip_symm (boundary : F → Finset E) (F₀ : F) :
    (faceFlip boundary F₀).symm = faceFlip boundary F₀ := rfl

/-- Applying `faceFlip boundary F₀` twice recovers the original MV assignment. -/
@[simp]
lemma faceFlip_faceFlip (boundary : F → Finset E) (F₀ : F) (σ : MVAssignment E) :
    faceFlip boundary F₀ (faceFlip boundary F₀ σ) = σ :=
  (faceFlip boundary F₀).left_inv σ

/-- Face flips along two faces `F₁` and `F₂` commute. -/
lemma faceFlip_comm (boundary : F → Finset E) (F₁ F₂ : F) (σ : MVAssignment E) :
    faceFlip boundary F₁ (faceFlip boundary F₂ σ) =
      faceFlip boundary F₂ (faceFlip boundary F₁ σ) := by
  ext e
  by_cases h1 : e ∈ boundary F₁ <;> by_cases h2 : e ∈ boundary F₂ <;> simp [h1, h2]

/-- `faceFlip` commutes with global sheet reversal `MVAssignment.flip`. -/
lemma faceFlip_flip (boundary : F → Finset E) (F₀ : F) (σ : MVAssignment E) :
    faceFlip boundary F₀ (MVAssignment.flip σ) =
      MVAssignment.flip (faceFlip boundary F₀ σ) := by
  ext e
  by_cases h : e ∈ boundary F₀ <;> simp [h]

/-- A face `F₀ : F` is flippable for `σ : MVAssignment E` relative to a validity predicate `P`
when flipping all creases in `boundary F₀` preserves `P`. -/
def IsFlippableFace (P : MVAssignment E → Prop) (boundary : F → Finset E)
    (σ : MVAssignment E) (F₀ : F) : Prop :=
  P (faceFlip boundary F₀ σ)

/-- Definitional expansion of `OrigamiFlatFold.IsFlippableFace`. -/
lemma isFlippableFace_def (P : MVAssignment E → Prop) (boundary : F → Finset E)
    (σ : MVAssignment E) (F₀ : F) :
    IsFlippableFace P boundary σ F₀ = P (faceFlip boundary F₀ σ) := rfl

/-- Characterization of `OrigamiFlatFold.IsFlippableFace`. -/
@[simp, grind =]
lemma isFlippableFace_iff (P : MVAssignment E → Prop) (boundary : F → Finset E)
    (σ : MVAssignment E) (F₀ : F) :
    IsFlippableFace P boundary σ F₀ ↔ P (faceFlip boundary F₀ σ) := Iff.rfl

/-- Decidability of `IsFlippableFace` when `P` is decidable. -/
instance instDecidableIsFlippableFace (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) (σ : MVAssignment E) (F₀ : F) :
    Decidable (IsFlippableFace P boundary σ F₀) :=
  inferInstanceAs (Decidable (P (faceFlip boundary F₀ σ)))

/-- The origami flip graph on valid MV assignments `Subtype P`: two distinct valid assignments
are adjacent when one is obtained from the other by a single face flip along `boundary F₀`. -/
def origamiFlipGraph (P : MVAssignment E → Prop) (boundary : F → Finset E) :
    SimpleGraph (Subtype P) where
  Adj σ τ := σ ≠ τ ∧ ∃ F₀ : F, faceFlip boundary F₀ σ.val = τ.val
  symm := ⟨@fun σ τ ⟨hne, F₀, hF⟩ ↦ ⟨hne.symm, F₀, by rw [← hF, faceFlip_faceFlip]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `OrigamiFlatFold.origamiFlipGraph`. -/
lemma origamiFlipGraph_def (P : MVAssignment E → Prop) (boundary : F → Finset E) :
    origamiFlipGraph P boundary =
      { Adj := fun σ τ ↦ σ ≠ τ ∧ ∃ F₀ : F, faceFlip boundary F₀ σ.val = τ.val
        symm := ⟨@fun σ τ ⟨hne, F₀, hF⟩ ↦ ⟨hne.symm, F₀, by rw [← hF, faceFlip_faceFlip]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `OrigamiFlatFold.origamiFlipGraph`. -/
@[simp, grind =]
lemma origamiFlipGraph_adj (P : MVAssignment E → Prop) (boundary : F → Finset E)
    (σ τ : Subtype P) :
    (origamiFlipGraph P boundary).Adj σ τ ↔
      σ ≠ τ ∧ ∃ F₀ : F, faceFlip boundary F₀ σ.val = τ.val := Iff.rfl

/-- Decidable adjacency relation for `origamiFlipGraph` when `E` and `F` are finite. -/
instance instDecidableRelOrigamiFlipGraphAdj [Fintype E] [Fintype F]
    (P : MVAssignment E → Prop) (boundary : F → Finset E) :
    DecidableRel (origamiFlipGraph P boundary).Adj :=
  fun σ τ ↦ decidable_of_iff (σ ≠ τ ∧ ∃ F₀ : F, faceFlip boundary F₀ σ.val = τ.val)
    (origamiFlipGraph_adj P boundary σ τ).symm

/-- One face-flip proposal step on `Subtype P` along face `F₀`: moves to
`faceFlip boundary F₀ σ.1` if it satisfies `P`, and remains at `σ` otherwise. -/
def faceFlipStep (P : MVAssignment E → Prop) [DecidablePred P] (boundary : F → Finset E)
    (σ : Subtype P) (F₀ : F) : Subtype P :=
  if h : P (faceFlip boundary F₀ σ.val) then ⟨faceFlip boundary F₀ σ.val, h⟩ else σ

/-- Definitional expansion of `OrigamiFlatFold.faceFlipStep`. -/
lemma faceFlipStep_def (P : MVAssignment E → Prop) [DecidablePred P] (boundary : F → Finset E)
    (σ : Subtype P) (F₀ : F) :
    faceFlipStep P boundary σ F₀ =
      if h : P (faceFlip boundary F₀ σ.val) then ⟨faceFlip boundary F₀ σ.val, h⟩ else σ := rfl

/-- When face `F₀` is flippable at `σ`, `faceFlipStep` moves to `⟨faceFlip boundary F₀ σ.1, h⟩`. -/
@[simp, grind =]
lemma faceFlipStep_apply_of_pos (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) (σ : Subtype P) (F₀ : F)
    (h : P (faceFlip boundary F₀ σ.val)) :
    faceFlipStep P boundary σ F₀ = ⟨faceFlip boundary F₀ σ.val, h⟩ := by
  rw [faceFlipStep_def]
  split_ifs
  rfl

/-- When face `F₀` is not flippable at `σ`, `faceFlipStep` stays at `σ`. -/
@[simp, grind =]
lemma faceFlipStep_apply_of_neg (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) (σ : Subtype P) (F₀ : F)
    (h : ¬ P (faceFlip boundary F₀ σ.val)) :
    faceFlipStep P boundary σ F₀ = σ := by
  rw [faceFlipStep_def]
  split_ifs
  rfl

/-- For every face `F₀`, `faceFlipStep P boundary · F₀` is an involution on `Subtype P`. -/
@[simp]
theorem faceFlipStep_faceFlipStep (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) (σ : Subtype P) (F₀ : F) :
    faceFlipStep P boundary (faceFlipStep P boundary σ F₀) F₀ = σ := by
  by_cases h : P (faceFlip boundary F₀ σ.val)
  · rw [faceFlipStep_apply_of_pos P boundary σ F₀ h]
    have h2 : P (faceFlip boundary F₀ (faceFlip boundary F₀ σ.val)) := by
      simpa [faceFlip_faceFlip] using σ.property
    rw [faceFlipStep_apply_of_pos P boundary ⟨faceFlip boundary F₀ σ.val, h⟩ F₀ h2]
    exact Subtype.ext (faceFlip_faceFlip boundary F₀ σ.val)
  · rw [faceFlipStep_apply_of_neg P boundary σ F₀ h,
      faceFlipStep_apply_of_neg P boundary σ F₀ h]

/-- Symmetry equivalence for the involutive step `faceFlipStep`:
`faceFlipStep P boundary σ F₀ = τ ↔ faceFlipStep P boundary τ F₀ = σ`. -/
lemma faceFlipStep_eq_iff (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) (σ τ : Subtype P) (F₀ : F) :
    faceFlipStep P boundary σ F₀ = τ ↔ faceFlipStep P boundary τ F₀ = σ :=
  ⟨fun h ↦ h ▸ faceFlipStep_faceFlipStep P boundary σ F₀,
   fun h ↦ h ▸ faceFlipStep_faceFlipStep P boundary τ F₀⟩

/-- Transition matrix of the lazy face-flip Markov chain on `Subtype P`: stays at `σ` with base
probability `1 / 2`, and with probability `1 / 2` picks a face `F₀ : F` uniformly at random and
applies `faceFlipStep P boundary σ F₀`. -/
noncomputable def faceFlipMatrix [Fintype F] (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) : Matrix (Subtype P) (Subtype P) ℝ := by
  classical
  exact Matrix.of fun σ τ ↦ (1 / 2 : ℝ) * (if σ = τ then 1 else 0) +
    (1 / (2 * (Fintype.card F : ℝ))) *
      ((Finset.univ.filter fun F₀ : F ↦ faceFlipStep P boundary σ F₀ = τ).card : ℝ)

/-- Definitional expansion of `OrigamiFlatFold.faceFlipMatrix`. -/
lemma faceFlipMatrix_def [Fintype F] (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) [DecidableEq (Subtype P)] :
    faceFlipMatrix P boundary =
      Matrix.of fun σ τ ↦ (1 / 2 : ℝ) * (if σ = τ then 1 else 0) +
        (1 / (2 * (Fintype.card F : ℝ))) *
          ((Finset.univ.filter fun F₀ : F ↦ faceFlipStep P boundary σ F₀ = τ).card : ℝ) := by
  classical
  ext σ τ
  rw [faceFlipMatrix]
  simp only [Matrix.of_apply]
  convert rfl

/-- Entrywise evaluation of `OrigamiFlatFold.faceFlipMatrix`. -/
@[simp, grind =]
lemma faceFlipMatrix_apply [Fintype F] (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) [DecidableEq (Subtype P)] (σ τ : Subtype P) :
    faceFlipMatrix P boundary σ τ =
      (1 / 2 : ℝ) * (if σ = τ then 1 else 0) +
        (1 / (2 * (Fintype.card F : ℝ))) *
          ((Finset.univ.filter fun F₀ : F ↦ faceFlipStep P boundary σ F₀ = τ).card : ℝ) := by
  rw [faceFlipMatrix_def P boundary, Matrix.of_apply]

/-- The lazy face-flip transition matrix `faceFlipMatrix P boundary` is symmetric. -/
theorem isSymm_faceFlipMatrix [Fintype F] (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) :
    (faceFlipMatrix P boundary).IsSymm := by
  classical
  ext σ τ
  simp only [Matrix.transpose_apply, faceFlipMatrix_apply]
  have hfilter :
      (Finset.univ.filter fun F₀ : F ↦ faceFlipStep P boundary τ F₀ = σ) =
        Finset.univ.filter fun F₀ : F ↦ faceFlipStep P boundary σ F₀ = τ :=
    Finset.filter_congr fun F₀ _ ↦ faceFlipStep_eq_iff P boundary τ σ F₀
  rw [hfilter]
  simp only [eq_comm (a := τ) (b := σ)]

/-- The lazy face-flip transition matrix `faceFlipMatrix P boundary` is row-stochastic when `E`
is finite and `F` is nonempty. -/
theorem isStochasticMatrix_faceFlipMatrix [Fintype E] [Fintype F] [Nonempty F]
    (P : MVAssignment E → Prop) [DecidablePred P] (boundary : F → Finset E) :
    ProbabilityTheory.IsStochasticMatrix (faceFlipMatrix P boundary) := by
  refine ⟨fun σ τ ↦ ?_, fun σ ↦ ?_⟩
  · rw [faceFlipMatrix_apply]
    have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (if σ = τ then 1 else 0) := by split_ifs <;> positivity
    have h2 : (0 : ℝ) ≤ (1 / (2 * (Fintype.card F : ℝ))) *
        ((Finset.univ.filter fun F₀ : F ↦ faceFlipStep P boundary σ F₀ = τ).card : ℝ) := by
      positivity
    exact add_nonneg h1 h2
  · simp only [faceFlipMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiag : (∑ τ : Subtype P, if σ = τ then (1 : ℝ) else 0) = 1 := by
      simp
    have hfiber :
        (∑ τ : Subtype P,
          ((Finset.univ.filter fun F₀ : F ↦ faceFlipStep P boundary σ F₀ = τ).card : ℝ)) =
          (Fintype.card F : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := faceFlipStep P boundary σ) (s := (Finset.univ : Finset F))
        (t := (Finset.univ : Finset (Subtype P))) (fun F₀ _ ↦ Finset.mem_univ _)
      simpa [Finset.card_univ] using hcard.symm
    have hF : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hdiag, hfiber]
    field_simp [hF]
    ring

/-- Every diagonal entry of `faceFlipMatrix P boundary` is at least `1 / 2`. -/
theorem half_le_diag_faceFlipMatrix [Fintype F] (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) (σ : Subtype P) :
    (1 / 2 : ℝ) ≤ faceFlipMatrix P boundary σ σ := by
  classical
  rw [faceFlipMatrix_apply]
  simp only [↓reduceIte, mul_one]
  have hnonneg : (0 : ℝ) ≤ (1 / (2 * (Fintype.card F : ℝ))) *
      ((Finset.univ.filter fun F₀ : F ↦ faceFlipStep P boundary σ F₀ = σ).card : ℝ) := by
    positivity
  linarith

/-- The uniform distribution `uniformDist (Subtype P)` satisfies detailed balance for
`faceFlipMatrix P boundary`. -/
theorem isReversibleMeasure_faceFlipMatrix_uniformDist [Fintype E] [Fintype F]
    (P : MVAssignment E → Prop) [DecidablePred P] (boundary : F → Finset E) :
    ProbabilityTheory.IsReversibleMeasure (faceFlipMatrix P boundary)
      (ProbabilityTheory.uniformDist (Subtype P)) := by
  intro σ τ
  simp only [ProbabilityTheory.uniformDist_apply]
  rw [← (isSymm_faceFlipMatrix P boundary).apply σ τ]

/-- The uniform distribution `uniformDist (Subtype P)` is stationary for
`faceFlipMatrix P boundary`. -/
theorem isStationaryMeasure_faceFlipMatrix_uniformDist [Fintype E] [Fintype F] [Nonempty F]
    (P : MVAssignment E → Prop) [DecidablePred P] (boundary : F → Finset E) :
    ProbabilityTheory.IsStationaryMeasure (faceFlipMatrix P boundary)
      (ProbabilityTheory.uniformDist (Subtype P)) :=
  (isReversibleMeasure_faceFlipMatrix_uniformDist P boundary).isStationaryMeasure
    (isStochasticMatrix_faceFlipMatrix P boundary)

/-- Off-diagonal entry formula for `faceFlipMatrix`: when `σ ≠ τ`, only faces `F₀` with
`faceFlip boundary F₀ σ.1 = τ.1` contribute to the transition weight. -/
theorem faceFlipMatrix_apply_of_ne [Fintype F] (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) [DecidableEq (MVAssignment E)] {σ τ : Subtype P} (hne : σ ≠ τ) :
    faceFlipMatrix P boundary σ τ =
      (1 / (2 * (Fintype.card F : ℝ))) *
        ((Finset.univ.filter fun F₀ : F ↦ faceFlip boundary F₀ σ.val = τ.val).card : ℝ) := by
  rw [faceFlipMatrix_apply]
  simp only [hne, ↓reduceIte, mul_zero, zero_add]
  have hfilt :
      (Finset.univ.filter fun F₀ : F ↦ faceFlipStep P boundary σ F₀ = τ) =
        Finset.univ.filter fun F₀ : F ↦ faceFlip boundary F₀ σ.val = τ.val := by
    refine Finset.filter_congr fun F₀ _ ↦ ?_
    constructor
    · intro hstep
      by_cases hP : P (faceFlip boundary F₀ σ.val)
      · rw [faceFlipStep_apply_of_pos P boundary σ F₀ hP] at hstep
        exact congrArg Subtype.val hstep
      · rw [faceFlipStep_apply_of_neg P boundary σ F₀ hP] at hstep
        exact absurd hstep hne
    · intro hflip
      have hP : P (faceFlip boundary F₀ σ.val) := hflip ▸ τ.property
      rw [faceFlipStep_apply_of_pos P boundary σ F₀ hP]
      exact Subtype.ext hflip
  rw [hfilt]

/-- When distinct flippable faces at `σ` produce distinct MV assignments, the off-diagonal entry
`faceFlipMatrix P boundary σ τ` (`σ ≠ τ`) equals `(2 * Fintype.card F)⁻¹` if `σ` and `τ` are
adjacent in `origamiFlipGraph P boundary`, and `0` otherwise. -/
theorem faceFlipMatrix_apply_of_adj_inj [Fintype F] (P : MVAssignment E → Prop) [DecidablePred P]
    (boundary : F → Finset E) {σ τ : Subtype P}
    [Decidable ((origamiFlipGraph P boundary).Adj σ τ)] (hne : σ ≠ τ)
    (hinj : ∀ F₁ F₂ : F, IsFlippableFace P boundary σ.val F₁ →
      IsFlippableFace P boundary σ.val F₂ →
      faceFlip boundary F₁ σ.val = faceFlip boundary F₂ σ.val → F₁ = F₂) :
    faceFlipMatrix P boundary σ τ =
      if (origamiFlipGraph P boundary).Adj σ τ then (2 * (Fintype.card F : ℝ))⁻¹ else 0 := by
  by_cases hadj : (origamiFlipGraph P boundary).Adj σ τ
  · simp only [hadj, ↓reduceIte]
    classical
    obtain ⟨_, F₀, hF₀⟩ := (origamiFlipGraph_adj P boundary σ τ).mp hadj
    have hfl₀ : IsFlippableFace P boundary σ.val F₀ := by
      rw [isFlippableFace_iff, hF₀]
      exact τ.property
    have hfilt :
        (Finset.univ.filter fun F₁ : F ↦ faceFlipStep P boundary σ F₁ = τ) = {F₀} := by
      ext F₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hstep
        by_cases hP : P (faceFlip boundary F₁ σ.val)
        · rw [faceFlipStep_apply_of_pos P boundary σ F₁ hP] at hstep
          have hfl₁ : IsFlippableFace P boundary σ.val F₁ := hP
          exact hinj F₁ F₀ hfl₁ hfl₀ ((congrArg Subtype.val hstep).trans hF₀.symm)
        · rw [faceFlipStep_apply_of_neg P boundary σ F₁ hP] at hstep
          exact absurd hstep hne
      · intro hF1
        subst hF1
        rw [faceFlipStep_apply_of_pos P boundary σ F₁ hfl₀]
        exact Subtype.ext hF₀
    rw [faceFlipMatrix_apply]
    simp only [hne, ↓reduceIte, mul_zero, zero_add, hfilt, Finset.card_singleton, Nat.cast_one,
      mul_one, one_div]
  · simp only [hadj, ↓reduceIte]
    classical
    have hfilt :
        (Finset.univ.filter fun F₁ : F ↦ faceFlipStep P boundary σ F₁ = τ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro F₁ _ hstep
      by_cases hP : P (faceFlip boundary F₁ σ.val)
      · rw [faceFlipStep_apply_of_pos P boundary σ F₁ hP] at hstep
        exact hadj ((origamiFlipGraph_adj P boundary σ τ).mpr
          ⟨hne, F₁, congrArg Subtype.val hstep⟩)
      · rw [faceFlipStep_apply_of_neg P boundary σ F₁ hP] at hstep
        exact hne hstep
    rw [faceFlipMatrix_apply]
    simp [hne, hfilt]

/-- Concrete non-vacuity witness for `OrigamiFlatFold`: two creases `Fin 2` with a single face
`Fin 1` whose boundary is `{0, 1}`, and validity predicate `σ 0 = σ 1` (two valid assignments:
all-mountain and all-valley, adjacent in `origamiFlipGraph`). -/
theorem witness_origamiFlipGraph_two_creases :
    let boundary : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let P : MVAssignment (Fin 2) → Prop := fun σ ↦ σ 0 = σ 1
    let σM : Subtype P := ⟨fun _ ↦ .mountain, rfl⟩
    let σV : Subtype P := ⟨fun _ ↦ .valley, rfl⟩
    σM ≠ σV ∧
      IsFlippableFace P boundary σM.val 0 ∧
      (origamiFlipGraph P boundary).Adj σM σV ∧
      ProbabilityTheory.IsStochasticMatrix (faceFlipMatrix P boundary) ∧
      ProbabilityTheory.IsReversibleMeasure (faceFlipMatrix P boundary)
        (ProbabilityTheory.uniformDist (Subtype P)) ∧
      faceFlipMatrix P boundary σM σV = 1 / 2 := by
  intro boundary P σM σV
  let _ : Nonempty (Subtype P) := ⟨σM⟩
  have hne : σM ≠ σV := by
    intro h
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp [σM, σV] at h0
  have hflip : faceFlip boundary 0 σM.val = σV.val := by
    ext e
    simp [boundary, σM, σV]
  refine ⟨hne, ?_, (origamiFlipGraph_adj P boundary σM σV).mpr ⟨hne, 0, hflip⟩,
    isStochasticMatrix_faceFlipMatrix P boundary,
    isReversibleMeasure_faceFlipMatrix_uniformDist P boundary, ?_⟩
  · rw [isFlippableFace_iff, hflip]
  · rw [faceFlipMatrix_apply_of_adj_inj P boundary hne (fun F₁ F₂ _ _ _ ↦ Subsingleton.elim F₁ F₂)]
    simp [hne, hflip]

end FaceFlip

end OrigamiFlatFold

namespace ProbabilityTheory

/-! ### 2. Coordinate-flip lazy hypercube walk and explicit coupon-collector coupling bound -/

section CoordFlipLazyWalk

/-- Flip the `i`-th Boolean coordinate of `u : Fin d → Bool`. -/
def flipBoolAt {d : ℕ} (i : Fin d) (u : Fin d → Bool) : Fin d → Bool :=
  Function.update u i (!(u i))

/-- Definitional expansion of `ProbabilityTheory.flipBoolAt`. -/
lemma flipBoolAt_def {d : ℕ} (i : Fin d) (u : Fin d → Bool) :
    flipBoolAt i u = Function.update u i (!(u i)) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.flipBoolAt`. -/
@[simp, grind =]
lemma flipBoolAt_apply {d : ℕ} (i : Fin d) (u : Fin d → Bool) (j : Fin d) :
    flipBoolAt i u j = if j = i then !(u i) else u j :=
  Function.update_apply u i (!(u i)) j

/-- Evaluating `flipBoolAt i u` at the flipped coordinate `i` negates `u i`. -/
lemma flipBoolAt_apply_self {d : ℕ} (i : Fin d) (u : Fin d → Bool) :
    flipBoolAt i u i = !(u i) := by
  simp

/-- Evaluating `flipBoolAt i u` at any coordinate `j ≠ i` leaves `u j` unchanged. -/
lemma flipBoolAt_apply_ne {d : ℕ} {i j : Fin d} (h : j ≠ i) (u : Fin d → Bool) :
    flipBoolAt i u j = u j := by
  simp [h]

/-- Flipping the same coordinate `i` twice recovers `u`. -/
@[simp]
lemma flipBoolAt_self {d : ℕ} (i : Fin d) (u : Fin d → Bool) :
    flipBoolAt i (flipBoolAt i u) = u := by
  ext j
  by_cases h : j = i <;> simp [h]

/-- Coordinate flips at `i` and `j` commute. -/
lemma flipBoolAt_comm {d : ℕ} (i j : Fin d) (u : Fin d → Bool) :
    flipBoolAt i (flipBoolAt j u) = flipBoolAt j (flipBoolAt i u) := by
  ext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all

/-- `flipBoolAt i` is injective on `Fin d → Bool`. -/
lemma flipBoolAt_inj {d : ℕ} (i : Fin d) :
    Function.Injective (flipBoolAt (d := d) i) :=
  fun _ _ h ↦ by simpa using congrArg (flipBoolAt i) h

private lemma flipBoolAt_ne_self {d : ℕ} (i : Fin d) (u : Fin d → Bool) :
    flipBoolAt i u ≠ u := by
  intro h
  have hi := congrFun h i
  simp only [flipBoolAt_apply_self] at hi
  exact Bool.not_ne_self (u i) hi

private lemma flipBoolAt_eq_iff {d : ℕ} (i : Fin d) (u v : Fin d → Bool) :
    flipBoolAt i u = v ↔ flipBoolAt i v = u :=
  ⟨fun h ↦ h ▸ flipBoolAt_self i u, fun h ↦ h ▸ flipBoolAt_self i v⟩

private lemma flipBoolAt_eq_flipBoolAt_iff {d : ℕ} (i j : Fin d) (u : Fin d → Bool) :
    flipBoolAt i u = flipBoolAt j u ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hij
  have hi := congrFun h i
  simp only [flipBoolAt_apply_self, flipBoolAt_apply_ne hij] at hi
  exact Bool.not_ne_self (u i) hi

/-- Transition matrix of the lazy coordinate-flip Markov chain on `Fin d → Bool` with parameter `n`:
stays at `u` with probability `1 - d / (2 * n)` and flips each coordinate `i : Fin d` with
probability `1 / (2 * n)`. -/
noncomputable def coordFlipLazyMatrix (n d : ℕ) : Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  Matrix.of fun u v ↦ (if u = v then 1 - (d : ℝ) / (2 * n) else 0) +
    (1 / (2 * (n : ℝ))) * ((Finset.univ.filter fun i : Fin d ↦ flipBoolAt i u = v).card : ℝ)

/-- Definitional expansion of `ProbabilityTheory.coordFlipLazyMatrix`. -/
lemma coordFlipLazyMatrix_def (n d : ℕ) :
    coordFlipLazyMatrix n d =
      Matrix.of fun u v ↦ (if u = v then 1 - (d : ℝ) / (2 * n) else 0) +
        (1 / (2 * (n : ℝ))) *
          ((Finset.univ.filter fun i : Fin d ↦ flipBoolAt i u = v).card : ℝ) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.coordFlipLazyMatrix`. -/
@[simp, grind =]
lemma coordFlipLazyMatrix_apply (n d : ℕ) (u v : Fin d → Bool) :
    coordFlipLazyMatrix n d u v =
      (if u = v then 1 - (d : ℝ) / (2 * n) else 0) +
        (1 / (2 * (n : ℝ))) *
          ((Finset.univ.filter fun i : Fin d ↦ flipBoolAt i u = v).card : ℝ) := rfl

/-- Diagonal entries of `coordFlipLazyMatrix n d` equal `1 - d / (2 * n)`. -/
lemma coordFlipLazyMatrix_diag (n d : ℕ) (u : Fin d → Bool) :
    coordFlipLazyMatrix n d u u = 1 - (d : ℝ) / (2 * n) := by
  have hfilt : (Finset.univ.filter fun i : Fin d ↦ flipBoolAt i u = u) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    exact flipBoolAt_ne_self i u
  simp [coordFlipLazyMatrix_apply, hfilt]

/-- Single-coordinate flip entries of `coordFlipLazyMatrix n d` equal `1 / (2 * n)`. -/
lemma coordFlipLazyMatrix_flipBoolAt (n d : ℕ) (u : Fin d → Bool) (i : Fin d) :
    coordFlipLazyMatrix n d u (flipBoolAt i u) = 1 / (2 * (n : ℝ)) := by
  have hfilt :
      (Finset.univ.filter fun j : Fin d ↦ flipBoolAt j u = flipBoolAt i u) = {i} := by
    ext j
    simp [flipBoolAt_eq_flipBoolAt_iff]
  simp [coordFlipLazyMatrix_apply, (flipBoolAt_ne_self i u).symm, hfilt]

/-- The lazy coordinate-flip transition matrix `coordFlipLazyMatrix n d` is symmetric. -/
theorem isSymm_coordFlipLazyMatrix (n d : ℕ) :
    (coordFlipLazyMatrix n d).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, coordFlipLazyMatrix_apply]
  have hfilter :
      (Finset.univ.filter fun i : Fin d ↦ flipBoolAt i v = u) =
        Finset.univ.filter fun i : Fin d ↦ flipBoolAt i u = v :=
    Finset.filter_congr fun i _ ↦ flipBoolAt_eq_iff i v u
  rw [hfilter]
  simp only [eq_comm (a := v) (b := u)]

/-- For `0 < n` and `d ≤ n`, `coordFlipLazyMatrix n d` is row-stochastic. -/
theorem isStochasticMatrix_coordFlipLazyMatrix {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n) :
    IsStochasticMatrix (coordFlipLazyMatrix n d) := by
  have hdn_real : (d : ℝ) ≤ 2 * (n : ℝ) := by
    have : (d : ℝ) ≤ n := Nat.cast_le.mpr hdn
    linarith
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hdiag_nonneg : (0 : ℝ) ≤ 1 - (d : ℝ) / (2 * n) :=
    sub_nonneg.mpr ((div_le_one hn_pos).mpr hdn_real)
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · rw [coordFlipLazyMatrix_apply]
    have h1 : (0 : ℝ) ≤ if u = v then 1 - (d : ℝ) / (2 * n) else 0 := by
      split_ifs <;> [exact hdiag_nonneg; exact le_rfl]
    have h2 : (0 : ℝ) ≤ (1 / (2 * (n : ℝ))) *
        ((Finset.univ.filter fun i : Fin d ↦ flipBoolAt i u = v).card : ℝ) := by
      positivity
    exact add_nonneg h1 h2
  · simp only [coordFlipLazyMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiag : (∑ v : Fin d → Bool, if u = v then 1 - (d : ℝ) / (2 * n) else 0) =
        1 - (d : ℝ) / (2 * n) := by
      simp
    have hfiber :
        (∑ v : Fin d → Bool,
          ((Finset.univ.filter fun i : Fin d ↦ flipBoolAt i u = v).card : ℝ)) = (d : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := fun i : Fin d ↦ flipBoolAt i u) (s := (Finset.univ : Finset (Fin d)))
        (t := (Finset.univ : Finset (Fin d → Bool))) (fun i _ ↦ Finset.mem_univ _)
      simpa [Finset.card_univ] using hcard.symm
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [hdiag, hfiber]
    field_simp [hn0]
    ring

/-- Every diagonal entry of `coordFlipLazyMatrix n d` is at least `1 / 2` when `0 < n` and
`d ≤ n`. -/
theorem half_le_diag_coordFlipLazyMatrix {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n)
    (u : Fin d → Bool) :
    (1 / 2 : ℝ) ≤ coordFlipLazyMatrix n d u u := by
  rw [coordFlipLazyMatrix_diag]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_real : (d : ℝ) ≤ n := Nat.cast_le.mpr hdn
  have hdiv : (d : ℝ) / (2 * n) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Detailed balance of `coordFlipLazyMatrix n d` with respect to `uniformDist (Fin d → Bool)`. -/
theorem isReversibleMeasure_coordFlipLazyMatrix (n d : ℕ) :
    IsReversibleMeasure (coordFlipLazyMatrix n d) (uniformDist (Fin d → Bool)) := by
  intro u v
  simp only [uniformDist_apply]
  rw [← (isSymm_coordFlipLazyMatrix n d).apply u v]

/-- Stationarity of `uniformDist (Fin d → Bool)` under `coordFlipLazyMatrix n d`. -/
theorem isStationaryMeasure_coordFlipLazyMatrix {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n) :
    IsStationaryMeasure (coordFlipLazyMatrix n d) (uniformDist (Fin d → Bool)) :=
  (isReversibleMeasure_coordFlipLazyMatrix n d).isStationaryMeasure
    (isStochasticMatrix_coordFlipLazyMatrix hn hdn)

private def boolHammingDist {d : ℕ} (u v : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ u i ≠ v i).card

private lemma boolHammingDist_comm {d : ℕ} (u v : Fin d → Bool) :
    boolHammingDist u v = boolHammingDist v u := by
  simp only [boolHammingDist]
  congr 1
  exact Finset.filter_congr fun i _ ↦ ne_comm

private lemma boolHammingDist_eq_zero_iff {d : ℕ} (u v : Fin d → Bool) :
    boolHammingDist u v = 0 ↔ u = v := by
  rw [boolHammingDist, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff]

private lemma boolHammingDist_le {d : ℕ} (u v : Fin d → Bool) :
    boolHammingDist u v ≤ d := by
  simpa [boolHammingDist] using (Finset.univ.filter fun i : Fin d ↦ u i ≠ v i).card_le_univ

private lemma boolHammingDist_flipBoolAt_self_of_eq {d : ℕ} (i : Fin d)
    {u v : Fin d → Bool} (h : u i = v i) :
    boolHammingDist (flipBoolAt i u) (flipBoolAt i v) = boolHammingDist u v := by
  simp only [boolHammingDist]
  congr 1
  refine Finset.filter_congr fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj]

private lemma boolHammingDist_flipBoolAt_left_of_ne {d : ℕ} (i : Fin d)
    {u v : Fin d → Bool} (h : u i ≠ v i) :
    boolHammingDist (flipBoolAt i u) v = boolHammingDist u v - 1 ∧ 1 ≤ boolHammingDist u v := by
  have hmem : i ∈ Finset.univ.filter (fun j : Fin d ↦ u j ≠ v j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
  have hcard : 1 ≤ boolHammingDist u v := Finset.card_pos.mpr ⟨i, hmem⟩
  have hfilt :
      (Finset.univ.filter fun j : Fin d ↦ flipBoolAt i u j ≠ v j) =
        (Finset.univ.filter fun j : Fin d ↦ u j ≠ v j).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flipBoolAt_apply]
    by_cases hj : j = i
    · subst hj
      cases hu : u j <;> cases hv : v j <;> simp_all
    · simp [hj]
  refine ⟨?_, hcard⟩
  rw [boolHammingDist, hfilt, Finset.card_erase_of_mem hmem, boolHammingDist]

private lemma coordFlipLazyMatrix_pow_pos_of_hamming_le {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n) :
    ∀ (k : ℕ) (u v : Fin d → Bool),
      boolHammingDist u v ≤ k → 0 < ((coordFlipLazyMatrix n d) ^ k) u v := by
  intro k
  induction k with
  | zero =>
    intro u v hk
    obtain rfl : u = v := (boolHammingDist_eq_zero_iff u v).mp (Nat.le_zero.mp hk)
    simp
  | succ k ih =>
    intro u v hk
    have hnn := (isStochasticMatrix_coordFlipLazyMatrix hn hdn).nonneg
    have hpow_nn : ∀ x y, 0 ≤ ((coordFlipLazyMatrix n d) ^ k) x y :=
      Matrix.pow_apply_nonneg hnn k
    by_cases huv : u = v
    · subst huv
      rw [pow_succ, Matrix.mul_apply]
      have hterm : 0 < ((coordFlipLazyMatrix n d) ^ k) u u * coordFlipLazyMatrix n d u u :=
        mul_pos (ih u u (by simp [boolHammingDist]))
          (lt_of_lt_of_le (by norm_num) (half_le_diag_coordFlipLazyMatrix hn hdn u))
      exact lt_of_lt_of_le hterm (Finset.single_le_sum
        (fun w _ ↦ mul_nonneg (hpow_nn u w) (hnn w u)) (Finset.mem_univ u))
    · obtain ⟨i, hi⟩ : ∃ i : Fin d, u i ≠ v i := by
        by_contra! hall
        exact huv (funext hall)
      obtain ⟨hsub, hle1⟩ := boolHammingDist_flipBoolAt_left_of_ne i hi
      have hle_k : boolHammingDist (flipBoolAt i u) v ≤ k := by omega
      rw [pow_succ', Matrix.mul_apply]
      have hstep_pos : 0 < coordFlipLazyMatrix n d u (flipBoolAt i u) := by
        rw [coordFlipLazyMatrix_flipBoolAt]
        positivity
      have hterm :
          0 < coordFlipLazyMatrix n d u (flipBoolAt i u) *
            ((coordFlipLazyMatrix n d) ^ k) (flipBoolAt i u) v :=
        mul_pos hstep_pos (ih (flipBoolAt i u) v hle_k)
      exact lt_of_lt_of_le hterm (Finset.single_le_sum
        (fun w _ ↦ mul_nonneg (hnn u w) (hpow_nn w v)) (Finset.mem_univ (flipBoolAt i u)))

/-- For `0 < n` and `d ≤ n`, `coordFlipLazyMatrix n d` is primitive (its `(d + 1)`-th power is
strictly positive). -/
theorem isPrimitive_coordFlipLazyMatrix {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n) :
    (coordFlipLazyMatrix n d).IsPrimitive := by
  refine ⟨(isStochasticMatrix_coordFlipLazyMatrix hn hdn).nonneg, d + 1, Nat.succ_pos d,
    fun u v ↦ ?_⟩
  exact coordFlipLazyMatrix_pow_pos_of_hamming_le hn hdn (d + 1) u v
    ((boolHammingDist_le u v).trans (Nat.le_succ d))

/-- Synchronous/anti-synchronous first coupled outcome on coordinate `i` for `(u, v)`. -/
def coupledFlipStep1 {d : ℕ} (i : Fin d) (u v : Fin d → Bool) :
    (Fin d → Bool) × (Fin d → Bool) :=
  if u i = v i then (flipBoolAt i u, flipBoolAt i v) else (flipBoolAt i u, v)

/-- Definitional expansion of `ProbabilityTheory.coupledFlipStep1`. -/
lemma coupledFlipStep1_def {d : ℕ} (i : Fin d) (u v : Fin d → Bool) :
    coupledFlipStep1 i u v =
      if u i = v i then (flipBoolAt i u, flipBoolAt i v) else (flipBoolAt i u, v) := rfl

/-- Evaluation of `ProbabilityTheory.coupledFlipStep1`. -/
@[simp, grind =]
lemma coupledFlipStep1_apply {d : ℕ} (i : Fin d) (u v : Fin d → Bool) :
    coupledFlipStep1 i u v =
      if u i = v i then (flipBoolAt i u, flipBoolAt i v) else (flipBoolAt i u, v) := rfl

/-- Synchronous/anti-synchronous second coupled outcome on coordinate `i` for `(u, v)`. -/
def coupledFlipStep2 {d : ℕ} (i : Fin d) (u v : Fin d → Bool) :
    (Fin d → Bool) × (Fin d → Bool) :=
  if u i = v i then (u, v) else (u, flipBoolAt i v)

/-- Definitional expansion of `ProbabilityTheory.coupledFlipStep2`. -/
lemma coupledFlipStep2_def {d : ℕ} (i : Fin d) (u v : Fin d → Bool) :
    coupledFlipStep2 i u v = if u i = v i then (u, v) else (u, flipBoolAt i v) := rfl

/-- Evaluation of `ProbabilityTheory.coupledFlipStep2`. -/
@[simp, grind =]
lemma coupledFlipStep2_apply {d : ℕ} (i : Fin d) (u v : Fin d → Bool) :
    coupledFlipStep2 i u v = if u i = v i then (u, v) else (u, flipBoolAt i v) := rfl

private lemma coupledFlipStep1_fst {d : ℕ} (i : Fin d) (u v : Fin d → Bool) :
    (coupledFlipStep1 i u v).1 = flipBoolAt i u := by
  by_cases h : u i = v i <;> simp [h]

private lemma coupledFlipStep2_fst {d : ℕ} (i : Fin d) (u v : Fin d → Bool) :
    (coupledFlipStep2 i u v).1 = u := by
  by_cases h : u i = v i <;> simp [h]

/-- Explicit synchronous/anti-synchronous coupling transition matrix on
`(Fin d → Bool) × (Fin d → Bool)` for `coordFlipLazyMatrix n d`. -/
noncomputable def coordFlipCouplingMatrix (n d : ℕ) :
    Matrix ((Fin d → Bool) × (Fin d → Bool)) ((Fin d → Bool) × (Fin d → Bool)) ℝ :=
  Matrix.of fun p q ↦
    (1 - (d : ℝ) / n) * (if q = p then 1 else 0) +
      (1 / (2 * (n : ℝ))) *
        ∑ i : Fin d,
          ((if q = coupledFlipStep1 i p.1 p.2 then (1 : ℝ) else 0) +
            (if q = coupledFlipStep2 i p.1 p.2 then (1 : ℝ) else 0))

/-- Definitional expansion of `ProbabilityTheory.coordFlipCouplingMatrix`. -/
lemma coordFlipCouplingMatrix_def (n d : ℕ) :
    coordFlipCouplingMatrix n d =
      Matrix.of fun p q ↦
        (1 - (d : ℝ) / n) * (if q = p then 1 else 0) +
          (1 / (2 * (n : ℝ))) *
            ∑ i : Fin d,
              ((if q = coupledFlipStep1 i p.1 p.2 then (1 : ℝ) else 0) +
                (if q = coupledFlipStep2 i p.1 p.2 then (1 : ℝ) else 0)) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.coordFlipCouplingMatrix`. -/
@[simp, grind =]
lemma coordFlipCouplingMatrix_apply (n d : ℕ)
    (p q : (Fin d → Bool) × (Fin d → Bool)) :
    coordFlipCouplingMatrix n d p q =
      (1 - (d : ℝ) / n) * (if q = p then 1 else 0) +
        (1 / (2 * (n : ℝ))) *
          ∑ i : Fin d,
            ((if q = coupledFlipStep1 i p.1 p.2 then (1 : ℝ) else 0) +
              (if q = coupledFlipStep2 i p.1 p.2 then (1 : ℝ) else 0)) := rfl

private lemma coordFlipCouplingMatrix_nonneg {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n)
    (p q : (Fin d → Bool) × (Fin d → Bool)) :
    0 ≤ coordFlipCouplingMatrix n d p q := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_real : (d : ℝ) ≤ n := Nat.cast_le.mpr hdn
  have hidle : (0 : ℝ) ≤ 1 - (d : ℝ) / n := sub_nonneg.mpr ((div_le_one hn_pos).mpr hdn_real)
  rw [coordFlipCouplingMatrix_apply]
  have h1 : (0 : ℝ) ≤ (1 - (d : ℝ) / n) * (if q = p then 1 else 0) :=
    mul_nonneg hidle (by split_ifs <;> norm_num)
  have h2 : (0 : ℝ) ≤ (1 / (2 * (n : ℝ))) * ∑ i : Fin d,
      ((if q = coupledFlipStep1 i p.1 p.2 then (1 : ℝ) else 0) +
        (if q = coupledFlipStep2 i p.1 p.2 then (1 : ℝ) else 0)) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_) <;>
      split_ifs <;> norm_num
  exact add_nonneg h1 h2

private lemma sum_prod_ite_eq_left {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (a : α) (w : α × β) :
    (∑ b : β, if (a, b) = w then (1 : ℝ) else 0) = if a = w.1 then 1 else 0 := by
  rcases w with ⟨w1, w2⟩
  by_cases ha : a = w1
  · subst ha; simp
  · simp [ha]

private lemma sum_prod_ite_eq_right {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (b : β) (w : α × β) :
    (∑ a : α, if (a, b) = w then (1 : ℝ) else 0) = if b = w.2 then 1 else 0 := by
  rcases w with ⟨w1, w2⟩
  by_cases hb : b = w2
  · subst hb; simp
  · simp [hb]

private lemma sum_coordFlipCouplingMatrix_left {n d : ℕ} (hn : 0 < n)
    (u v u' : Fin d → Bool) :
    ∑ v' : Fin d → Bool, coordFlipCouplingMatrix n d (u, v) (u', v') =
      coordFlipLazyMatrix n d u u' := by
  simp only [coordFlipCouplingMatrix_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_prod_ite_eq_left u' (u, v), Finset.sum_comm]
  simp only [Finset.sum_add_distrib, sum_prod_ite_eq_left, coupledFlipStep1_fst,
    coupledFlipStep2_fst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hflip_sum :
      (∑ i : Fin d, if u' = flipBoolAt i u then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i : Fin d ↦ flipBoolAt i u = u').card : ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eq_comm (a := u') (b := flipBoolAt i u)]
  rw [hflip_sum]
  simp only [coordFlipLazyMatrix_apply, eq_comm (a := u') (b := u)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hu : u = u'
  · subst hu; simp only [↓reduceIte, mul_one]; field_simp [hn0]; ring
  · simp only [hu, ↓reduceIte, mul_zero, zero_add]; ring

private lemma sum_coordFlipCouplingMatrix_right {n d : ℕ} (hn : 0 < n)
    (u v v' : Fin d → Bool) :
    ∑ u' : Fin d → Bool, coordFlipCouplingMatrix n d (u, v) (u', v') =
      coordFlipLazyMatrix n d v v' := by
  simp only [coordFlipCouplingMatrix_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_prod_ite_eq_right v' (u, v), Finset.sum_comm]
  simp only [Finset.sum_add_distrib, sum_prod_ite_eq_right]
  have hswap :
      (∑ i : Fin d, if v' = (coupledFlipStep1 i u v).2 then (1 : ℝ) else 0) +
        (∑ i : Fin d, if v' = (coupledFlipStep2 i u v).2 then (1 : ℝ) else 0) =
      (∑ i : Fin d, if flipBoolAt i v = v' then (1 : ℝ) else 0) +
        (d : ℝ) * (if v' = v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    have h1 :
        (∑ i : Fin d, ((if v' = (coupledFlipStep1 i u v).2 then (1 : ℝ) else 0) +
          (if v' = (coupledFlipStep2 i u v).2 then (1 : ℝ) else 0))) =
        ∑ i : Fin d, ((if flipBoolAt i v = v' then (1 : ℝ) else 0) +
          (if v' = v then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : u i = v i
      · simp [hi, eq_comm (a := v') (b := flipBoolAt i v)]
      · simp [hi, eq_comm (a := v') (b := flipBoolAt i v), add_comm]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hswap, Finset.sum_boole]
  simp only [coordFlipLazyMatrix_apply, eq_comm (a := v') (b := v)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases hv : v = v'
  · subst hv; simp only [↓reduceIte, mul_one]; field_simp [hn0]; ring
  · simp only [hv, ↓reduceIte, mul_zero, zero_add]; ring

private lemma sum_pow_coupling_marginals {S : Type*} [Fintype S] [DecidableEq S]
    (K : Matrix (S × S) (S × S) ℝ) (P : Matrix S S ℝ)
    (hL : ∀ u v u', ∑ v', K (u, v) (u', v') = P u u')
    (hR : ∀ u v v', ∑ u', K (u, v) (u', v') = P v v') (t : ℕ) :
    (∀ u v u', ∑ v', (K ^ t) (u, v) (u', v') = (P ^ t) u u') ∧
      (∀ u v v', ∑ u', (K ^ t) (u, v) (u', v') = (P ^ t) v v') := by
  induction t with
  | zero =>
    refine ⟨fun u v u' ↦ ?_, fun u v v' ↦ ?_⟩
    · simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]
      by_cases hu : u = u' <;> simp [hu]
    · simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]
      by_cases hv : v = v' <;> simp [hv]
  | succ t ih =>
    rcases ih with ⟨ihL, ihR⟩
    refine ⟨fun u v u'' ↦ ?_, fun u v v'' ↦ ?_⟩
    · calc ∑ v'', (K ^ (t + 1)) (u, v) (u'', v'')
          = ∑ v'', ∑ u', ∑ v', (K ^ t) (u, v) (u', v') * K (u', v') (u'', v'') := by
            simp only [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
        _ = ∑ u', ∑ v', (K ^ t) (u, v) (u', v') * ∑ v'', K (u', v') (u'', v'') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v' _ ↦ ?_
            rw [Finset.mul_sum]
        _ = ∑ u', (P ^ t) u u' * P u' u'' := by
            simp_rw [hL, ← Finset.sum_mul, ihL]
        _ = (P ^ (t + 1)) u u'' := by
            simp [pow_succ, Matrix.mul_apply]
    · calc ∑ u'', (K ^ (t + 1)) (u, v) (u'', v'')
          = ∑ u'', ∑ u', ∑ v', (K ^ t) (u, v) (u', v') * K (u', v') (u'', v'') := by
            simp only [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
        _ = ∑ v', ∑ u', (K ^ t) (u, v) (u', v') * ∑ u'', K (u', v') (u'', v'') := by
            rw [Finset.sum_comm]
            have hsw :
                (∑ u', ∑ u'', ∑ v', (K ^ t) (u, v) (u', v') * K (u', v') (u'', v'')) =
                  ∑ u', ∑ v', ∑ u'', (K ^ t) (u, v) (u', v') * K (u', v') (u'', v'') :=
              Finset.sum_congr rfl fun u' _ ↦ Finset.sum_comm
            rw [hsw, Finset.sum_comm]
            refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
            rw [Finset.mul_sum]
        _ = ∑ v', (P ^ t) v v' * P v' v'' := by
            simp_rw [hR, ← Finset.sum_mul, ihR]
        _ = (P ^ (t + 1)) v v'' := by
            simp [pow_succ, Matrix.mul_apply]

private lemma coordFlipCouplingMatrix_mulVec_hamming {n d : ℕ} (hn : 0 < n) :
    coordFlipCouplingMatrix n d *ᵥ (fun z : (Fin d → Bool) × (Fin d → Bool) ↦
      (boolHammingDist z.1 z.2 : ℝ)) =
      (1 - 1 / (n : ℝ)) • (fun z : (Fin d → Bool) × (Fin d → Bool) ↦
        (boolHammingDist z.1 z.2 : ℝ)) := by
  ext ⟨u, v⟩
  have h0 :
      (∑ z : (Fin d → Bool) × (Fin d → Bool),
        (if z = (u, v) then (1 : ℝ) else 0) * (boolHammingDist z.1 z.2 : ℝ)) =
        (boolHammingDist u v : ℝ) := by
    simp
  have h1 :
      (∑ z : (Fin d → Bool) × (Fin d → Bool),
        (∑ i : Fin d,
          ((if z = coupledFlipStep1 i u v then (1 : ℝ) else 0) +
            (if z = coupledFlipStep2 i u v then (1 : ℝ) else 0))) *
          (boolHammingDist z.1 z.2 : ℝ)) =
        ∑ i : Fin d,
          ((boolHammingDist (coupledFlipStep1 i u v).1 (coupledFlipStep1 i u v).2 : ℝ) +
            (boolHammingDist (coupledFlipStep2 i u v).1 (coupledFlipStep2 i u v).2 : ℝ)) := by
    simp_rw [Finset.sum_mul, add_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib]
    simp [-coupledFlipStep1_apply, -coupledFlipStep2_apply]
  have h2 :
      (∑ i : Fin d,
        ((boolHammingDist (coupledFlipStep1 i u v).1 (coupledFlipStep1 i u v).2 : ℝ) +
          (boolHammingDist (coupledFlipStep2 i u v).1 (coupledFlipStep2 i u v).2 : ℝ))) =
        2 * (d : ℝ) * (boolHammingDist u v : ℝ) - 2 * (boolHammingDist u v : ℝ) := by
    have hstep (i : Fin d) :
        (boolHammingDist (coupledFlipStep1 i u v).1 (coupledFlipStep1 i u v).2 : ℝ) +
          (boolHammingDist (coupledFlipStep2 i u v).1 (coupledFlipStep2 i u v).2 : ℝ) =
          2 * (boolHammingDist u v : ℝ) - (if u i = v i then (0 : ℝ) else 2) := by
      by_cases hi : u i = v i
      · simp [hi, boolHammingDist_flipBoolAt_self_of_eq i hi]
        ring
      · obtain ⟨hL, hL1⟩ := boolHammingDist_flipBoolAt_left_of_ne i hi
        obtain ⟨hR, _⟩ := boolHammingDist_flipBoolAt_left_of_ne i (Ne.symm hi)
        rw [boolHammingDist_comm v u] at hR
        have hR' : boolHammingDist u (flipBoolAt i v) = boolHammingDist u v - 1 := by
          rw [boolHammingDist_comm]; exact hR
        simp only [coupledFlipStep1_apply, coupledFlipStep2_apply, hi, ↓reduceIte]
        rw [hL, hR', Nat.cast_sub hL1, Nat.cast_one]
        ring
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hne_sum :
        (∑ i : Fin d, if u i = v i then (0 : ℝ) else 2) = 2 * (boolHammingDist u v : ℝ) := by
      have hite : ∀ i : Fin d,
          (if u i = v i then (0 : ℝ) else (2 : ℝ)) = if u i ≠ v i then 2 else 0 := by
        intro i; by_cases h : u i = v i <;> simp [h]
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, boolHammingDist]
      ring
    rw [hne_sum]
    ring
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, coordFlipCouplingMatrix_apply,
    add_mul]
  rw [Finset.sum_add_distrib]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, h0, h1, h2]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]
  ring

private lemma tvDistVec_le_of_coupling {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix (S × S) (S × S) ℝ) (hM : ∀ p q, 0 ≤ M p q) (u v : S)
    (μ ν : S → ℝ) (hμ : ∀ x, ∑ y, M (u, v) (x, y) = μ x)
    (hν : ∀ y, ∑ x, M (u, v) (x, y) = ν y) :
    tvDistVec μ ν ≤ ∑ z : S × S, M (u, v) z * (if z.1 ≠ z.2 then (1 : ℝ) else 0) := by
  have hpoint (x : S) :
      |μ x - ν x| ≤
        (∑ y : S, M (u, v) (x, y) * (if x ≠ y then (1 : ℝ) else 0)) +
          (∑ y : S, M (u, v) (y, x) * (if y ≠ x then (1 : ℝ) else 0)) := by
    have hsub :
        μ x - ν x =
          (∑ y ∈ Finset.univ.erase x, M (u, v) (x, y)) -
            (∑ y ∈ Finset.univ.erase x, M (u, v) (y, x)) := by
      rw [← hμ x, ← hν x, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase Finset.univ (fun y ↦ M (u, v) (y, x)) (Finset.mem_univ x)]
      ring
    have habs :
        |μ x - ν x| ≤
          (∑ y ∈ Finset.univ.erase x, M (u, v) (x, y)) +
            (∑ y ∈ Finset.univ.erase x, M (u, v) (y, x)) := by
      rw [hsub]
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (Finset.sum_nonneg fun y _ ↦ hM _ _),
        abs_of_nonneg (Finset.sum_nonneg fun y _ ↦ hM _ _)]
    have h1 :
        (∑ y ∈ Finset.univ.erase x, M (u, v) (x, y)) =
          ∑ y : S, M (u, v) (x, y) * (if x ≠ y then (1 : ℝ) else 0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp [(Finset.mem_erase.mp hy).1.symm]
    have h2 :
        (∑ y ∈ Finset.univ.erase x, M (u, v) (y, x)) =
          ∑ y : S, M (u, v) (y, x) * (if y ≠ x then (1 : ℝ) else 0) := by
      rw [← Finset.add_sum_erase Finset.univ (fun y ↦ M (u, v) (y, x) * _) (Finset.mem_univ x)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp [(Finset.mem_erase.mp hy).1]
    rwa [h1, h2] at habs
  have hprod1 :
      (∑ x : S, ∑ y : S, M (u, v) (x, y) * (if x ≠ y then (1 : ℝ) else 0)) =
        ∑ z : S × S, M (u, v) z * (if z.1 ≠ z.2 then (1 : ℝ) else 0) :=
    (Fintype.sum_prod_type fun z : S × S ↦ M (u, v) z * (if z.1 ≠ z.2 then (1 : ℝ) else 0)).symm
  have hprod2 :
      (∑ x : S, ∑ y : S, M (u, v) (y, x) * (if y ≠ x then (1 : ℝ) else 0)) =
        ∑ z : S × S, M (u, v) z * (if z.1 ≠ z.2 then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    exact hprod1
  have hsum :
      ∑ x : S, |μ x - ν x| ≤
        2 * ∑ z : S × S, M (u, v) z * (if z.1 ≠ z.2 then (1 : ℝ) else 0) := by
    calc ∑ x : S, |μ x - ν x|
        ≤ ∑ x : S,
            ((∑ y : S, M (u, v) (x, y) * (if x ≠ y then (1 : ℝ) else 0)) +
              (∑ y : S, M (u, v) (y, x) * (if y ≠ x then (1 : ℝ) else 0))) :=
          Finset.sum_le_sum fun x _ ↦ hpoint x
      _ = (∑ x : S, ∑ y : S, M (u, v) (x, y) * (if x ≠ y then (1 : ℝ) else 0)) +
            (∑ x : S, ∑ y : S, M (u, v) (y, x) * (if y ≠ x then (1 : ℝ) else 0)) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ z : S × S, M (u, v) z * (if z.1 ≠ z.2 then (1 : ℝ) else 0) := by
          rw [hprod1, hprod2]; ring
  rw [tvDistVec_apply]
  linarith

private lemma tvDistVec_coordFlipLazyMatrix_pow_pair_le {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n)
    (u v : Fin d → Bool) (t : ℕ) :
    tvDistVec (((coordFlipLazyMatrix n d) ^ t) u) (((coordFlipLazyMatrix n d) ^ t) v) ≤
      (d : ℝ) * Real.exp (-(t : ℝ) / n) := by
  have hK_nn : ∀ p q, 0 ≤ ((coordFlipCouplingMatrix n d) ^ t) p q :=
    Matrix.pow_apply_nonneg (coordFlipCouplingMatrix_nonneg hn hdn) t
  obtain ⟨hL, hR⟩ := sum_pow_coupling_marginals (coordFlipCouplingMatrix n d)
    (coordFlipLazyMatrix n d) (sum_coordFlipCouplingMatrix_left hn)
    (sum_coordFlipCouplingMatrix_right hn) t
  have hcoupl := tvDistVec_le_of_coupling ((coordFlipCouplingMatrix n d) ^ t) hK_nn u v
    (((coordFlipLazyMatrix n d) ^ t) u) (((coordFlipLazyMatrix n d) ^ t) v)
    (fun x ↦ hL u v x) (fun y ↦ hR u v y)
  have hind_le :
      (∑ z : (Fin d → Bool) × (Fin d → Bool),
        ((coordFlipCouplingMatrix n d) ^ t) (u, v) z * (if z.1 ≠ z.2 then (1 : ℝ) else 0)) ≤
        (((coordFlipCouplingMatrix n d) ^ t) *ᵥ
          (fun z : (Fin d → Bool) × (Fin d → Bool) ↦ (boolHammingDist z.1 z.2 : ℝ))) (u, v) := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hK_nn (u, v) z)
    by_cases hz : z.1 = z.2
    · simp [hz]
    · have hpos : 1 ≤ boolHammingDist z.1 z.2 := by
        obtain ⟨i, hi⟩ : ∃ i : Fin d, z.1 i ≠ z.2 i := by
          by_contra! hall
          exact hz (funext hall)
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte]
      exact_mod_cast hpos
  have hmulvec :
      (((coordFlipCouplingMatrix n d) ^ t) *ᵥ
        (fun z : (Fin d → Bool) × (Fin d → Bool) ↦ (boolHammingDist z.1 z.2 : ℝ))) (u, v) =
        (1 - 1 / (n : ℝ)) ^ t * (boolHammingDist u v : ℝ) := by
    rw [Matrix.pow_mulVec_eq_pow_smul (coordFlipCouplingMatrix_mulVec_hamming hn) t,
      Pi.smul_apply, smul_eq_mul]
  have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact sub_nonneg.mpr (div_le_one_of_le₀ hn1 (Nat.cast_nonneg n))
  have hexp : (1 - 1 / (n : ℝ)) ^ t ≤ Real.exp (-(t : ℝ) / n) := by
    have h1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
      linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
    calc (1 - 1 / (n : ℝ)) ^ t ≤ (Real.exp (-(1 / (n : ℝ)))) ^ t :=
          pow_le_pow_left₀ hbase_nn h1 t
      _ = Real.exp ((t : ℝ) * (-(1 / (n : ℝ)))) := (Real.exp_natCast_mul t _).symm
      _ = Real.exp (-(t : ℝ) / n) := by ring_nf
  have hham_le : (boolHammingDist u v : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast boolHammingDist_le u v
  calc tvDistVec (((coordFlipLazyMatrix n d) ^ t) u) (((coordFlipLazyMatrix n d) ^ t) v)
      ≤ (1 - 1 / (n : ℝ)) ^ t * (boolHammingDist u v : ℝ) :=
        hcoupl.trans (hind_le.trans_eq hmulvec)
    _ ≤ Real.exp (-(t : ℝ) / n) * (d : ℝ) :=
        mul_le_mul hexp hham_le (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = (d : ℝ) * Real.exp (-(t : ℝ) / n) := mul_comm _ _

/-- Coupon-collector total-variation bound from any starting configuration `u : Fin d → Bool`:
`tvDistVec ((coordFlipLazyMatrix n d ^ t) u) (uniformDist (Fin d → Bool)) ≤ d * exp (-t / n)`. -/
theorem tvDistVec_coordFlipLazyMatrix_pow_le {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n)
    (u : Fin d → Bool) (t : ℕ) :
    tvDistVec ((coordFlipLazyMatrix n d ^ t) u) (uniformDist (Fin d → Bool)) ≤
      (d : ℝ) * Real.exp (-(t : ℝ) / n) := by
  have hstat :
      uniformDist (Fin d → Bool) ᵥ* (coordFlipLazyMatrix n d) ^ t =
        uniformDist (Fin d → Bool) :=
    (isStationaryMeasure_coordFlipLazyMatrix hn hdn).pow t
  have hconv := Matrix.tvDistVec_vecMul_le_sum ((coordFlipLazyMatrix n d) ^ t)
    (((coordFlipLazyMatrix n d) ^ t) u) (isProbDist_uniformDist (Fin d → Bool))
  rw [hstat, tvDistVec_comm] at hconv
  calc tvDistVec (((coordFlipLazyMatrix n d) ^ t) u) (uniformDist (Fin d → Bool))
      ≤ ∑ v : Fin d → Bool,
          uniformDist (Fin d → Bool) v *
            tvDistVec (((coordFlipLazyMatrix n d) ^ t) v) (((coordFlipLazyMatrix n d) ^ t) u) :=
        hconv
    _ ≤ ∑ v : Fin d → Bool,
          uniformDist (Fin d → Bool) v * ((d : ℝ) * Real.exp (-(t : ℝ) / n)) :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
          (tvDistVec_coordFlipLazyMatrix_pow_pair_le hn hdn v u t)
          ((isProbDist_uniformDist (Fin d → Bool)).nonneg v)
    _ = (d : ℝ) * Real.exp (-(t : ℝ) / n) := by
        rw [← Finset.sum_mul, (isProbDist_uniformDist (Fin d → Bool)).sum_eq_one, one_mul]

/-- Worst-case total-variation distance bound for `coordFlipLazyMatrix n d` at time `t`:
`maxTvDist ≤ d * exp (-t / n)`. -/
theorem maxTvDist_coordFlipLazyMatrix_pow_le {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n) (t : ℕ) :
    (coordFlipLazyMatrix n d).maxTvDist (uniformDist (Fin d → Bool)) t ≤
      (d : ℝ) * Real.exp (-(t : ℝ) / n) := by
  refine Matrix.maxTvDist_le_of_forall (by positivity) fun ν hν ↦ ?_
  calc tvDistVec (ν ᵥ* (coordFlipLazyMatrix n d) ^ t) (uniformDist (Fin d → Bool))
      ≤ ∑ u : Fin d → Bool,
          ν u * tvDistVec (((coordFlipLazyMatrix n d) ^ t) u) (uniformDist (Fin d → Bool)) :=
        Matrix.tvDistVec_vecMul_le_sum ((coordFlipLazyMatrix n d) ^ t)
          (uniformDist (Fin d → Bool)) hν
    _ ≤ ∑ u : Fin d → Bool, ν u * ((d : ℝ) * Real.exp (-(t : ℝ) / n)) :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
          (tvDistVec_coordFlipLazyMatrix_pow_le hn hdn u t) (hν.nonneg u)
    _ = (d : ℝ) * Real.exp (-(t : ℝ) / n) := by
        rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]

/-- Explicit `ε`-mixing time upper bound for `coordFlipLazyMatrix n d`:
`mixingTime ≤ Nat.ceil (n * Real.log ((n + 1) / ε))`. -/
theorem mixingTime_coordFlipLazyMatrix_le_of_le {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    (coordFlipLazyMatrix n d).mixingTime (uniformDist (Fin d → Bool)) ε ≤
      Nat.ceil ((n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / ε)) := by
  set t : ℕ := Nat.ceil ((n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / ε))
  refine Matrix.mixingTime_le_of_le
    ((maxTvDist_coordFlipLazyMatrix_pow_le hn hdn t).trans ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hceil : (n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / ε) ≤ (t : ℝ) := Nat.le_ceil _
  have hlog : Real.log (((n + 1 : ℕ) : ℝ) / ε) ≤ (t : ℝ) / (n : ℝ) :=
    (le_div_iff₀' hn_pos).mpr hceil
  have hneg : -(t : ℝ) / (n : ℝ) ≤ Real.log (ε / ((n + 1 : ℕ) : ℝ)) := by
    rw [← inv_div (((n + 1 : ℕ) : ℝ)) ε, Real.log_inv, neg_div]
    linarith
  have hexp : Real.exp (-(t : ℝ) / (n : ℝ)) ≤ ε / ((n + 1 : ℕ) : ℝ) := by
    have hpos : 0 < ε / ((n + 1 : ℕ) : ℝ) := div_pos hε (Nat.cast_pos.mpr (Nat.succ_pos n))
    exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log hpos)
  have hd_le : (d : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hdn
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  calc (d : ℝ) * Real.exp (-(t : ℝ) / (n : ℝ))
      ≤ ((n + 1 : ℕ) : ℝ) * (ε / ((n + 1 : ℕ) : ℝ)) :=
        mul_le_mul hd_le hexp (Real.exp_pos _).le (Nat.cast_nonneg _)
    _ = ε := mul_div_cancel₀ ε hn1_ne

/-- For `2 ≤ n` and `d ≤ n`, the `1 / 4`-mixing time of `coordFlipLazyMatrix n d` is at most
`5 * n * Real.log n`. -/
theorem mixingTime_coordFlipLazyMatrix_quarter_le {n d : ℕ} (hn2 : 2 ≤ n) (hdn : d ≤ n) :
    ((coordFlipLazyMatrix n d).mixingTime (uniformDist (Fin d → Bool)) (1 / 4) : ℝ) ≤
      5 * (n : ℝ) * Real.log n := by
  have hn : 0 < n := by omega
  have hmt :
      ((coordFlipLazyMatrix n d).mixingTime (uniformDist (Fin d → Bool)) (1 / 4) : ℝ) ≤
        (Nat.ceil ((n : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (1 / 4))) : ℝ) := by
    exact_mod_cast mixingTime_coordFlipLazyMatrix_le_of_le hn hdn (by norm_num : (0 : ℝ) < 1 / 4)
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hratio : ((n + 1 : ℕ) : ℝ) / (1 / 4 : ℝ) = 4 * ((n : ℝ) + 1) := by
    push_cast; ring
  have hpos4 : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by linarith
  have hx_nonneg : 0 ≤ (n : ℝ) * Real.log (4 * ((n : ℝ) + 1)) :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by linarith))
  have hceil_lt :
      (Nat.ceil ((n : ℝ) * Real.log (4 * ((n : ℝ) + 1))) : ℝ) ≤
        (n : ℝ) * Real.log (4 * ((n : ℝ) + 1)) + 1 :=
    (Nat.ceil_lt_add_one hx_nonneg).le
  have hn_sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn_cube : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
  have hn_four : 4 * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 4 := by nlinarith
  have hlog_four : (n : ℝ) * Real.log (4 * ((n : ℝ) + 1)) ≤ 4 * (n : ℝ) * Real.log n := by
    have hle : Real.log (4 * ((n : ℝ) + 1)) ≤ Real.log ((n : ℝ) ^ 4) :=
      Real.log_le_log hpos4 hn_four
    rw [Real.log_pow] at hle
    calc (n : ℝ) * Real.log (4 * ((n : ℝ) + 1))
        ≤ (n : ℝ) * (4 * Real.log n) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
      _ = 4 * (n : ℝ) * Real.log n := by ring
  have hone_le : (1 : ℝ) ≤ (n : ℝ) * Real.log n := by
    have hexp_lt : Real.exp 1 < (n : ℝ) ^ 2 := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    have hlog2 : (1 : ℝ) ≤ 2 * Real.log n := by
      have hle := Real.log_le_log (Real.exp_pos 1) hexp_lt.le
      rw [Real.log_exp, Real.log_pow] at hle
      simpa using hle
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    nlinarith
  rw [hratio] at hmt
  calc ((coordFlipLazyMatrix n d).mixingTime (uniformDist (Fin d → Bool)) (1 / 4) : ℝ)
      ≤ (Nat.ceil ((n : ℝ) * Real.log (4 * ((n : ℝ) + 1))) : ℝ) := hmt
    _ ≤ (n : ℝ) * Real.log (4 * ((n : ℝ) + 1)) + 1 := hceil_lt
    _ ≤ 4 * (n : ℝ) * Real.log n + (n : ℝ) * Real.log n := add_le_add hlog_four hone_le
    _ = 5 * (n : ℝ) * Real.log n := by ring

/-- Concrete non-vacuity witness for `coordFlipLazyMatrix` at `n = 4` and `d = 2`: verifies
stochasticity, symmetry, primitivity, reversibility, stationarity for `uniformDist (Fin 2 → Bool)`,
exact diagonal (`3 / 4`) and single-flip (`1 / 8`) entries, and the `1 / 4`-mixing time bound
`≤ 20 * Real.log 4`. -/
theorem witness_coordFlipLazyMatrix_two_four :
    IsStochasticMatrix (coordFlipLazyMatrix 4 2) ∧
      (coordFlipLazyMatrix 4 2).IsSymm ∧
      (coordFlipLazyMatrix 4 2).IsPrimitive ∧
      IsReversibleMeasure (coordFlipLazyMatrix 4 2) (uniformDist (Fin 2 → Bool)) ∧
      IsStationaryMeasure (coordFlipLazyMatrix 4 2) (uniformDist (Fin 2 → Bool)) ∧
      (∀ u : Fin 2 → Bool, coordFlipLazyMatrix 4 2 u u = 3 / 4) ∧
      (∀ (u : Fin 2 → Bool) (i : Fin 2),
        coordFlipLazyMatrix 4 2 u (flipBoolAt i u) = 1 / 8) ∧
      ((coordFlipLazyMatrix 4 2).mixingTime (uniformDist (Fin 2 → Bool)) (1 / 4) : ℝ) ≤
        20 * Real.log 4 := by
  refine ⟨isStochasticMatrix_coordFlipLazyMatrix (by omega) (by omega),
    isSymm_coordFlipLazyMatrix 4 2,
    isPrimitive_coordFlipLazyMatrix (by omega) (by omega),
    isReversibleMeasure_coordFlipLazyMatrix 4 2,
    isStationaryMeasure_coordFlipLazyMatrix (by omega) (by omega),
    fun u ↦ by rw [coordFlipLazyMatrix_diag]; norm_num,
    fun u i ↦ by rw [coordFlipLazyMatrix_flipBoolAt]; norm_num, ?_⟩
  have hq := mixingTime_coordFlipLazyMatrix_quarter_le (n := 4) (d := 2) (by decide) (by decide)
  norm_num at hq
  exact hq

end CoordFlipLazyWalk

end ProbabilityTheory
