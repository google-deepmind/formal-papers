module

public import PaperLib.Logic.ManyValued.FuzzyNumber
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Fuzzy Numbers and Level-Set Representation

This module defines real fuzzy numbers (`PaperLib.FuzzyNumber`) as normalized, fuzzy-convex, upper
semicontinuous membership functions `ℝ → [0, 1]` whose zero-level set (the closure of the strict
support) is compact, and establishes their fundamental $\alpha$-level set and endpoint API under
standard Lean axioms:

1. **Core type and coercion** (`PaperLib.FuzzyNumber`, `PaperLib.FuzzyNumber.instFunLike`):
   unit-interval bounds, normality, Zadeh fuzzy convexity, upper semicontinuity, and compact
   zero-level set.
2. **Level sets and interval bounds** (`PaperLib.FuzzyNumber.levelSet`,
   `PaperLib.FuzzyNumber.lower`, `PaperLib.FuzzyNumber.upper`): antitonicity, closedness,
   compactness, convexity, nonemptiness for `α ≤ 1`, and the compact-interval characterization
   `X.levelSet α = Set.Icc (X.lower α) (X.upper α)`.
3. **One-sided continuity on `[0, 1]`**: left-continuity of `X.lower` and `X.upper` on
   `Set.Ioc 0 1` (`PaperLib.FuzzyNumber.tendsto_lower_nhdsLT`,
   `PaperLib.FuzzyNumber.tendsto_upper_nhdsLT`) and right-continuity at `0`
   (`PaperLib.FuzzyNumber.tendsto_lower_nhdsGT_zero`,
   `PaperLib.FuzzyNumber.tendsto_upper_nhdsGT_zero`).
4. **Negoita–Ralescu uniqueness and admissibility**: pointwise resolution
   `PaperLib.FuzzyNumber.apply_eq_sSup_levelSet`, level-set and bound extensionality
   (`PaperLib.FuzzyNumber.ext_iff_levelSet`, `PaperLib.FuzzyNumber.ext_iff_bounds`,
   `PaperLib.FuzzyNumber.ext_bounds`), and the admissibility bridge
   `PaperLib.FuzzyNumber.isAdmissibleFuzzySet_zeroCut`.

## Main definitions

- `PaperLib.FuzzyNumber`, `PaperLib.FuzzyNumber.instFunLike`: real fuzzy numbers and function
  coercion.
- `PaperLib.FuzzyNumber.levelSet`, `PaperLib.FuzzyNumber.lower`, `PaperLib.FuzzyNumber.upper`:
  $\alpha$-level cuts and lower/upper level endpoints.

## Main results

- `PaperLib.FuzzyNumber.levelSet_antitone`, `PaperLib.FuzzyNumber.isClosed_levelSet`,
  `PaperLib.FuzzyNumber.isCompact_levelSet`, `PaperLib.FuzzyNumber.convex_levelSet`,
  `PaperLib.FuzzyNumber.nonempty_levelSet`, `PaperLib.FuzzyNumber.levelSet_subset_zero`,
  `PaperLib.FuzzyNumber.lower_le_upper`, `PaperLib.FuzzyNumber.levelSet_eq_Icc`,
  `PaperLib.FuzzyNumber.mem_levelSet_iff`.
- `PaperLib.FuzzyNumber.lower_le_lower_of_le`, `PaperLib.FuzzyNumber.upper_le_upper_of_le`,
  `PaperLib.FuzzyNumber.lower_zero_le_lower`, `PaperLib.FuzzyNumber.upper_le_upper_zero`,
  `PaperLib.FuzzyNumber.tendsto_lower_nhdsLT`, `PaperLib.FuzzyNumber.tendsto_upper_nhdsLT`,
  `PaperLib.FuzzyNumber.tendsto_lower_nhdsGT_zero`,
  `PaperLib.FuzzyNumber.tendsto_upper_nhdsGT_zero`.
- `PaperLib.FuzzyNumber.apply_eq_sSup_levelSet`, `PaperLib.FuzzyNumber.ext_iff_levelSet`,
  `PaperLib.FuzzyNumber.ext_iff_bounds`, `PaperLib.FuzzyNumber.ext_bounds`,
  `PaperLib.FuzzyNumber.isAdmissibleFuzzySet_zeroCut`.

## References

- R. Goetschel and W. Voxman, *Elementary fuzzy calculus*, Fuzzy Sets and Systems 18 (1986),
  31–43, doi:10.1016/0165-0114(86)90026-6.
- P. Diamond and P. Kloeden, *Metric Spaces of Fuzzy Sets: Theory and Applications*, World
  Scientific, 1994, doi:10.1142/2326.
* Hıfsı Altınok, Damla Yağdıran, *Lacunary statistical convergence of order beta in difference
  sequences of fuzzy numbers*, arXiv:1509.04529 (2015) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology

namespace PaperLib

/-- A real fuzzy number: a normalized, fuzzy-convex, upper semicontinuous membership function
`ℝ → [0, 1]` whose zero-level cut (closure of the strict support) is compact in `ℝ`. -/
@[ext]
structure FuzzyNumber where
  /-- The underlying membership function `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Membership values lie in `[0, 1]` everywhere on `ℝ`. -/
  unitInterval' : FuzzySet.IsUnitIntervalValued toFun Set.univ
  /-- Normality: there exists `t₀ : ℝ` with `toFun t₀ = 1`. -/
  normal' : ∃ t₀ : ℝ, toFun t₀ = 1
  /-- Fuzzy convexity of the membership function on `ℝ`. -/
  convex' : FuzzySet.IsConvexFuzzySet toFun Set.univ
  /-- Upper semicontinuity of the membership function. -/
  upperSemicontinuous' : UpperSemicontinuous toFun
  /-- Compactness of the zero-level cut `FuzzySet.alphaCut toFun Set.univ 0`. -/
  compactZeroCut' : IsCompact (FuzzySet.alphaCut toFun Set.univ 0)

namespace FuzzyNumber

/-- Coercion of a `FuzzyNumber` to its underlying membership function `ℝ → ℝ`. -/
instance instFunLike : FunLike FuzzyNumber ℝ ℝ where
  coe := FuzzyNumber.toFun
  coe_injective X Y h := by cases X; cases Y; congr

@[simp]
lemma coe_mk (f : ℝ → ℝ) (h₁ : FuzzySet.IsUnitIntervalValued f Set.univ)
    (h₂ : ∃ t₀ : ℝ, f t₀ = 1) (h₃ : FuzzySet.IsConvexFuzzySet f Set.univ)
    (h₄ : UpperSemicontinuous f) (h₅ : IsCompact (FuzzySet.alphaCut f Set.univ 0)) :
    ⇑(mk f h₁ h₂ h₃ h₄ h₅) = f := rfl

@[simp]
lemma toFun_eq_coe (X : FuzzyNumber) : X.toFun = (X : ℝ → ℝ) := rfl

/-- Every membership value `X t` lies in `[0, 1]`. -/
lemma mem_Icc (X : FuzzyNumber) (t : ℝ) : 0 ≤ X t ∧ X t ≤ 1 :=
  X.unitInterval'.mem_Icc (Set.mem_univ t)

/-- Every membership value `X t` is nonnegative. -/
lemma nonneg (X : FuzzyNumber) (t : ℝ) : 0 ≤ X t := (X.mem_Icc t).1

/-- Every membership value `X t` is at most `1`. -/
lemma le_one (X : FuzzyNumber) (t : ℝ) : X t ≤ 1 := (X.mem_Icc t).2

/-- Normality: every fuzzy number attains membership degree `1`. -/
theorem exists_eq_one (X : FuzzyNumber) : ∃ t₀ : ℝ, X t₀ = 1 := X.normal'

/-- Every fuzzy number defines a convex fuzzy set on `ℝ`. -/
theorem isConvexFuzzySet (X : FuzzyNumber) : FuzzySet.IsConvexFuzzySet X Set.univ := X.convex'

/-- Every fuzzy number is upper semicontinuous on `ℝ`. -/
theorem upperSemicontinuous (X : FuzzyNumber) : UpperSemicontinuous X := X.upperSemicontinuous'

/-- The zero-level topological $\alpha$-cut of every fuzzy number is compact. -/
theorem compactZeroCut (X : FuzzyNumber) : IsCompact (FuzzySet.alphaCut X Set.univ 0) :=
  X.compactZeroCut'

/-- The $\alpha$-level set `[X]^α` of a fuzzy number `X` at level `α : ℝ`. -/
noncomputable def levelSet (X : FuzzyNumber) (α : ℝ) : Set ℝ :=
  FuzzySet.alphaCut X Set.univ α

/-- Definitional unfolding of `FuzzyNumber.levelSet`. -/
lemma levelSet_def (X : FuzzyNumber) (α : ℝ) :
    X.levelSet α = FuzzySet.alphaCut X Set.univ α := by rw [levelSet]

/-- Characterization of `X.levelSet α` for `0 < α`. -/
@[grind =]
lemma levelSet_of_pos (X : FuzzyNumber) {α : ℝ} (hα : 0 < α) :
    X.levelSet α = {t : ℝ | α ≤ X t} := by
  rw [levelSet_def, FuzzySet.alphaCut_of_pos hα]
  ext t
  simp

/-- Characterization of `X.levelSet α` for `α ≤ 0`. -/
@[grind =]
lemma levelSet_of_nonpos (X : FuzzyNumber) {α : ℝ} (hα : α ≤ 0) :
    X.levelSet α = closure (FuzzySet.fuzzySupport X Set.univ) := by
  rw [levelSet_def, FuzzySet.alphaCut_of_nonpos hα]

/-- Membership characterization for `X.levelSet α` at `0 < α`. -/
@[simp, grind =]
lemma mem_levelSet_of_pos {X : FuzzyNumber} {α : ℝ} (hα : 0 < α) {t : ℝ} :
    t ∈ X.levelSet α ↔ α ≤ X t := by
  rw [levelSet_def, FuzzySet.mem_alphaCut_of_pos hα]
  simp

/-- The zero-level set `X.levelSet 0` equals `closure (FuzzySet.fuzzySupport X Set.univ)`. -/
@[simp, grind =]
lemma levelSet_zero (X : FuzzyNumber) :
    X.levelSet 0 = closure (FuzzySet.fuzzySupport X Set.univ) :=
  FuzzySet.alphaCut_zero X Set.univ

/-- Level sets of a fuzzy number are antitone in the threshold `α`. -/
theorem levelSet_antitone (X : FuzzyNumber) : Antitone X.levelSet :=
  FuzzySet.alphaCut_antitone X Set.univ

/-- Every level set `X.levelSet α` is closed in `ℝ`. -/
theorem isClosed_levelSet (X : FuzzyNumber) (α : ℝ) : IsClosed (X.levelSet α) := by
  rw [levelSet_def]
  refine FuzzySet.isClosed_alphaCut_of_isClosed_superlevel (fun c _ ↦ ?_) α
  simpa [Set.preimage, Set.Ici] using X.upperSemicontinuous.isClosed_preimage c

/-- Every level set `X.levelSet α` is contained in the zero-level set `X.levelSet 0`. -/
theorem levelSet_subset_zero (X : FuzzyNumber) (α : ℝ) : X.levelSet α ⊆ X.levelSet 0 := by
  by_cases hα : 0 ≤ α
  · exact X.levelSet_antitone hα
  · rw [X.levelSet_of_nonpos (not_le.mp hα).le, levelSet_zero]

/-- Every level set `X.levelSet α` is compact in `ℝ`. -/
theorem isCompact_levelSet (X : FuzzyNumber) (α : ℝ) : IsCompact (X.levelSet α) :=
  X.compactZeroCut.of_isClosed_subset (X.isClosed_levelSet α) (X.levelSet_subset_zero α)

/-- Every level set `X.levelSet α` is convex in `ℝ`. -/
theorem convex_levelSet (X : FuzzyNumber) (α : ℝ) : Convex ℝ (X.levelSet α) :=
  FuzzySet.convex_alphaCut convex_univ X.isConvexFuzzySet α

/-- Every level set `X.levelSet α` at level `α ≤ 1` is nonempty. -/
theorem nonempty_levelSet (X : FuzzyNumber) {α : ℝ} (hα : α ≤ 1) : (X.levelSet α).Nonempty := by
  obtain ⟨t₀, ht₀⟩ := X.exists_eq_one
  exact ⟨t₀, X.levelSet_antitone hα ((mem_levelSet_of_pos zero_lt_one).mpr ht₀.symm.le)⟩

/-- The lower endpoint `X⁻(α) = sInf (X.levelSet α)` of a fuzzy number `X`. -/
noncomputable def lower (X : FuzzyNumber) (α : ℝ) : ℝ := sInf (X.levelSet α)

/-- The upper endpoint `X⁺(α) = sSup (X.levelSet α)` of a fuzzy number `X`. -/
noncomputable def upper (X : FuzzyNumber) (α : ℝ) : ℝ := sSup (X.levelSet α)

/-- Definitional unfolding of `FuzzyNumber.lower`. -/
lemma lower_def (X : FuzzyNumber) (α : ℝ) : X.lower α = sInf (X.levelSet α) := by rw [lower]

/-- Definitional unfolding of `FuzzyNumber.upper`. -/
lemma upper_def (X : FuzzyNumber) (α : ℝ) : X.upper α = sSup (X.levelSet α) := by rw [upper]

private lemma bddBelow_levelSet (X : FuzzyNumber) (α : ℝ) : BddBelow (X.levelSet α) :=
  (X.isCompact_levelSet α).bddBelow

private lemma bddAbove_levelSet (X : FuzzyNumber) (α : ℝ) : BddAbove (X.levelSet α) :=
  (X.isCompact_levelSet α).bddAbove

private lemma lower_mem_levelSet (X : FuzzyNumber) {α : ℝ} (hα : α ≤ 1) :
    X.lower α ∈ X.levelSet α :=
  (X.isClosed_levelSet α).csInf_mem (X.nonempty_levelSet hα) (X.bddBelow_levelSet α)

private lemma upper_mem_levelSet (X : FuzzyNumber) {α : ℝ} (hα : α ≤ 1) :
    X.upper α ∈ X.levelSet α :=
  (X.isClosed_levelSet α).csSup_mem (X.nonempty_levelSet hα) (X.bddAbove_levelSet α)

/-- For every `α ≤ 1`, the lower level endpoint does not exceed the upper level endpoint. -/
theorem lower_le_upper (X : FuzzyNumber) {α : ℝ} (hα : α ≤ 1) : X.lower α ≤ X.upper α :=
  le_csSup (X.bddAbove_levelSet α) (X.lower_mem_levelSet hα)

/-- For every `α ≤ 1`, the level set `X.levelSet α` equals the closed interval
`Set.Icc (X.lower α) (X.upper α)`. -/
theorem levelSet_eq_Icc (X : FuzzyNumber) {α : ℝ} (hα : α ≤ 1) :
    X.levelSet α = Set.Icc (X.lower α) (X.upper α) :=
  eq_Icc_csInf_csSup_of_connected_bdd_closed
    ⟨X.nonempty_levelSet hα, Real.convex_iff_isPreconnected.mp (X.convex_levelSet α)⟩
    (X.bddBelow_levelSet α) (X.bddAbove_levelSet α) (X.isClosed_levelSet α)

/-- For every `α ≤ 1`, `t ∈ X.levelSet α` if and only if `X.lower α ≤ t ≤ X.upper α`. -/
lemma mem_levelSet_iff (X : FuzzyNumber) {α : ℝ} (hα : α ≤ 1) {t : ℝ} :
    t ∈ X.levelSet α ↔ X.lower α ≤ t ∧ t ≤ X.upper α := by
  rw [X.levelSet_eq_Icc hα, Set.mem_Icc]

/-- The lower endpoint function `X.lower` is nondecreasing on `(-∞, 1]`. -/
theorem lower_le_lower_of_le (X : FuzzyNumber) {α β : ℝ} (hαβ : α ≤ β) (hβ : β ≤ 1) :
    X.lower α ≤ X.lower β :=
  csInf_le_csInf (X.bddBelow_levelSet α) (X.nonempty_levelSet hβ) (X.levelSet_antitone hαβ)

/-- The upper endpoint function `X.upper` is nonincreasing on `(-∞, 1]`. -/
theorem upper_le_upper_of_le (X : FuzzyNumber) {α β : ℝ} (hαβ : α ≤ β) (hβ : β ≤ 1) :
    X.upper β ≤ X.upper α :=
  csSup_le_csSup (X.bddAbove_levelSet α) (X.nonempty_levelSet hβ) (X.levelSet_antitone hαβ)

/-- For every `α ≤ 1`, `X.lower 0 ≤ X.lower α`. -/
theorem lower_zero_le_lower (X : FuzzyNumber) {α : ℝ} (hα : α ≤ 1) :
    X.lower 0 ≤ X.lower α :=
  csInf_le_csInf (X.bddBelow_levelSet 0) (X.nonempty_levelSet hα) (X.levelSet_subset_zero α)

/-- For every `α ≤ 1`, `X.upper α ≤ X.upper 0`. -/
theorem upper_le_upper_zero (X : FuzzyNumber) {α : ℝ} (hα : α ≤ 1) :
    X.upper α ≤ X.upper 0 :=
  csSup_le_csSup (X.bddAbove_levelSet 0) (X.nonempty_levelSet hα) (X.levelSet_subset_zero α)

private lemma mem_levelSet_of_forall_Ioo {X : FuzzyNumber} {α t : ℝ} (hα : 0 < α)
    (ht : ∀ β ∈ Set.Ioo (0 : ℝ) α, t ∈ X.levelSet β) : t ∈ X.levelSet α := by
  rw [mem_levelSet_of_pos hα]
  refine le_of_forall_lt fun c hc ↦ ?_
  by_cases hc0 : c ≤ 0
  · exact hc0.trans_lt <| by
      have hb : α / 2 ∈ Set.Ioo (0 : ℝ) α := ⟨by linarith, by linarith⟩
      exact hb.1.trans_le ((mem_levelSet_of_pos hb.1).mp (ht (α / 2) hb))
  · have hmem : (c + α) / 2 ∈ Set.Ioo (0 : ℝ) α := ⟨by linarith [not_le.mp hc0], by linarith⟩
    have hle := (mem_levelSet_of_pos hmem.1).mp (ht ((c + α) / 2) hmem)
    linarith

/-- Left-continuity of the lower endpoint function `X.lower` at every `α ∈ Set.Ioc 0 1`. -/
theorem tendsto_lower_nhdsLT (X : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto X.lower (𝓝[<] α) (𝓝 (X.lower α)) := by
  have hmono : MonotoneOn X.lower (Set.Iio α) := fun β _ γ hγ hβγ ↦
    X.lower_le_lower_of_le hβγ (hγ.le.trans hα.2)
  have hbdd : BddAbove (X.lower '' Set.Iio α) :=
    ⟨X.lower α, by rintro _ ⟨β, hβ, rfl⟩; exact X.lower_le_lower_of_le hβ.le hα.2⟩
  have htend := hmono.tendsto_nhdsLT hbdd
  set ℓ := sSup (X.lower '' Set.Iio α)
  have hne : (Set.Iio α).Nonempty := ⟨0, hα.1⟩
  have hle : ℓ ≤ X.lower α :=
    csSup_le (hne.image _) (by rintro _ ⟨β, hβ, rfl⟩; exact X.lower_le_lower_of_le hβ.le hα.2)
  have hmem : ℓ ∈ X.levelSet α := by
    refine mem_levelSet_of_forall_Ioo hα.1 fun β hβ ↦ ?_
    rw [X.mem_levelSet_iff (hβ.2.le.trans hα.2)]
    refine ⟨le_csSup hbdd ⟨β, hβ.2, rfl⟩, csSup_le (hne.image _) ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    rcases le_total γ β with hγβ | hβγ
    · exact (X.lower_le_lower_of_le hγβ (hβ.2.le.trans hα.2)).trans
        (X.lower_le_upper (hβ.2.le.trans hα.2))
    · exact (X.lower_le_upper (hγ.le.trans hα.2)).trans
        (X.upper_le_upper_of_le hβγ (hγ.le.trans hα.2))
  have hge : X.lower α ≤ ℓ := csInf_le (X.bddBelow_levelSet α) hmem
  rwa [le_antisymm hle hge] at htend

/-- Left-continuity of the upper endpoint function `X.upper` at every `α ∈ Set.Ioc 0 1`. -/
theorem tendsto_upper_nhdsLT (X : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto X.upper (𝓝[<] α) (𝓝 (X.upper α)) := by
  have hanti : AntitoneOn X.upper (Set.Iio α) := fun β _ γ hγ hβγ ↦
    X.upper_le_upper_of_le hβγ (hγ.le.trans hα.2)
  have hbdd : BddBelow (X.upper '' Set.Iio α) :=
    ⟨X.upper α, by rintro _ ⟨β, hβ, rfl⟩; exact X.upper_le_upper_of_le hβ.le hα.2⟩
  have htend := hanti.tendsto_nhdsLT hbdd
  set u := sInf (X.upper '' Set.Iio α)
  have hne : (Set.Iio α).Nonempty := ⟨0, hα.1⟩
  have hge : X.upper α ≤ u :=
    le_csInf (hne.image _) (by rintro _ ⟨β, hβ, rfl⟩; exact X.upper_le_upper_of_le hβ.le hα.2)
  have hmem : u ∈ X.levelSet α := by
    refine mem_levelSet_of_forall_Ioo hα.1 fun β hβ ↦ ?_
    rw [X.mem_levelSet_iff (hβ.2.le.trans hα.2)]
    refine ⟨le_csInf (hne.image _) ?_, csInf_le hbdd ⟨β, hβ.2, rfl⟩⟩
    rintro _ ⟨γ, hγ, rfl⟩
    rcases le_total γ β with hγβ | hβγ
    · exact (X.lower_le_upper (hβ.2.le.trans hα.2)).trans
        (X.upper_le_upper_of_le hγβ (hβ.2.le.trans hα.2))
    · exact (X.lower_le_lower_of_le hβγ (hγ.le.trans hα.2)).trans
        (X.lower_le_upper (hγ.le.trans hα.2))
  have hle : u ≤ X.upper α := le_csSup (X.bddAbove_levelSet α) hmem
  rwa [le_antisymm hle hge] at htend

private lemma fuzzySupport_subset_Icc_Ioo_bounds (X : FuzzyNumber) :
    FuzzySet.fuzzySupport X Set.univ ⊆
      Set.Icc (sInf (X.lower '' Set.Ioo (0 : ℝ) 1)) (sSup (X.upper '' Set.Ioo (0 : ℝ) 1)) := by
  have hbdd_l : BddBelow (X.lower '' Set.Ioo (0 : ℝ) 1) :=
    ⟨X.lower 0, by rintro _ ⟨β, hβ, rfl⟩; exact X.lower_zero_le_lower hβ.2.le⟩
  have hbdd_u : BddAbove (X.upper '' Set.Ioo (0 : ℝ) 1) :=
    ⟨X.upper 0, by rintro _ ⟨β, hβ, rfl⟩; exact X.upper_le_upper_zero hβ.2.le⟩
  intro t ht
  rcases FuzzySet.mem_fuzzySupport.mp ht with ⟨_, htpos⟩
  let β := min (X t) (1 / 2 : ℝ)
  have hβ0 : 0 < β := lt_min htpos (by norm_num)
  have hβ1 : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hmem : t ∈ X.levelSet β := (mem_levelSet_of_pos hβ0).mpr (min_le_left _ _)
  rw [X.mem_levelSet_iff hβ1.le] at hmem
  exact ⟨(csInf_le hbdd_l ⟨β, ⟨hβ0, hβ1⟩, rfl⟩).trans hmem.1,
    hmem.2.trans (le_csSup hbdd_u ⟨β, ⟨hβ0, hβ1⟩, rfl⟩)⟩

/-- Right-continuity of the lower endpoint function `X.lower` at `0`. -/
theorem tendsto_lower_nhdsGT_zero (X : FuzzyNumber) :
    Tendsto X.lower (𝓝[>] (0 : ℝ)) (𝓝 (X.lower 0)) := by
  have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
  have hmono : MonotoneOn X.lower (Set.Ioo (0 : ℝ) 1) := fun β _ γ hγ hβγ ↦
    X.lower_le_lower_of_le hβγ hγ.2.le
  have hbdd : BddBelow (X.lower '' Set.Ioo (0 : ℝ) 1) :=
    ⟨X.lower 0, by rintro _ ⟨β, hβ, rfl⟩; exact X.lower_zero_le_lower hβ.2.le⟩
  have htend := hmono.tendsto_nhdsWithin_Ioo_right hne hbdd
  set a₀ := sInf (X.lower '' Set.Ioo (0 : ℝ) 1)
  have hge : X.lower 0 ≤ a₀ :=
    le_csInf (hne.image _) (by rintro _ ⟨β, hβ, rfl⟩; exact X.lower_zero_le_lower hβ.2.le)
  have hsub : X.levelSet 0 ⊆
      Set.Icc a₀ (sSup (X.upper '' Set.Ioo (0 : ℝ) 1)) := by
    rw [levelSet_zero]
    exact isClosed_Icc.closure_subset_iff.mpr (fuzzySupport_subset_Icc_Ioo_bounds X)
  have hle : a₀ ≤ X.lower 0 := (hsub (X.lower_mem_levelSet zero_le_one)).1
  rwa [le_antisymm hle hge] at htend

/-- Right-continuity of the upper endpoint function `X.upper` at `0`. -/
theorem tendsto_upper_nhdsGT_zero (X : FuzzyNumber) :
    Tendsto X.upper (𝓝[>] (0 : ℝ)) (𝓝 (X.upper 0)) := by
  have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
  have hanti : AntitoneOn X.upper (Set.Ioo (0 : ℝ) 1) := fun β _ γ hγ hβγ ↦
    X.upper_le_upper_of_le hβγ hγ.2.le
  have hbdd : BddAbove (X.upper '' Set.Ioo (0 : ℝ) 1) :=
    ⟨X.upper 0, by rintro _ ⟨β, hβ, rfl⟩; exact X.upper_le_upper_zero hβ.2.le⟩
  have htend := hanti.tendsto_nhdsWithin_Ioo_right hne hbdd
  set b₀ := sSup (X.upper '' Set.Ioo (0 : ℝ) 1)
  have hle : b₀ ≤ X.upper 0 :=
    csSup_le (hne.image _) (by rintro _ ⟨β, hβ, rfl⟩; exact X.upper_le_upper_zero hβ.2.le)
  have hsub : X.levelSet 0 ⊆
      Set.Icc (sInf (X.lower '' Set.Ioo (0 : ℝ) 1)) b₀ := by
    rw [levelSet_zero]
    exact isClosed_Icc.closure_subset_iff.mpr (fuzzySupport_subset_Icc_Ioo_bounds X)
  have hge : X.upper 0 ≤ b₀ := (hsub (X.upper_mem_levelSet zero_le_one)).2
  rwa [le_antisymm hle hge] at htend

/-- Pointwise Negoita–Ralescu resolution identity: `X t` is the supremum of `0` and all
`α ∈ Set.Ioc 0 1` with `t ∈ X.levelSet α`. -/
theorem apply_eq_sSup_levelSet (X : FuzzyNumber) (t : ℝ) :
    X t = sSup ({(0 : ℝ)} ∪ {α : ℝ | α ∈ Set.Ioc (0 : ℝ) 1 ∧ t ∈ X.levelSet α}) := by
  let S : Set ℝ := {(0 : ℝ)} ∪ {α : ℝ | α ∈ Set.Ioc (0 : ℝ) 1 ∧ t ∈ X.levelSet α}
  have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
  have hbdd : BddAbove S := ⟨1, fun α hα ↦ by
    rcases hα with rfl | ⟨hα, _⟩
    · exact zero_le_one
    · exact hα.2⟩
  refine le_antisymm ?_ (csSup_le hne fun α hα ↦ ?_)
  · by_cases hpos : 0 < X t
    · exact le_csSup hbdd (Or.inr ⟨⟨hpos, X.le_one t⟩, (mem_levelSet_of_pos hpos).mpr le_rfl⟩)
    · have ht0 : X t = 0 := le_antisymm (not_lt.mp hpos) (X.nonneg t)
      rw [ht0]
      exact le_csSup hbdd (Or.inl rfl)
  · rcases hα with rfl | ⟨hα, htmem⟩
    · exact X.nonneg t
    · exact (mem_levelSet_of_pos hα.1).mp htmem

/-- Negoita–Ralescu uniqueness: two fuzzy numbers are equal if and only if their `α`-level sets
coincide for all `α ∈ Set.Icc 0 1`. -/
theorem ext_iff_levelSet {X Y : FuzzyNumber} :
    X = Y ↔ ∀ α ∈ Set.Icc (0 : ℝ) 1, X.levelSet α = Y.levelSet α := by
  refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext t
  rw [toFun_eq_coe, toFun_eq_coe, apply_eq_sSup_levelSet, apply_eq_sSup_levelSet]
  congr 2
  ext α
  exact and_congr_right fun hα ↦ by rw [h α (Set.Ioc_subset_Icc_self hα)]

/-- Two fuzzy numbers are equal if and only if their lower and upper endpoints coincide for all
`α ∈ Set.Icc 0 1`. -/
theorem ext_iff_bounds {X Y : FuzzyNumber} :
    X = Y ↔ ∀ α ∈ Set.Icc (0 : ℝ) 1, X.lower α = Y.lower α ∧ X.upper α = Y.upper α := by
  rw [ext_iff_levelSet]
  refine ⟨fun h α hα ↦ ?_, fun h α hα ↦ ?_⟩
  · simp [lower_def, upper_def, h α hα]
  · rw [X.levelSet_eq_Icc hα.2, Y.levelSet_eq_Icc hα.2, (h α hα).1, (h α hα).2]

/-- Two fuzzy numbers with identical lower and upper endpoints on `Set.Icc 0 1` are equal. -/
theorem ext_bounds {X Y : FuzzyNumber}
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1, X.lower α = Y.lower α ∧ X.upper α = Y.upper α) : X = Y :=
  ext_iff_bounds.mpr h

/-- Compatibility with `FuzzySet.IsAdmissibleFuzzySet`: every fuzzy number `X` restricts to an
admissible fuzzy set on its compact zero-level cut `X.levelSet 0`. -/
theorem isAdmissibleFuzzySet_zeroCut (X : FuzzyNumber) :
    FuzzySet.IsAdmissibleFuzzySet X (X.levelSet 0) :=
  { mem_Icc := fun z _ ↦ X.mem_Icc z
    domain_nonempty := X.nonempty_levelSet zero_le_one
    domain_isClosed := X.isClosed_levelSet 0
    domain_isCompact := X.isCompact_levelSet 0
    domain_convex := X.convex_levelSet 0
    isClosed_superlevel := fun a _ ↦
      (X.isClosed_levelSet 0).inter (X.upperSemicontinuous.isClosed_preimage a)
    convex_fuzzy := fun x _ y _ t ht0 ht1 ↦
      X.isConvexFuzzySet (Set.mem_univ x) (Set.mem_univ y) ht0 ht1
    exists_eq_one := by
      obtain ⟨t₀, ht₀⟩ := X.exists_eq_one
      exact ⟨t₀, X.levelSet_antitone zero_le_one
        ((mem_levelSet_of_pos zero_lt_one).mpr ht₀.symm.le), ht₀⟩ }

end FuzzyNumber

end PaperLib
