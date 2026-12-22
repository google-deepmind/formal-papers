module

public import PaperLib.Analysis.LipschitzSelection.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Balanced-Refinement Conjectures, Equivalence, Base Cases, and Norm-Equivalence Invariance

Formalization (under standard Lean axioms) of Shvartsman's open balanced-refinement conjectures for
Lipschitz selections
of set-valued mappings `F: M → Set X` from an extended pseudometric space `M` into
`Metric.compactConvexDimLe m X` (`𝓚_m(X)`), following the `RiemannHypothesis` pattern
(`PaperLib/CONJECTURES.md`):

1. **Balanced-refinement core and stabilization conjectures**: object-wise predicates
   `Metric.BalancedRefinementCoreConjectureFor` and
   `Metric.BalancedRefinementStabilizationConjectureFor` together with universe-polymorphic global
   statements `Metric.BalancedRefinementCoreConjecture` and
   `Metric.BalancedRefinementStabilizationConjecture`, complete with `_def` and `@[simp, grind =]`
   `_iff` unfolding lemmas.
2. **Unconditional equivalence**: `Metric.balancedRefinementCoreConjectureFor_iff_stabilization` and
   `Metric.balancedRefinementCoreConjecture_iff_stabilization`, showing under standard Lean axioms
   that the core
   conjecture and the core-free stabilization conjecture are
   logically equivalent for all `M`, `X`, and `m: ℕ`.
3. **Unconditional `m = 0` base case**: exact evaluations of `Metric.finitenessExponent 0 X` and
   `Metric.finitenessNumber 0 X` across `[Subsingleton X]` and `[Nontrivial X]`, singleton-family
   core and fixed-point theorems (`Metric.hasLipschitzSelection_of_mem_compactConvexDimLe_zero`,
   `Metric.isGammaCore_of_mem_compactConvexDimLe_zero`), and unconditional validity of both
   conjectures at `m = 0` (`Metric.balancedRefinementCoreConjectureFor_zero`,
   `Metric.balancedRefinementStabilizationConjectureFor_zero`,
   `Metric.balancedRefinementCoreConjecture_zero`,
   `Metric.balancedRefinementStabilizationConjecture_zero`).
4. **Finiteness Principle, norm-equivalence invariance, and sharpness**: quantitative finiteness
   principle predicate `Metric.HasFinitenessPrinciple`, conditional core-to-selection bridge
   `Metric.BalancedRefinementCoreConjectureFor.exists_hasFinitenessPrinciple`, invariance of
   `Metric.compactConvexDimLe`, `Metric.finitenessExponent`, and `Metric.finitenessNumber` under
   continuous linear equivalences, quantitative Banach–Mazur norm-equivalence transport
   `Metric.hasFinitenessPrinciple_of_continuousLinearEquiv` with constant `α ^ 2 * γ`, and a sharp
   `[Nontrivial]` two-point counterexample `Metric.not_isGammaCore_zero_of_finset_one` showing that
   `finitenessNumber 0 ℝ = 2` cannot be lowered to `1`.

## Main declarations

* `Metric.BalancedRefinementCoreConjectureFor`, `Metric.BalancedRefinementCoreConjecture`,
  `Metric.balancedRefinementCoreConjectureFor_def`, `Metric.balancedRefinementCoreConjecture_def`,
  `Metric.balancedRefinementCoreConjectureFor_iff`, `Metric.balancedRefinementCoreConjecture_iff`.
* `Metric.BalancedRefinementStabilizationConjectureFor`,
  `Metric.BalancedRefinementStabilizationConjecture`,
  `Metric.balancedRefinementStabilizationConjectureFor_def`,
  `Metric.balancedRefinementStabilizationConjecture_def`,
  `Metric.balancedRefinementStabilizationConjectureFor_iff`,
  `Metric.balancedRefinementStabilizationConjecture_iff`.
* `Metric.balancedRefinementCoreConjectureFor_iff_stabilization`,
  `Metric.balancedRefinementCoreConjecture_iff_stabilization`.
* `Metric.finitenessExponent_zero_of_subsingleton`, `Metric.finitenessNumber_zero_of_subsingleton`,
  `Metric.finitenessExponent_zero_of_nontrivial`, `Metric.finitenessNumber_zero_of_nontrivial`,
  `Metric.hasLipschitzSelection_of_mem_compactConvexDimLe_zero`,
  `Metric.isGammaCore_of_mem_compactConvexDimLe_zero`,
  `Metric.balancedRefinementCoreConjectureFor_zero`,
  `Metric.balancedRefinementStabilizationConjectureFor_zero`,
  `Metric.balancedRefinementCoreConjecture_zero`,
  `Metric.balancedRefinementStabilizationConjecture_zero`.
* `Metric.HasFinitenessPrinciple`, `Metric.hasFinitenessPrinciple_def`,
  `Metric.hasFinitenessPrinciple_iff`, `Metric.hasFinitenessPrinciple_zero`,
  `Metric.finitenessExponent_congr`, `Metric.finitenessNumber_congr`,
  `Metric.image_mem_compactConvexDimLe`, `Metric.preimage_mem_compactConvexDimLe_iff`,
  `Metric.smul_mem_compactConvexDimLe`, `Metric.hasFinitenessPrinciple_of_continuousLinearEquiv`,
  `Metric.not_isGammaCore_zero_of_finset_one`.

## References

* Pavel Shvartsman, *On the Core of a Low Dimensional Set-Valued Mapping*, arXiv:2102.07609
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set
open scoped NNReal ENNReal Pointwise

namespace Metric

/-! ### 1. Shvartsman's balanced-refinement core and stabilization conjectures -/

section ConjectureStatements

/-- Shvartsman's balanced-refinement core conjecture for a fixed
extended pseudometric space `M`, real normed space `X`, and dimension bound `m: ℕ`: there exist
`γ ≥ 1` and a parameter list `lams` of length `finitenessExponent m X` with entries `≥ 1` such that
every `F: M → Set X` valued in `compactConvexDimLe m X` and satisfying the
`(finitenessNumber m X, 1)`-finite Lipschitz selection condition has
`iteratedBalancedRefinement lams F` as a `γ`-core. -/
def BalancedRefinementCoreConjectureFor (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (m : ℕ) : Prop :=
  ∃ (γ : ℝ≥0) (lams : List ℝ≥0),
    1 ≤ γ ∧ lams.length = finitenessExponent m X ∧ (∀ μ ∈ lams, 1 ≤ μ) ∧
      ∀ F : M → Set X, (∀ x, F x ∈ compactConvexDimLe m X) →
        HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
          IsGammaCore m γ F (iteratedBalancedRefinement lams F)

/-- Definitional expansion of `Metric.BalancedRefinementCoreConjectureFor`. -/
theorem balancedRefinementCoreConjectureFor_def (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (m : ℕ) :
    BalancedRefinementCoreConjectureFor M X m =
      ∃ (γ : ℝ≥0) (lams : List ℝ≥0),
        1 ≤ γ ∧ lams.length = finitenessExponent m X ∧ (∀ μ ∈ lams, 1 ≤ μ) ∧
          ∀ F : M → Set X, (∀ x, F x ∈ compactConvexDimLe m X) →
            HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
              IsGammaCore m γ F (iteratedBalancedRefinement lams F) := rfl

@[simp, grind =]
theorem balancedRefinementCoreConjectureFor_iff {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} :
    BalancedRefinementCoreConjectureFor M X m ↔
      ∃ (γ : ℝ≥0) (lams : List ℝ≥0),
        1 ≤ γ ∧ lams.length = finitenessExponent m X ∧ (∀ μ ∈ lams, 1 ≤ μ) ∧
          ∀ F : M → Set X, (∀ x, F x ∈ compactConvexDimLe m X) →
            HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
              IsGammaCore m γ F (iteratedBalancedRefinement lams F) := Iff.rfl

/-- Global form of Shvartsman's balanced-refinement core conjecture at dimension
bound `m: ℕ`, universally quantified over all extended pseudometric spaces `M: Type u` and real
Banach spaces `X: Type v`. -/
def BalancedRefinementCoreConjecture.{u, v} (m : ℕ) : Prop :=
  ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X], BalancedRefinementCoreConjectureFor M X m

/-- Definitional expansion of `Metric.BalancedRefinementCoreConjecture`. -/
theorem balancedRefinementCoreConjecture_def.{u, v} (m : ℕ) :
    BalancedRefinementCoreConjecture.{u, v} m =
      ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [CompleteSpace X], BalancedRefinementCoreConjectureFor M X m := rfl

@[simp, grind =]
theorem balancedRefinementCoreConjecture_iff.{u, v} {m : ℕ} :
    BalancedRefinementCoreConjecture.{u, v} m ↔
      ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [CompleteSpace X], BalancedRefinementCoreConjectureFor M X m := Iff.rfl

/-- Conditional instantiation of `BalancedRefinementCoreConjecture` at a concrete extended
pseudometric space `M` and real Banach space `X`. -/
theorem BalancedRefinementCoreConjecture.forSpace.{u, v} {m : ℕ}
    (h : BalancedRefinementCoreConjecture.{u, v} m) (M : Type u) [PseudoEMetricSpace M]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    BalancedRefinementCoreConjectureFor M X m :=
  h M X

/-- Shvartsman's balanced-refinement stabilization conjecture (
 ) for a fixed extended pseudometric space `M`, real normed space `X`, and dimension
bound `m: ℕ`: there exists a parameter list `lams` of length `finitenessExponent m X + 1` with
entries `≥ 1` such that for every `F: M → Set X` valued in `compactConvexDimLe m X` and satisfying
the `(finitenessNumber m X, 1)`-finite Lipschitz selection condition, the `ℓ`-th iterate
`iteratedBalancedRefinement lams.dropLast F` is pointwise nonempty and equals the `(ℓ + 1)`-st
iterate `iteratedBalancedRefinement lams F`. -/
def BalancedRefinementStabilizationConjectureFor (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (m : ℕ) : Prop :=
  ∃ lams : List ℝ≥0,
    lams.length = finitenessExponent m X + 1 ∧ (∀ μ ∈ lams, 1 ≤ μ) ∧
      ∀ F : M → Set X, (∀ x, F x ∈ compactConvexDimLe m X) →
        HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
          (∀ x, (iteratedBalancedRefinement lams.dropLast F x).Nonempty) ∧
            ∀ x, iteratedBalancedRefinement lams F x =
              iteratedBalancedRefinement lams.dropLast F x

/-- Definitional expansion of `Metric.BalancedRefinementStabilizationConjectureFor`. -/
theorem balancedRefinementStabilizationConjectureFor_def (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (m : ℕ) :
    BalancedRefinementStabilizationConjectureFor M X m =
      ∃ lams : List ℝ≥0,
        lams.length = finitenessExponent m X + 1 ∧ (∀ μ ∈ lams, 1 ≤ μ) ∧
          ∀ F : M → Set X, (∀ x, F x ∈ compactConvexDimLe m X) →
            HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
              (∀ x, (iteratedBalancedRefinement lams.dropLast F x).Nonempty) ∧
                ∀ x, iteratedBalancedRefinement lams F x =
                  iteratedBalancedRefinement lams.dropLast F x := rfl

@[simp, grind =]
theorem balancedRefinementStabilizationConjectureFor_iff {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} :
    BalancedRefinementStabilizationConjectureFor M X m ↔
      ∃ lams : List ℝ≥0,
        lams.length = finitenessExponent m X + 1 ∧ (∀ μ ∈ lams, 1 ≤ μ) ∧
          ∀ F : M → Set X, (∀ x, F x ∈ compactConvexDimLe m X) →
            HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
              (∀ x, (iteratedBalancedRefinement lams.dropLast F x).Nonempty) ∧
                ∀ x, iteratedBalancedRefinement lams F x =
                  iteratedBalancedRefinement lams.dropLast F x := Iff.rfl

/-- Global form of Shvartsman's balanced-refinement stabilization conjecture at
dimension bound `m: ℕ`, universally quantified over all extended pseudometric spaces `M: Type u`
and real Banach spaces `X: Type v`. -/
def BalancedRefinementStabilizationConjecture.{u, v} (m : ℕ) : Prop :=
  ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X], BalancedRefinementStabilizationConjectureFor M X m

/-- Definitional expansion of `Metric.BalancedRefinementStabilizationConjecture`. -/
theorem balancedRefinementStabilizationConjecture_def.{u, v} (m : ℕ) :
    BalancedRefinementStabilizationConjecture.{u, v} m =
      ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [CompleteSpace X], BalancedRefinementStabilizationConjectureFor M X m := rfl

@[simp, grind =]
theorem balancedRefinementStabilizationConjecture_iff.{u, v} {m : ℕ} :
    BalancedRefinementStabilizationConjecture.{u, v} m ↔
      ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        [CompleteSpace X], BalancedRefinementStabilizationConjectureFor M X m := Iff.rfl

/-- Conditional instantiation of `BalancedRefinementStabilizationConjecture` at a concrete extended
pseudometric space `M` and real Banach space `X`. -/
theorem BalancedRefinementStabilizationConjecture.forSpace.{u, v} {m : ℕ}
    (h : BalancedRefinementStabilizationConjecture.{u, v} m) (M : Type u) [PseudoEMetricSpace M]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    BalancedRefinementStabilizationConjectureFor M X m :=
  h M X

end ConjectureStatements

/-! ### 2. Equivalence (under standard Lean axioms) between the core and stabilization conjectures
-/

section ConjectureEquivalence

/-- Equivalence (under standard Lean axioms) between `BalancedRefinementCoreConjectureFor M X m`
 and
`BalancedRefinementStabilizationConjectureFor M X m`. -/
theorem balancedRefinementCoreConjectureFor_iff_stabilization {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} :
    BalancedRefinementCoreConjectureFor M X m ↔
      BalancedRefinementStabilizationConjectureFor M X m := by
  constructor
  · rintro ⟨γ, lams, hγ, hlen, hlams, hcore⟩
    refine ⟨lams ++ [γ], by simp [hlen], ?_, fun F hF hFS ↦ ?_⟩
    · intro μ hμ
      rcases List.mem_append.mp hμ with hmem | hmem
      · exact hlams μ hmem
      · simpa [List.mem_singleton.mp hmem] using hγ
    · simpa only [List.dropLast_concat] using
        (isGammaCore_iteratedBalancedRefinement_iff (zero_lt_one.trans_le hγ) hF).mp
          (hcore F hF hFS)
  · rintro ⟨lams, hlen, hlams, hstab⟩
    have hne : lams ≠ [] := by
      rintro rfl
      simp at hlen
    refine ⟨lams.getLast hne, lams.dropLast, hlams _ (List.getLast_mem hne),
      by simp [List.length_dropLast, hlen],
      fun μ hμ ↦ hlams μ (List.dropLast_subset lams hμ), fun F hF hFS ↦ ?_⟩
    have hγ_pos : 0 < lams.getLast hne := zero_lt_one.trans_le (hlams _ (List.getLast_mem hne))
    rw [isGammaCore_iteratedBalancedRefinement_iff hγ_pos hF, List.dropLast_append_getLast hne]
    exact hstab F hF hFS

/-- Conditional forward implication from the core conjecture to the stabilization conjecture on a
fixed `(M, X, m)`. -/
theorem BalancedRefinementCoreConjectureFor.stabilization {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    (h : BalancedRefinementCoreConjectureFor M X m) :
    BalancedRefinementStabilizationConjectureFor M X m :=
  balancedRefinementCoreConjectureFor_iff_stabilization.mp h

/-- Conditional reverse implication from the stabilization conjecture to the core conjecture on a
fixed `(M, X, m)`. -/
theorem BalancedRefinementStabilizationConjectureFor.core {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    (h : BalancedRefinementStabilizationConjectureFor M X m) :
    BalancedRefinementCoreConjectureFor M X m :=
  balancedRefinementCoreConjectureFor_iff_stabilization.mpr h

/-- Global equivalence (under standard Lean axioms) between `BalancedRefinementCoreConjecture.{u, v}
  m` and
`BalancedRefinementStabilizationConjecture.{u, v} m`. -/
theorem balancedRefinementCoreConjecture_iff_stabilization.{u, v} (m : ℕ) :
    BalancedRefinementCoreConjecture.{u, v} m ↔
      BalancedRefinementStabilizationConjecture.{u, v} m := by
  simp only [balancedRefinementCoreConjecture_iff,
    balancedRefinementStabilizationConjecture_iff,
    balancedRefinementCoreConjectureFor_iff_stabilization]

end ConjectureEquivalence

/-! ### 3. Unconditional zero-dimensional base case (`m = 0`) -/

section ZeroDimBaseCase

@[simp, grind =]
theorem finitenessExponent_zero_of_subsingleton (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Subsingleton X] : finitenessExponent 0 X = 0 := by
  rw [finitenessExponent_def, rank_subsingleton']
  simp

@[simp, grind =]
theorem finitenessNumber_zero_of_subsingleton (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Subsingleton X] : finitenessNumber 0 X = 1 := by
  rw [finitenessNumber_def, finitenessExponent_zero_of_subsingleton]
  rfl

@[simp, grind =]
theorem finitenessExponent_zero_of_nontrivial (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] : finitenessExponent 0 X = 1 := by
  have hpos : (0 : Cardinal) < Module.rank ℝ X := rank_pos_iff_nontrivial.mpr inferInstance
  have hone : ((0 + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ X := by
    rcases lt_or_ge (Module.rank ℝ X) Cardinal.aleph0 with hlt | hge
    · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
      rw [hn] at hpos ⊢
      have hn_pos : 0 < n := by exact_mod_cast hpos
      exact Nat.cast_le.mpr hn_pos
    · exact Cardinal.natCast_lt_aleph0.le.trans hge
  rw [finitenessExponent_def, min_eq_left hone, Cardinal.toNat_natCast]

@[simp, grind =]
theorem finitenessNumber_zero_of_nontrivial (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] : finitenessNumber 0 X = 2 := by
  rw [finitenessNumber_def, finitenessExponent_zero_of_nontrivial]
  rfl

/-- Every zero-dimensional (singleton-valued) mapping `F : M → compactConvexDimLe 0 X` satisfying
the `(2, 1)`-finite Lipschitz selection condition admits a global `1`-Lipschitz selection. -/
theorem hasLipschitzSelection_of_mem_compactConvexDimLe_zero {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : M → Set X}
    (hF : ∀ x, F x ∈ compactConvexDimLe 0 X) (hFS : HasFinsetLipschitzSelection F 2 1) :
    HasLipschitzSelection F 1 := by
  choose g hg using fun x ↦ mem_compactConvexDimLe_zero_iff_exists_singleton.mp (hF x)
  refine ⟨g, fun x ↦ by simp [hg x], fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp
  · let S : Finset M :=
      ⟨x ::ₘ {y}, Multiset.nodup_cons.mpr ⟨by simp [hxy], Multiset.nodup_singleton y⟩⟩
    obtain ⟨f, hfF, hflip⟩ := hFS S (by simp [S])
    let x' : S := ⟨x, Multiset.mem_cons_self x {y}⟩
    let y' : S := ⟨y, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self y)⟩
    have hfx : f x' = g x := Set.mem_singleton_iff.mp (hg x ▸ hfF x')
    have hfy : f y' = g y := Set.mem_singleton_iff.mp (hg y ▸ hfF y')
    have hxy_lip : edist (f x') (f y') ≤ (1 : ℝ≥0∞) * edist x y := hflip x' y'
    rwa [hfx, hfy] at hxy_lip

/-- For `m = 0`, every singleton-valued mapping `F : M → compactConvexDimLe 0 X` satisfying the
`(2, 1)`-finite Lipschitz selection condition is already a `1`-core of itself and is fixed by
`balancedRefinement lam` for every `1 ≤ lam`. -/
theorem isGammaCore_of_mem_compactConvexDimLe_zero {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : M → Set X}
    (hF : ∀ x, F x ∈ compactConvexDimLe 0 X) (hFS : HasFinsetLipschitzSelection F 2 1) :
    IsGammaCore 0 1 F F ∧ ∀ lam : ℝ≥0, 1 ≤ lam → balancedRefinement lam F = F := by
  obtain ⟨g, hg⟩ := hasLipschitzSelection_of_mem_compactConvexDimLe_zero hF hFS
  have hbal : ∀ lam : ℝ≥0, 1 ≤ lam → balancedRefinement lam F = F := by
    intro lam hlam
    funext x
    obtain ⟨a, ha⟩ := mem_compactConvexDimLe_zero_iff_exists_singleton.mp (hF x)
    have hgx : g x = a := Set.mem_singleton_iff.mp (ha ▸ hg.1 x)
    refine Subset.antisymm (balancedRefinement_subset lam F x) ?_
    rw [ha, Set.singleton_subset_iff, ← hgx]
    exact (hg.mono_const hlam).mem_balancedRefinement x
  refine ⟨?_, hbal⟩
  rw [isGammaCore_iff_balancedRefinement_eq_self]
  exact ⟨zero_lt_one, hF, fun _ ↦ Subset.rfl, fun x ↦ congrFun (hbal 1 le_rfl) x⟩

/-- Unconditional validity of `BalancedRefinementCoreConjectureFor M X 0` for every extended
pseudometric space `M` and real normed vector space `X` (handling both `[Subsingleton X]` and
`[Nontrivial X]`). -/
theorem balancedRefinementCoreConjectureFor_zero (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] : BalancedRefinementCoreConjectureFor M X 0 := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · refine ⟨1, [], le_rfl, ?_, by simp, fun F hF _ ↦ ?_⟩
    · simp [@finitenessExponent_zero_of_subsingleton X _ _ hsub]
    · rw [iteratedBalancedRefinement_nil, isGammaCore_iff_balancedRefinement_eq_self]
      refine ⟨zero_lt_one, hF, fun _ ↦ Subset.rfl, fun x ↦ ?_⟩
      refine Subset.antisymm (balancedRefinement_subset 1 F x) fun v _ ↦ ?_
      have hsel : IsLipschitzSelection F 1 (fun _ : M ↦ (0 : X)) := by
        refine ⟨fun z ↦ ?_, (LipschitzWith.const 0).weaken zero_le_one⟩
        obtain ⟨w, hw⟩ := (hF z).1
        exact hsub.elim w 0 ▸ hw
      exact hsub.elim 0 v ▸ hsel.mem_balancedRefinement x
  · refine ⟨1, [1], le_rfl, ?_, by simp, fun F hF hFS ↦ ?_⟩
    · simp [@finitenessExponent_zero_of_nontrivial X _ _ hnontriv]
    · rw [@finitenessNumber_zero_of_nontrivial X _ _ hnontriv] at hFS
      obtain ⟨hcore, hbal⟩ := isGammaCore_of_mem_compactConvexDimLe_zero hF hFS
      simpa only [iteratedBalancedRefinement_singleton, hbal 1 le_rfl] using hcore

/-- Unconditional validity of `BalancedRefinementStabilizationConjectureFor M X 0` for every
extended pseudometric space `M` and real normed vector space `X`. -/
theorem balancedRefinementStabilizationConjectureFor_zero (M X : Type*) [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    BalancedRefinementStabilizationConjectureFor M X 0 :=
  (balancedRefinementCoreConjectureFor_zero M X).stabilization

/-- Unconditional global zero-dimensional core conjecture `BalancedRefinementCoreConjecture 0`. -/
theorem balancedRefinementCoreConjecture_zero.{u, v} :
    BalancedRefinementCoreConjecture.{u, v} 0 :=
  fun M _ X _ _ _ ↦ balancedRefinementCoreConjectureFor_zero M X

/-- Unconditional global zero-dimensional stabilization conjecture
`BalancedRefinementStabilizationConjecture 0`. -/
theorem balancedRefinementStabilizationConjecture_zero.{u, v} :
    BalancedRefinementStabilizationConjecture.{u, v} 0 :=
  fun M _ X _ _ _ ↦ balancedRefinementStabilizationConjectureFor_zero M X

end ZeroDimBaseCase

/-! ### 4. Finiteness Principle, norm-equivalence invariance, and `m = 0` sharpness -/

section FinitenessPrincipleInvariance

/-- Quantitative Finiteness Principle for Lipschitz selections into `compactConvexDimLe m X` with
constant `γ > 0`: every `F : M → Set X` valued in `compactConvexDimLe m X` that admits
`1`-Lipschitz selections on all subsets of cardinality at most `finitenessNumber m X` admits a
global `γ`-Lipschitz selection. -/
def HasFinitenessPrinciple (M X : Type*) [PseudoEMetricSpace M] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (m : ℕ) (γ : ℝ≥0) : Prop :=
  0 < γ ∧ ∀ F : M → Set X, (∀ x, F x ∈ compactConvexDimLe m X) →
    HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
      HasLipschitzSelection F γ

/-- Definitional expansion of `Metric.HasFinitenessPrinciple`. -/
theorem hasFinitenessPrinciple_def (M X : Type*) [PseudoEMetricSpace M] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (m : ℕ) (γ : ℝ≥0) :
    HasFinitenessPrinciple M X m γ =
      (0 < γ ∧ ∀ F : M → Set X, (∀ x, F x ∈ compactConvexDimLe m X) →
        HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
          HasLipschitzSelection F γ) := rfl

@[simp, grind =]
theorem hasFinitenessPrinciple_iff {M X : Type*} [PseudoEMetricSpace M] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {m : ℕ} {γ : ℝ≥0} :
    HasFinitenessPrinciple M X m γ ↔
      0 < γ ∧ ∀ F : M → Set X, (∀ x, F x ∈ compactConvexDimLe m X) →
        HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
          HasLipschitzSelection F γ := Iff.rfl

/-- Monotonicity of `HasFinitenessPrinciple` in the global Lipschitz constant `γ`. -/
theorem HasFinitenessPrinciple.mono_const {M X : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {γ₁ γ₂ : ℝ≥0} (hγ : γ₁ ≤ γ₂)
    (h : HasFinitenessPrinciple M X m γ₁) : HasFinitenessPrinciple M X m γ₂ :=
  ⟨h.1.trans_le hγ, fun F hF hFS ↦ (h.2 F hF hFS).mono_const hγ⟩

/-- Unconditional Finiteness Principle `HasFinitenessPrinciple M X 0 1` at `m = 0` for all `M` and
`X`. -/
theorem hasFinitenessPrinciple_zero (M X : Type*) [PseudoEMetricSpace M] [NormedAddCommGroup X]
    [NormedSpace ℝ X] : HasFinitenessPrinciple M X 0 1 := by
  refine ⟨zero_lt_one, fun F hF hFS ↦ ?_⟩
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · refine ⟨fun _ ↦ 0, fun x ↦ ?_, (LipschitzWith.const 0).weaken zero_le_one⟩
    obtain ⟨w, hw⟩ := (hF x).1
    exact hsub.elim w 0 ▸ hw
  · rw [@finitenessNumber_zero_of_nontrivial X _ _ hnontriv] at hFS
    exact hasLipschitzSelection_of_mem_compactConvexDimLe_zero hF hFS

/-- Conditional core-to-selection bridge: if `X` admits a `C`-Hausdorff-Lipschitz selector `st` on
`compactConvexDimLe m X` (`0 < C`), then `BalancedRefinementCoreConjectureFor M X m` implies
`HasFinitenessPrinciple M X m (C * γ)` for some `1 ≤ γ`. -/
theorem BalancedRefinementCoreConjectureFor.exists_hasFinitenessPrinciple {M X : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    (hconj : BalancedRefinementCoreConjectureFor M X m) {C : ℝ≥0} (hC : 0 < C) (st : Set X → X)
    (hst_mem : ∀ K ∈ compactConvexDimLe m X, st K ∈ K)
    (hst_lip : ∀ K₁ ∈ compactConvexDimLe m X, ∀ K₂ ∈ compactConvexDimLe m X,
      edist (st K₁) (st K₂) ≤ (C : ℝ≥0∞) * Metric.hausdorffEDist K₁ K₂) :
    ∃ γ : ℝ≥0, 1 ≤ γ ∧ HasFinitenessPrinciple M X m (C * γ) := by
  obtain ⟨γ, lams, hγ, -, -, hcore⟩ := hconj
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  refine ⟨γ, hγ, mul_pos hC hγ_pos, fun F hF hFS ↦ ?_⟩
  obtain ⟨-, hG_mem, hGF, hG_lip⟩ := hcore F hF hFS
  refine ⟨fun x ↦ st (iteratedBalancedRefinement lams F x),
    fun x ↦ hGF x (hst_mem _ (hG_mem x)), fun x y ↦ ?_⟩
  calc
    edist (st (iteratedBalancedRefinement lams F x)) (st (iteratedBalancedRefinement lams F y))
      ≤ (C : ℝ≥0∞) * Metric.hausdorffEDist (iteratedBalancedRefinement lams F x)
          (iteratedBalancedRefinement lams F y) := hst_lip _ (hG_mem x) _ (hG_mem y)
    _ ≤ (C : ℝ≥0∞) * ((γ : ℝ≥0∞) * edist x y) := by gcongr; exact hG_lip x y
    _ = ((C * γ : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; rw [mul_assoc]

/-- Continuous linear equivalences preserve `finitenessExponent` across arbitrary universes. -/
theorem finitenessExponent_congr.{u₁, u₂} {X₁ : Type u₁} {X₂ : Type u₂}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (m : ℕ) (e : X₁ ≃L[ℝ] X₂) : finitenessExponent m X₁ = finitenessExponent m X₂ := by
  rw [finitenessExponent_def, finitenessExponent_def]
  have hrk : Cardinal.lift.{u₂} (Module.rank ℝ X₁) = Cardinal.lift.{u₁} (Module.rank ℝ X₂) :=
    LinearEquiv.lift_rank_eq e.toLinearEquiv
  rw [← Cardinal.toNat_lift.{u₂} (min ((m + 1 : ℕ) : Cardinal) (Module.rank ℝ X₁)),
    ← Cardinal.toNat_lift.{u₁} (min ((m + 1 : ℕ) : Cardinal) (Module.rank ℝ X₂)),
    Cardinal.lift_min, Cardinal.lift_min, Cardinal.lift_natCast, Cardinal.lift_natCast, hrk]

/-- Continuous linear equivalences preserve `finitenessNumber` across arbitrary universes. -/
theorem finitenessNumber_congr {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] (m : ℕ) (e : X₁ ≃L[ℝ] X₂) :
    finitenessNumber m X₁ = finitenessNumber m X₂ := by
  rw [finitenessNumber_def, finitenessNumber_def, finitenessExponent_congr m e]

/-- Continuous linear equivalences map `compactConvexDimLe m X₁` into `compactConvexDimLe m X₂`
across arbitrary universes. -/
theorem image_mem_compactConvexDimLe.{u₁, u₂} {X₁ : Type u₁} {X₂ : Type u₂}
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {m : ℕ} (e : X₁ ≃L[ℝ] X₂) {K : Set X₁} (hK : K ∈ compactConvexDimLe m X₁) :
    e '' K ∈ compactConvexDimLe m X₂ := by
  refine ⟨hK.1.image e, hK.2.1.image e.continuous, hK.2.2.1.linear_image e.toLinearMap, ?_⟩
  have hspan : vectorSpan ℝ (e '' K) ≤ (vectorSpan ℝ K).comap e.symm.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_comap, vsub_eq_sub]
    change e.symm (e p₁ - e p₂) ∈ vectorSpan ℝ K
    rw [map_sub, e.symm_apply_apply, e.symm_apply_apply, ← vsub_eq_sub]
    exact vsub_mem_vectorSpan ℝ hp₁ hp₂
  let L : vectorSpan ℝ (e '' K) →ₗ[ℝ] vectorSpan ℝ K :=
    (e.symm.toLinearMap.domRestrict (vectorSpan ℝ (e '' K))).codRestrict (vectorSpan ℝ K)
      fun x ↦ hspan x.property
  have hLinj : Function.Injective L := fun x y hxy ↦
    Subtype.ext (e.symm.injective (congrArg Subtype.val hxy))
  have hK_rk : Module.rank ℝ (vectorSpan ℝ K) ≤ (m : Cardinal.{u₁}) := by
    rw [← direction_affineSpan]
    exact hK.2.2.2
  rw [direction_affineSpan, ← Cardinal.lift_le.{u₁}]
  calc
    Cardinal.lift.{u₁} (Module.rank ℝ (vectorSpan ℝ (e '' K)))
      ≤ Cardinal.lift.{u₂} (Module.rank ℝ (vectorSpan ℝ K)) :=
        LinearMap.lift_rank_le_of_injective L hLinj
    _ ≤ Cardinal.lift.{u₂} (m : Cardinal.{u₁}) := Cardinal.lift_le.mpr hK_rk
    _ = Cardinal.lift.{u₁} (m : Cardinal.{u₂}) := by simp

/-- Preimage invariance of `compactConvexDimLe m` under a continuous linear equivalence. -/
theorem preimage_mem_compactConvexDimLe_iff {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] {m : ℕ} (e : X₁ ≃L[ℝ] X₂)
    {K : Set X₂} : e ⁻¹' K ∈ compactConvexDimLe m X₁ ↔ K ∈ compactConvexDimLe m X₂ := by
  have hpre : e ⁻¹' K = e.symm '' K := by
    ext x
    simp [e.symm_apply_eq]
  rw [hpre]
  refine ⟨fun h ↦ ?_, image_mem_compactConvexDimLe e.symm⟩
  have himg := image_mem_compactConvexDimLe e h
  have himg_eq : e '' (e.symm '' K) = K := by
    ext y
    simp
  rwa [himg_eq] at himg

/-- Nonzero real scalar multiplication preserves `compactConvexDimLe m X`. -/
theorem smul_mem_compactConvexDimLe {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {c : ℝ} (hc : c ≠ 0) {K : Set X} (hK : K ∈ compactConvexDimLe m X) :
    c • K ∈ compactConvexDimLe m X := by
  let e : X ≃L[ℝ] X :=
    { toFun := fun x ↦ c • x
      map_add' := smul_add c
      map_smul' := fun r x ↦ by simp [smul_smul, mul_comm]
      invFun := fun x ↦ c⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul₀ hc x
      right_inv := fun x ↦ smul_inv_smul₀ hc x
      continuous_toFun := continuous_const_smul c
      continuous_invFun := continuous_const_smul c⁻¹ }
  exact image_mem_compactConvexDimLe e hK

/-- Norm-equivalence / Banach–Mazur invariance of the Finiteness Principle: if `e : X₁ ≃L[ℝ] X₂`
satisfies `‖e x‖ ≤ α * ‖x‖` and `‖e.symm y‖ ≤ α * ‖y‖` with `0 < α` (in particular for equivalent
norms `α⁻¹ ‖x‖₁ ≤ ‖x‖₂ ≤ α ‖x‖₁` with `1 ≤ α`), then `HasFinitenessPrinciple M X₁ m γ` implies
`HasFinitenessPrinciple M X₂ m (α ^ 2 * γ)`. -/
theorem hasFinitenessPrinciple_of_continuousLinearEquiv {M X₁ X₂ : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {m : ℕ} {γ α : ℝ≥0} (e : X₁ ≃L[ℝ] X₂) (hα : 0 < α)
    (he : ∀ x : X₁, ‖e x‖ ≤ (α : ℝ) * ‖x‖) (hesym : ∀ y : X₂, ‖e.symm y‖ ≤ (α : ℝ) * ‖y‖)
    (hFP : HasFinitenessPrinciple M X₁ m γ) :
    HasFinitenessPrinciple M X₂ m (α ^ 2 * γ) := by
  have hα_real : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hα_ne : (α : ℝ) ≠ 0 := hα_real.ne'
  refine ⟨mul_pos (pow_pos hα 2) hFP.1, fun F hF hFS ↦ ?_⟩
  let F' : M → Set X₁ := fun x ↦ (α : ℝ)⁻¹ • (e ⁻¹' F x)
  have hF' : ∀ x, F' x ∈ compactConvexDimLe m X₁ := fun x ↦
    smul_mem_compactConvexDimLe (inv_ne_zero hα_ne)
      ((preimage_mem_compactConvexDimLe_iff e).mpr (hF x))
  have hFS' : HasFinsetLipschitzSelection F' (finitenessNumber m X₁) 1 := by
    intro S hS
    rw [finitenessNumber_congr m e] at hS
    obtain ⟨f, hfF, hflip⟩ := hFS S hS
    refine ⟨fun s ↦ (α : ℝ)⁻¹ • e.symm (f s), ?_, fun s t ↦ ?_⟩
    · intro s
      refine Set.mem_smul_set.mpr ⟨e.symm (f s), ?_, rfl⟩
      simpa using hfF s
    · have hnorm : ‖(α : ℝ)⁻¹ • e.symm (f s) - (α : ℝ)⁻¹ • e.symm (f t)‖ ≤ ‖f s - f t‖ := by
        rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_real)]
        calc
          (α : ℝ)⁻¹ * ‖e.symm (f s - f t)‖
            ≤ (α : ℝ)⁻¹ * ((α : ℝ) * ‖f s - f t‖) := by gcongr; exact hesym (f s - f t)
          _ = ‖f s - f t‖ := inv_mul_cancel_left₀ hα_ne _
      calc
        edist ((α : ℝ)⁻¹ • e.symm (f s)) ((α : ℝ)⁻¹ • e.symm (f t))
          = ENNReal.ofReal ‖(α : ℝ)⁻¹ • e.symm (f s) - (α : ℝ)⁻¹ • e.symm (f t)‖ := by
            rw [edist_dist, dist_eq_norm]
        _ ≤ ENNReal.ofReal ‖f s - f t‖ := ENNReal.ofReal_le_ofReal hnorm
        _ = edist (f s) (f t) := by rw [edist_dist, dist_eq_norm]
        _ ≤ (1 : ℝ≥0∞) * edist s t := hflip s t
  obtain ⟨g', hg'F, hg'lip⟩ := hFP.2 F' hF' hFS'
  refine ⟨fun x ↦ e ((α : ℝ) • g' x), ?_, fun x y ↦ ?_⟩
  · intro x
    obtain ⟨w, hw, hw_eq⟩ := Set.mem_smul_set.mp (hg'F x)
    have hsmul : (α : ℝ) • g' x = w := by
      rw [← hw_eq, smul_inv_smul₀ hα_ne]
    simpa [hsmul] using hw
  · have hnorm : ‖e ((α : ℝ) • g' x) - e ((α : ℝ) • g' y)‖ ≤
        ((α ^ 2 : ℝ≥0) : ℝ) * ‖g' x - g' y‖ := by
      rw [← map_sub, ← smul_sub]
      calc
        ‖e ((α : ℝ) • (g' x - g' y))‖
          ≤ (α : ℝ) * ‖(α : ℝ) • (g' x - g' y)‖ := he _
        _ = ((α ^ 2 : ℝ≥0) : ℝ) * ‖g' x - g' y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_real]
          push_cast
          ring
    calc
      edist (e ((α : ℝ) • g' x)) (e ((α : ℝ) • g' y))
        = ENNReal.ofReal ‖e ((α : ℝ) • g' x) - e ((α : ℝ) • g' y)‖ := by
          rw [edist_dist, dist_eq_norm]
      _ ≤ ENNReal.ofReal (((α ^ 2 : ℝ≥0) : ℝ) * ‖g' x - g' y‖) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ((α ^ 2 : ℝ≥0) : ℝ≥0∞) * edist (g' x) (g' y) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
            edist_dist, dist_eq_norm]
      _ ≤ ((α ^ 2 : ℝ≥0) : ℝ≥0∞) * ((γ : ℝ≥0∞) * edist x y) := by
          gcongr; exact hg'lip x y
      _ = ((α ^ 2 * γ : ℝ≥0) : ℝ≥0∞) * edist x y := by
          push_cast; rw [mul_assoc]

/-- Sharp `[Nontrivial]` two-point witness showing that `finitenessNumber 0 ℝ = 2` cannot be
lowered to `1`: on `M = {0, 1} ⊆ ℝ`, `F(0) = {0}`, `F(1) = {2}` maps into
`compactConvexDimLe 0 ℝ` and satisfies `HasFinsetLipschitzSelection F 1 1`, yet
`balancedRefinement 1 F` is empty, `F` admits no `1`-Lipschitz selection, and `F` has no
`1`-core. -/
theorem not_isGammaCore_zero_of_finset_one :
    let F : ({0, 1} : Set ℝ) → Set ℝ :=
      fun x ↦ if (x : ℝ) = 0 then {(0 : ℝ)} else {(2 : ℝ)}
    (∀ x, F x ∈ compactConvexDimLe 0 ℝ) ∧
      HasFinsetLipschitzSelection F 1 1 ∧
      balancedRefinement 1 F ⟨0, Or.inl rfl⟩ = ∅ ∧
      ¬ HasLipschitzSelection F 1 ∧
      ¬ ∃ G, IsGammaCore 0 1 F G := by
  intro F
  let x₀ : ({0, 1} : Set ℝ) := ⟨0, Or.inl rfl⟩
  let x₁ : ({0, 1} : Set ℝ) := ⟨1, Or.inr rfl⟩
  have hFx₀ : F x₀ = {0} := by simp [F, x₀]
  have hFx₁ : F x₁ = {2} := by simp [F, x₁]
  have hedist01 : edist x₀ x₁ = 1 := by
    change edist (0 : ℝ) (1 : ℝ) = 1
    simp [edist_dist]
  have hF : ∀ x, F x ∈ compactConvexDimLe 0 ℝ := by
    intro x
    dsimp only [F]
    split_ifs <;> exact singleton_mem_compactConvexDimLe 0 _
  have hFS : HasFinsetLipschitzSelection F 1 1 := by
    intro S hS
    refine ⟨fun s ↦ if (s.val : ℝ) = 0 then 0 else 2, fun s ↦ ?_, fun s t ↦ ?_⟩
    · dsimp only [F]
      split_ifs <;> simp
    · have hst : s = t := Subtype.ext (Finset.card_le_one.mp hS s.val s.property t.val t.property)
      subst hst
      simp
  have hbal : balancedRefinement 1 F x₀ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    have hv₀ : v = 0 := by
      have h0 := mem_balancedRefinement_iff.mp hv x₀
      simpa [hFx₀] using h0
    have hv₁ := mem_balancedRefinement_iff.mp hv x₁
    rw [hFx₁, hedist01, mul_one, mem_closedThickening_iff] at hv₁
    rcases hv₁ with ⟨a, ha, hva⟩
    rw [Set.mem_singleton_iff.mp ha, hv₀, edist_dist, Real.dist_eq] at hva
    norm_num at hva
  have hnosel : ¬ HasLipschitzSelection F 1 := by
    rintro ⟨f, hf⟩
    have hmem := hf.mem_balancedRefinement x₀
    rw [hbal] at hmem
    exact hmem
  have hnocore : ¬ ∃ G, IsGammaCore 0 1 F G := by
    rintro ⟨G, hcore⟩
    obtain ⟨-, hG_mem, hGF, hG_stab⟩ := isGammaCore_iff_balancedRefinement_eq_self.mp hcore
    obtain ⟨v, hv⟩ := (hG_mem x₀).1
    have hv_bal : v ∈ balancedRefinement 1 F x₀ :=
      balancedRefinement_mono le_rfl hGF x₀ (hG_stab x₀ ▸ hv)
    rw [hbal] at hv_bal
    exact hv_bal
  exact ⟨hF, hFS, hbal, hnosel, hnocore⟩

end FinitenessPrincipleInvariance

end Metric
