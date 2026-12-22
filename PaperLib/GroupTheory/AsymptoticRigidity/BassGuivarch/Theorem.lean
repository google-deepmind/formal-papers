module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank

import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.Degree
import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.LowerBound
import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.UpperBound

/-!
# The Bass–Guivarc'h Exact Polynomial Growth Degree Theorem and Concrete Archetypes

Under standard Lean axioms, assembly of the two-sided Bass–Guivarc'h polynomial growth bounds,
exact polynomial growth
degree formulas, logarithmic growth limits, subgroup independence of
`PaperLib.Group.bassGuivarchNilpotentDegree`, the universe-polymorphic
`Group.BassGuivarchDegree` theorem, and exact degree evaluations on `Multiplicative ℤ` (`1`),
`Fin d → Multiplicative ℤ` (`d`), and `TauCeti.HeisenbergGroup ℤ` (`4`).

## Main declarations

* `Group.exists_cayleyGrowth_bounds_bassGuivarchStepSum`,
  `Group.polynomialGrowthDegree_eq_bassGuivarchStepSum`,
  `Group.polynomialGrowthDegree_eq_bassGuivarchNilpotentDegree`,
  `Group.tendsto_log_cayleyGrowth_div_log_of_isNilpotentOfStep`,
  `Group.bassGuivarchNilpotentDegree_eq_of_finiteIndex`.
* `Group.BassGuivarchDegree`, `Group.bassGuivarchDegree_iff`,
  `Group.bassGuivarchDegree_iff_two_sided_bound`, `Group.bassGuivarchDegree`.
* `Group.polynomialGrowthDegree_intSymmGenSet`, `Group.polynomialGrowthDegree_multiplicative_int`,
  `Group.polynomialGrowthDegree_pi_multiplicative_int`,
  `Group.polynomialGrowthDegree_heisenbergGroup_int`.

## References

* Guy Salomon, Yotam Svoray, Ariel Yadin, *Completely Syndetic Sets in Discrete Groups*,
  arXiv:2506.18784 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace Group

open PaperLib.Group

/-! ### The Bass–Guivarc'h Exact Degree Theorem and Concrete Archetypes -/

section BassGuivarchTheorem

/-- **Bass–Guivarc'h Two-Sided Polynomial Growth Bounds** (under standard Lean axioms): for every
group `G`, finite
symmetric generating set `S` (`1 ∈ S`), and finite-index step-`s` nilpotent subgroup `Γ ≤ G`,
there exist `0 < c₁ ≤ c₂` such that `c₁ * n ^ D ≤ γ_{G,S}(n) ≤ c₂ * n ^ D` for all `n ≥ 1`, where
`D = bassGuivarchStepSum Γ s`. -/
theorem exists_cayleyGrowth_bounds_bassGuivarchStepSum {G : Type*} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) (Γ : Subgroup G) [Γ.FiniteIndex] {s : ℕ}
    (hs : IsNilpotentOfStep Γ s) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ bassGuivarchStepSum Γ s ≤ (cayleyGrowth S n : ℝ) ∧
        (cayleyGrowth S n : ℝ) ≤ c₂ * (n : ℝ) ^ bassGuivarchStepSum Γ s := by
  obtain ⟨c₁, hc₁, hlo⟩ := exists_cayleyGrowth_lower_bound_bassGuivarchStepSum hS Γ s
  obtain ⟨c₂, _, hhi⟩ := exists_cayleyGrowth_upper_bound_bassGuivarchStepSum hS Γ hs
  exact ⟨c₁, c₂, hc₁, by simpa using (hlo 1 le_rfl).trans (hhi 1 le_rfl),
    fun n hn ↦ ⟨hlo n hn, hhi n hn⟩⟩

/-- **Bass–Guivarc'h Exact Degree Formula (step-`s` form)** (under standard Lean axioms): for any
finite symmetric
generating set `S` of `G` and finite-index step-`s` nilpotent subgroup `Γ ≤ G`,
`polynomialGrowthDegree S = (bassGuivarchStepSum Γ s : ℝ≥0∞)`. -/
theorem polynomialGrowthDegree_eq_bassGuivarchStepSum {G : Type*} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) (Γ : Subgroup G) [Γ.FiniteIndex] {s : ℕ}
    (hs : IsNilpotentOfStep Γ s) :
    polynomialGrowthDegree S = (bassGuivarchStepSum Γ s : ℝ≥0∞) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hb⟩ := exists_cayleyGrowth_bounds_bassGuivarchStepSum hS Γ hs
  exact polynomialGrowthDegree_eq_natCast_of_cayleyGrowth_bounds hc₁ (hc₁.trans_le hc₁₂) hb

/-- **Bass–Guivarc'h Exact Degree Formula (intrinsic nilpotent degree form)** (in Lean with standard
axioms): for any
finite symmetric generating set `S` of `G` and finite-index nilpotent subgroup `Γ ≤ G`,
`polynomialGrowthDegree S = (bassGuivarchNilpotentDegree Γ : ℝ≥0∞)`. -/
theorem polynomialGrowthDegree_eq_bassGuivarchNilpotentDegree {G : Type*} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) (Γ : Subgroup G) [Γ.FiniteIndex] [IsNilpotent Γ] :
    polynomialGrowthDegree S = (bassGuivarchNilpotentDegree Γ : ℝ≥0∞) := by
  obtain ⟨s, hs⟩ := (isNilpotent_iff_exists_isNilpotentOfStep Γ).mp inferInstance
  rw [← bassGuivarchStepSum_eq_bassGuivarchNilpotentDegree hs]
  exact polynomialGrowthDegree_eq_bassGuivarchStepSum hS Γ hs

/-- **Logarithmic Growth Limit for Virtually Nilpotent Groups** (under standard Lean axioms): for
any finite
symmetric generating set `S` of `G` and finite-index step-`s` nilpotent subgroup `Γ ≤ G`,
`lim_{n → ∞} log(γ_{G,S}(n)) / log(n) = bassGuivarchStepSum Γ s`. -/
theorem tendsto_log_cayleyGrowth_div_log_of_isNilpotentOfStep {G : Type*} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) (Γ : Subgroup G) [Γ.FiniteIndex] {s : ℕ}
    (hs : IsNilpotentOfStep Γ s) :
    Tendsto (fun n : ℕ ↦ Real.log (cayleyGrowth S n : ℝ) / Real.log (n : ℝ)) atTop
      (nhds (bassGuivarchStepSum Γ s : ℝ)) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hb⟩ := exists_cayleyGrowth_bounds_bassGuivarchStepSum hS Γ hs
  exact tendsto_log_cayleyGrowth_div_log_of_cayleyGrowth_bounds hc₁ (hc₁.trans_le hc₁₂) hb

/-- **Subgroup Independence of `Group.bassGuivarchNilpotentDegree`** (under standard Lean axioms):
any two
finite-index nilpotent subgroups `Γ₁, Γ₂ ≤ G` of a finitely generated group `G` have the same
Bass–Guivarc'h nilpotent degree. -/
theorem bassGuivarchNilpotentDegree_eq_of_finiteIndex {G : Type*} [Group G] [Group.FG G]
    (Γ₁ Γ₂ : Subgroup G) [Γ₁.FiniteIndex] [IsNilpotent Γ₁] [Γ₂.FiniteIndex] [IsNilpotent Γ₂] :
    bassGuivarchNilpotentDegree Γ₁ = bassGuivarchNilpotentDegree Γ₂ := by
  obtain ⟨S, hS⟩ := exists_isFiniteSymmGenSet G
  exact Nat.cast_injective (R := ℝ≥0∞) <|
    (polynomialGrowthDegree_eq_bassGuivarchNilpotentDegree hS Γ₁).symm.trans
      (polynomialGrowthDegree_eq_bassGuivarchNilpotentDegree hS Γ₂)

/-- **Bass–Guivarc'h Exact Polynomial Growth Degree Formula** (`Prop` packaging): for every group
`G` in `Type u`, subgroup independence of `bassGuivarchNilpotentDegree` across finite-index
nilpotent subgroups and exact polynomial growth degree plus two-sided bounds for every finite
symmetric generating set `S` (`1 ∈ S`). -/
def BassGuivarchDegree.{u} : Prop :=
  ∀ (G : Type u) [Group G],
    (∀ [Group.FG G] (Γ₁ Γ₂ : Subgroup G),
      Γ₁.FiniteIndex → IsNilpotent Γ₁ → Γ₂.FiniteIndex → IsNilpotent Γ₂ →
        bassGuivarchNilpotentDegree Γ₁ = bassGuivarchNilpotentDegree Γ₂) ∧
    (∀ (Γ : Subgroup G) (s : ℕ), Γ.FiniteIndex → IsNilpotentOfStep Γ s →
      ∀ (S : Set G), IsFiniteSymmGenSet S →
        polynomialGrowthDegree S = (bassGuivarchNilpotentDegree Γ : ℝ≥0∞) ∧
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
          ∀ n : ℕ, 1 ≤ n →
            c₁ * (n : ℝ) ^ bassGuivarchStepSum Γ s ≤ (cayleyGrowth S n : ℝ) ∧
            (cayleyGrowth S n : ℝ) ≤ c₂ * (n : ℝ) ^ bassGuivarchStepSum Γ s)

/-- Unfolding characterization of `Group.BassGuivarchDegree`. -/
@[simp, grind =]
theorem bassGuivarchDegree_iff.{u} :
    BassGuivarchDegree.{u} ↔
      ∀ (G : Type u) [Group G],
        (∀ [Group.FG G] (Γ₁ Γ₂ : Subgroup G),
          Γ₁.FiniteIndex → IsNilpotent Γ₁ → Γ₂.FiniteIndex → IsNilpotent Γ₂ →
            bassGuivarchNilpotentDegree Γ₁ = bassGuivarchNilpotentDegree Γ₂) ∧
        (∀ (Γ : Subgroup G) (s : ℕ), Γ.FiniteIndex → IsNilpotentOfStep Γ s →
          ∀ (S : Set G), IsFiniteSymmGenSet S →
            polynomialGrowthDegree S = (bassGuivarchNilpotentDegree Γ : ℝ≥0∞) ∧
            ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, 1 ≤ n →
              c₁ * (n : ℝ) ^ bassGuivarchStepSum Γ s ≤ (cayleyGrowth S n : ℝ) ∧
              (cayleyGrowth S n : ℝ) ≤ c₂ * (n : ℝ) ^ bassGuivarchStepSum Γ s) := Iff.rfl

/-- Logical equivalence confirming that `Group.BassGuivarchDegree` is equivalent to the two-sided
polynomial Cayley-ball bound across finite-index step-`s` nilpotent subgroups. -/
theorem bassGuivarchDegree_iff_two_sided_bound.{u} :
    BassGuivarchDegree.{u} ↔
      ∀ (G : Type u) [Group G] (Γ : Subgroup G) (s : ℕ), Γ.FiniteIndex → IsNilpotentOfStep Γ s →
        ∀ (S : Set G), IsFiniteSymmGenSet S → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ n : ℕ, 1 ≤ n →
          c₁ * (n : ℝ) ^ bassGuivarchStepSum Γ s ≤ (cayleyGrowth S n : ℝ) ∧
          (cayleyGrowth S n : ℝ) ≤ c₂ * (n : ℝ) ^ bassGuivarchStepSum Γ s := by
  refine ⟨fun hBG G _ Γ s hfin hs S hS ↦ ((hBG G).2 Γ s hfin hs S hS).2, fun hbound G _ ↦ ?_⟩
  have hdeg (Γ : Subgroup G) (s : ℕ) (hfin : Γ.FiniteIndex) (hs : IsNilpotentOfStep Γ s)
      (S : Set G) (hS : IsFiniteSymmGenSet S) :
      polynomialGrowthDegree S = (bassGuivarchNilpotentDegree Γ : ℝ≥0∞) := by
    obtain ⟨c₁, c₂, hc₁, hc₁₂, hb⟩ := hbound G Γ s hfin hs S hS
    rw [← bassGuivarchStepSum_eq_bassGuivarchNilpotentDegree hs]
    exact polynomialGrowthDegree_eq_natCast_of_cayleyGrowth_bounds hc₁ (hc₁.trans_le hc₁₂) hb
  refine ⟨fun Γ₁ Γ₂ hfin₁ hnil₁ hfin₂ hnil₂ ↦ ?_,
    fun Γ s hfin hs S hS ↦ ⟨hdeg Γ s hfin hs S hS, hbound G Γ s hfin hs S hS⟩⟩
  obtain ⟨S, hS⟩ := exists_isFiniteSymmGenSet G
  obtain ⟨s₁, hs₁⟩ := (isNilpotent_iff_exists_isNilpotentOfStep Γ₁).mp hnil₁
  obtain ⟨s₂, hs₂⟩ := (isNilpotent_iff_exists_isNilpotentOfStep Γ₂).mp hnil₂
  exact Nat.cast_injective ((hdeg Γ₁ s₁ hfin₁ hs₁ S hS).symm.trans (hdeg Γ₂ s₂ hfin₂ hs₂ S hS))

/-- **Bass–Guivarc'h Theorem** (unconditional (under standard Lean axioms)):
`Group.BassGuivarchDegree.{u}` holds in
every universe `u`. -/
theorem bassGuivarchDegree.{u} : BassGuivarchDegree.{u} :=
  bassGuivarchDegree_iff_two_sided_bound.mpr fun _ _ Γ _ hfin hs _ hS ↦
    @exists_cayleyGrowth_bounds_bassGuivarchStepSum _ _ _ hS Γ hfin _ hs

/-- Exact polynomial growth degree `1` of `Group.intSymmGenSet` in `Multiplicative ℤ`. -/
theorem polynomialGrowthDegree_intSymmGenSet : polynomialGrowthDegree intSymmGenSet = 1 := by
  rw [polynomialGrowthDegree_eq_bassGuivarchStepSum isFiniteSymmGenSet_intSymmGenSet
      (⊤ : Subgroup (Multiplicative ℤ))
      ((isNilpotentOfStep_congr Subgroup.topEquiv).mpr
        (isNilpotentOfStep_one_of_commGroup (Multiplicative ℤ))),
    bassGuivarchStepSum_congr Subgroup.topEquiv 1, bassGuivarchStepSum_one_of_commGroup,
    mulTorsionFreeRank_multiplicative_int, Nat.cast_one]

/-- Every finite symmetric generating set `S` (`1 ∈ S`) of `Multiplicative ℤ` has polynomial
growth degree `1`. -/
theorem polynomialGrowthDegree_multiplicative_int {S : Set (Multiplicative ℤ)}
    (hS : IsFiniteSymmGenSet S) : polynomialGrowthDegree S = 1 :=
  (polynomialGrowthDegree_eq_of_isFiniteSymmGenSet hS isFiniteSymmGenSet_intSymmGenSet).trans
    polynomialGrowthDegree_intSymmGenSet

/-- Every finite symmetric generating set `S` (`1 ∈ S`) of `Fin d → Multiplicative ℤ` has exact
polynomial growth degree `d`. -/
theorem polynomialGrowthDegree_pi_multiplicative_int {d : ℕ}
    {S : Set (Fin d → Multiplicative ℤ)} (hS : IsFiniteSymmGenSet S) :
    polynomialGrowthDegree S = (d : ℝ≥0∞) := by
  rw [polynomialGrowthDegree_eq_bassGuivarchStepSum hS (⊤ : Subgroup (Fin d → Multiplicative ℤ))
      ((isNilpotentOfStep_congr Subgroup.topEquiv).mpr
        (isNilpotentOfStep_one_of_commGroup (Fin d → Multiplicative ℤ))),
    bassGuivarchStepSum_congr Subgroup.topEquiv 1, bassGuivarchStepSum_pi_multiplicative_int]

/-- Every finite symmetric generating set `S` (`1 ∈ S`) of `TauCeti.HeisenbergGroup ℤ` has exact
homogeneous quartic polynomial growth degree `4`. -/
theorem polynomialGrowthDegree_heisenbergGroup_int {S : Set (TauCeti.HeisenbergGroup ℤ)}
    (hS : IsFiniteSymmGenSet S) : polynomialGrowthDegree S = 4 := by
  rw [polynomialGrowthDegree_eq_bassGuivarchStepSum hS (⊤ : Subgroup (TauCeti.HeisenbergGroup ℤ))
      ((isNilpotentOfStep_congr Subgroup.topEquiv).mpr (isNilpotentOfStep_two_heisenbergGroup ℤ)),
    bassGuivarchStepSum_congr Subgroup.topEquiv 2, bassGuivarchStepSum_heisenbergGroup_int]
  norm_num

end BassGuivarchTheorem
end Group
