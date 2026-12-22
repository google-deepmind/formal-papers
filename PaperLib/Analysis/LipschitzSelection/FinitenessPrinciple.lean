module

public import PaperLib.Analysis.LipschitzSelection.Conjectures
public import PaperLib.Analysis.LipschitzSelection.Defs
public import PaperLib.Analysis.LipschitzSelection.Extension
public import PaperLib.Analysis.LipschitzSelection.SegmentSelector

import PaperLib.Analysis.BanachLocalTheory.GrunbaumProjection
import PaperLib.Analysis.LipschitzSelection.SteinerSelector
import PaperLib.Meta.Megatheorem

/-!
# Shvartsman's Steiner-Type Selector and the Fefferman–Shvartsman Finiteness Principle

Pillar leaf module for `PaperLib.Analysis.LipschitzSelection`, combining unconditional standard
Lean axioms base-case and hypothesis-sharpness witnesses with the canonical Fefferman–Shvartsman
`megatheorem` pillar and its `@[megatheorem_corollary]` consequences (including Shvartsman's
Steiner-type Lipschitz selector):

1. **Base-case and sharpness witnesses (under standard Lean axioms)** (unmarked; axioms strictly
   `{propext, Classical.choice, Quot.sound}`):
   - `Metric.exists_lipschitz_selector_zero` and `Metric.exists_lipschitz_selector_one`: exact
     `1`-Lipschitz Hausdorff selectors on `compactConvexDimLe 0 X` and `compactConvexDimLe 1 X` in
     every real normed vector space `X` via `Metric.segmentMidpoint`.
   - `Metric.finiteness_principle_zero`: exact `γ = 1` Finiteness Principle for `m = 0` in every
     extended pseudometric space `M` and real normed space `X`.
   - `Metric.not_finiteness_principle_of_three_points` and
     `Metric.not_uniform_finiteness_principle_fin_four_of_three_points`: qualitative and
     quantitative sharpness showing that the finiteness number `N(1, ℝ²) = 4` cannot be lowered to
     `3`.
   - `Metric.not_exists_selector_without_nonempty`: sharpness showing that the nonemptiness
     hypothesis in `compactConvexDimLe m X` cannot be omitted.
2. **Canonical `megatheorem` pillar**:
   - `Metric.fefferman_shvartsman_finiteness_principle`: Fefferman–Shvartsman Finiteness Principle
     (`2018`) for Lipschitz selections of set-valued mappings into `compactConvexDimLe m X`
     (`1 ≤ m`) with finiteness number `finitenessNumber m X` and constant depending only on `m`.
3. **`@[megatheorem_corollary]` consequences**:
   - `Metric.shvartsman_steiner_selector`: Shvartsman's Steiner-type Lipschitz selector (`2004`) on
     `compactConvexDimLe m X` for every real Banach space `X` with constant depending only on `m`,
     derived from `Metric.fefferman_shvartsman_finiteness_principle` on `compactConvexDimLe m X`
     equipped with a scaled Hausdorff extended pseudometric via finite-subfamily Auerbach–Steiner
     selections (`Metric.exists_finset_lipschitz_selector_compactConvexDimLe`).
   - `Metric.exists_lipschitzSelection_of_isGammaCore`: existence of a `(C * γ)`-Lipschitz
     selection from any `γ`-core `G` of `F` in a real Banach space.
   - `Metric.BalancedRefinementCoreConjectureFor.exists_hasFinitenessPrinciple_of_complete`:
     deduction of `HasFinitenessPrinciple M X m γ` from `BalancedRefinementCoreConjectureFor M X m`
     when `X` is complete.
   - `Metric.exists_hasFinitenessPrinciple_of_one_le`: packaged `HasFinitenessPrinciple` form of the
     Fefferman–Shvartsman Finiteness Principle.
   - `Metric.lipschitzExtConst_le_four_thirds_of_finrank_le_two` and
     `Metric.exists_lipschitzWith_extension_four_thirds_of_finrank_le_two`: Chalmers–Lewicki–Rieffel
     `4 / 3` Lipschitz extension bound and exact finite-dimensional attainment for real normed
     spaces of dimension at most `2`.

## Main results

* `Metric.exists_lipschitz_selector_zero`, `Metric.exists_lipschitz_selector_one`,
  `Metric.finiteness_principle_zero`, `Metric.not_finiteness_principle_of_three_points`,
  `Metric.not_uniform_finiteness_principle_fin_four_of_three_points`,
  `Metric.not_exists_selector_without_nonempty`: base cases and hypothesis-sharpness witnesses
  proved under standard Lean axioms.
* `Metric.fefferman_shvartsman_finiteness_principle`: Fefferman–Shvartsman Finiteness Principle
  for Lipschitz selections into `compactConvexDimLe m X` (`1 ≤ m`).
* `Metric.shvartsman_steiner_selector`, `Metric.exists_lipschitzSelection_of_isGammaCore`,
  `Metric.BalancedRefinementCoreConjectureFor.exists_hasFinitenessPrinciple_of_complete`,
  `Metric.exists_hasFinitenessPrinciple_of_one_le`: `@[megatheorem_corollary]` consequences.
* `Metric.lipschitzExtConst_le_four_thirds_of_finrank_le_two`,
  `Metric.exists_lipschitzWith_extension_four_thirds_of_finrank_le_two`: the
  Chalmers–Lewicki–Rieffel `4 / 3` extension bound (under standard Lean axioms).

## References

* C. Fefferman and P. Shvartsman, *Sharp Finiteness Principles for Lipschitz Selections*,
  Geom. Funct. Anal. 28 (2018), no. 6, 1641–1705, DOI: `10.1007/s00039-018-0467-6`.
* P. Shvartsman, *Barycentric selectors and a Steiner-type point of a convex body in a Banach
  space*, J. Funct. Anal. 210 (2004), no. 1, 1–42, DOI: `10.1016/S0022-1236(03)00211-8`.
* P. Shvartsman, *Lipschitz selections of set-valued mappings and Helly's theorem*,
  J. Geom. Anal. 12 (2002), no. 2, 289–324, DOI: `10.1007/BF02922044`.
* P. Shvartsman, *On Lipschitz selections of affine-set valued mappings*,
  Geom. Funct. Anal. 11 (2001), no. 4, 840–868, DOI: `10.1007/PL00001687`.
* B. L. Chalmers and G. Lewicki, *A proof of the Grünbaum conjecture*,
  Studia Math. 200 (2010), no. 2, 103–129, DOI: `10.4064/sm200-2-1`.
* A. Brudnyi and Y. Brudnyi, *Methods of Geometric Analysis in Extension and Trace Problems*,
  Monographs in Mathematics, vols. 102–103, Birkhäuser/Springer, Basel, 2012,
  DOI: `10.1007/978-3-0348-0209-3`.
* Y. Benyamini and J. Lindenstrauss, *Geometric Nonlinear Functional Analysis*, Vol. 1,
  AMS Colloquium Publications, vol. 48, American Mathematical Society, Providence, RI, 2000,
  DOI: `10.1090/coll/048`.
* Pavel Shvartsman, *On the Core of a Low Dimensional Set-Valued Mapping*, arXiv:2102.07609
  (2021) (source licensed under CC0 1.0).

## Tags

Lipschitz selection, finiteness principle, Steiner selector, Banach spaces, Hausdorff distance
-/

public section

open Set
open scoped NNReal ENNReal

namespace Metric

/-! ### Part 1: Base Cases and Sharpness Witnesses (under standard Lean axioms) -/

section StandardLeanAxiomsWitnesses

/-- **`m = 0` base case of Shvartsman's Steiner selector (under standard Lean axioms).** Every real
normed vector space `X` admits a `1`-Hausdorff-Lipschitz selector on `compactConvexDimLe 0 X`. -/
theorem exists_lipschitz_selector_zero.{u} (X : Type u)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∃ st : Set X → X, (∀ K ∈ compactConvexDimLe 0 X, st K ∈ K) ∧
      ∀ K₁ ∈ compactConvexDimLe 0 X, ∀ K₂ ∈ compactConvexDimLe 0 X,
        edist (st K₁) (st K₂) ≤ (1 : ℝ≥0∞) * hausdorffEDist K₁ K₂ := by
  refine ⟨segmentMidpoint,
    fun K hK ↦ segmentMidpoint_mem (compactConvexDimLe_mono (Nat.zero_le 1) hK),
    fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
  rw [one_mul]
  exact edist_segmentMidpoint_le_hausdorffEDist
    (compactConvexDimLe_mono (Nat.zero_le 1) hK₁)
    (compactConvexDimLe_mono (Nat.zero_le 1) hK₂)

/-- **`m = 1` base case of Shvartsman's Steiner selector (under standard Lean axioms).** Every real
normed vector space `X` admits a `1`-Hausdorff-Lipschitz selector on `compactConvexDimLe 1 X` via
`Metric.segmentMidpoint`. -/
theorem exists_lipschitz_selector_one.{u} (X : Type u)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∃ st : Set X → X, (∀ K ∈ compactConvexDimLe 1 X, st K ∈ K) ∧
      ∀ K₁ ∈ compactConvexDimLe 1 X, ∀ K₂ ∈ compactConvexDimLe 1 X,
        edist (st K₁) (st K₂) ≤ (1 : ℝ≥0∞) * hausdorffEDist K₁ K₂ :=
  ⟨segmentMidpoint, fun _ hK ↦ segmentMidpoint_mem hK,
    fun _ hK₁ _ hK₂ ↦ by rw [one_mul]; exact edist_segmentMidpoint_le_hausdorffEDist hK₁ hK₂⟩

/-- **`m = 0` base case of the Fefferman–Shvartsman Finiteness Principle (under standard Lean
axioms).** Every singleton-valued mapping `F : M → Set X` in `compactConvexDimLe 0 X` satisfying the
`(finitenessNumber 0 X, 1)`-finite Lipschitz selection condition admits a global `1`-Lipschitz
selection. -/
theorem finiteness_principle_zero.{u, v} {M : Type u} [PseudoEMetricSpace M]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : M → Set X}
    (hF : ∀ x, F x ∈ compactConvexDimLe 0 X)
    (hFS : HasFinsetLipschitzSelection F (finitenessNumber 0 X) 1) :
    HasLipschitzSelection F 1 :=
  (hasFinitenessPrinciple_zero M X).2 F hF hFS

/-- **Sharpness of `N(1, ℝ²) = 4` (qualitative).** Replacing the finiteness number
`finitenessNumber 1 (EuclideanSpace ℝ (Fin 2)) = 4` by `3` falsifies the Finiteness Principle: no
finite constant `γ : ℝ≥0` suffices across all extended pseudometric spaces `M` and segment-valued
mappings into `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_finiteness_principle_of_three_points :
    ¬ ∃ γ : ℝ≥0,
      ∀ (M : Type) [PseudoEMetricSpace M] (F : M → Set (EuclideanSpace ℝ (Fin 2))),
        (∀ x, F x ∈ compactConvexDimLe 1 (EuclideanSpace ℝ (Fin 2))) →
          HasFinsetLipschitzSelection F 3 1 → HasLipschitzSelection F γ := by
  rintro ⟨γ, hγ⟩
  obtain ⟨inst, F, hF, hFS, hno⟩ :=
    exists_segment_three_point_selection_no_lipschitzSelection_euclidean
  exact hno ⟨γ, @hγ (ℕ × Fin 4) inst F hF hFS⟩

/-- **Sharpness of `N(1, ℝ²) = 4` on finite `4`-point spaces (quantitative).** Even restricted to
pseudometrics on `Fin 4`, no uniform constant `γ : ℝ≥0` guarantees a global `γ`-Lipschitz selection
from `3`-point `1`-Lipschitz selections into `compactConvexDimLe 1 (EuclideanSpace ℝ (Fin 2))`. -/
theorem not_uniform_finiteness_principle_fin_four_of_three_points :
    ¬ ∃ γ : ℝ≥0,
      ∀ (inst : PseudoEMetricSpace (Fin 4)) (F : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))),
        (∀ i, F i ∈ compactConvexDimLe 1 (EuclideanSpace ℝ (Fin 2))) →
          @HasFinsetLipschitzSelection (Fin 4) (EuclideanSpace ℝ (Fin 2)) inst _ F 3 1 →
            @HasLipschitzSelection (Fin 4) (EuclideanSpace ℝ (Fin 2)) inst _ F γ := by
  rintro ⟨γ, hγ⟩
  have hε : (0 : ℝ) < ((γ : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  obtain ⟨inst, F, hF, hFS, hlow⟩ :=
    exists_fin_four_segment_three_point_selection_euclidean hε
  obtain ⟨f, hf⟩ := hγ inst F hF hFS
  have hbound := hlow γ f hf
  rw [one_div, inv_inv] at hbound
  linarith

/-- **Sharpness of the nonemptiness hypothesis in `compactConvexDimLe m X`.** Without requiring
`K.Nonempty`, no selector `st : Set X → X` can satisfy `st K ∈ K` on all compact convex subsets of
affine dimension at most `m`, because `∅` is compact, convex, and has zero-dimensional affine
direction. -/
theorem not_exists_selector_without_nonempty.{u} (m : ℕ) (X : Type u)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ¬ ∃ st : Set X → X,
      ∀ K : Set X, IsCompact K → Convex ℝ K →
        Module.rank ℝ (affineSpan ℝ K).direction ≤ (m : Cardinal) → st K ∈ K := by
  rintro ⟨st, hst⟩
  have hrank : Module.rank ℝ (affineSpan ℝ (∅ : Set X)).direction ≤ (m : Cardinal) := by
    rw [direction_affineSpan, vectorSpan_empty]
    simp
  exact hst ∅ isCompact_empty convex_empty hrank

end StandardLeanAxiomsWitnesses

/-! ### Part 2: Canonical `megatheorem` Pillar -/

section Megatheorems

private inductive HygAlign.megatheoremAx : Prop

@[instance_reducible]
private noncomputable def scaledHausdorffPseudoEMetric (m : ℕ) (C₀ : ℝ≥0)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    PseudoEMetricSpace {K : Set X // K ∈ compactConvexDimLe m X} where
  edist K₁ K₂ := (C₀ : ℝ≥0∞) * hausdorffEDist K₁.val K₂.val
  edist_self K := by rw [hausdorffEDist_self, mul_zero]
  edist_comm K₁ K₂ := by rw [hausdorffEDist_comm]
  edist_triangle K₁ K₂ K₃ := by
    rw [← mul_add]
    gcongr
    exact hausdorffEDist_triangle

/-- **Fefferman–Shvartsman Finiteness Principle for Lipschitz Selections (`2018`).** For every
integer `m ≥ 1`, there exists a positive constant `γ : ℝ≥0` depending only on `m` such that for
every extended pseudometric space `M`, every real Banach space `X`, and every set-valued mapping
`F : M → Set X` taking values in `compactConvexDimLe m X`, if every finite subset of `M` of
cardinality at most `finitenessNumber m X` admits a `1`-Lipschitz selection of `F`, then `F` admits
a global `γ`-Lipschitz selection.

References:
- C. Fefferman and P. Shvartsman, *Sharp Finiteness Principles for Lipschitz Selections*,
  Geom. Funct. Anal. 28 (2018), no. 6, 1641–1705, DOI: `10.1007/s00039-018-0467-6`. -/
megatheorem fefferman_shvartsman_finiteness_principle.{u, v} (m : ℕ) (hm : 1 ≤ m) :
    ∃ γ : ℝ≥0, 0 < γ ∧
      ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v)
        [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (F : M → Set X),
        (∀ x, F x ∈ compactConvexDimLe m X) →
          HasFinsetLipschitzSelection F (finitenessNumber m X) 1 →
            HasLipschitzSelection F γ

end Megatheorems

/-! ### Part 3: `@[megatheorem_corollary]` Corollaries -/

section Corollaries

/-- **Shvartsman's Steiner-Type Lipschitz Selector Theorem (`2004`).** For every dimension bound
`m : ℕ`, there exists a positive constant `C : ℝ≥0` depending only on `m` such that every real
Banach space `X` admits a selector `st : Set X → X` satisfying `st K ∈ K` for every
`K ∈ compactConvexDimLe m X` and `edist (st K₁) (st K₂) ≤ C * hausdorffEDist K₁ K₂` for all
`K₁, K₂ ∈ compactConvexDimLe m X`.

Derived as a `@[megatheorem_corollary]` from `fefferman_shvartsman_finiteness_principle` (`m ≥ 1`,
together with `exists_lipschitz_selector_zero` for `m = 0`) applied to the subtype
`{K : Set X // K ∈ compactConvexDimLe m X}` equipped with the scaled Hausdorff extended
pseudometric `C₀(m) * hausdorffEDist`, using `exists_finset_lipschitz_selector_compactConvexDimLe`
for finite subfamilies of cardinality at most `finitenessNumber m X ≤ 2 ^ (m + 1)`.

References:
- P. Shvartsman, *Barycentric selectors and a Steiner-type point of a convex body in a Banach
  space*, J. Funct. Anal. 210 (2004), no. 1, 1–42, DOI: `10.1016/S0022-1236(03)00211-8`. -/
@[megatheorem_corollary]
theorem shvartsman_steiner_selector.{u} (m : ℕ) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        ∃ st : Set X → X, (∀ K ∈ compactConvexDimLe m X, st K ∈ K) ∧
          ∀ K₁ ∈ compactConvexDimLe m X, ∀ K₂ ∈ compactConvexDimLe m X,
            edist (st K₁) (st K₂) ≤ (C : ℝ≥0∞) * hausdorffEDist K₁ K₂ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, zero_lt_one, fun X _ _ _ ↦ exists_lipschitz_selector_zero X⟩
  · obtain ⟨γ, hγ, hFP⟩ := fefferman_shvartsman_finiteness_principle.{u, u} m hm
    set N : ℕ := 2 ^ (m + 1)
    set k₀ : ℕ := max ((N * (m + 1)) ^ 3) 1
    set C₀ : ℝ≥0 := (k₀ : ℝ≥0)
    have hC₀_pos : 0 < C₀ := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1))
    refine ⟨γ * C₀, mul_pos hγ hC₀_pos, fun X _ _ _ ↦ ?_⟩
    classical
    let inst : PseudoEMetricSpace {K : Set X // K ∈ compactConvexDimLe m X} :=
      scaledHausdorffPseudoEMetric m C₀ X
    let _ : PseudoEMetricSpace {K : Set X // K ∈ compactConvexDimLe m X} := inst
    have hFS : HasFinsetLipschitzSelection
        (fun K : {K : Set X // K ∈ compactConvexDimLe m X} ↦ K.val) (finitenessNumber m X) 1 := by
      intro S hS
      have hSN : S.card ≤ N := hS.trans (finitenessNumber_le_pow_succ m X)
      obtain ⟨f, hf_mem, hf_lip⟩ := exists_finset_lipschitz_selector_compactConvexDimLe m N S hSN
      refine ⟨f, hf_mem, fun s t ↦ ?_⟩
      change edist (f s) (f t) ≤ (1 : ℝ≥0∞) * ((C₀ : ℝ≥0∞) * hausdorffEDist s.val.val t.val.val)
      rw [one_mul, ENNReal.coe_natCast]
      exact hf_lip s t
    obtain ⟨sel, hsel_mem, hsel_lip⟩ :=
      @hFP {K : Set X // K ∈ compactConvexDimLe m X} inst X _ _ _
        (fun K ↦ K.val) (fun K ↦ K.property) hFS
    refine ⟨fun K ↦ if hK : K ∈ compactConvexDimLe m X then sel ⟨K, hK⟩ else 0,
      fun K hK ↦ ?_, fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
    · simp only [hK, ↓reduceDIte]
      exact hsel_mem ⟨K, hK⟩
    · simp only [hK₁, hK₂, ↓reduceDIte]
      calc
        edist (sel ⟨K₁, hK₁⟩) (sel ⟨K₂, hK₂⟩)
          ≤ (γ : ℝ≥0∞) * ((C₀ : ℝ≥0∞) * hausdorffEDist K₁ K₂) := hsel_lip ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
        _ = ((γ * C₀ : ℝ≥0) : ℝ≥0∞) * hausdorffEDist K₁ K₂ := by push_cast; rw [mul_assoc]

/-- **Lipschitz selection from a `γ`-core in any real Banach space.** For every `m : ℕ`, there
exists `C > 0` depending only on `m` such that every `γ`-core `G` of a set-valued mapping
`F : M → Set X` into a real Banach space `X` yields a global `(C * γ)`-Lipschitz selection of `F`.
-/
@[megatheorem_corollary]
theorem exists_lipschitzSelection_of_isGammaCore.{u, v} (m : ℕ) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v)
        [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        (γ : ℝ≥0) (F G : M → Set X),
        IsGammaCore m γ F G → HasLipschitzSelection F (C * γ) := by
  obtain ⟨C, hC, hst_all⟩ := shvartsman_steiner_selector.{v} m
  refine ⟨C, hC, fun M _ X _ _ _ γ F G hcore ↦ ?_⟩
  obtain ⟨st, hst_mem, hst_lip⟩ := hst_all X
  obtain ⟨-, hG_mem, hGF, hG_lip⟩ := hcore
  refine ⟨fun x ↦ st (G x), fun x ↦ hGF x (hst_mem _ (hG_mem x)), fun x y ↦ ?_⟩
  calc
    edist (st (G x)) (st (G y))
      ≤ (C : ℝ≥0∞) * hausdorffEDist (G x) (G y) := hst_lip _ (hG_mem x) _ (hG_mem y)
    _ ≤ (C : ℝ≥0∞) * ((γ : ℝ≥0∞) * edist x y) := by gcongr; exact hG_lip x y
    _ = ((C * γ : ℝ≥0) : ℝ≥0∞) * edist x y := by push_cast; rw [mul_assoc]

/-- **Core conjecture implies Finiteness Principle in complete target spaces.** Whenever
`BalancedRefinementCoreConjectureFor M X m` holds for a real Banach space `X`, composing the
iterated balanced-refinement core with Shvartsman's Steiner-type selector yields
`HasFinitenessPrinciple M X m γ` for some `γ > 0`. -/
@[megatheorem_corollary]
theorem BalancedRefinementCoreConjectureFor.exists_hasFinitenessPrinciple_of_complete.{u, v}
    {M : Type u} {X : Type v} [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {m : ℕ} (hconj : BalancedRefinementCoreConjectureFor M X m) :
    ∃ γ : ℝ≥0, 0 < γ ∧ HasFinitenessPrinciple M X m γ := by
  obtain ⟨C, hC, hst_all⟩ := shvartsman_steiner_selector.{v} m
  obtain ⟨st, hst_mem, hst_lip⟩ := hst_all X
  obtain ⟨γ, hγ, hFP⟩ := hconj.exists_hasFinitenessPrinciple hC st hst_mem hst_lip
  exact ⟨C * γ, mul_pos hC (zero_lt_one.trans_le hγ), hFP⟩

/-- **Packaged `HasFinitenessPrinciple` form of the Fefferman–Shvartsman theorem.** For every
`1 ≤ m`, there exists `γ > 0` depending only on `m` such that `HasFinitenessPrinciple M X m γ`
holds for every extended pseudometric space `M` and every real Banach space `X`. -/
@[megatheorem_corollary]
theorem exists_hasFinitenessPrinciple_of_one_le.{u, v} (m : ℕ) (hm : 1 ≤ m) :
    ∃ γ : ℝ≥0, 0 < γ ∧
      ∀ (M : Type u) [PseudoEMetricSpace M] (X : Type v)
        [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        HasFinitenessPrinciple M X m γ := by
  obtain ⟨γ, hγ, hFP⟩ := fefferman_shvartsman_finiteness_principle.{u, v} m hm
  exact ⟨γ, hγ, fun M _ X _ _ _ ↦ ⟨hγ, fun F hF hFS ↦ hFP M X F hF hFS⟩⟩

/-- **Chalmers–Lewicki–Rieffel two-dimensional Lipschitz extension bound.** For every extended
pseudometric space `M` and every finite-dimensional real normed space `X` of dimension at most `2`,
`Metric.lipschitzExtConst M X ≤ ENNReal.ofReal (4 / 3)`. -/
theorem lipschitzExtConst_le_four_thirds_of_finrank_le_two (M X : Type*)
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) :
    lipschitzExtConst M X ≤ ENNReal.ofReal (4 / 3) :=
  (lipschitzExtConst_le_projectionConstant M X).trans
    (NormedSpace.chalmers_lewicki_projectionConstant_le_four_thirds X hdim)

/-- **Exact attainment of the Chalmers–Lewicki–Rieffel `4 / 3` extension bound.** For every
extended pseudometric space `M`, every real normed space `X` with `Module.finrank ℝ X ≤ 2`, every
subset `S : Set M`, and every `c`-Lipschitz map `f : S → X`, there exists a global extension
`g : M → X` agreeing with `f` on `S` and satisfying `LipschitzWith ((4 / 3 : ℝ≥0) * c) g`. -/
theorem exists_lipschitzWith_extension_four_thirds_of_finrank_le_two {M X : Type*}
    [PseudoEMetricSpace M] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {S : Set M} {c : ℝ≥0} {f : S → X} (hf : LipschitzWith c f) :
    ∃ g : M → X, (∀ x : S, g x.val = f x) ∧ LipschitzWith ((4 / 3 : ℝ≥0) * c) g := by
  have hconst : lipschitzExtConst M X ≤ ((4 / 3 : ℝ≥0) : ℝ≥0∞) := by
    calc
      lipschitzExtConst M X ≤ ENNReal.ofReal (4 / 3) :=
        lipschitzExtConst_le_four_thirds_of_finrank_le_two M X hdim
      _ = ((4 / 3 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        norm_num
  exact exists_lipschitzWith_extension_of_lipschitzExtConst_le (by positivity) hconst hf

end Corollaries

end Metric
