module

public import PaperLib.NumberTheory.Transcendental.NilssonSector

import PaperLib.NumberTheory.Transcendental.NilssonMultiplicityEstimate
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Polynomial.Order
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Nilsson-Class Remainders and Differential-Galois Multiplicity Estimates

This module re-exports the complex-analytic sectorial Nilsson-class infrastructure on the Riemann
sphere `OnePoint ℂ` from `PaperLib.NumberTheory.Transcendental.NilssonSector` and establishes,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
multi-point Shidlovsky--Bertrand--Beukers--Fischler multiplicity estimate
(`SiegelShidlovsky.bertrand_beukers_fischler_multiplicity`), its universe-polymorphic finite-index
corollary, and polynomial base-case and hypothesis-sharpness theorems.

1. **Multi-point Shidlovsky--Bertrand--Beukers--Fischler multiplicity estimate**:
   `bertrand_beukers_fischler_multiplicity` proves the multi-point multiplicity estimate of
   Bertrand--Beukers (1985) and Fischler (2018) with a system-dependent constant `c₁ ≥ 0` uniform
   across all degrees, polynomial tuples, sectors, solution families, and annihilating operators,
   proved via formal Nilsson expansions, local Ore differential operators, the formal
   Hukuhara--Turrittin--Levelt theorem, Wronskian valuation-residue identities, and the global
   residue sum theorem on `ℙ¹(ℂ)`; `bertrand_beukers_fischler_multiplicity_fintype` lifts the index
   sets from `Fin (d σ)` to arbitrary universe-polymorphic finite types `J σ`.
2. **Base-case and sharpness theorems**:
   `trivial_system_polynomial_multiplicity` establishes the zero-defect (`c₁ = 0`) estimate for
   polynomial remainders of the trivial system `A = 0` both with and without `∞`;
   `sharpness_constant_depends_on_system` proves that `c₁` cannot be bounded independently of the
   system `A`; and `sharpness_linearIndependent_required` proves that dropping sectorial linear
   independence allows arbitrarily large order sums for fixed `A`, `m`, and `L`.

## Main declarations

- **Multi-point multiplicity estimate & finite-index corollary**:
  `SiegelShidlovsky.bertrand_beukers_fischler_multiplicity`,
  `SiegelShidlovsky.bertrand_beukers_fischler_multiplicity_fintype`.
- **Base case & sharpness theorems**:
  `SiegelShidlovsky.trivial_system_polynomial_multiplicity`,
  `SiegelShidlovsky.sharpness_constant_depends_on_system`,
  `SiegelShidlovsky.sharpness_linearIndependent_required`.

## References

* Stéphane Fischler, *Linear independence of odd zeta values using Siegel's lemma*,
  arXiv:2109.10136 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial nonZeroDivisors

namespace SiegelShidlovsky

export PaperLib.SiegelShidlovsky.Sector (
  sectorStrip sectorStrip_def mem_sectorStrip sectorStrip_mono isOpen_sectorStrip
  sectorStrip_nonempty convex_sectorStrip isConnected_sectorStrip sectorMap sectorMap_def
  sectorMap_some sectorMap_none sectorSet sectorSet_def mem_sectorSet sectorSet_mono
  continuous_sectorMap analyticOnNhd_sectorMap isOpenMap_sectorMap injOn_sectorMap_sectorStrip
  sectorSet_nonempty isConnected_sectorSet isOpen_sectorSet sectorSet_subset_ball
  ne_of_mem_sectorSet_some ne_zero_of_mem_sectorSet_none IsNilssonSector isNilssonSector_def
  isNilssonSector_iff nilssonGrowthSet nilssonGrowthSet_def mem_nilssonGrowthSet nilssonOrder
  nilssonOrder_def nilssonGrowthSet_mono_exponent nilssonGrowthSet_nonempty
  nilssonGrowthSet_le_of_lowerBound bddAbove_nilssonGrowthSet_of_lowerBound
  nilssonOrder_eq_of_bounds isNilssonSector_of_analyticOrderAt nilssonOrder_eq_of_analyticOrderAt
  isNilssonSector_eval_polynomial_some nilssonOrder_eval_polynomial_some
  isNilssonSector_eval_polynomial_none nilssonOrder_eval_polynomial_none evalRatFunc evalRatFunc_def
  evalRatFunc_zero evalRatFunc_one evalRatFunc_C evalRatFunc_X evalRatFunc_algebraMap
  evalRatFunc_div_of_coprime IsAnalyticVecSolution isAnalyticVecSolution_def
  isAnalyticVecSolution_iff remFn remFn_def remFn_apply ratFuncSigmaDeriv ratFuncSigmaDeriv_def
  ratFuncSigmaDeriv_apply ComplexRatDiffOp evalComplexRatDiffOp evalComplexRatDiffOp_def
  evalComplexRatDiffOp_zero evalComplexRatDiffOp_C AnnihilatesOn annihilatesOn_def annihilatesOn_iff
)

namespace IsNilssonSector
export PaperLib.SiegelShidlovsky.Sector.IsNilssonSector (analyticOnNhd)
end IsNilssonSector

/-! ### 1. Multi-Point Shidlovsky--Bertrand--Beukers--Fischler Multiplicity Estimate -/

/-- **Bertrand--Beukers--Fischler Multi-Point Nilsson Multiplicity Estimate**: for any integer
`N ≥ 1`, any `N × N` rational differential system `Y' = A Y` over `RatFunc ℂ`, and any finite
set of points `S_pts ⊂ OnePoint ℂ` containing `∞` (`none`), there exists a constant `c₁ ≥ 0`
depending only on `N`, `A`, and `S_pts` such that for every polynomial degree bound `m`, every
tuple `S : Fin N → Polynomial ℂ` of degree `≤ m`, every collection of open sectors at `σ ∈ S_pts`
of angular opening `0 < θ₂ σ - θ₁ σ ≤ 2π`, every family `Y σ j` (`j : Fin (d σ)`) of analytic
solutions of `Y' = A Y` whose remainders `remFn S (Y σ j)` are in the sectorial Nilsson class and
are `ℂ`-linearly independent on each sector, and every nonzero scalar operator
`L : ComplexRatDiffOp` annihilating all remainders, the sum of sectorial Nilsson orders across
`S_pts` is bounded above by `(m + 1) * (L.natDegree - d none) + c₁`. -/
theorem bertrand_beukers_fischler_multiplicity
    {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (S_pts : Finset (OnePoint ℂ)) (h_inf : (none : OnePoint ℂ) ∈ S_pts) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      ∀ (m : ℕ) (S : Fin N → Polynomial ℂ), (∀ i, (S i).natDegree ≤ m) →
      ∀ (R θ₁ θ₂ : OnePoint ℂ → ℝ),
        (∀ σ ∈ S_pts, θ₁ σ < θ₂ σ ∧ θ₂ σ - θ₁ σ ≤ 2 * Real.pi) →
      ∀ (d : OnePoint ℂ → ℕ) (Y : ∀ σ, Fin (d σ) → ℂ → Fin N → ℂ),
        (∀ σ ∈ S_pts, ∀ j : Fin (d σ),
          IsAnalyticVecSolution A (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (Y σ j)) →
        (∀ σ ∈ S_pts, ∀ j : Fin (d σ),
          IsNilssonSector σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j))) →
        (∀ σ ∈ S_pts, LinearIndependent ℂ
          (fun j : Fin (d σ) ↦
            Set.domRestrict (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (remFn S (Y σ j)))) →
      ∀ (L : ComplexRatDiffOp), L ≠ 0 →
        (∀ σ ∈ S_pts, ∀ j : Fin (d σ),
          AnnihilatesOn L (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (remFn S (Y σ j))) →
      ∑ σ ∈ S_pts, ∑ j : Fin (d σ),
          nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) ≤
        ((m + 1 : ℝ) * ((L.natDegree : ℝ) - (d none : ℝ))) + c₁ :=
  PaperLib.SiegelShidlovsky.bertrand_beukers_fischler_multiplicity_estimate hN A S_pts h_inf

/-- Universe-polymorphic finite-index corollary of `bertrand_beukers_fischler_multiplicity`,
lifting the solution index families `Fin (d σ)` at each `σ ∈ S_pts` to arbitrary finite types
`J σ` (`[∀ σ, Fintype (J σ)]`) via `Fintype.equivFin` with the same uniform constant `c₁`. -/
theorem bertrand_beukers_fischler_multiplicity_fintype.{u}
    {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (S_pts : Finset (OnePoint ℂ)) (h_inf : (none : OnePoint ℂ) ∈ S_pts) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧
      ∀ (m : ℕ) (S : Fin N → Polynomial ℂ), (∀ i, (S i).natDegree ≤ m) →
      ∀ (R θ₁ θ₂ : OnePoint ℂ → ℝ),
        (∀ σ ∈ S_pts, θ₁ σ < θ₂ σ ∧ θ₂ σ - θ₁ σ ≤ 2 * Real.pi) →
      ∀ (J : OnePoint ℂ → Type u) [∀ σ, Fintype (J σ)]
        (Y : ∀ σ, J σ → ℂ → Fin N → ℂ),
        (∀ σ ∈ S_pts, ∀ j : J σ,
          IsAnalyticVecSolution A (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (Y σ j)) →
        (∀ σ ∈ S_pts, ∀ j : J σ,
          IsNilssonSector σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j))) →
        (∀ σ ∈ S_pts, LinearIndependent ℂ
          (fun j : J σ ↦
            Set.domRestrict (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (remFn S (Y σ j)))) →
      ∀ (L : ComplexRatDiffOp), L ≠ 0 →
        (∀ σ ∈ S_pts, ∀ j : J σ,
          AnnihilatesOn L (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (remFn S (Y σ j))) →
      ∑ σ ∈ S_pts, ∑ j : J σ,
          nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) ≤
        ((m + 1 : ℝ) * ((L.natDegree : ℝ) - (Fintype.card (J OnePoint.infty) : ℝ))) + c₁ := by
  obtain ⟨c₁, hc₁, hmain⟩ := bertrand_beukers_fischler_multiplicity hN A S_pts h_inf
  refine ⟨c₁, hc₁, fun m S hS R θ₁ θ₂ hθ J _ Y hSol hNil hLI L hL hAnn ↦ ?_⟩
  let d : OnePoint ℂ → ℕ := fun σ ↦ Fintype.card (J σ)
  let e : ∀ σ, Fin (d σ) ≃ J σ := fun σ ↦ (Fintype.equivFin (J σ)).symm
  let Y' : ∀ σ, Fin (d σ) → ℂ → Fin N → ℂ := fun σ i ↦ Y σ (e σ i)
  have hbound := hmain m S hS R θ₁ θ₂ hθ d Y'
    (fun σ hσ i ↦ hSol σ hσ (e σ i))
    (fun σ hσ i ↦ hNil σ hσ (e σ i))
    (fun σ hσ ↦ (hLI σ hσ).comp (e σ) (e σ).injective)
    L hL (fun σ hσ i ↦ hAnn σ hσ (e σ i))
  have hsum_eq : ∑ σ ∈ S_pts, ∑ j : J σ,
      nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) =
    ∑ σ ∈ S_pts, ∑ i : Fin (d σ),
      nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y' σ i)) :=
    Finset.sum_congr rfl fun σ _ ↦
      ((e σ).sum_comp (fun j ↦ nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)))).symm
  rw [hsum_eq]
  exact hbound

/-! ### 5. Base Cases and Sharpness Counterexamples Under Standard Lean Axioms -/

private lemma linearIndependent_singleton_of_ne_zero {U : Set ℂ} {f : ℂ → ℂ}
    {z : ℂ} (hz : z ∈ U) (hfz : f z ≠ 0) :
    LinearIndependent ℂ (fun _ : Fin 1 ↦ Set.domRestrict U f) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  rw [Fin.sum_univ_one] at hg
  have h := congrFun hg ⟨z, hz⟩
  simp only [Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  exact h.resolve_right hfz

private lemma exists_eval_ne_zero_on_sectorSet {P : Polynomial ℂ} (hP : P ≠ 0)
    (σ : OnePoint ℂ) (R : ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ < θ₂) :
    ∃ z ∈ sectorSet σ R θ₁ θ₂, P.eval z ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨z₀, hz₀⟩ := sectorSet_nonempty σ hθ
  have hev : ∀ᶠ z in nhds z₀, P.eval z = 0 :=
    Filter.Eventually.mono ((isOpen_sectorSet σ R θ₁ θ₂).mem_nhds hz₀) hall
  have htop : analyticOrderAt (fun z ↦ P.eval z) z₀ = ⊤ := analyticOrderAt_eq_top.mpr hev
  rw [Polynomial.analyticOrderAt_eval hP z₀] at htop
  exact ENat.natCast_ne_top _ htop

private lemma firstOrderDiffOp_props {a₁ : RatFunc ℂ} (ha₁ : a₁ ≠ 0) (a₀ : RatFunc ℂ) :
    let L : ComplexRatDiffOp :=
      TauCeti.OreExtension.C a₁ * TauCeti.OreExtension.X + TauCeti.OreExtension.C a₀
    L.coeff 0 = a₀ ∧ L.coeff 1 = a₁ ∧ L ≠ 0 ∧ L.natDegree = 1 := by
  intro L
  have hL_eq : L = TauCeti.OreExtension.monomial 1 a₁ + TauCeti.OreExtension.monomial 0 a₀ := by
    dsimp [L]
    rw [TauCeti.OreExtension.X_eq_monomial, TauCeti.OreExtension.C_mul_monomial, mul_one,
      TauCeti.OreExtension.monomial_zero_left]
  have hc0 : L.coeff 0 = a₀ := by
    rw [hL_eq, TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_monomial,
      TauCeti.OreExtension.coeff_monomial]
    simp
  have hc1 : L.coeff 1 = a₁ := by
    rw [hL_eq, TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_monomial,
      TauCeti.OreExtension.coeff_monomial]
    simp
  have hne : L ≠ 0 := fun h0 ↦
    ha₁ (by simpa [hc1, TauCeti.OreExtension.coeff_zero] using congrArg (·.coeff 1) h0)
  have hdeg : L.natDegree = 1 := by
    apply le_antisymm
    · rw [hL_eq]
      exact (TauCeti.OreExtension.natDegree_add_le _ _).trans
        ((max_le_max (TauCeti.OreExtension.natDegree_monomial_le 1 _)
          (TauCeti.OreExtension.natDegree_monomial_le 0 _)).trans (by norm_num))
    · exact TauCeti.OreExtension.le_natDegree_of_ne_zero (by rwa [hc1])
  exact ⟨hc0, hc1, hne, hdeg⟩

/-- **Base case (`N = 1`, `A = 0`) under standard Lean axioms**: for the trivial differential
system `A = 0` with constant solution `Y = 1` and nonzero polynomial remainder
`remFn (fun _ ↦ P) Y = fun z ↦ P.eval z` (`P ≠ 0`, `P.natDegree ≤ m`) over any finite set of
finite points `S_fin : Finset ℂ`:
1. `Y` solves `Y' = 0`, `remFn (fun _ ↦ P) Y` is sectorially Nilsson and `ℂ`-linearly independent
   on every nonempty sector (`θ₁ < θ₂`), and the Nilsson orders equal `P.rootMultiplicity σ₀` at
   each `σ₀ ∈ S_fin` and `-P.natDegree` at `∞`.
2. Including `∞` (`d_∞ = 1`), for any `μ ≥ 1`, the total Nilsson order across `S_fin ∪ {∞}`
   satisfies `(∑ σ₀ ∈ S_fin, P.rootMultiplicity σ₀ : ℝ) + (-P.natDegree) ≤ 0 ≤
   (m + 1) * (μ - 1)` (holding with defect constant `c₁ = 0`).
3. Omitting `∞` (`d_∞ = 0`), for any `μ ≥ 1`, the total Nilsson order across `S_fin` satisfies
   `(∑ σ₀ ∈ S_fin, P.rootMultiplicity σ₀ : ℝ) ≤ P.natDegree ≤ m ≤ (m + 1) * (μ - 0)` (also
   holding with defect constant `c₁ = 0`). -/
theorem trivial_system_polynomial_multiplicity
    {m : ℕ} {P : Polynomial ℂ} (hP : P ≠ 0) (hdeg : P.natDegree ≤ m)
    (S_fin : Finset ℂ) (R θ₁ θ₂ : OnePoint ℂ → ℝ)
    (hθ_fin : ∀ σ₀ ∈ S_fin, θ₁ (some σ₀) < θ₂ (some σ₀))
    (hθ_inf : θ₁ (none : OnePoint ℂ) < θ₂ (none : OnePoint ℂ))
    {μ : ℕ} (hμ : 1 ≤ μ) :
    let A : Matrix (Fin 1) (Fin 1) (RatFunc ℂ) := 0
    let Y : ℂ → Fin 1 → ℂ := fun _ _ ↦ 1
    let S : Fin 1 → Polynomial ℂ := fun _ ↦ P
    (∀ σ : OnePoint ℂ, IsAnalyticVecSolution A (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) Y) ∧
      (∀ σ₀ ∈ S_fin,
        IsNilssonSector (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀)) (remFn S Y) ∧
        LinearIndependent ℂ (fun _ : Fin 1 ↦
          Set.domRestrict (sectorSet (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀)))
            (remFn S Y)) ∧
        nilssonOrder (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀)) (remFn S Y) =
          (P.rootMultiplicity σ₀ : ℝ)) ∧
      (IsNilssonSector (none : OnePoint ℂ) (R none) (θ₁ none) (θ₂ none) (remFn S Y) ∧
        LinearIndependent ℂ (fun _ : Fin 1 ↦
          Set.domRestrict (sectorSet (none : OnePoint ℂ) (R none) (θ₁ none) (θ₂ none))
            (remFn S Y)) ∧
        nilssonOrder (none : OnePoint ℂ) (R none) (θ₁ none) (θ₂ none) (remFn S Y) =
          -(P.natDegree : ℝ)) ∧
      ((∑ σ₀ ∈ S_fin,
          nilssonOrder (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀)) (remFn S Y)) +
          nilssonOrder (none : OnePoint ℂ) (R none) (θ₁ none) (θ₂ none) (remFn S Y) ≤
        (m + 1 : ℝ) * ((μ : ℝ) - 1)) ∧
      ((∑ σ₀ ∈ S_fin,
          nilssonOrder (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀)) (remFn S Y)) ≤
        (m + 1 : ℝ) * ((μ : ℝ) - 0)) := by
  intro A Y S
  have hrem : remFn S Y = fun z ↦ P.eval z := by ext z; simp [remFn_apply, S, Y]
  have hsol : ∀ σ : OnePoint ℂ, IsAnalyticVecSolution A (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) Y :=
    fun _ ↦ isAnalyticVecSolution_iff.mpr
      ⟨fun _ _ _ _ ↦ by simp [A], fun _ _ _ ↦ analyticAt_const, fun _ _ _ ↦ by simp [A, Y]⟩
  have hfin : ∀ σ₀ ∈ S_fin,
      IsNilssonSector (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀)) (remFn S Y) ∧
      LinearIndependent ℂ (fun _ : Fin 1 ↦
        Set.domRestrict (sectorSet (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀)))
          (remFn S Y)) ∧
      nilssonOrder (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀)) (remFn S Y) =
        (P.rootMultiplicity σ₀ : ℝ) := by
    intro σ₀ hσ₀
    rw [hrem]
    obtain ⟨z, hz, hPz⟩ := exists_eval_ne_zero_on_sectorSet hP (some σ₀) (R (some σ₀))
      (hθ_fin σ₀ hσ₀)
    exact ⟨isNilssonSector_eval_polynomial_some hP σ₀ _ _ _,
      linearIndependent_singleton_of_ne_zero hz hPz,
      nilssonOrder_eval_polynomial_some hP σ₀ _ (hθ_fin σ₀ hσ₀)⟩
  have hinf_part :
      IsNilssonSector (none : OnePoint ℂ) (R none) (θ₁ none) (θ₂ none) (remFn S Y) ∧
      LinearIndependent ℂ (fun _ : Fin 1 ↦
        Set.domRestrict (sectorSet (none : OnePoint ℂ) (R none) (θ₁ none) (θ₂ none))
          (remFn S Y)) ∧
      nilssonOrder (none : OnePoint ℂ) (R none) (θ₁ none) (θ₂ none) (remFn S Y) =
        -(P.natDegree : ℝ) := by
    rw [hrem]
    obtain ⟨z, hz, hPz⟩ := exists_eval_ne_zero_on_sectorSet hP none (R none) hθ_inf
    exact ⟨isNilssonSector_eval_polynomial_none P _ _ _,
      linearIndependent_singleton_of_ne_zero hz hPz,
      nilssonOrder_eval_polynomial_none hP _ hθ_inf⟩
  have hsum_eq : (∑ σ₀ ∈ S_fin,
      nilssonOrder (some σ₀) (R (some σ₀)) (θ₁ (some σ₀)) (θ₂ (some σ₀)) (remFn S Y)) =
      ∑ σ₀ ∈ S_fin, (P.rootMultiplicity σ₀ : ℝ) :=
    Finset.sum_congr rfl fun σ₀ hσ₀ ↦ (hfin σ₀ hσ₀).2.2
  have hroots_le : (∑ σ₀ ∈ S_fin, (P.rootMultiplicity σ₀ : ℝ)) ≤ (P.natDegree : ℝ) := by
    exact_mod_cast Polynomial.sum_rootMultiplicity_le_natDegree P S_fin
  have hdeg_real : (P.natDegree : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdeg
  have hμ_real : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  refine ⟨hsol, hfin, hinf_part, ?_, ?_⟩
  · rw [hsum_eq, hinf_part.2.2]
    have hnonneg : (0 : ℝ) ≤ (m + 1 : ℝ) * ((μ : ℝ) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hμ_real)
    linarith
  · rw [hsum_eq]
    nlinarith

/-- **Sharpness counterexample 1 (`c₁` must depend on the differential system `A`)**: for every
integer `k ≥ 1`, let `A_k = (-k / X)` be the `1 × 1` Fuchsian system at `∞` (`S_pts = {none}`),
`m = 0`, `S_0 = 1`, sector `(R, θ₁, θ₂) = (0, -1, 1)`, solution `Y(z) = (z ^ k)⁻¹` (`d_∞ = 1`,
so `Y(exp(-w)) = exp(k w)`), and annihilating operator `L_k = X ∂ + k` (`L_k.natDegree = 1`).
All hypotheses of `bertrand_beukers_fischler_multiplicity` hold, `nilssonOrder` at `∞` equals
`k`, and `(m + 1) * (L_k.natDegree - d_∞) = 0 < k`; hence any admissible defect constant `c₁`
for `A_k` must satisfy `k ≤ c₁`, ruling out any system-independent universal bound. -/
theorem sharpness_constant_depends_on_system {k : ℕ} (hk : 1 ≤ k) :
    let r_k : RatFunc ℂ := -(RatFunc.C (k : ℂ)) / RatFunc.X
    let A_k : Matrix (Fin 1) (Fin 1) (RatFunc ℂ) := Matrix.of fun _ _ ↦ r_k
    let S : Fin 1 → Polynomial ℂ := fun _ ↦ 1
    let Y : ℂ → Fin 1 → ℂ := fun z _ ↦ (z ^ k)⁻¹
    let L_k : ComplexRatDiffOp :=
      TauCeti.OreExtension.C RatFunc.X * TauCeti.OreExtension.X +
        TauCeti.OreExtension.C (RatFunc.C (k : ℂ))
    (∀ i, (S i).natDegree ≤ 0) ∧
      ((-1 : ℝ) < 1 ∧ (1 : ℝ) - (-1) ≤ 2 * Real.pi) ∧
      IsAnalyticVecSolution A_k (sectorSet (none : OnePoint ℂ) 0 (-1) 1) Y ∧
      IsNilssonSector (none : OnePoint ℂ) 0 (-1) 1 (remFn S Y) ∧
      LinearIndependent ℂ (fun _ : Fin 1 ↦
        Set.domRestrict (sectorSet (none : OnePoint ℂ) 0 (-1) 1) (remFn S Y)) ∧
      L_k ≠ 0 ∧ L_k.natDegree = 1 ∧
      AnnihilatesOn L_k (sectorSet (none : OnePoint ℂ) 0 (-1) 1) (remFn S Y) ∧
      nilssonOrder (none : OnePoint ℂ) 0 (-1) 1 (remFn S Y) = (k : ℝ) ∧
      ((0 + 1 : ℝ) * ((L_k.natDegree : ℝ) - 1)) <
        nilssonOrder (none : OnePoint ℂ) 0 (-1) 1 (remFn S Y) := by
  intro r_k A_k S Y L_k
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hneg_ne : -(k : ℂ) ≠ 0 := neg_ne_zero.mpr hk_ne
  have hcop : IsCoprime (Polynomial.C (-(k : ℂ))) (Polynomial.X : Polynomial ℂ) :=
    ⟨Polynomial.C (-(k : ℂ))⁻¹, 0, by
      rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hneg_ne, Polynomial.C_1]⟩
  have hr_eq : r_k = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C (-(k : ℂ))) /
      algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X := by
    simp [r_k, RatFunc.algebraMap_X, neg_div]
  obtain ⟨hr_num, hr_denom⟩ :=
    (TauCeti.RatFunc.num_eq_and_denom_eq_iff_eq_div hcop Polynomial.monic_X).mpr hr_eq
  have hrem : remFn S Y = fun z ↦ (z ^ k)⁻¹ := by ext z; simp [remFn_apply, S, Y]
  have hderiv_inv_pow : ∀ {z : ℂ}, z ≠ 0 →
      deriv (fun w : ℂ ↦ (w ^ k)⁻¹) z = (-(k : ℂ) / z) * (z ^ k)⁻¹ := by
    intro z hz
    have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
    have hd1 : HasDerivAt (fun w : ℂ ↦ w ^ k) ((k : ℂ) * z ^ (k - 1) * 1) z :=
      (hasDerivAt_id z).pow k
    have hd2 : HasDerivAt (fun w : ℂ ↦ (w ^ k)⁻¹)
        (-((k : ℂ) * z ^ (k - 1) * 1) / (z ^ k) ^ 2) z := hd1.fun_inv hzk
    rw [hd2.deriv]
    have hpow : z ^ (k - 1) * z = z ^ k := by
      cases k with
      | zero => omega
      | succ n => simp [pow_succ]
    field_simp [hz, hzk]
    rw [hpow]
  have hSol : IsAnalyticVecSolution A_k (sectorSet (none : OnePoint ℂ) 0 (-1) 1) Y := by
    rw [isAnalyticVecSolution_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz _ _
      simp only [A_k, Matrix.of_apply, hr_denom, Polynomial.eval_X]
      exact ne_zero_of_mem_sectorSet_none hz
    · intro _ z hz
      exact (analyticAt_id.pow k).inv (pow_ne_zero k (ne_zero_of_mem_sectorSet_none hz))
    · intro z hz _
      have hz0 : z ≠ 0 := ne_zero_of_mem_sectorSet_none hz
      rw [Fin.sum_univ_one]
      simp only [Y, A_k, Matrix.of_apply, evalRatFunc_def, hr_num, hr_denom,
        Polynomial.eval_C, Polynomial.eval_X]
      exact hderiv_inv_pow hz0
  have hexp_inv : ∀ w : ℂ, (Complex.exp (-w) ^ k)⁻¹ = Complex.exp ((k : ℂ) * w) := by
    intro w
    rw [← Complex.exp_natCast_mul, ← Complex.exp_neg]
    congr 1
    ring
  have hNil : IsNilssonSector (none : OnePoint ℂ) 0 (-1) 1 (remFn S Y) := by
    rw [hrem]
    refine isNilssonSector_iff.mpr ⟨fun z hz ↦
        (analyticAt_id.pow k).inv (pow_ne_zero k (ne_zero_of_mem_sectorSet_none hz)),
      1, fun _ ↦ (k : ℂ), fun _ ↦ 0, fun _ _ ↦ 1, 0, le_rfl, fun _ ↦ analyticAt_const,
      fun w _ ↦ ?_⟩
    rw [sectorMap_none, Fin.sum_univ_one]
    dsimp only
    rw [pow_zero, mul_one, one_mul, hexp_inv w]
  have hLI : LinearIndependent ℂ (fun _ : Fin 1 ↦
      Set.domRestrict (sectorSet (none : OnePoint ℂ) 0 (-1) 1) (remFn S Y)) := by
    rw [hrem]
    obtain ⟨z, hz⟩ := sectorSet_nonempty (none : OnePoint ℂ) (R := 0)
      (θ₁ := -1) (θ₂ := 1) (by norm_num)
    exact linearIndependent_singleton_of_ne_zero hz
      (inv_ne_zero (pow_ne_zero k (ne_zero_of_mem_sectorSet_none hz)))
  obtain ⟨hL_coeff0, hL_coeff1, hL_ne, hL_deg⟩ :=
    firstOrderDiffOp_props RatFunc.X_ne_zero (RatFunc.C (k : ℂ))
  have hAnn : AnnihilatesOn L_k (sectorSet (none : OnePoint ℂ) 0 (-1) 1) (remFn S Y) := by
    rw [annihilatesOn_iff]
    intro z hz _
    have hz0 : z ≠ 0 := ne_zero_of_mem_sectorSet_none hz
    rw [hrem, evalComplexRatDiffOp_def, hL_deg, Finset.sum_range_succ, Finset.sum_range_one,
      hL_coeff0, hL_coeff1, evalRatFunc_C, evalRatFunc_X, iteratedDeriv_zero, iteratedDeriv_one,
      hderiv_inv_pow hz0]
    field_simp [hz0]
    ring
  have hord : nilssonOrder (none : OnePoint ℂ) 0 (-1) 1 (remFn S Y) = (k : ℝ) := by
    rw [hrem]
    have hnorm : ∀ w : ℂ, ‖(sectorMap (none : OnePoint ℂ) w ^ k)⁻¹‖ =
        1 * Real.exp ((k : ℝ) * w.re) := by
      intro w
      rw [sectorMap_none, hexp_inv w, Complex.norm_exp, one_mul]
      simp
    exact nilssonOrder_eq_of_bounds (by norm_num) le_rfl zero_lt_one zero_lt_one
      (fun w _ ↦ (hnorm w).ge) (fun w _ ↦ (hnorm w).le)
  have hpi : (1 : ℝ) - (-1) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  refine ⟨fun _ ↦ by simp [S], ⟨by norm_num, hpi⟩, hSol, hNil, hLI, hL_ne, hL_deg, hAnn, hord, ?_⟩
  rw [hL_deg, hord]
  push_cast
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  linarith

/-- **Sharpness counterexample 2 (`LinearIndependent ℂ` of the remainders is required)**: for the
trivial system `A = 0` (`N = 1`) on `S_pts = {some 0, none}` with `m = 1`, `S_0 = X`, sector
parameters `(0, -1, 1)`, and first-order annihilating operator `L = X ∂ - 1` (`L.natDegree = 1`),
if the `LinearIndependent ℂ` hypothesis is omitted then for every candidate constant `c₁ : ℝ`
repeating the constant solution `Y = 1` (`remFn S Y = id`, `nilssonOrder` equal to `1` at `0`)
`M` times at `some 0` and `0` times at `none` satisfies `IsAnalyticVecSolution`,
`IsNilssonSector`, and `AnnihilatesOn` while making the sum of Nilsson orders strictly exceed
`(m + 1) * (L.natDegree - d none) + c₁`. -/
theorem sharpness_linearIndependent_required (c₁ : ℝ) :
    let A : Matrix (Fin 1) (Fin 1) (RatFunc ℂ) := 0
    let S_pts : Finset (OnePoint ℂ) :=
      Finset.cons ((0 : ℂ) : OnePoint ℂ) {OnePoint.infty} (by simp)
    let S : Fin 1 → Polynomial ℂ := fun _ ↦ Polynomial.X
    let R : OnePoint ℂ → ℝ := fun _ ↦ 0
    let θ₁ : OnePoint ℂ → ℝ := fun _ ↦ -1
    let θ₂ : OnePoint ℂ → ℝ := fun _ ↦ 1
    let L : ComplexRatDiffOp :=
      TauCeti.OreExtension.C RatFunc.X * TauCeti.OreExtension.X -
        TauCeti.OreExtension.C 1
    ∃ (d : OnePoint ℂ → ℕ) (Y : ∀ σ, Fin (d σ) → ℂ → Fin 1 → ℂ),
      (∀ i, (S i).natDegree ≤ 1) ∧
      (∀ σ ∈ S_pts, θ₁ σ < θ₂ σ ∧ θ₂ σ - θ₁ σ ≤ 2 * Real.pi) ∧
      (∀ σ ∈ S_pts, ∀ j : Fin (d σ),
        IsAnalyticVecSolution A (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (Y σ j)) ∧
      (∀ σ ∈ S_pts, ∀ j : Fin (d σ),
        IsNilssonSector σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j))) ∧
      L ≠ 0 ∧ L.natDegree = 1 ∧
      (∀ σ ∈ S_pts, ∀ j : Fin (d σ),
        AnnihilatesOn L (sectorSet σ (R σ) (θ₁ σ) (θ₂ σ)) (remFn S (Y σ j))) ∧
      ((1 + 1 : ℝ) * ((L.natDegree : ℝ) - (d none : ℝ))) + c₁ <
        ∑ σ ∈ S_pts, ∑ j : Fin (d σ),
          nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) := by
  intro A S_pts S R θ₁ θ₂ L
  let M : ℕ := Nat.floor (max 0 (2 + c₁)) + 1
  let d : OnePoint ℂ → ℕ := fun σ ↦
    match σ with
    | some _ => M
    | none => 0
  let Y : ∀ σ, Fin (d σ) → ℂ → Fin 1 → ℂ := fun _ _ _ _ ↦ 1
  have hrem : ∀ σ (j : Fin (d σ)), remFn S (Y σ j) = fun z ↦ Polynomial.X.eval z :=
    fun _ _ ↦ by ext z; simp [remFn_apply, S, Y]
  have hL_add : L = TauCeti.OreExtension.C RatFunc.X * TauCeti.OreExtension.X +
      TauCeti.OreExtension.C (-1 : RatFunc ℂ) := by
    change TauCeti.OreExtension.C RatFunc.X * TauCeti.OreExtension.X -
        TauCeti.OreExtension.C 1 = _
    rw [sub_eq_add_neg, ← TauCeti.OreExtension.CRingHom_eq_C (-1 : RatFunc ℂ), map_neg,
      TauCeti.OreExtension.CRingHom_eq_C]
  obtain ⟨hL_coeff0, hL_coeff1, hL_ne, hL_deg⟩ :=
    hL_add ▸ firstOrderDiffOp_props RatFunc.X_ne_zero (-1 : RatFunc ℂ)
  have hpi : (1 : ℝ) - (-1) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  refine ⟨d, Y, fun _ ↦ Polynomial.natDegree_X_le, fun _ _ ↦ ⟨by norm_num, hpi⟩, ?_, ?_,
    hL_ne, hL_deg, ?_, ?_⟩
  · exact fun _ _ _ ↦ isAnalyticVecSolution_iff.mpr
      ⟨fun _ _ _ _ ↦ by simp [A], fun _ _ _ ↦ analyticAt_const, fun _ _ _ ↦ by simp [A, Y]⟩
  · intro σ _ j
    rw [hrem σ j]
    cases σ with
    | coe σ₀ => exact isNilssonSector_eval_polynomial_some Polynomial.X_ne_zero σ₀ _ _ _
    | infty => exact isNilssonSector_eval_polynomial_none Polynomial.X _ _ _
  · intro σ _ j
    rw [annihilatesOn_iff]
    intro z _ _
    rw [hrem σ j, evalComplexRatDiffOp_def, hL_deg, Finset.sum_range_succ, Finset.sum_range_one,
      hL_coeff0, hL_coeff1]
    have heval_neg_one : evalRatFunc (-1 : RatFunc ℂ) z = -1 := by
      rw [show (-1 : RatFunc ℂ) = RatFunc.C (-1 : ℂ) by simp, evalRatFunc_C]
    have hfun : (fun w : ℂ ↦ Polynomial.X.eval w) = id := by ext w; simp
    rw [heval_neg_one, evalRatFunc_X, hfun, iteratedDeriv_zero, iteratedDeriv_one, deriv_id]
    simp
  · have hsum_pts : ∑ σ ∈ S_pts, ∑ j : Fin (d σ),
        nilssonOrder σ (R σ) (θ₁ σ) (θ₂ σ) (remFn S (Y σ j)) = (M : ℝ) := by
      dsimp [S_pts]
      rw [Finset.sum_cons, Finset.sum_singleton]
      have hnone_sum : ∑ j : Fin (d OnePoint.infty),
          nilssonOrder OnePoint.infty (R OnePoint.infty) (θ₁ OnePoint.infty) (θ₂ OnePoint.infty)
            (remFn S (Y OnePoint.infty j)) = 0 := by
        change ∑ j : Fin 0, _ = 0
        simp
      have hsome_sum : ∑ j : Fin (d ((0 : ℂ) : OnePoint ℂ)),
          nilssonOrder ((0 : ℂ) : OnePoint ℂ) (R ((0 : ℂ) : OnePoint ℂ))
            (θ₁ ((0 : ℂ) : OnePoint ℂ)) (θ₂ ((0 : ℂ) : OnePoint ℂ))
            (remFn S (Y ((0 : ℂ) : OnePoint ℂ) j)) = (M : ℝ) := by
        have heach : ∀ j : Fin (d ((0 : ℂ) : OnePoint ℂ)),
            nilssonOrder ((0 : ℂ) : OnePoint ℂ) (R ((0 : ℂ) : OnePoint ℂ))
              (θ₁ ((0 : ℂ) : OnePoint ℂ)) (θ₂ ((0 : ℂ) : OnePoint ℂ))
              (remFn S (Y ((0 : ℂ) : OnePoint ℂ) j)) = 1 := by
          intro j
          rw [hrem ((0 : ℂ) : OnePoint ℂ) j]
          change nilssonOrder (some 0) 0 (-1) 1 (fun z ↦ Polynomial.X.eval z) = 1
          exact nilssonOrder_eq_of_bounds (by norm_num) le_rfl zero_lt_one zero_lt_one
            (fun w _ ↦ by simp [sectorMap_some, Complex.norm_exp])
            (fun w _ ↦ by simp [sectorMap_some, Complex.norm_exp])
        rw [Finset.sum_congr rfl fun j _ ↦ heach j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        change M • (1 : ℝ) = (M : ℝ)
        simp
      rw [hsome_sum, hnone_sum, add_zero]
    rw [hsum_pts, hL_deg]
    change ((1 + 1 : ℝ) * (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))) + c₁ < (M : ℝ)
    push_cast
    have h1 : max 0 (2 + c₁) < (Nat.floor (max 0 (2 + c₁)) : ℝ) + 1 :=
      Nat.lt_floor_add_one (max 0 (2 + c₁))
    have h2 : 2 + c₁ ≤ max 0 (2 + c₁) := le_max_right 0 (2 + c₁)
    dsimp [M]
    push_cast
    linarith

end SiegelShidlovsky
