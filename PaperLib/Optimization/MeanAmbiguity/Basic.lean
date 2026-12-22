module

public import PaperLib.Optimization.MomentDuality.Basic

import PaperLib.Optimization.Conic.Duality

/-!
# Equality-Mean Moment Ambiguity Sets, Box Strong Duality, and Lipschitz Clamping

This module develops equality-mean moment ambiguity sets over `ι → ℝ`, epigraph and minimax dual
formulations, unconditional strong moment duality and dual attainment on symmetric coordinate boxes
`symBox dBar r` (including degenerate faces `r i = 0`), coordinatewise Lipschitz clamping onto
`[-K, K]`, and attainment / boundary-mean sharpness witnesses.

## Main declarations

- `Optimization.meanAmbiguitySet`, `Optimization.meanAmbiguitySet_eq_momentAmbiguitySet`,
  `Optimization.meanAmbiguitySet_mono_support`, `Optimization.dirac_mem_meanAmbiguitySet_iff`,
  `Optimization.dirac_self_mem_meanAmbiguitySet`,
  `Optimization.integral_le_sSup_of_mem_meanAmbiguitySet`,
  `Optimization.affine_le_integral_of_mem_meanAmbiguitySet`,
  `Optimization.le_integral_of_affine_minorant_at_mean`.
- `Optimization.IsMeanDualEpigraphFeasible`, `Optimization.meanDualObj`,
  `Optimization.isMeanDualEpigraphFeasible_sSup`, `Optimization.le_meanDualObj_of_mem`,
  `Optimization.sInf_epigraph_eq_sInf_meanDualObj`, `Optimization.integral_le_meanDualObj`,
  `Optimization.sSup_integral_le_sInf_meanDualObj`.
- `Optimization.symBox`, `Optimization.self_mem_symBox`,
  `Optimization.bddAbove_sub_dotProduct_symBox`,
  `Optimization.exists_meanDualObj_eq_sSup_integral_symBox`,
  `Optimization.sInf_meanDualObj_eq_sSup_integral_symBox`,
  `Optimization.sInf_epigraph_eq_sSup_integral_symBox`.
- `Optimization.clampBox`, `Optimization.clampBox_mem_Icc`, `Optimization.clampBox_eq_self`,
  `Optimization.meanDualObj_update_clamp_le`, `Optimization.meanDualObj_clampBox_le`,
  `Optimization.exists_mem_Icc_meanDualObj_eq_sSup_integral_symBox`,
  `Optimization.sInf_Icc_meanDualObj_eq_sSup_integral_symBox`.
- `Optimization.symBox_abs_witness`, `Optimization.boundary_mean_sqrt_nonattainment_witness`,
  `Optimization.boundary_mean_indicator_gap_witness`.

## References

* Xinyi Zhao, Lei Fan, Fei Ding, Weijia Liu, Chaoyue Zhao, *A Distributionally Robust
  Optimization Framework for Stochastic Assessment of Power System Flexibility in Economic
  Dispatch*, arXiv:2407.14947 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Optimization

/-! ### 1. Equality-Mean Moment Ambiguity Sets and Primal Expectation Bounds -/

section MeanAmbiguitySet

variable {ι : Type*}

/-- The equality-mean moment ambiguity set of Borel probability measures `P` on `ι → ℝ` supported
on `S` (`P Sᶜ = 0`) whose coordinate projections `ξ ↦ ξ i` are `P`-integrable with mean
`∫ ξ, ξ i ∂P = dBar i` for every `i : ι`. -/
@[expose]
def meanAmbiguitySet (S : Set (ι → ℝ)) (dBar : ι → ℝ) : Set (Measure (ι → ℝ)) :=
  {P | IsProbabilityMeasure P ∧ P Sᶜ = 0 ∧ (∀ i, Integrable (fun ξ ↦ ξ i) P) ∧
    ∀ i, (∫ ξ, ξ i ∂P) = dBar i}

lemma meanAmbiguitySet_def (S : Set (ι → ℝ)) (dBar : ι → ℝ) :
    meanAmbiguitySet S dBar = {P | IsProbabilityMeasure P ∧ P Sᶜ = 0 ∧
      (∀ i, Integrable (fun ξ ↦ ξ i) P) ∧ ∀ i, (∫ ξ, ξ i ∂P) = dBar i} := rfl

lemma mem_meanAmbiguitySet_iff {S : Set (ι → ℝ)} {dBar : ι → ℝ}
    {P : Measure (ι → ℝ)} :
    P ∈ meanAmbiguitySet S dBar ↔ IsProbabilityMeasure P ∧ P Sᶜ = 0 ∧
      (∀ i, Integrable (fun ξ ↦ ξ i) P) ∧ ∀ i, (∫ ξ, ξ i ∂P) = dBar i := .rfl

/-- Exact bridge expressing `Optimization.meanAmbiguitySet` as the signed two-sided inequality
`Optimization.momentAmbiguitySet` indexed by `ι ⊕ ι`. -/
theorem meanAmbiguitySet_eq_momentAmbiguitySet (S : Set (ι → ℝ)) (dBar : ι → ℝ) :
    meanAmbiguitySet S dBar = momentAmbiguitySet S
      (Sum.elim (fun i ξ ↦ ξ i) (fun i ξ ↦ -ξ i)) (Sum.elim dBar (-dBar)) := by
  ext P; rw [mem_meanAmbiguitySet_iff, mem_momentAmbiguitySet_iff]
  refine ⟨fun ⟨hprob, hsupp, hint, hmean⟩ ↦ ⟨hprob, hsupp, ?_, ?_⟩,
    fun ⟨hprob, hsupp, hint, hle⟩ ↦ ⟨hprob, hsupp, fun i ↦ hint (Sum.inl i), fun i ↦ ?_⟩⟩
  · rintro (i | i); exacts [hint i, (hint i).neg]
  · rintro (i | i) <;> simp [integral_neg, hmean i]
  · have h₁ : ∫ ξ, ξ i ∂P ≤ dBar i := hle (Sum.inl i)
    have h₂ : ∫ ξ, -ξ i ∂P ≤ -dBar i := hle (Sum.inr i)
    rw [integral_neg] at h₂; linarith

/-- Enlarging the support set `S` enlarges `Optimization.meanAmbiguitySet`. -/
theorem meanAmbiguitySet_mono_support {S₁ S₂ : Set (ι → ℝ)} {dBar : ι → ℝ} (h : S₁ ⊆ S₂) :
    meanAmbiguitySet S₁ dBar ⊆ meanAmbiguitySet S₂ dBar := by
  rw [meanAmbiguitySet_eq_momentAmbiguitySet, meanAmbiguitySet_eq_momentAmbiguitySet]
  exact momentAmbiguitySet_mono_support h

/-- When `ι` is countable, a Dirac measure `Measure.dirac ξ` belongs to `meanAmbiguitySet S dBar`
if and only if `ξ ∈ S` and `ξ = dBar`. -/
theorem dirac_mem_meanAmbiguitySet_iff [Countable ι] {S : Set (ι → ℝ)} {dBar ξ : ι → ℝ} :
    Measure.dirac ξ ∈ meanAmbiguitySet S dBar ↔ ξ ∈ S ∧ ξ = dBar := by
  rw [meanAmbiguitySet_eq_momentAmbiguitySet, dirac_mem_momentAmbiguitySet_iff]
  refine ⟨fun ⟨hξ, hle⟩ ↦ ⟨hξ, funext fun i ↦ ?_⟩, fun ⟨hξ, hEq⟩ ↦ ⟨hξ, ?_⟩⟩
  · have h₁ : ξ i ≤ dBar i := hle (Sum.inl i)
    have h₂ : -ξ i ≤ -dBar i := hle (Sum.inr i); linarith
  · subst hEq; rintro (i | i) <;> simp

/-- When `ι` is countable and `dBar ∈ S`, the point mass `Measure.dirac dBar` belongs to
`meanAmbiguitySet S dBar`. -/
theorem dirac_self_mem_meanAmbiguitySet [Countable ι] {S : Set (ι → ℝ)} {dBar : ι → ℝ}
    (hd : dBar ∈ S) : Measure.dirac dBar ∈ meanAmbiguitySet S dBar :=
  dirac_mem_meanAmbiguitySet_iff.mpr ⟨hd, rfl⟩

/-- Deterministic upper bound: for any `P ∈ meanAmbiguitySet S dBar`, if `φ` is `P`-integrable and
bounded above on `S`, then `∫ ξ, φ ξ ∂P ≤ sSup (φ '' S)`. -/
theorem integral_le_sSup_of_mem_meanAmbiguitySet {S : Set (ι → ℝ)} {dBar : ι → ℝ}
    {φ : (ι → ℝ) → ℝ} {P : Measure (ι → ℝ)}
    (hP : P ∈ meanAmbiguitySet S dBar) (hφ : Integrable φ P) (hbdd : BddAbove (φ '' S)) :
    ∫ ξ, φ ξ ∂P ≤ sSup (φ '' S) := by
  have : IsProbabilityMeasure P := hP.1
  have hae : ∀ᵐ ξ ∂P, φ ξ ≤ sSup (φ '' S) :=
    (ae_iff.mpr hP.2.1).mono fun ξ hξ ↦ le_csSup hbdd ⟨ξ, hξ, rfl⟩
  exact (integral_mono_ae hφ (integrable_const _) hae).trans_eq (by simp)

/-- Affine minorant lower bound: over a finite index type `ι`, if `P ∈ meanAmbiguitySet S dBar`,
`φ` is `P`-integrable, and `a₀ + a ⬝ᵥ ξ ≤ φ ξ` holds for every `ξ ∈ S`, then
`a₀ + a ⬝ᵥ dBar ≤ ∫ ξ, φ ξ ∂P`. -/
theorem affine_le_integral_of_mem_meanAmbiguitySet [Fintype ι] {S : Set (ι → ℝ)} {dBar : ι → ℝ}
    {φ : (ι → ℝ) → ℝ} {P : Measure (ι → ℝ)} {a₀ : ℝ} {a : ι → ℝ}
    (hP : P ∈ meanAmbiguitySet S dBar) (hφ : Integrable φ P)
    (haff : ∀ ξ ∈ S, a₀ + a ⬝ᵥ ξ ≤ φ ξ) :
    a₀ + a ⬝ᵥ dBar ≤ ∫ ξ, φ ξ ∂P := by
  obtain ⟨hprob, hsupp, hint, hmean⟩ := hP
  have hint_dot : Integrable (fun ξ : ι → ℝ ↦ a ⬝ᵥ ξ) P :=
    integrable_finsetSum _ fun i _ ↦ (hint i).const_mul (a i)
  have hae : ∀ᵐ ξ ∂P, a₀ + a ⬝ᵥ ξ ≤ φ ξ := (ae_iff.mpr hsupp).mono fun ξ hξ ↦ haff ξ hξ
  have hint_eq : ∫ ξ, (a₀ + a ⬝ᵥ ξ) ∂P = a₀ + a ⬝ᵥ dBar := by
    rw [integral_add (integrable_const a₀) hint_dot, integral_const, probReal_univ, one_smul]
    congr 1
    simp only [dotProduct, integral_finsetSum _ fun i _ ↦ (hint i).const_mul (a i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hmean i]
  exact hint_eq ▸ integral_mono_ae ((integrable_const a₀).add hint_dot) hφ hae

/-- Jensen-type lower bound for functions minorized at the mean: over a finite index type `ι`, if
`P ∈ meanAmbiguitySet S dBar`, `φ` is `P`-integrable, and `φ dBar + a ⬝ᵥ (ξ - dBar) ≤ φ ξ` for all
`ξ ∈ S`, then `φ dBar ≤ ∫ ξ, φ ξ ∂P`. -/
theorem le_integral_of_affine_minorant_at_mean [Fintype ι] {S : Set (ι → ℝ)} {dBar : ι → ℝ}
    {φ : (ι → ℝ) → ℝ} {P : Measure (ι → ℝ)} {a : ι → ℝ}
    (hP : P ∈ meanAmbiguitySet S dBar) (hφ : Integrable φ P)
    (hmin : ∀ ξ ∈ S, φ dBar + a ⬝ᵥ (ξ - dBar) ≤ φ ξ) :
    φ dBar ≤ ∫ ξ, φ ξ ∂P := by
  have hle := affine_le_integral_of_mem_meanAmbiguitySet hP hφ
    (a₀ := φ dBar - a ⬝ᵥ dBar) (a := a) fun ξ hξ ↦ by
      have h := hmin ξ hξ; rw [dotProduct_sub] at h; linarith
  linarith

end MeanAmbiguitySet

/-! ### 2. Epigraph Dual, Minimax Dual Objective, and Weak Moment Duality -/

section DualAndWeakDuality

variable {ι : Type*} [Fintype ι]

/-- Epigraph dual feasibility for the equality-mean moment problem: the affine function
`ξ ↦ α + ξ ⬝ᵥ γ` majorizes `φ` pointwise on `S`. -/
@[expose]
def IsMeanDualEpigraphFeasible (S : Set (ι → ℝ)) (φ : (ι → ℝ) → ℝ) (α : ℝ) (γ : ι → ℝ) : Prop :=
  ∀ ξ ∈ S, φ ξ ≤ α + ξ ⬝ᵥ γ

lemma isMeanDualEpigraphFeasible_def (S : Set (ι → ℝ)) (φ : (ι → ℝ) → ℝ) (α : ℝ) (γ : ι → ℝ) :
    IsMeanDualEpigraphFeasible S φ α γ = (∀ ξ ∈ S, φ ξ ≤ α + ξ ⬝ᵥ γ) := rfl

lemma isMeanDualEpigraphFeasible_iff {S : Set (ι → ℝ)} {φ : (ι → ℝ) → ℝ}
    {α : ℝ} {γ : ι → ℝ} :
    IsMeanDualEpigraphFeasible S φ α γ ↔ ∀ ξ ∈ S, φ ξ ≤ α + ξ ⬝ᵥ γ := .rfl

/-- The equality-mean minimax dual objective `dBar ⬝ᵥ γ + sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S)` at
an unrestricted dual multiplier `γ : ι → ℝ`. -/
@[expose]
noncomputable def meanDualObj (S : Set (ι → ℝ)) (dBar : ι → ℝ) (φ : (ι → ℝ) → ℝ) (γ : ι → ℝ) : ℝ :=
  dBar ⬝ᵥ γ + sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S)

lemma meanDualObj_def (S : Set (ι → ℝ)) (dBar : ι → ℝ) (φ : (ι → ℝ) → ℝ) (γ : ι → ℝ) :
    meanDualObj S dBar φ γ = dBar ⬝ᵥ γ + sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S) := rfl

lemma meanDualObj_apply (S : Set (ι → ℝ)) (dBar : ι → ℝ) (φ : (ι → ℝ) → ℝ)
    (γ : ι → ℝ) :
    meanDualObj S dBar φ γ = dBar ⬝ᵥ γ + sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S) := rfl

/-- Whenever `ξ ↦ φ ξ - ξ ⬝ᵥ γ` is bounded above on `S`, choosing
`α = sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S)` produces an epigraph-feasible pair `(α, γ)`. -/
theorem isMeanDualEpigraphFeasible_sSup {S : Set (ι → ℝ)} {φ : (ι → ℝ) → ℝ} {γ : ι → ℝ}
    (hbdd : BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S)) :
    IsMeanDualEpigraphFeasible S φ (sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S)) γ := fun ξ hξ ↦ by
  linarith [le_csSup hbdd ⟨ξ, hξ, rfl⟩]

/-- If `dBar ∈ S` and `ξ ↦ φ ξ - ξ ⬝ᵥ γ` is bounded above on `S`, then `meanDualObj S dBar φ γ` is
bounded below by the nominal value `φ dBar`. -/
theorem le_meanDualObj_of_mem {S : Set (ι → ℝ)} {dBar : ι → ℝ} {φ : (ι → ℝ) → ℝ} {γ : ι → ℝ}
    (hd : dBar ∈ S) (hbdd : BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S)) :
    φ dBar ≤ meanDualObj S dBar φ γ := by
  rw [meanDualObj_apply]
  linarith [le_csSup hbdd ⟨dBar, hd, rfl⟩]

/-- Equivalence of the semi-infinite epigraph dual infimum and the unconstrained minimax dual
infimum when `dBar ∈ S` and `ξ ↦ φ ξ - ξ ⬝ᵥ γ` is bounded above on `S` for every `γ`. -/
theorem sInf_epigraph_eq_sInf_meanDualObj {S : Set (ι → ℝ)} {dBar : ι → ℝ} {φ : (ι → ℝ) → ℝ}
    (hd : dBar ∈ S) (hbdd : ∀ γ : ι → ℝ, BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S)) :
    sInf ((fun p : ℝ × (ι → ℝ) ↦ p.1 + dBar ⬝ᵥ p.2) ''
        {p | IsMeanDualEpigraphFeasible S φ p.1 p.2}) =
      sInf (Set.range (meanDualObj S dBar φ)) := by
  let E : Set ℝ :=
    (fun p : ℝ × (ι → ℝ) ↦ p.1 + dBar ⬝ᵥ p.2) '' {p | IsMeanDualEpigraphFeasible S φ p.1 p.2}
  have hE_ne : E.Nonempty :=
    ⟨_, ⟨(sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ 0) '' S), 0), isMeanDualEpigraphFeasible_sSup (hbdd 0), rfl⟩⟩
  have hE_bdd : BddBelow E := ⟨φ dBar, by rintro _ ⟨⟨α, γ⟩, hfeas, rfl⟩; exact hfeas dBar hd⟩
  have hM_bdd : BddBelow (Set.range (meanDualObj S dBar φ)) :=
    ⟨φ dBar, Set.forall_mem_range.mpr fun γ ↦ le_meanDualObj_of_mem hd (hbdd γ)⟩
  refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) (le_csInf hE_ne ?_)
  · rintro _ ⟨γ, rfl⟩
    let α := sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S)
    exact (csInf_le hE_bdd ⟨(α, γ), isMeanDualEpigraphFeasible_sSup (hbdd γ), rfl⟩).trans_eq
      (by rw [meanDualObj_apply, add_comm])
  · rintro _ ⟨⟨α, γ⟩, hfeas, rfl⟩
    have hsSup_le : sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S) ≤ α :=
      csSup_le (Set.Nonempty.image _ ⟨dBar, hd⟩) fun _ ⟨ξ, hξ, hEq⟩ ↦ by
        subst hEq; linarith [hfeas ξ hξ]
    exact (csInf_le hM_bdd ⟨γ, rfl⟩).trans (by rw [meanDualObj_apply]; linarith)

/-- **Pointwise weak moment duality**: for every `P ∈ meanAmbiguitySet S dBar` integrating `φ` and
every `γ : ι → ℝ` with `ξ ↦ φ ξ - ξ ⬝ᵥ γ` bounded above on `S`,
`∫ ξ, φ ξ ∂P ≤ meanDualObj S dBar φ γ`. -/
theorem integral_le_meanDualObj {S : Set (ι → ℝ)} {dBar : ι → ℝ} {φ : (ι → ℝ) → ℝ}
    {P : Measure (ι → ℝ)} {γ : ι → ℝ}
    (hP : P ∈ meanAmbiguitySet S dBar) (hφ : Integrable φ P)
    (hbdd : BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S)) :
    ∫ ξ, φ ξ ∂P ≤ meanDualObj S dBar φ γ := by
  obtain ⟨hprob, hsupp, hint, hmean⟩ := hP
  let M : ℝ := sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S)
  have hae : ∀ᵐ ξ ∂P, φ ξ - ξ ⬝ᵥ γ ≤ M :=
    (ae_iff.mpr hsupp).mono fun ξ hξ ↦ le_csSup hbdd ⟨ξ, hξ, rfl⟩
  have hint_dot : Integrable (fun ξ : ι → ℝ ↦ ξ ⬝ᵥ γ) P :=
    integrable_finsetSum _ fun i _ ↦ (hint i).mul_const (γ i)
  have hmono : ∫ ξ, (φ ξ - ξ ⬝ᵥ γ) ∂P ≤ M :=
    (integral_mono_ae (hφ.sub hint_dot) (integrable_const M) hae).trans_eq (by simp)
  have hdot_eq : ∫ ξ, (ξ ⬝ᵥ γ) ∂P = dBar ⬝ᵥ γ := by
    simp only [dotProduct, integral_finsetSum _ fun i _ ↦ (hint i).mul_const (γ i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_mul_const, hmean i]
  rw [integral_sub hφ hint_dot, hdot_eq] at hmono
  rw [meanDualObj_apply]
  linarith

/-- **Minimax weak moment duality**: whenever `meanAmbiguitySet S dBar` is nonempty, `φ` is
`P`-integrable for all `P ∈ meanAmbiguitySet S dBar`, and `ξ ↦ φ ξ - ξ ⬝ᵥ γ` is bounded above on
`S` for every `γ : ι → ℝ`, the primal supremum is at most the dual infimum. -/
theorem sSup_integral_le_sInf_meanDualObj {S : Set (ι → ℝ)} {dBar : ι → ℝ} {φ : (ι → ℝ) → ℝ}
    (hneP : (meanAmbiguitySet S dBar).Nonempty)
    (hbdd : ∀ γ : ι → ℝ, BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S))
    (hφ : ∀ P ∈ meanAmbiguitySet S dBar, Integrable φ P) :
    sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet S dBar) ≤
      sInf (Set.range (meanDualObj S dBar φ)) := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨γ, rfl⟩
  refine csSup_le (hneP.image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact integral_le_meanDualObj hP (hφ P hP) (hbdd γ)

end DualAndWeakDuality

/-! ### 3. Symmetric Coordinate Boxes and Strong Moment Duality -/

section SymBoxStrongDuality

variable {ι : Type*}

/-- The symmetric coordinate box `B(dBar, r) = {ξ : ι → ℝ | ∀ i, dBar i - r i ≤ ξ i ≤ dBar i + r i}`
centered at `dBar` with coordinate half-widths `r`. -/
@[expose]
def symBox (dBar r : ι → ℝ) : Set (ι → ℝ) := {ξ | ∀ i, dBar i - r i ≤ ξ i ∧ ξ i ≤ dBar i + r i}

lemma symBox_def (dBar r : ι → ℝ) :
    symBox dBar r = {ξ | ∀ i, dBar i - r i ≤ ξ i ∧ ξ i ≤ dBar i + r i} := rfl

lemma mem_symBox_iff {dBar r ξ : ι → ℝ} :
    ξ ∈ symBox dBar r ↔ ∀ i, dBar i - r i ≤ ξ i ∧ ξ i ≤ dBar i + r i := .rfl

/-- Whenever `r ≥ 0`, the center `dBar` belongs to `symBox dBar r`. -/
theorem self_mem_symBox (dBar : ι → ℝ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) : dBar ∈ symBox dBar r :=
  fun i ↦ ⟨by linarith [hr i], by linarith [hr i]⟩

private lemma abs_coord_le_of_mem_symBox {dBar r ξ : ι → ℝ} (hξ : ξ ∈ symBox dBar r) (i : ι) :
    |ξ i| ≤ |dBar i| + |r i| := by
  obtain ⟨hlo, hhi⟩ := hξ i
  have hsub : |ξ i - dBar i| ≤ |r i| :=
    (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_abs_self (r i))
  calc |ξ i| = |(ξ i - dBar i) + dBar i| := by ring_nf
    _ ≤ |ξ i - dBar i| + |dBar i| := abs_add_le _ _
    _ ≤ |dBar i| + |r i| := by linarith

private lemma update_mem_symBox [DecidableEq ι] {dBar r ξ : ι → ℝ} (hξ : ξ ∈ symBox dBar r)
    (i : ι) {v : ℝ} (hv : dBar i - r i ≤ v ∧ v ≤ dBar i + r i) :
    Function.update ξ i v ∈ symBox dBar r := fun j ↦ by
  by_cases hji : j = i
  · subst hji; simpa using hv
  · simpa [Function.update_of_ne hji] using hξ j

/-- On any symmetric box `symBox dBar r` over a finite index type `ι`, if `φ` is bounded above on
`symBox dBar r`, then `ξ ↦ φ ξ - ξ ⬝ᵥ γ` is bounded above on `symBox dBar r` for every `γ`. -/
theorem bddAbove_sub_dotProduct_symBox [Fintype ι] {dBar r : ι → ℝ} {φ : (ι → ℝ) → ℝ}
    (hbdd : ∃ M, ∀ ξ ∈ symBox dBar r, φ ξ ≤ M) (γ : ι → ℝ) :
    BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' symBox dBar r) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M + ∑ i, (|dBar i| + |r i|) * |γ i|, Set.forall_mem_image.mpr fun ξ hξ ↦ ?_⟩
  have hneg_dot : -(ξ ⬝ᵥ γ) ≤ ∑ i, (|dBar i| + |r i|) * |γ i| := by
    simp only [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_coord_le_of_mem_symBox hξ i) (abs_nonneg _)
  linarith [hM ξ hξ]

private lemma isFiniteMeasure_ofReal_smul_mean {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsFiniteMeasure μ] (t : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal t • μ) :=
  ⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)⟩

private lemma integrable_coord_of_symBox_null {dBar r : ι → ℝ} {μ : Measure (ι → ℝ)}
    [IsFiniteMeasure μ] (hsupp : μ (symBox dBar r)ᶜ = 0) (i : ι) :
    Integrable (fun ξ ↦ ξ i) μ :=
  integrable_of_boundedOn_support hsupp (measurable_pi_apply i).aestronglyMeasurable
    (C := |dBar i| + |r i|) fun _ hξ ↦ abs_coord_le_of_mem_symBox hξ i

private lemma integral_coord_eq_of_radius_nonpos {dBar r : ι → ℝ} {μ : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] (hsupp : μ (symBox dBar r)ᶜ = 0) {i : ι}
    (hri_nonneg : 0 ≤ r i) (hri_not_pos : ¬ 0 < r i) :
    ∫ ξ, ξ i ∂μ = dBar i := by
  have hri_zero : r i = 0 := le_antisymm (not_lt.mp hri_not_pos) hri_nonneg
  have hae : (fun ξ : ι → ℝ ↦ ξ i) =ᵐ[μ] fun _ ↦ dBar i :=
    (ae_iff.mpr hsupp).mono fun ξ hξ ↦ by obtain ⟨hlo, hhi⟩ := hξ i; linarith
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private abbrev MeanSepSpace (J : Type*) : Type _ :=
  WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ J × ℝ))

private noncomputable def meanSepPack {J : Type*} (a : ℝ) (b : J → ℝ) (d : ℝ) :
    MeanSepSpace J :=
  WithLp.toLp 2 (a, WithLp.toLp 2 (WithLp.toLp 2 b, d))

private lemma meanSepPack_inner {J : Type*} [Fintype J] (α : ℝ) (y : EuclideanSpace ℝ J)
    (τ a : ℝ) (b : J → ℝ) (d : ℝ) :
    inner ℝ (meanSepPack α y τ) (meanSepPack a b d) =
      α * a + (∑ j : J, y j * b j) + τ * d := by
  have hsub : inner ℝ (WithLp.toLp 2 (y, τ)) (WithLp.toLp 2 (WithLp.toLp 2 b, d)) =
      (∑ j : J, y j * b j) + τ * d := by
    rw [WithLp.prod_inner_apply]
    simp [PiLp.inner_apply, mul_comm]
  rw [meanSepPack, meanSepPack, WithLp.prod_inner_apply, hsub]
  simp [mul_comm]
  ring

private def meanSepSet (dBar r : ι → ℝ) (φ : (ι → ℝ) → ℝ) (pStar : ℝ) :
    Set (MeanSepSpace {i : ι // 0 < r i}) :=
  {z | ∃ (μ : Measure (ι → ℝ)) (ε : ℝ),
    (IsFiniteMeasure μ ∧ μ (symBox dBar r)ᶜ = 0 ∧ Integrable φ μ) ∧ 0 < ε ∧
      z = meanSepPack (μ.real Set.univ - 1)
        (fun j : {i : ι // 0 < r i} ↦ ∫ ξ, ξ j.val ∂μ - dBar j.val)
        (pStar - ∫ ξ, φ ξ ∂μ + ε)}

private lemma convex_meanSepSet (dBar r : ι → ℝ) (φ : (ι → ℝ) → ℝ) (pStar : ℝ) :
    Convex ℝ (meanSepSet dBar r φ pStar) := by
  rintro _ ⟨μ₁, ε₁, ⟨hfin₁, hsupp₁, hφ₁⟩, hε₁, rfl⟩
    _ ⟨μ₂, ε₂, ⟨hfin₂, hsupp₂, hφ₂⟩, hε₂, rfl⟩ u v hu hv huv
  let μ : Measure (ι → ℝ) := ENNReal.ofReal u • μ₁ + ENNReal.ofReal v • μ₂
  have hfinU := isFiniteMeasure_ofReal_smul_mean μ₁ u
  have hfinV := isFiniteMeasure_ofReal_smul_mean μ₂ v
  have hε : 0 < u * ε₁ + v * ε₂ := by
    rcases eq_or_lt_of_le hu with rfl | hu'
    · rw [zero_add] at huv; subst huv; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' hε₁) (mul_nonneg hv hε₂.le)
  have hint_comb {g : (ι → ℝ) → ℝ} (hg₁ : Integrable g μ₁) (hg₂ : Integrable g μ₂) :
      ∫ ξ, g ξ ∂μ = u * ∫ ξ, g ξ ∂μ₁ + v * ∫ ξ, g ξ ∂μ₂ := by
    dsimp [μ]
    rw [integral_add_measure (hg₁.smul_measure ENNReal.ofReal_ne_top)
        (hg₂.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
      ENNReal.toReal_ofReal hv, smul_eq_mul, smul_eq_mul]
  refine ⟨μ, u * ε₁ + v * ε₂, ⟨inferInstance, by simp [μ, hsupp₁, hsupp₂],
    (hφ₁.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hφ₂.smul_measure ENNReal.ofReal_ne_top)⟩, hε,
    (WithLp.equiv 2 _).injective (Prod.ext ?_ ((WithLp.equiv 2 _).injective (Prod.ext
      ((WithLp.equiv 2 _).injective (funext fun j ↦ ?_)) ?_)))⟩
  · change u * (μ₁.real Set.univ - 1) + v * (μ₂.real Set.univ - 1) = μ.real Set.univ - 1
    dsimp [μ]
    rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv]
    linarith
  · change u * (∫ ξ, ξ j.val ∂μ₁ - dBar j.val) + v * (∫ ξ, ξ j.val ∂μ₂ - dBar j.val) =
      ∫ ξ, ξ j.val ∂μ - dBar j.val
    rw [hint_comb (integrable_coord_of_symBox_null hsupp₁ j.val)
      (integrable_coord_of_symBox_null hsupp₂ j.val)]
    linear_combination -(dBar j.val) * huv
  · change u * (pStar - ∫ ξ, φ ξ ∂μ₁ + ε₁) + v * (pStar - ∫ ξ, φ ξ ∂μ₂ + ε₂) =
      pStar - ∫ ξ, φ ξ ∂μ + (u * ε₁ + v * ε₂)
    rw [hint_comb hφ₁ hφ₂]
    linear_combination pStar * huv

/-- **Strong moment duality and dual attainment on symmetric coordinate boxes**: for finite `ι` and
nonnegative radii `r ≥ 0` (including degenerate coordinates `r i = 0`), if `φ` is `P`-integrable
for every `P ∈ meanAmbiguitySet (symBox dBar r) dBar` and bounded above on `symBox dBar r`, then
there exists an optimal dual multiplier `γ : ι → ℝ` attaining the exact primal supremum. -/
theorem exists_meanDualObj_eq_sSup_integral_symBox [Fintype ι] {dBar r : ι → ℝ}
    {φ : (ι → ℝ) → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hf : ∀ P ∈ meanAmbiguitySet (symBox dBar r) dBar, Integrable φ P)
    (hbdd : ∃ M, ∀ ξ ∈ symBox dBar r, φ ξ ≤ M) :
    ∃ γ : ι → ℝ,
      meanDualObj (symBox dBar r) dBar φ γ =
        sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet (symBox dBar r) dBar) := by
  classical
  let S : Set (ι → ℝ) := symBox dBar r
  have hd_mem : dBar ∈ S := self_mem_symBox dBar hr
  let P₀ : Measure (ι → ℝ) := Measure.dirac dBar
  have hP₀ : P₀ ∈ meanAmbiguitySet S dBar := dirac_self_mem_meanAmbiguitySet hd_mem
  have : IsProbabilityMeasure P₀ := hP₀.1
  let pStar : ℝ := sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet S dBar)
  have hbddS : BddAbove (φ '' S) := let ⟨M, hM⟩ := hbdd; ⟨M, Set.forall_mem_image.mpr hM⟩
  have hbddP : BddAbove ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet S dBar) :=
    ⟨sSup (φ '' S), Set.forall_mem_image.mpr fun P hP ↦
      integral_le_sSup_of_mem_meanAmbiguitySet hP (hf P hP) hbddS⟩
  let J := {i : ι // 0 < r i}
  let Adm (μ : Measure (ι → ℝ)) : Prop := IsFiniteMeasure μ ∧ μ Sᶜ = 0 ∧ Integrable φ μ
  have hAdm₀ : Adm P₀ := ⟨inferInstance, hP₀.2.1, hf P₀ hP₀⟩
  have hW_ne : (meanSepSet dBar r φ pStar).Nonempty := ⟨_, P₀, 1, hAdm₀, zero_lt_one, rfl⟩
  have h0_not_mem : (0 : MeanSepSpace J) ∉ meanSepSet dBar r φ pStar := by
    rintro ⟨μ, ε, ⟨hfin, hsupp, hφμ⟩, hε, heq⟩
    have h1 : μ.real Set.univ - 1 = 0 := congrArg (fun z : MeanSepSpace J ↦ z.fst) heq.symm
    have h2 : ∀ j : J, ∫ ξ, ξ j.val ∂μ - dBar j.val = 0 := fun j ↦
      congrFun (congrArg (fun z : MeanSepSpace J ↦ (z.snd.fst : J → ℝ)) heq.symm) j
    have h3 : pStar - ∫ ξ, φ ξ ∂μ + ε = 0 := congrArg (fun z : MeanSepSpace J ↦ z.snd.snd) heq.symm
    have hprob : IsProbabilityMeasure μ := ⟨by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def,
        sub_eq_zero.mp h1, ENNReal.ofReal_one]⟩
    have hmem : μ ∈ meanAmbiguitySet S dBar := by
      refine ⟨hprob, hsupp, integrable_coord_of_symBox_null hsupp, fun i ↦ ?_⟩
      by_cases hi : 0 < r i
      · exact sub_eq_zero.mp (h2 ⟨i, hi⟩)
      · exact integral_coord_eq_of_radius_nonpos hsupp (hr i) hi
    linarith [le_csSup hbddP ⟨μ, hmem, rfl⟩]
  obtain ⟨v, hv0, hvW⟩ :=
    (convex_meanSepSet dBar r φ pStar).exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let α : ℝ := v.fst
  let ψ₀ : EuclideanSpace ℝ J := v.snd.fst
  let τ : ℝ := v.snd.snd
  have hv_eq : v = meanSepPack α ψ₀ τ := (WithLp.equiv 2 _).injective
    (Prod.ext rfl ((WithLp.equiv 2 _).injective (Prod.ext rfl rfl)))
  have hsep {μ : Measure (ι → ℝ)} (hAdm : Adm μ) {ε : ℝ} (hε : 0 < ε) :
      0 ≤ α * (μ.real Set.univ - 1) + (∑ j : J, ψ₀ j * (∫ ξ, ξ j.val ∂μ - dBar j.val)) +
        τ * (pStar - ∫ ξ, φ ξ ∂μ + ε) := by
    have hle := hvW _ ⟨μ, ε, hAdm, hε, rfl⟩
    rwa [hv_eq, meanSepPack_inner] at hle
  have hAdm_dirac {ξ : ι → ℝ} (hξ : ξ ∈ S) : Adm (Measure.dirac ξ) :=
    ⟨inferInstance,
      by rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξ)],
      integrable_dirac (by simp)⟩
  have hτ_nonneg : 0 ≤ τ := by
    by_contra hτ; push Not at hτ
    let A : ℝ := α * (P₀.real Set.univ - 1) + (∑ j : J, ψ₀ j * (∫ ξ, ξ j.val ∂P₀ - dBar j.val)) +
      τ * (pStar - ∫ ξ, φ ξ ∂P₀)
    let ε : ℝ := (|A| + 1) / (-τ)
    have hle := hsep hAdm₀ (show 0 < ε from div_pos (by positivity) (neg_pos.mpr hτ))
    have hcancel : τ * ε = -(|A| + 1) := by have := hτ.ne; dsimp [ε]; field_simp
    have hsplit : α * (P₀.real Set.univ - 1) + (∑ j : J, ψ₀ j * (∫ ξ, ξ j.val ∂P₀ - dBar j.val)) +
        τ * (pStar - ∫ ξ, φ ξ ∂P₀ + ε) = A + τ * ε := by dsimp [A]; ring
    linarith [le_abs_self A]
  have hτ_pos : 0 < τ := by
    refine lt_of_le_of_ne hτ_nonneg fun h0 ↦ ?_
    have hτ0 : τ = 0 := h0.symm
    have hψ₀_zero : ψ₀ = 0 := by
      ext j
      have hplus := hsep (hAdm_dirac (update_mem_symBox hd_mem j.val
        ⟨by linarith [hr j.val], le_rfl⟩)) zero_lt_one
      have hminus := hsep (hAdm_dirac (update_mem_symBox hd_mem j.val
        ⟨le_rfl, by linarith [hr j.val]⟩)) zero_lt_one
      have hdirac_one (ξ : ι → ℝ) : (Measure.dirac ξ).real Set.univ = 1 := by simp [Measure.real]
      simp only [hdirac_one, sub_self, mul_zero, zero_add, hτ0, zero_mul, add_zero,
        integral_dirac] at hplus hminus
      have hsum (δ : ℝ) : ∑ k : J, ψ₀ k * (Function.update dBar j.val (dBar j.val + δ) k.val -
          dBar k.val) = ψ₀ j * δ := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [Function.update_of_ne (show k.val ≠ j.val from fun hEq ↦ hkj (Subtype.ext hEq))]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hsum (r j.val)] at hplus
      rw [show dBar j.val - r j.val = dBar j.val + (-r j.val) by ring, hsum (-r j.val)] at hminus
      exact le_antisymm (nonpos_of_mul_nonpos_left (by linarith) j.property)
        (nonneg_of_mul_nonneg_left hplus j.property)
    have hα_nonpos : α ≤ 0 := by
      have hle := hsep ⟨inferInstance, by simp, integrable_zero_measure⟩ zero_lt_one
      simp only [measureReal_zero_apply, zero_sub, mul_neg, mul_one, hψ₀_zero, WithLp.ofLp_zero,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hτ0] at hle
      linarith
    have hAdm_two : Adm (ENNReal.ofReal 2 • P₀) :=
      ⟨isFiniteMeasure_ofReal_smul_mean P₀ 2, by simp [hP₀.2.1],
        (hf P₀ hP₀).smul_measure ENNReal.ofReal_ne_top⟩
    have hα_nonneg : 0 ≤ α := by
      have hle := hsep hAdm_two zero_lt_one
      have hP₀_one : P₀.real Set.univ = 1 := by simp [P₀, Measure.real]
      rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by norm_num), hP₀_one] at hle
      simp only [hψ₀_zero, WithLp.ofLp_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, hτ0] at hle
      linarith
    exact hv0 (hv_eq.trans ((WithLp.equiv 2 _).injective (Prod.ext (le_antisymm hα_nonpos hα_nonneg)
      ((WithLp.equiv 2 _).injective (Prod.ext hψ₀_zero hτ0)))))
  let γ : ι → ℝ := fun i ↦ if h : 0 < r i then τ⁻¹ * ψ₀ ⟨i, h⟩ else 0
  have hbound : ∀ ξ ∈ S, φ ξ - ξ ⬝ᵥ γ ≤ pStar - dBar ⬝ᵥ γ := by
    intro ξ hξ
    have hineq : ∀ ε : ℝ, 0 < ε →
        0 ≤ (∑ j : J, (τ⁻¹ * ψ₀ j) * (ξ j.val - dBar j.val)) + (pStar - φ ξ) + ε := by
      intro ε hε
      have hle := mul_nonneg (inv_nonneg.mpr hτ_pos.le) (hsep (hAdm_dirac hξ) hε)
      have hdirac_one : (Measure.dirac ξ).real Set.univ = 1 := by simp [Measure.real]
      simp only [hdirac_one, sub_self, mul_zero, zero_add, integral_dirac] at hle
      have hrew : τ⁻¹ * ((∑ j : J, ψ₀ j * (ξ j.val - dBar j.val)) + τ * (pStar - φ ξ + ε)) =
          (∑ j : J, (τ⁻¹ * ψ₀ j) * (ξ j.val - dBar j.val)) + (pStar - φ ξ) + ε := by
        rw [mul_add, Finset.mul_sum]
        simp_rw [show ∀ j : J, τ⁻¹ * (ψ₀ j * (ξ j.val - dBar j.val)) =
          (τ⁻¹ * ψ₀ j) * (ξ j.val - dBar j.val) from fun _ ↦ by ring]
        have := hτ_pos.ne'; field_simp; ring
      rwa [hrew] at hle
    have hnonneg : 0 ≤ (∑ j : J, (τ⁻¹ * ψ₀ j) * (ξ j.val - dBar j.val)) + (pStar - φ ξ) := by
      have hle := le_of_forall_pos_le_add
        (a := -((∑ j : J, (τ⁻¹ * ψ₀ j) * (ξ j.val - dBar j.val)) + (pStar - φ ξ))) (b := 0)
        fun ε hε ↦ by linarith [hineq ε hε]
      linarith
    have hsum_eq : ∑ j : J, (τ⁻¹ * ψ₀ j) * (ξ j.val - dBar j.val) = ξ ⬝ᵥ γ - dBar ⬝ᵥ γ := by
      have hdot : ξ ⬝ᵥ γ - dBar ⬝ᵥ γ = ∑ i : ι, γ i * (ξ i - dBar i) := by
        simp only [dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdot, ← Fintype.sum_subtype_add_sum_subtype (fun i : ι ↦ 0 < r i)
        (fun i ↦ γ i * (ξ i - dBar i))]
      have hzero : ∑ j : {i : ι // ¬ 0 < r i}, γ j.val * (ξ j.val - dBar j.val) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [γ, j.property]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [γ, j.property]
    linarith [hsum_eq]
  have hdual_le : meanDualObj S dBar φ γ ≤ pStar := by
    rw [meanDualObj_apply]
    linarith [csSup_le (Set.Nonempty.image _ ⟨dBar, hd_mem⟩) (Set.forall_mem_image.mpr hbound)]
  have hpStar_le : pStar ≤ meanDualObj S dBar φ γ :=
    csSup_le (Set.Nonempty.image _ ⟨P₀, hP₀⟩) fun _ ⟨P, hP, hPeq⟩ ↦
      hPeq ▸ integral_le_meanDualObj hP (hf P hP) (bddAbove_sub_dotProduct_symBox hbdd γ)
  exact ⟨γ, le_antisymm hdual_le hpStar_le⟩

/-- **Strong minimax moment duality on symmetric coordinate boxes (`inf = sup`)**: under the
hypotheses of `Optimization.exists_meanDualObj_eq_sSup_integral_symBox`, the unconstrained minimax
dual infimum equals the worst-case expectation over `meanAmbiguitySet (symBox dBar r) dBar`. -/
theorem sInf_meanDualObj_eq_sSup_integral_symBox [Fintype ι] {dBar r : ι → ℝ}
    {φ : (ι → ℝ) → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hf : ∀ P ∈ meanAmbiguitySet (symBox dBar r) dBar, Integrable φ P)
    (hbdd : ∃ M, ∀ ξ ∈ symBox dBar r, φ ξ ≤ M) :
    sInf (Set.range (meanDualObj (symBox dBar r) dBar φ)) =
      sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet (symBox dBar r) dBar) := by
  obtain ⟨γStar, hγStar⟩ := exists_meanDualObj_eq_sSup_integral_symBox hr hf hbdd
  have hd_mem : dBar ∈ symBox dBar r := self_mem_symBox dBar hr
  have hbddDual := bddAbove_sub_dotProduct_symBox hbdd
  have hbddBelow : BddBelow (Set.range (meanDualObj (symBox dBar r) dBar φ)) :=
    ⟨φ dBar, Set.forall_mem_range.mpr fun γ ↦ le_meanDualObj_of_mem hd_mem (hbddDual γ)⟩
  refine le_antisymm ((csInf_le hbddBelow ⟨γStar, rfl⟩).trans_eq hγStar) ?_
  exact sSup_integral_le_sInf_meanDualObj
    ⟨Measure.dirac dBar, dirac_self_mem_meanAmbiguitySet hd_mem⟩ hbddDual hf

/-- **Strong epigraph moment duality on symmetric coordinate boxes**: under the hypotheses of
`Optimization.exists_meanDualObj_eq_sSup_integral_symBox`, the semi-infinite epigraph dual infimum
equals the worst-case expectation over `meanAmbiguitySet (symBox dBar r) dBar`. -/
theorem sInf_epigraph_eq_sSup_integral_symBox [Fintype ι] {dBar r : ι → ℝ}
    {φ : (ι → ℝ) → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hf : ∀ P ∈ meanAmbiguitySet (symBox dBar r) dBar, Integrable φ P)
    (hbdd : ∃ M, ∀ ξ ∈ symBox dBar r, φ ξ ≤ M) :
    sInf ((fun p : ℝ × (ι → ℝ) ↦ p.1 + dBar ⬝ᵥ p.2) ''
        {p | IsMeanDualEpigraphFeasible (symBox dBar r) φ p.1 p.2}) =
      sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet (symBox dBar r) dBar) :=
  (sInf_epigraph_eq_sInf_meanDualObj (self_mem_symBox dBar hr)
    (bddAbove_sub_dotProduct_symBox hbdd)).trans
    (sInf_meanDualObj_eq_sSup_integral_symBox hr hf hbdd)

end SymBoxStrongDuality

/-! ### 4. Coordinatewise Lipschitz Clamping of Dual Multipliers -/

section LipschitzClamping

variable {ι : Type*}

/-- Coordinatewise clamping of a multiplier vector `γ : ι → ℝ` onto the symmetric box `[-K, K]^ι`:
`clampBox K γ i = max (-K) (min K (γ i))`. -/
@[expose]
def clampBox (K : ℝ) (γ : ι → ℝ) : ι → ℝ := fun i ↦ max (-K) (min K (γ i))

lemma clampBox_def (K : ℝ) (γ : ι → ℝ) : clampBox K γ = fun i ↦ max (-K) (min K (γ i)) := rfl

@[simp, grind =] lemma clampBox_apply (K : ℝ) (γ : ι → ℝ) (i : ι) :
    clampBox K γ i = max (-K) (min K (γ i)) := rfl

/-- When `0 ≤ K`, every coordinate of `clampBox K γ` lies in `Set.Icc (-K) K`. -/
theorem clampBox_mem_Icc {K : ℝ} (hK : 0 ≤ K) (γ : ι → ℝ) (i : ι) :
    clampBox K γ i ∈ Set.Icc (-K) K :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Vectors whose coordinates already belong to `Set.Icc (-K) K` are fixed by `clampBox K`. -/
@[simp] theorem clampBox_eq_self {K : ℝ} {γ : ι → ℝ} (hγ : ∀ i, γ i ∈ Set.Icc (-K) K) :
    clampBox K γ = γ :=
  funext fun i ↦ by rw [clampBox_apply, min_eq_right (hγ i).2, max_eq_right (hγ i).1]

private lemma dotProduct_sub_update_eq [Fintype ι]
    (dBar ξ η γ γ' : ι → ℝ) (i : ι)
    (hξη : ∀ j ≠ i, η j = ξ j) (hγγ' : ∀ j ≠ i, γ' j = γ j) :
    ((ξ - dBar) ⬝ᵥ γ') - ((η - dBar) ⬝ᵥ γ) =
      (ξ i - dBar i) * γ' i - (η i - dBar i) * γ i := by
  classical
  simp only [dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · intro j _ hji; rw [hξη j hji, hγγ' j hji, sub_self]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Single-coordinate Lipschitz clamping monotonicity**: if `φ` satisfies the coordinatewise
Lipschitz bound `|φ ξ - φ η| ≤ ∑ i, L i * |ξ i - η i|` and is bounded above on `symBox dBar r` with
`r ≥ 0` and `L i ≤ K` (`0 ≤ K`), then clamping a single coordinate `γ i` to `clampBox K γ i` never
increases `meanDualObj`. -/
theorem meanDualObj_update_clamp_le [Fintype ι] [DecidableEq ι] {dBar r L : ι → ℝ}
    {φ : (ι → ℝ) → ℝ} {K : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hLip : ∀ ξ ∈ symBox dBar r, ∀ η ∈ symBox dBar r,
      |φ ξ - φ η| ≤ ∑ i, L i * |ξ i - η i|)
    (hbdd : ∃ M, ∀ ξ ∈ symBox dBar r, φ ξ ≤ M)
    (hLK : ∀ i, L i ≤ K) (hK : 0 ≤ K) (γ : ι → ℝ) (i : ι) :
    meanDualObj (symBox dBar r) dBar φ (Function.update γ i (clampBox K γ i)) ≤
      meanDualObj (symBox dBar r) dBar φ γ := by
  let S := symBox dBar r
  let γ' := Function.update γ i (clampBox K γ i)
  have hd_mem : dBar ∈ S := self_mem_symBox dBar hr
  have hbddγ : BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S) := bddAbove_sub_dotProduct_symBox hbdd γ
  rw [meanDualObj_apply, meanDualObj_apply]
  suffices hsSup : sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ') '' S) ≤
      dBar ⬝ᵥ γ + sSup ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S) - dBar ⬝ᵥ γ' by linarith
  refine csSup_le (Set.Nonempty.image _ ⟨dBar, hd_mem⟩) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  suffices hex : ∃ η ∈ S, φ ξ - (ξ - dBar) ⬝ᵥ γ' ≤ φ η - (η - dBar) ⬝ᵥ γ by
    obtain ⟨η, hη, hle⟩ := hex
    rw [sub_dotProduct, sub_dotProduct] at hle
    linarith [le_csSup hbddγ ⟨η, hη, rfl⟩]
  have hlip_upd (val : ℝ) (hval : Function.update ξ i val ∈ S) :
      φ ξ - φ (Function.update ξ i val) ≤ K * |ξ i - val| := by
    have h2 := hLip ξ hξ _ hval
    have hsum : ∑ j, L j * |ξ j - Function.update ξ i val j| = L i * |ξ i - val| := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Function.update_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum] at h2
    exact ((le_abs_self _).trans h2).trans (mul_le_mul_of_nonneg_right (hLK i) (abs_nonneg _))
  by_cases hhi : K < γ i
  · let η := Function.update ξ i (dBar i - r i)
    have hη : η ∈ S := update_mem_symBox hξ i ⟨le_rfl, by linarith [hr i]⟩
    refine ⟨η, hη, ?_⟩
    have hclamp : γ' i = K := by
      simp only [γ', Function.update_self, clampBox_apply, min_eq_left hhi.le]
      exact max_eq_right (by linarith)
    have hφ_diff : φ ξ - φ η ≤ K * (ξ i - (dBar i - r i)) := by
      simpa [abs_of_nonneg (sub_nonneg.mpr (hξ i).1)] using hlip_upd (dBar i - r i) hη
    have hdot := dotProduct_sub_update_eq dBar ξ η γ γ' i
      (fun j hji ↦ Function.update_of_ne hji _ _) (fun j hji ↦ Function.update_of_ne hji _ _)
    rw [hclamp, show η i - dBar i = -r i by simp [η]] at hdot
    linarith [mul_nonneg (hr i) (show 0 ≤ γ i - K by linarith)]
  · by_cases hlo : γ i < -K
    · let η := Function.update ξ i (dBar i + r i)
      have hη : η ∈ S := update_mem_symBox hξ i ⟨by linarith [hr i], le_rfl⟩
      refine ⟨η, hη, ?_⟩
      have hclamp : γ' i = -K := by
        simp only [γ', Function.update_self, clampBox_apply, min_eq_right (by linarith : γ i ≤ K)]
        exact max_eq_left hlo.le
      have hφ_diff : φ ξ - φ η ≤ K * (dBar i + r i - ξ i) := by
        have h := hlip_upd (dBar i + r i) hη
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hξ i).2)] at h
      have hdot := dotProduct_sub_update_eq dBar ξ η γ γ' i
        (fun j hji ↦ Function.update_of_ne hji _ _) (fun j hji ↦ Function.update_of_ne hji _ _)
      rw [hclamp, show η i - dBar i = r i by simp [η]] at hdot
      linarith [mul_nonneg (hr i) (show 0 ≤ -K - γ i by linarith)]
    · refine ⟨ξ, hξ, ?_⟩
      have hγ'_eq : γ' = γ := funext fun j ↦ by
        by_cases hji : j = i
        · subst hji
          simp [γ', clampBox_apply, min_eq_right (not_lt.mp hhi), max_eq_right (not_lt.mp hlo)]
        · exact Function.update_of_ne hji _ _
      rw [hγ'_eq]

/-- **Coordinatewise Lipschitz box clamping monotonicity**: under the hypotheses of
`Optimization.meanDualObj_update_clamp_le`, clamping every coordinate of `γ` onto `[-K, K]` via
`clampBox K γ` never increases `meanDualObj`. -/
theorem meanDualObj_clampBox_le [Fintype ι] {dBar r L : ι → ℝ} {φ : (ι → ℝ) → ℝ} {K : ℝ}
    (hr : ∀ i, 0 ≤ r i)
    (hLip : ∀ ξ ∈ symBox dBar r, ∀ η ∈ symBox dBar r,
      |φ ξ - φ η| ≤ ∑ i, L i * |ξ i - η i|)
    (hbdd : ∃ M, ∀ ξ ∈ symBox dBar r, φ ξ ≤ M)
    (hLK : ∀ i, L i ≤ K) (hK : 0 ≤ K) (γ : ι → ℝ) :
    meanDualObj (symBox dBar r) dBar φ (clampBox K γ) ≤
      meanDualObj (symBox dBar r) dBar φ γ := by
  classical
  let clampOn (s : Finset ι) : ι → ℝ := fun j ↦ if j ∈ s then clampBox K γ j else γ j
  have hstep : ∀ s : Finset ι,
      meanDualObj (symBox dBar r) dBar φ (clampOn s) ≤
        meanDualObj (symBox dBar r) dBar φ γ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show clampOn ∅ = γ from funext fun j ↦ by simp [clampOn]]
    | @insert i t hit ih =>
      have hupd : clampOn (insert i t) =
          Function.update (clampOn t) i (clampBox K (clampOn t) i) := funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [clampOn, hit]
        · simp [clampOn, hji]
      rw [hupd]
      exact (meanDualObj_update_clamp_le hr hLip hbdd hLK hK (clampOn t) i).trans ih
  simpa [show clampOn Finset.univ = clampBox K γ from funext fun j ↦ by simp [clampOn]] using
    hstep Finset.univ

/-- **Bounded-multiplier strong moment duality and attainment**: if `r ≥ 0`, `φ` is `P`-integrable
against all `P ∈ meanAmbiguitySet (symBox dBar r) dBar`, bounded above on `symBox dBar r`, and
coordinatewise `L`-Lipschitz on `symBox dBar r` with `L i ≤ K` and `0 ≤ K`, then there exists an
optimal dual multiplier `γ` in `[-K, K]^ι` attaining the primal worst-case expectation. -/
theorem exists_mem_Icc_meanDualObj_eq_sSup_integral_symBox [Fintype ι] {dBar r L : ι → ℝ}
    {φ : (ι → ℝ) → ℝ} {K : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hf : ∀ P ∈ meanAmbiguitySet (symBox dBar r) dBar, Integrable φ P)
    (hLip : ∀ ξ ∈ symBox dBar r, ∀ η ∈ symBox dBar r,
      |φ ξ - φ η| ≤ ∑ i, L i * |ξ i - η i|)
    (hbdd : ∃ M, ∀ ξ ∈ symBox dBar r, φ ξ ≤ M)
    (hLK : ∀ i, L i ≤ K) (hK : 0 ≤ K) :
    ∃ γ : ι → ℝ, (∀ i, γ i ∈ Set.Icc (-K) K) ∧
      meanDualObj (symBox dBar r) dBar φ γ =
        sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet (symBox dBar r) dBar) := by
  obtain ⟨γ₀, hγ₀⟩ := exists_meanDualObj_eq_sSup_integral_symBox hr hf hbdd
  let γ := clampBox K γ₀
  refine ⟨γ, clampBox_mem_Icc hK γ₀, le_antisymm ?_ ?_⟩
  · exact (meanDualObj_clampBox_le hr hLip hbdd hLK hK γ₀).trans_eq hγ₀
  · have hP₀ := dirac_self_mem_meanAmbiguitySet (self_mem_symBox dBar hr)
    exact csSup_le (Set.Nonempty.image _ ⟨Measure.dirac dBar, hP₀⟩) fun _ ⟨P, hP, hPeq⟩ ↦
      hPeq ▸ integral_le_meanDualObj hP (hf P hP) (bddAbove_sub_dotProduct_symBox hbdd γ)

/-- **Clamped minimax strong duality (`min_{γ ∈ [-K, K]^ι} = sup`)**: under the hypotheses of
`Optimization.exists_mem_Icc_meanDualObj_eq_sSup_integral_symBox`, the dual infimum restricted to
`[-K, K]^ι` equals the primal worst-case expectation. -/
theorem sInf_Icc_meanDualObj_eq_sSup_integral_symBox [Fintype ι] {dBar r L : ι → ℝ}
    {φ : (ι → ℝ) → ℝ} {K : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hf : ∀ P ∈ meanAmbiguitySet (symBox dBar r) dBar, Integrable φ P)
    (hLip : ∀ ξ ∈ symBox dBar r, ∀ η ∈ symBox dBar r,
      |φ ξ - φ η| ≤ ∑ i, L i * |ξ i - η i|)
    (hbdd : ∃ M, ∀ ξ ∈ symBox dBar r, φ ξ ≤ M)
    (hLK : ∀ i, L i ≤ K) (hK : 0 ≤ K) :
    sInf (meanDualObj (symBox dBar r) dBar φ '' {γ : ι → ℝ | ∀ i, γ i ∈ Set.Icc (-K) K}) =
      sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet (symBox dBar r) dBar) := by
  obtain ⟨γStar, hγMem, hγEq⟩ :=
    exists_mem_Icc_meanDualObj_eq_sSup_integral_symBox hr hf hLip hbdd hLK hK
  let pStar := sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet (symBox dBar r) dBar)
  have hP₀ := dirac_self_mem_meanAmbiguitySet (self_mem_symBox dBar hr)
  have hle_dual : ∀ γ : ι → ℝ, pStar ≤ meanDualObj (symBox dBar r) dBar φ γ := fun γ ↦
    csSup_le (Set.Nonempty.image _ ⟨Measure.dirac dBar, hP₀⟩) fun _ ⟨P, hP, hPeq⟩ ↦
      hPeq ▸ integral_le_meanDualObj hP (hf P hP) (bddAbove_sub_dotProduct_symBox hbdd γ)
  have hbddBelow : BddBelow (meanDualObj (symBox dBar r) dBar φ ''
      {γ : ι → ℝ | ∀ i, γ i ∈ Set.Icc (-K) K}) :=
    ⟨pStar, Set.forall_mem_image.mpr fun γ _ ↦ hle_dual γ⟩
  refine le_antisymm ((csInf_le hbddBelow ⟨γStar, hγMem, rfl⟩).trans_eq hγEq) ?_
  exact le_csInf (Set.Nonempty.image _ ⟨γStar, hγMem⟩)
    (Set.forall_mem_image.mpr fun γ _ ↦ hle_dual γ)

end LipschitzClamping

/-! ### 5. Concrete Non-Vacuity and Boundary-Mean Sharpness Witnesses -/

section Witnesses

private lemma sSup_integral_unitInterval_eq_zero {φ : (Unit → ℝ) → ℝ} (hφ0 : φ 0 = 0) :
    sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet {ξ | ξ () ∈ Set.Icc 0 1} 0) = 0 := by
  let S : Set (Unit → ℝ) := {ξ | ξ () ∈ Set.Icc 0 1}
  have hP₀ : Measure.dirac 0 ∈ meanAmbiguitySet S 0 :=
    dirac_self_mem_meanAmbiguitySet ⟨le_rfl, zero_le_one⟩
  have hint_zero : ∀ P ∈ meanAmbiguitySet S 0, ∫ ξ, φ ξ ∂P = 0 := by
    intro P ⟨_, hsupp, hint, hmean⟩
    have hzero : (fun ξ : Unit → ℝ ↦ ξ ()) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae ((ae_iff.mpr hsupp).mono fun _ hξ ↦ hξ.1) (hint ())).mp
        (hmean ())
    have hae : φ =ᵐ[P] 0 := hzero.mono fun ξ hξ ↦ by
      have hEq : ξ = 0 := funext fun _ ↦ hξ; simp [hEq, hφ0]
    rw [integral_congr_ae hae, Pi.zero_def, integral_zero]
  have himg : (fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet S 0 = {0} := Set.ext fun y ↦
    ⟨fun ⟨P, hP, hEq⟩ ↦ hEq.symm.trans (hint_zero P hP), fun hy ↦
      ⟨Measure.dirac 0, hP₀, (hint_zero _ hP₀).trans (Set.mem_singleton_iff.mp hy).symm⟩⟩
  rw [himg, csSup_singleton]

private lemma bddAbove_unitInterval_dual {φ : (Unit → ℝ) → ℝ}
    (hφ1 : ∀ ξ, ξ () ∈ Set.Icc 0 1 → φ ξ ≤ 1) (γ : Unit → ℝ) :
    BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' {ξ : Unit → ℝ | ξ () ∈ Set.Icc 0 1}) := by
  refine ⟨1 + |γ ()|, Set.forall_mem_image.mpr fun ξ hξ ↦ ?_⟩
  have hdot : -(ξ ⬝ᵥ γ) ≤ |γ ()| := by
    simp only [dotProduct, Fintype.univ_punit, Finset.sum_singleton]
    exact (neg_le_abs _).trans ((abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_right
      (by rw [abs_of_nonneg hξ.1]; exact hξ.2) (abs_nonneg _)).trans_eq (one_mul _)))
  linarith [hφ1 ξ hξ]

/-- Explicit symmetric-box strong duality and Lipschitz-clamped attainment witness on `[-1, 1]`
(`Unit → ℝ`): for `S = symBox 0 (fun _ ↦ 1)` and `φ ξ = |ξ ()|`, the two-point Rademacher measure
`(1 / 2) • dirac (-1) + (1 / 2) • dirac 1` belongs to `meanAmbiguitySet S 0` with integral `1`, the
primal supremum equals `1`, and `meanDualObj S 0 φ 0 = 1`. -/
theorem symBox_abs_witness :
    let dBar : Unit → ℝ := 0
    let r : Unit → ℝ := fun _ ↦ 1
    let S : Set (Unit → ℝ) := symBox dBar r
    let φ : (Unit → ℝ) → ℝ := fun ξ ↦ |ξ ()|
    let PStar : Measure (Unit → ℝ) :=
      ENNReal.ofReal (1 / 2) • Measure.dirac (fun _ ↦ -1) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (fun _ ↦ 1)
    PStar ∈ meanAmbiguitySet S dBar ∧ ∫ ξ, φ ξ ∂PStar = 1 ∧
      sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet S dBar) = 1 ∧
      meanDualObj S dBar φ 0 = 1 := by
  intro dBar r S φ PStar
  let ξNeg : Unit → ℝ := fun _ ↦ -1
  let ξPos : Unit → ℝ := fun _ ↦ 1
  have hξNeg : ξNeg ∈ S := fun _ ↦ ⟨by norm_num [dBar, r, ξNeg], by norm_num [dBar, r, ξNeg]⟩
  have hξPos : ξPos ∈ S := fun _ ↦ ⟨by norm_num [dBar, r, ξPos], by norm_num [dBar, r, ξPos]⟩
  have hprob : IsProbabilityMeasure PStar := ⟨by
    simp only [PStar, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hint_PStar_val (f : (Unit → ℝ) → ℝ) : ∫ ξ, f ξ ∂PStar = (f ξNeg + f ξPos) / 2 := by
    dsimp [PStar]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num)]; ring
  have hPStar_mem : PStar ∈ meanAmbiguitySet S dBar :=
    ⟨hprob, by simpa [PStar] using ⟨hξNeg, hξPos⟩,
      fun _ ↦ ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      fun _ ↦ by rw [hint_PStar_val]; norm_num [ξNeg, ξPos, dBar]⟩
  have hint_PStar : ∫ ξ, φ ξ ∂PStar = 1 := by rw [hint_PStar_val]; norm_num [φ, ξNeg, ξPos]
  have hφ_le : ∀ ξ ∈ S, φ ξ ≤ 1 := fun ξ hξ ↦ by
    obtain ⟨hlo, hhi⟩ := hξ (); simp only [dBar, r, Pi.zero_apply, zero_sub, zero_add] at hlo hhi
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hle_one : ∀ P ∈ meanAmbiguitySet S dBar, ∫ ξ, φ ξ ∂P ≤ 1 := fun P hP ↦ by
    have : IsProbabilityMeasure P := hP.1
    have hφ_int : Integrable φ P := integrable_of_boundedOn_support hP.2.1
      (continuous_abs.comp (continuous_apply ())).aestronglyMeasurable
      fun ξ hξ ↦ by simpa [φ] using hφ_le ξ hξ
    exact (integral_mono_ae hφ_int (integrable_const 1)
      ((ae_iff.mpr hP.2.1).mono hφ_le)).trans_eq (by simp)
  have hprimal : sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet S dBar) = 1 :=
    le_antisymm
      (csSup_le (Set.Nonempty.image _ ⟨PStar, hPStar_mem⟩) (Set.forall_mem_image.mpr hle_one))
      (hint_PStar ▸ le_csSup ⟨1, Set.forall_mem_image.mpr hle_one⟩ ⟨PStar, hPStar_mem, rfl⟩)
  have hdual : meanDualObj S dBar φ 0 = 1 := by
    rw [meanDualObj_apply]; simp only [dBar, dotProduct_zero, zero_add, sub_zero]
    exact le_antisymm
      (csSup_le (Set.Nonempty.image _ ⟨ξPos, hξPos⟩) (Set.forall_mem_image.mpr hφ_le))
      ((show φ ξPos = 1 by simp [φ, ξPos]) ▸
        le_csSup ⟨1, Set.forall_mem_image.mpr hφ_le⟩ ⟨ξPos, hξPos, rfl⟩)
  exact ⟨hPStar_mem, hint_PStar, hprimal, hdual⟩

/-- Boundary-mean sharpness witness with zero duality gap and no dual attainment on `[0, 1]`: for
`S = {ξ : Unit → ℝ | ξ () ∈ Set.Icc 0 1}`, `dBar = 0`, and continuous `φ ξ = Real.sqrt (ξ ())`,
both the primal supremum and the minimax dual infimum equal `0`, yet `0 < meanDualObj S dBar φ γ`
for every `γ : Unit → ℝ`. -/
theorem boundary_mean_sqrt_nonattainment_witness :
    let S : Set (Unit → ℝ) := {ξ | ξ () ∈ Set.Icc 0 1}
    let dBar : Unit → ℝ := 0
    let φ : (Unit → ℝ) → ℝ := fun ξ ↦ Real.sqrt (ξ ())
    sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet S dBar) = 0 ∧
      sInf (Set.range (meanDualObj S dBar φ)) = 0 ∧
      ∀ γ : Unit → ℝ, 0 < meanDualObj S dBar φ γ := by
  intro S dBar φ
  have h0_mem : dBar ∈ S := ⟨le_rfl, zero_le_one⟩
  have hbddDual (γ : Unit → ℝ) : BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S) :=
    bddAbove_unitInterval_dual (fun _ hξ ↦ Real.sqrt_le_one.mpr hξ.2) γ
  have hpos : ∀ γ : Unit → ℝ, 0 < meanDualObj S dBar φ γ := by
    intro γ
    rw [meanDualObj_apply]; simp only [dBar, zero_dotProduct, zero_add]
    let g := γ ()
    by_cases hg : g ≤ 1 / 2
    · let ξ₁ : Unit → ℝ := fun _ ↦ 1
      have hval : 0 < φ ξ₁ - ξ₁ ⬝ᵥ γ := by
        simp only [φ, ξ₁, Real.sqrt_one, dotProduct, Fintype.univ_punit, Finset.sum_singleton,
          one_mul]; linarith
      exact hval.trans_le (le_csSup (hbddDual γ) ⟨ξ₁, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    · push Not at hg
      have hg_pos : 0 < g := by linarith
      let x : ℝ := 1 / (4 * g ^ 2)
      let ξx : Unit → ℝ := fun _ ↦ x
      have hx_le : x ≤ 1 := by dsimp [x]; rw [div_le_one (by positivity)]; nlinarith
      have hsqrt_x : Real.sqrt x = 1 / (2 * g) := by
        rw [show x = (1 / (2 * g)) ^ 2 by dsimp [x]; ring, Real.sqrt_sq (by positivity)]
      have hval : 0 < φ ξx - ξx ⬝ᵥ γ := by
        simp only [φ, ξx, hsqrt_x, dotProduct, Fintype.univ_punit, Finset.sum_singleton]
        rw [show 1 / (2 * g) - x * g = 1 / (4 * g) by dsimp [x]; field_simp; ring]; positivity
      exact hval.trans_le (le_csSup (hbddDual γ) ⟨ξx, ⟨by positivity, hx_le⟩, rfl⟩)
  have hdual_inf : sInf (Set.range (meanDualObj S dBar φ)) = 0 := by
    have hbddB : BddBelow (Set.range (meanDualObj S dBar φ)) :=
      ⟨0, Set.forall_mem_range.mpr fun γ ↦ (hpos γ).le⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun γ ↦ (hpos γ).le))
    rw [zero_add]
    let g : ℝ := max 1 (1 / (4 * ε))
    have hg_pos : 0 < g := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine (csInf_le hbddB ⟨fun _ ↦ g, rfl⟩).trans ?_
    rw [meanDualObj_apply]; simp only [dBar, zero_dotProduct, zero_add]
    refine csSup_le (Set.Nonempty.image _ ⟨dBar, h0_mem⟩) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    let t := Real.sqrt (ξ ())
    have hquad : t - ξ () * g ≤ 1 / (4 * g) := by
      rw [← Real.sq_sqrt hξ.1]
      have hsq_nonneg : 0 ≤ g * (t - 1 / (2 * g)) ^ 2 := by positivity
      have hexpand : g * (t - 1 / (2 * g)) ^ 2 = t ^ 2 * g - t + 1 / (4 * g) := by
        have := hg_pos.ne'; field_simp; ring
      linarith
    have hquarter_le : 1 / (4 * g) ≤ ε := by
      have := mul_le_mul_of_nonneg_left (le_max_right 1 (1 / (4 * ε))) (by positivity : 0 ≤ 4 * ε)
      have hcancel : 4 * ε * (1 / (4 * ε)) = 1 := by field_simp
      rw [div_le_iff₀ (by positivity)]; linarith
    simp only [φ, dotProduct, Fintype.univ_punit, Finset.sum_singleton]
    exact hquad.trans hquarter_le
  exact ⟨sSup_integral_unitInterval_eq_zero (by simp [φ]), hdual_inf, hpos⟩

/-- Boundary-mean discontinuous indicator witness on `[0, 1]`: for
`S = {ξ : Unit → ℝ | ξ () ∈ Set.Icc 0 1}`, `dBar = 0`, and `φ ξ = if ξ () = 0 then 0 else 1`,
every `P ∈ meanAmbiguitySet S dBar` satisfies `∫ ξ, φ ξ ∂P = 0` so the primal supremum equals `0`,
whereas `1 ≤ meanDualObj S dBar φ γ` (hence `0 < meanDualObj S dBar φ γ`) for all `γ : Unit → ℝ`
and `sInf (Set.range (meanDualObj S dBar φ)) = 1`. -/
theorem boundary_mean_indicator_gap_witness :
    let S : Set (Unit → ℝ) := {ξ | ξ () ∈ Set.Icc 0 1}
    let dBar : Unit → ℝ := 0
    let φ : (Unit → ℝ) → ℝ := fun ξ ↦ if ξ () = 0 then 0 else 1
    sSup ((fun P ↦ ∫ ξ, φ ξ ∂P) '' meanAmbiguitySet S dBar) = 0 ∧
      sInf (Set.range (meanDualObj S dBar φ)) = 1 ∧
      ∀ γ : Unit → ℝ, 1 ≤ meanDualObj S dBar φ γ := by
  intro S dBar φ
  have h0_mem : dBar ∈ S := ⟨le_rfl, zero_le_one⟩
  have hbddDual (γ : Unit → ℝ) : BddAbove ((fun ξ ↦ φ ξ - ξ ⬝ᵥ γ) '' S) :=
    bddAbove_unitInterval_dual (fun _ _ ↦ by dsimp [φ]; split_ifs <;> norm_num) γ
  have hge_one : ∀ γ : Unit → ℝ, 1 ≤ meanDualObj S dBar φ γ := fun γ ↦ by
    rw [meanDualObj_apply]; simp only [dBar, zero_dotProduct, zero_add]
    let g := γ ()
    by_cases hg : g ≤ 0
    · have hval : 1 ≤ φ (fun _ ↦ 1) - (fun _ ↦ 1) ⬝ᵥ γ := by
        simp only [φ, one_ne_zero, ↓reduceIte, dotProduct, Fintype.univ_punit,
          Finset.sum_singleton, one_mul]; linarith
      exact hval.trans (le_csSup (hbddDual γ) ⟨fun _ ↦ 1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    · push Not at hg
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let x : ℝ := min 1 (ε / (g + 1))
      have hx_pos : 0 < x := lt_min zero_lt_one (div_pos hε (by linarith))
      have hx_le : x * g ≤ ε :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hg.le).trans
          (by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith)
      have hpt : 1 - ε ≤ φ (fun _ ↦ x) - (fun _ ↦ x) ⬝ᵥ γ := by
        simp only [φ, hx_pos.ne', ↓reduceIte, dotProduct, Fintype.univ_punit,
          Finset.sum_singleton]; linarith
      linarith [le_csSup (hbddDual γ) ⟨fun _ ↦ x, ⟨hx_pos.le, min_le_left _ _⟩, rfl⟩]
  have hdual_zero : meanDualObj S dBar φ 0 = 1 := le_antisymm
    (by rw [meanDualObj_apply]; simp only [dBar, dotProduct_zero, zero_add, sub_zero]
        refine csSup_le (Set.Nonempty.image _ ⟨dBar, h0_mem⟩) ?_
        rintro _ ⟨ξ, _, rfl⟩; dsimp [φ]; split_ifs <;> norm_num) (hge_one 0)
  have hdual_inf : sInf (Set.range (meanDualObj S dBar φ)) = 1 :=
    le_antisymm ((csInf_le ⟨1, Set.forall_mem_range.mpr hge_one⟩ ⟨0, rfl⟩).trans_eq hdual_zero)
      (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr hge_one))
  exact ⟨sSup_integral_unitInterval_eq_zero (by simp [φ]), hdual_inf, hge_one⟩

end Witnesses

end Optimization
