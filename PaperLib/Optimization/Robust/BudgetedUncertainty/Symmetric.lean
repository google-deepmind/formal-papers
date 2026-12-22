module

public import PaperLib.Optimization.Robust.BudgetedUncertainty.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Order.Compact

/-!
# Symmetric Budgeted Polytopes and Robust Counterpart Duality

Symmetric Bertsimas--Sim--Pachamanova budgeted uncertainty sets and exact linear programming
duality over arbitrary finite index types `ι`:

1. **Symmetric budgeted polytope (`PaperLib.Optimization.symmBudgetPolytope`)**:
   `{z : ι → ℝ | (∀ i, |z i| ≤ ρ) ∧ ∑ i, |z i| ≤ Γ}`, with membership, emptiness,
   nonemptiness, zero-radius and zero-budget regimes, monotonicity, convexity, closedness,
   compactness, and boundedness.
2. **Symmetric budgeted uncertainty set (`PaperLib.Optimization.symmBudgetedUncertaintySet`)**:
   affine parametrization `{u | ∃ z ∈ symmBudgetPolytope ι ρ Γ, ∀ i, u i = μ i + σ i * z i}`,
   equivalence with the normalized `|(u i - μ i) / σ i|` formulation when `0 < σ i`, convexity,
   compactness, and monotonicity.
3. **Symmetric budgeted robust counterpart duality**:
   - Weak duality (`PaperLib.Optimization.symmBudget_weak_duality`) and simultaneous primal--dual
     attainment (`PaperLib.Optimization.exists_symmBudgetPolytope_and_dual_eq`) for maximizing
     `∑ i, c i * z i` over `symmBudgetPolytope ι ρ Γ` against
     `ρ * ∑ i, |y i| + Γ * ‖c - y‖`.
   - Exact supremum--infimum identity
     (`PaperLib.Optimization.sSup_symmBudgetPolytope_eq_sInf_dual`).
   - Exact robust counterpart equivalence for linear constraints under symmetric budgeted
     uncertainty (`PaperLib.Optimization.forall_symmBudget_linear_le_iff`,
     `PaperLib.Optimization.forall_symmBudget_matrix_le_iff`, and the nonnegative-multiplier LP
     form `PaperLib.Optimization.forall_symmBudget_linear_le_iff_nonneg_dual`).

## Main definitions

- `PaperLib.Optimization.symmBudgetPolytope`: the symmetric budgeted polytope
  `B_{ρ, Γ} = {z : ι → ℝ | (∀ i, |z i| ≤ ρ) ∧ ∑ i, |z i| ≤ Γ}`.
- `PaperLib.Optimization.symmBudgetedUncertaintySet`: the affine symmetric budgeted uncertainty
  set `U_symm(μ, σ, ρ, Γ) = {u | ∃ z ∈ B_{ρ, Γ}, ∀ i, u i = μ i + σ i * z i}`.

## Main results

- **Symmetric budgeted polytope**: `PaperLib.Optimization.symmBudgetPolytope_def`,
  `PaperLib.Optimization.mem_symmBudgetPolytope_iff`,
  `PaperLib.Optimization.zero_mem_symmBudgetPolytope`,
  `PaperLib.Optimization.zero_mem_symmBudgetPolytope_iff`,
  `PaperLib.Optimization.symmBudgetPolytope_eq_empty_of_lt_zero`,
  `PaperLib.Optimization.symmBudgetPolytope_nonempty_iff`,
  `PaperLib.Optimization.symmBudgetPolytope_zero_budget`,
  `PaperLib.Optimization.symmBudgetPolytope_zero_radius`,
  `PaperLib.Optimization.symmBudgetPolytope_mono`,
  `PaperLib.Optimization.convex_symmBudgetPolytope`,
  `PaperLib.Optimization.isClosed_symmBudgetPolytope`,
  `PaperLib.Optimization.isCompact_symmBudgetPolytope`,
  `PaperLib.Optimization.isBounded_symmBudgetPolytope`.
- **Symmetric budgeted uncertainty set**: `PaperLib.Optimization.symmBudgetedUncertaintySet_def`,
  `PaperLib.Optimization.mem_symmBudgetedUncertaintySet_iff`,
  `PaperLib.Optimization.symmBudgetedUncertaintySet_eq_div_of_pos`,
  `PaperLib.Optimization.self_mem_symmBudgetedUncertaintySet_of_nonneg`,
  `PaperLib.Optimization.convex_symmBudgetedUncertaintySet`,
  `PaperLib.Optimization.isCompact_symmBudgetedUncertaintySet`,
  `PaperLib.Optimization.symmBudgetedUncertaintySet_mono`.
- **Symmetric budgeted robust counterpart duality**:
  `PaperLib.Optimization.symmBudget_weak_duality`,
  `PaperLib.Optimization.exists_symmBudgetPolytope_and_dual_eq`,
  `PaperLib.Optimization.sSup_symmBudgetPolytope_eq_sInf_dual`,
  `PaperLib.Optimization.forall_symmBudget_linear_le_iff`,
  `PaperLib.Optimization.forall_symmBudget_matrix_le_iff`,
  `PaperLib.Optimization.forall_symmBudget_linear_le_iff_nonneg_dual`.

## References

- D. Bertsimas, D. Pachamanova, and M. Sim, *Robust linear optimization under general norms*,
  Operations Research Letters (2004), DOI:10.1016/j.orl.2003.12.007.
- D. Bertsimas and M. Sim, *The Price of Robustness*, Operations Research 52 (2004), 35--53,
  DOI:10.1287/opre.1030.0065.
- A. Ben-Tal, L. El Ghaoui, and A. Nemirovski, *Robust Optimization*, Princeton University
  Press, 2009, DOI:10.1515/9781400831050.
* Xiaotong Guo, Baichuan Mo, Haris N. Koutsopoulos, Shenhao Wang, Jinhua Zhao, *Transit
  Frequency Setting Problem with Demand Uncertainty*, arXiv:2204.12666 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

/-! ### Symmetric budgeted polytopes -/

section SymmBudgetPolytope

/-- The symmetric budgeted polytope
`B_{ρ, Γ} = {z : ι → ℝ | (∀ i, |z i| ≤ ρ) ∧ ∑ i, |z i| ≤ Γ}` with coordinatewise bound `ρ`
and total `ℓ₁` budget `Γ`. -/
@[expose] def symmBudgetPolytope (ι : Type*) [Fintype ι] (ρ Γ : ℝ) : Set (ι → ℝ) :=
  {z | (∀ i, |z i| ≤ ρ) ∧ ∑ i, |z i| ≤ Γ}

lemma symmBudgetPolytope_def (ι : Type*) [Fintype ι] (ρ Γ : ℝ) :
    symmBudgetPolytope ι ρ Γ = {z | (∀ i, |z i| ≤ ρ) ∧ ∑ i, |z i| ≤ Γ} := rfl

variable {ι : Type*} [Fintype ι]

@[grind =]
lemma mem_symmBudgetPolytope_iff {ρ Γ : ℝ} {z : ι → ℝ} :
    z ∈ symmBudgetPolytope ι ρ Γ ↔ (∀ i, |z i| ≤ ρ) ∧ ∑ i, |z i| ≤ Γ := Iff.rfl

/-- For `0 ≤ ρ` and `0 ≤ Γ`, the zero vector belongs to `symmBudgetPolytope ι ρ Γ`. -/
lemma zero_mem_symmBudgetPolytope {ρ Γ : ℝ} (hρ : 0 ≤ ρ) (hΓ : 0 ≤ Γ) :
    (0 : ι → ℝ) ∈ symmBudgetPolytope ι ρ Γ := by
  simp [mem_symmBudgetPolytope_iff, hρ, hΓ]

lemma zero_mem_symmBudgetPolytope_iff [Nonempty ι] {ρ Γ : ℝ} :
    (0 : ι → ℝ) ∈ symmBudgetPolytope ι ρ Γ ↔ 0 ≤ ρ ∧ 0 ≤ Γ := by
  simp [mem_symmBudgetPolytope_iff]

/-- If `Γ < 0`, then `symmBudgetPolytope ι ρ Γ` is empty. -/
theorem symmBudgetPolytope_eq_empty_of_lt_zero {ρ Γ : ℝ} (hΓ : Γ < 0) :
    symmBudgetPolytope ι ρ Γ = ∅ := by
  ext z
  simp only [mem_symmBudgetPolytope_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hsum
  have h0 : 0 ≤ ∑ i : ι, |z i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i)
  linarith

/-- For `0 ≤ ρ`, `symmBudgetPolytope ι ρ Γ` is nonempty if and only if `0 ≤ Γ`. -/
theorem symmBudgetPolytope_nonempty_iff {ρ Γ : ℝ} (hρ : 0 ≤ ρ) :
    (symmBudgetPolytope ι ρ Γ).Nonempty ↔ 0 ≤ Γ := by
  refine ⟨fun ⟨z, hz⟩ ↦ (Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i)).trans hz.2,
    fun hΓ ↦ ⟨0, zero_mem_symmBudgetPolytope hρ hΓ⟩⟩

/-- At zero budget `Γ = 0` with `0 ≤ ρ`, `symmBudgetPolytope ι ρ 0` is `{0}`. -/
theorem symmBudgetPolytope_zero_budget {ρ : ℝ} (hρ : 0 ≤ ρ) :
    symmBudgetPolytope ι ρ 0 = {0} := by
  ext z
  simp only [mem_symmBudgetPolytope_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hsum⟩ ↦ funext fun i ↦ ?_, ?_⟩
  · have hsum0 : ∑ j : ι, |z j| = 0 :=
      le_antisymm hsum (Finset.sum_nonneg fun j _ ↦ abs_nonneg (z j))
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (z j)).mp
      hsum0 i (Finset.mem_univ i)
    exact abs_eq_zero.mp hi
  · rintro rfl
    simp [hρ]

/-- At zero radius `ρ = 0` with `0 ≤ Γ`, `symmBudgetPolytope ι 0 Γ` is `{0}`. -/
theorem symmBudgetPolytope_zero_radius {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    symmBudgetPolytope ι 0 Γ = {0} := by
  ext z
  simp only [mem_symmBudgetPolytope_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hbox, _⟩ ↦ funext fun i ↦ abs_nonpos_iff.mp (hbox i), ?_⟩
  · rintro rfl
    simp [hΓ]

/-- `symmBudgetPolytope ι ρ Γ` is monotone in both `ρ` and `Γ`. -/
theorem symmBudgetPolytope_mono {ρ₁ ρ₂ Γ₁ Γ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hΓ : Γ₁ ≤ Γ₂) :
    symmBudgetPolytope ι ρ₁ Γ₁ ⊆ symmBudgetPolytope ι ρ₂ Γ₂ :=
  fun _ hz ↦ ⟨fun i ↦ (hz.1 i).trans hρ, hz.2.trans hΓ⟩

/-- `symmBudgetPolytope ι ρ Γ` is convex. -/
theorem convex_symmBudgetPolytope (ρ Γ : ℝ) : Convex ℝ (symmBudgetPolytope ι ρ Γ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * ρ + b * ρ := add_le_add
          (mul_le_mul_of_nonneg_left (hx.1 i) ha)
          (mul_le_mul_of_nonneg_left (hy.1 i) hb)
      _ = ρ := by linear_combination ρ * hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i : ι, |a * x i + b * y i|
        ≤ ∑ i : ι, (a * |x i| + b * |y i|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
            _ = a * |x i| + b * |y i| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * ∑ i : ι, |x i| + b * ∑ i : ι, |y i| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * Γ + b * Γ := add_le_add
          (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = Γ := by linear_combination Γ * hab

/-- `symmBudgetPolytope ι ρ Γ` is closed. -/
theorem isClosed_symmBudgetPolytope (ρ Γ : ℝ) : IsClosed (symmBudgetPolytope ι ρ Γ) := by
  have hEq : symmBudgetPolytope ι ρ Γ =
      (⋂ i : ι, {z : ι → ℝ | |z i| ≤ ρ}) ∩ {z : ι → ℝ | ∑ i : ι, |z i| ≤ Γ} := by
    ext z; simp [mem_symmBudgetPolytope_iff]
  rw [hEq]
  refine (isClosed_iInter fun i ↦ ?_).inter ?_
  · exact isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const
  · exact isClosed_le
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_abs.comp (continuous_apply i))
      continuous_const

/-- `symmBudgetPolytope ι ρ Γ` is compact. -/
theorem isCompact_symmBudgetPolytope (ρ Γ : ℝ) : IsCompact (symmBudgetPolytope ι ρ Γ) := by
  by_cases hρ : 0 ≤ ρ
  · have hbox : IsCompact (Set.univ.pi fun _ : ι ↦ Set.Icc (-ρ) ρ) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset (isClosed_symmBudgetPolytope ρ Γ) fun z hz i _ ↦ ?_
    exact abs_le.mp (hz.1 i)
  · by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      have hempty : symmBudgetPolytope ι ρ Γ = ∅ := by
        ext z
        simp only [mem_symmBudgetPolytope_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hbox _
        exact hρ ((abs_nonneg (z i₀)).trans (hbox i₀))
      rw [hempty]
      exact isCompact_empty
    · rw [not_nonempty_iff] at hne
      by_cases hΓ : 0 ≤ Γ
      · have hzero : symmBudgetPolytope ι ρ Γ = {0} := by
          ext z
          simp only [mem_symmBudgetPolytope_iff, Set.mem_singleton_iff]
          exact ⟨fun _ ↦ funext fun i ↦ (hne.false i).elim,
            fun hz ↦ ⟨fun i ↦ (hne.false i).elim, by simp [hz, hΓ]⟩⟩
        rw [hzero]
        exact isCompact_singleton
      · have hempty : symmBudgetPolytope ι ρ Γ = ∅ := by
          ext z
          simp only [mem_symmBudgetPolytope_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hsum
          have h0 : ∑ i : ι, |z i| = 0 := Finset.sum_eq_zero fun i _ ↦ (hne.false i).elim
          linarith
        rw [hempty]
        exact isCompact_empty

/-- `symmBudgetPolytope ι ρ Γ` is bounded. -/
theorem isBounded_symmBudgetPolytope (ρ Γ : ℝ) :
    Bornology.IsBounded (symmBudgetPolytope ι ρ Γ) :=
  (isCompact_symmBudgetPolytope ρ Γ).isBounded

end SymmBudgetPolytope

/-! ### Symmetric budgeted uncertainty sets -/

section SymmBudgetedUncertaintySet

variable {ι : Type*} [Fintype ι]

/-- Symmetric budgeted uncertainty set
`U_symm(μ, σ, ρ, Γ) = {u | ∃ z ∈ symmBudgetPolytope ι ρ Γ, ∀ i, u i = μ i + σ i * z i}`
centered at mean `μ` with scale `σ`, radius `ρ`, and total deviation budget `Γ`. -/
@[expose] def symmBudgetedUncertaintySet (μ σ : ι → ℝ) (ρ Γ : ℝ) : Set (ι → ℝ) :=
  {u | ∃ z ∈ symmBudgetPolytope ι ρ Γ, ∀ i, u i = μ i + σ i * z i}

lemma symmBudgetedUncertaintySet_def (μ σ : ι → ℝ) (ρ Γ : ℝ) :
    symmBudgetedUncertaintySet μ σ ρ Γ =
      {u | ∃ z ∈ symmBudgetPolytope ι ρ Γ, ∀ i, u i = μ i + σ i * z i} := rfl

@[grind =]
lemma mem_symmBudgetedUncertaintySet_iff {μ σ u : ι → ℝ} {ρ Γ : ℝ} :
    u ∈ symmBudgetedUncertaintySet μ σ ρ Γ ↔
      ∃ z ∈ symmBudgetPolytope ι ρ Γ, ∀ i, u i = μ i + σ i * z i := Iff.rfl

/-- When every scale `σ i` is strictly positive, `u ∈ symmBudgetedUncertaintySet μ σ ρ Γ`
is equivalent to the normalized inequality system `|(u i - μ i) / σ i| ≤ ρ` and
`∑ i, |(u i - μ i) / σ i| ≤ Γ`. -/
theorem symmBudgetedUncertaintySet_eq_div_of_pos {μ σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (ρ Γ : ℝ) :
    symmBudgetedUncertaintySet μ σ ρ Γ =
      {u | (∀ i, |(u i - μ i) / σ i| ≤ ρ) ∧ ∑ i, |(u i - μ i) / σ i| ≤ Γ} := by
  ext u
  simp only [mem_symmBudgetedUncertaintySet_iff, mem_symmBudgetPolytope_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, hu⟩
    have hdiv : ∀ i, (u i - μ i) / σ i = z i := fun i ↦ by
      rw [hu i, add_sub_cancel_left, mul_div_cancel_left₀ _ (hσ i).ne']
    simpa [hdiv] using ⟨hz1, hz2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ (u i - μ i) / σ i, ⟨h1, h2⟩, fun i ↦ ?_⟩
    rw [mul_div_cancel₀ _ (hσ i).ne', add_sub_cancel]

/-- For `0 ≤ ρ` and `0 ≤ Γ`, the nominal mean vector `μ` belongs to
`symmBudgetedUncertaintySet μ σ ρ Γ`. -/
theorem self_mem_symmBudgetedUncertaintySet_of_nonneg (μ σ : ι → ℝ) {ρ Γ : ℝ}
    (hρ : 0 ≤ ρ) (hΓ : 0 ≤ Γ) :
    μ ∈ symmBudgetedUncertaintySet μ σ ρ Γ :=
  ⟨0, zero_mem_symmBudgetPolytope hρ hΓ, fun i ↦ by simp⟩

/-- `symmBudgetedUncertaintySet μ σ ρ Γ` is convex. -/
theorem convex_symmBudgetedUncertaintySet (μ σ : ι → ℝ) (ρ Γ : ℝ) :
    Convex ℝ (symmBudgetedUncertaintySet μ σ ρ Γ) := by
  let T : (ι → ℝ) →ᵃ[ℝ] (ι → ℝ) :=
    { toFun := fun z i ↦ μ i + σ i * z i
      linear :=
        { toFun := fun z i ↦ σ i * z i
          map_add' := fun x y ↦ funext fun i ↦ by simp [mul_add]
          map_smul' := fun r x ↦ funext fun i ↦ by simp [mul_left_comm] }
      map_vadd' := fun p v ↦ funext fun i ↦ by simp [vadd_eq_add, mul_add]; ring }
  have himg : symmBudgetedUncertaintySet μ σ ρ Γ = T '' symmBudgetPolytope ι ρ Γ := by
    ext u
    simp only [mem_symmBudgetedUncertaintySet_iff, Set.mem_image]
    constructor
    · rintro ⟨z, hz, hu⟩; exact ⟨z, hz, funext fun i ↦ (hu i).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, fun _ ↦ rfl⟩
  rw [himg]
  exact (convex_symmBudgetPolytope ρ Γ).affine_image T

/-- `symmBudgetedUncertaintySet μ σ ρ Γ` is compact. -/
theorem isCompact_symmBudgetedUncertaintySet (μ σ : ι → ℝ) (ρ Γ : ℝ) :
    IsCompact (symmBudgetedUncertaintySet μ σ ρ Γ) := by
  have himg : symmBudgetedUncertaintySet μ σ ρ Γ =
      (fun z : ι → ℝ ↦ fun i ↦ μ i + σ i * z i) '' symmBudgetPolytope ι ρ Γ := by
    ext u
    simp only [mem_symmBudgetedUncertaintySet_iff, Set.mem_image]
    constructor
    · rintro ⟨z, hz, hu⟩; exact ⟨z, hz, funext fun i ↦ (hu i).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, fun _ ↦ rfl⟩
  rw [himg]
  refine (isCompact_symmBudgetPolytope ρ Γ).image ?_
  exact continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))

/-- `symmBudgetedUncertaintySet μ σ ρ Γ` is monotone in `ρ` and `Γ`. -/
theorem symmBudgetedUncertaintySet_mono (μ σ : ι → ℝ) {ρ₁ ρ₂ Γ₁ Γ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hΓ : Γ₁ ≤ Γ₂) :
    symmBudgetedUncertaintySet μ σ ρ₁ Γ₁ ⊆ symmBudgetedUncertaintySet μ σ ρ₂ Γ₂ :=
  fun _ ⟨z, hz, hu⟩ ↦ ⟨z, symmBudgetPolytope_mono hρ hΓ hz, hu⟩

end SymmBudgetedUncertaintySet

/-! ### Symmetric budgeted robust counterpart duality -/

section SymmBudgetDuality

variable {ι : Type*} [Fintype ι]

/-- **Weak duality for symmetric budgeted linear maximization**: for any
`z ∈ symmBudgetPolytope ι ρ Γ` and arbitrary `c y : ι → ℝ`,
`∑ i, c i * z i ≤ ρ * ∑ i, |y i| + Γ * ‖c - y‖`. -/
theorem symmBudget_weak_duality {ρ Γ : ℝ}
    {z : ι → ℝ} (hz : z ∈ symmBudgetPolytope ι ρ Γ) (c y : ι → ℝ) :
    ∑ i, c i * z i ≤ ρ * (∑ i, |y i|) + Γ * ‖c - y‖ := by
  obtain ⟨hinf, hl1⟩ := mem_symmBudgetPolytope_iff.mp hz
  have hterm : ∀ i, c i * z i ≤ |y i| * ρ + ‖c - y‖ * |z i| := fun i ↦ by
    have hci : c i * z i = y i * z i + (c i - y i) * z i := by ring
    have h1 : y i * z i ≤ |y i| * ρ :=
      (le_abs_self (y i * z i)).trans <| by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hinf i) (abs_nonneg (y i))
    have h2 : (c i - y i) * z i ≤ ‖c - y‖ * |z i| :=
      (le_abs_self ((c i - y i) * z i)).trans <| by
        rw [abs_mul]
        have hnorm : |c i - y i| ≤ ‖c - y‖ := norm_le_pi_norm (c - y) i
        exact mul_le_mul_of_nonneg_right hnorm (abs_nonneg (z i))
    linarith
  calc ∑ i : ι, c i * z i
      ≤ ∑ i : ι, (|y i| * ρ + ‖c - y‖ * |z i|) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ρ * (∑ i : ι, |y i|) + ‖c - y‖ * (∑ i : ι, |z i|) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_comm _ ρ]
    _ ≤ ρ * (∑ i : ι, |y i|) + ‖c - y‖ * Γ :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hl1 (norm_nonneg (c - y)))
    _ = ρ * (∑ i : ι, |y i|) + Γ * ‖c - y‖ := by ring

/-- **Simultaneous primal--dual attainment for symmetric budgeted linear maximization**: for every
`0 ≤ ρ`, `0 ≤ Γ`, and `c : ι → ℝ`, there exist `zStar ∈ symmBudgetPolytope ι ρ Γ` and
`yStar : ι → ℝ` attaining `∑ i, c i * zStar i = ρ * ∑ i, |yStar i| + Γ * ‖c - yStar‖`. -/
theorem exists_symmBudgetPolytope_and_dual_eq {ρ Γ : ℝ} (hρ : 0 ≤ ρ) (hΓ : 0 ≤ Γ)
    (c : ι → ℝ) :
    ∃ zStar ∈ symmBudgetPolytope ι ρ Γ, ∃ yStar : ι → ℝ,
      ∑ i, c i * zStar i = ρ * (∑ i, |yStar i|) + Γ * ‖c - yStar‖ := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · refine ⟨0, zero_mem_symmBudgetPolytope le_rfl hΓ, c, ?_⟩
    simp
  · have hΓ' : 0 ≤ Γ / ρ := div_nonneg hΓ hρ_pos.le
    obtain ⟨δStar, hδStar_ext, πStar, qStar, hdual, hEq⟩ :=
      exists_extremePoint_and_bertsimasSimDual_eq hΓ' (fun i ↦ |c i|)
    obtain ⟨hπ, hq, hle⟩ := isBertsimasSimDualFeasible_iff.mp hdual
    have hδ_mem := mem_budgetPolytope_iff.mp (extremePoints_subset hδStar_ext)
    let zStar : ι → ℝ := fun i ↦ if 0 ≤ c i then ρ * δStar i else -(ρ * δStar i)
    let yStar : ι → ℝ := fun i ↦
      if 0 ≤ c i then max (c i - πStar) 0 else -max (-c i - πStar) 0
    have hzStar_abs : ∀ i, |zStar i| = ρ * δStar i := fun i ↦ by
      by_cases hci : 0 ≤ c i
      · simp [zStar, hci, abs_of_nonneg (mul_nonneg hρ_pos.le (hδ_mem.1 i).1)]
      · simp [zStar, hci, abs_of_nonneg (mul_nonneg hρ_pos.le (hδ_mem.1 i).1)]
    have hzStar_mem : zStar ∈ symmBudgetPolytope ι ρ Γ := by
      refine mem_symmBudgetPolytope_iff.mpr ⟨fun i ↦ ?_, ?_⟩
      · rw [hzStar_abs i]
        exact mul_le_of_le_one_right hρ_pos.le (hδ_mem.1 i).2
      · calc ∑ i : ι, |zStar i|
            = ∑ i : ι, ρ * δStar i := Finset.sum_congr rfl fun i _ ↦ hzStar_abs i
          _ = ρ * ∑ i : ι, δStar i := (Finset.mul_sum _ _ _).symm
          _ ≤ ρ * (Γ / ρ) := mul_le_mul_of_nonneg_left hδ_mem.2 hρ_pos.le
          _ = Γ := mul_div_cancel₀ Γ hρ_pos.ne'
    have hprimal_eq : ∑ i : ι, c i * zStar i = Γ * πStar + ρ * ∑ i : ι, qStar i := by
      have hterm : ∀ i, c i * zStar i = ρ * (|c i| * δStar i) := fun i ↦ by
        by_cases hci : 0 ≤ c i
        · simp only [zStar, hci, ↓reduceIte, abs_of_nonneg hci]; ring
        · push Not at hci
          simp only [zStar, not_le.mpr hci, ↓reduceIte, abs_of_neg hci]; ring
      calc ∑ i : ι, c i * zStar i
          = ∑ i : ι, ρ * (|c i| * δStar i) := Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = ρ * ∑ i : ι, |c i| * δStar i := (Finset.mul_sum _ _ _).symm
        _ = ρ * ((Γ / ρ) * πStar + ∑ i : ι, qStar i) := by rw [hEq]
        _ = Γ * πStar + ρ * ∑ i : ι, qStar i := by
            rw [mul_add, ← mul_assoc, mul_div_cancel₀ Γ hρ_pos.ne']
    have hy_le_q : ∀ i, |yStar i| ≤ qStar i := fun i ↦ by
      by_cases hci : 0 ≤ c i
      · simp only [yStar, hci, ↓reduceIte]
        rw [abs_of_nonneg (le_max_right _ _)]
        have hi := hle i
        rw [abs_of_nonneg hci] at hi
        exact max_le (by linarith) (hq i)
      · push Not at hci
        simp only [yStar, not_le.mpr hci, ↓reduceIte, abs_neg]
        rw [abs_of_nonneg (le_max_right _ _)]
        have hi := hle i
        rw [abs_of_neg hci] at hi
        exact max_le (by linarith) (hq i)
    have hdiff_le_pi : ‖c - yStar‖ ≤ πStar := by
      rw [pi_norm_le_iff_of_nonneg hπ]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs]
      by_cases hci : 0 ≤ c i
      · simp only [yStar, hci, ↓reduceIte]
        by_cases hcp : c i - πStar ≤ 0
        · rw [max_eq_right hcp, sub_zero, abs_of_nonneg hci]
          linarith
        · push Not at hcp
          rw [max_eq_left hcp.le, show c i - (c i - πStar) = πStar by ring, abs_of_nonneg hπ]
      · push Not at hci
        simp only [yStar, not_le.mpr hci, ↓reduceIte]
        by_cases hcp : -c i - πStar ≤ 0
        · rw [max_eq_right hcp, neg_zero, sub_zero, abs_of_neg hci]
          linarith
        · push Not at hcp
          rw [max_eq_left hcp.le, show c i - -(-c i - πStar) = -πStar by ring,
            abs_neg, abs_of_nonneg hπ]
    have hdual_le : ρ * (∑ i : ι, |yStar i|) + Γ * ‖c - yStar‖ ≤
        Γ * πStar + ρ * ∑ i : ι, qStar i := by
      have h1 : ρ * (∑ i : ι, |yStar i|) ≤ ρ * ∑ i : ι, qStar i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hy_le_q i) hρ_pos.le
      have h2 : Γ * ‖c - yStar‖ ≤ Γ * πStar := mul_le_mul_of_nonneg_left hdiff_le_pi hΓ
      linarith
    have hweak := symmBudget_weak_duality hzStar_mem c yStar
    exact ⟨zStar, hzStar_mem, yStar, le_antisymm hweak (hdual_le.trans_eq hprimal_eq.symm)⟩

/-- **Supremum--infimum duality for symmetric budgeted linear maximization**: for `0 ≤ ρ`, `0 ≤ Γ`,
and `c : ι → ℝ`,
`sSup ((fun z ↦ ∑ i, c i * z i) '' symmBudgetPolytope ι ρ Γ)` equals
`sInf ((fun y : ι → ℝ ↦ ρ * ∑ i, |y i| + Γ * ‖c - y‖) '' Set.univ)`. -/
theorem sSup_symmBudgetPolytope_eq_sInf_dual {ρ Γ : ℝ} (hρ : 0 ≤ ρ) (hΓ : 0 ≤ Γ)
    (c : ι → ℝ) :
    sSup ((fun z ↦ ∑ i, c i * z i) '' symmBudgetPolytope ι ρ Γ) =
      sInf ((fun y : ι → ℝ ↦ ρ * (∑ i, |y i|) + Γ * ‖c - y‖) '' Set.univ) := by
  obtain ⟨zStar, hzStar, yStar, hEq⟩ := exists_symmBudgetPolytope_and_dual_eq hρ hΓ c
  have hprimal : IsGreatest ((fun z ↦ ∑ i, c i * z i) '' symmBudgetPolytope ι ρ Γ)
      (∑ i, c i * zStar i) :=
    ⟨⟨zStar, hzStar, rfl⟩, by
      rintro _ ⟨z, hz, rfl⟩
      exact (symmBudget_weak_duality hz c yStar).trans_eq hEq.symm⟩
  have hdual : IsLeast ((fun y : ι → ℝ ↦ ρ * (∑ i, |y i|) + Γ * ‖c - y‖) '' Set.univ)
      (ρ * (∑ i, |yStar i|) + Γ * ‖c - yStar‖) :=
    ⟨⟨yStar, Set.mem_univ _, rfl⟩, by
      rintro _ ⟨y, _, rfl⟩
      exact hEq.symm.trans_le (symmBudget_weak_duality hzStar c y)⟩
  rw [hprimal.csSup_eq, hdual.csInf_eq, hEq]

/-- **Robust counterpart equivalence for linear constraints under symmetric budgeted uncertainty**:
for `0 ≤ ρ` and `0 ≤ Γ`, a scalar-offset linear constraint `a₀ + ∑ i, p i * z i ≤ b` holds for
all `z ∈ symmBudgetPolytope ι ρ Γ` if and only if there exists `y : ι → ℝ` such that
`a₀ + ρ * ∑ i, |y i| + Γ * ‖p - y‖ ≤ b`. -/
theorem forall_symmBudget_linear_le_iff {ρ Γ : ℝ} (hρ : 0 ≤ ρ) (hΓ : 0 ≤ Γ)
    (a₀ : ℝ) (p : ι → ℝ) (b : ℝ) :
    (∀ z ∈ symmBudgetPolytope ι ρ Γ, a₀ + ∑ i, p i * z i ≤ b) ↔
      ∃ y : ι → ℝ, a₀ + ρ * (∑ i, |y i|) + Γ * ‖p - y‖ ≤ b := by
  constructor
  · intro hforall
    obtain ⟨zStar, hzStar, yStar, hEq⟩ := exists_symmBudgetPolytope_and_dual_eq hρ hΓ p
    refine ⟨yStar, ?_⟩
    have hz := hforall zStar hzStar
    linarith
  · rintro ⟨y, hy⟩ z hz
    have hweak := symmBudget_weak_duality hz p y
    linarith

/-- **Matrix-vector robust counterpart equivalence under symmetric budgeted uncertainty**: for
`0 ≤ ρ`, `0 ≤ Γ`, `aBar x : n → ℝ`, `P : Matrix n ι ℝ`, and `b : ℝ`, the uncertain constraint
`(aBar + P *ᵥ z) ⬝ᵥ x ≤ b` holds for all `z ∈ symmBudgetPolytope ι ρ Γ` if and only if there
exists `y : ι → ℝ` such that `aBar ⬝ᵥ x + ρ * ∑ i, |y i| + Γ * ‖Pᵀ *ᵥ x - y‖ ≤ b`. -/
theorem forall_symmBudget_matrix_le_iff {n : Type*} [Fintype n] {ρ Γ : ℝ}
    (hρ : 0 ≤ ρ) (hΓ : 0 ≤ Γ) (aBar x : n → ℝ) (P : Matrix n ι ℝ) (b : ℝ) :
    (∀ z ∈ symmBudgetPolytope ι ρ Γ, (aBar + P *ᵥ z) ⬝ᵥ x ≤ b) ↔
      ∃ y : ι → ℝ, aBar ⬝ᵥ x + ρ * (∑ i, |y i|) + Γ * ‖Pᵀ *ᵥ x - y‖ ≤ b := by
  have hrewrite : ∀ z : ι → ℝ,
      (aBar + P *ᵥ z) ⬝ᵥ x = aBar ⬝ᵥ x + ∑ i : ι, (Pᵀ *ᵥ x) i * z i := fun z ↦ by
    rw [add_dotProduct, dotProduct_comm (P *ᵥ z) x, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    rfl
  simp_rw [hrewrite]
  exact forall_symmBudget_linear_le_iff hρ hΓ (aBar ⬝ᵥ x) (Pᵀ *ᵥ x) b

/-- **Linearized nonnegative-multiplier robust counterpart equivalence**: for `0 ≤ ρ` and `0 ≤ Γ`,
the uncertain constraint `a₀ + ∑ i, p i * z i ≤ b` holds for all `z ∈ symmBudgetPolytope ι ρ Γ`
if and only if there exist `ν₁ : ι → ℝ` and `ν₂ : ℝ` with `0 ≤ ν₁ i`, `0 ≤ ν₂`,
`p i ≤ ν₁ i + ν₂`, `-p i ≤ ν₁ i + ν₂`, and `a₀ + ρ * ∑ i, ν₁ i + Γ * ν₂ ≤ b`. -/
theorem forall_symmBudget_linear_le_iff_nonneg_dual {ρ Γ : ℝ} (hρ : 0 ≤ ρ) (hΓ : 0 ≤ Γ)
    (a₀ : ℝ) (p : ι → ℝ) (b : ℝ) :
    (∀ z ∈ symmBudgetPolytope ι ρ Γ, a₀ + ∑ i, p i * z i ≤ b) ↔
      ∃ (ν₁ : ι → ℝ) (ν₂ : ℝ),
        (∀ i, 0 ≤ ν₁ i) ∧ 0 ≤ ν₂ ∧
        (∀ i, p i ≤ ν₁ i + ν₂) ∧ (∀ i, -p i ≤ ν₁ i + ν₂) ∧
        a₀ + ρ * (∑ i, ν₁ i) + Γ * ν₂ ≤ b := by
  rw [forall_symmBudget_linear_le_iff hρ hΓ a₀ p b]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun i ↦ |y i|, ‖p - y‖, fun i ↦ abs_nonneg (y i), norm_nonneg (p - y),
      fun i ↦ ?_, fun i ↦ ?_, hy⟩
    · have hnorm : |p i - y i| ≤ ‖p - y‖ := norm_le_pi_norm (p - y) i
      linarith [le_abs_self (p i - y i), le_abs_self (y i)]
    · have hnorm : |p i - y i| ≤ ‖p - y‖ := norm_le_pi_norm (p - y) i
      linarith [neg_le_abs (p i - y i), neg_le_abs (y i)]
  · rintro ⟨ν₁, ν₂, hν₁, hν₂, hpos, hneg, hbound⟩
    let y : ι → ℝ := fun i ↦
      if 0 ≤ p i then max (p i - ν₂) (0 : ℝ) else -max (-p i - ν₂) (0 : ℝ)
    refine ⟨y, ?_⟩
    have hy_le : ∀ i, |y i| ≤ ν₁ i := fun i ↦ by
      by_cases hpi : 0 ≤ p i
      · simp only [y, hpi, ↓reduceIte, abs_of_nonneg (le_max_right _ (0 : ℝ))]
        exact max_le (by linarith [hpos i]) (hν₁ i)
      · push Not at hpi
        simp only [y, not_le.mpr hpi, ↓reduceIte, abs_neg,
          abs_of_nonneg (le_max_right _ (0 : ℝ))]
        exact max_le (by linarith [hneg i]) (hν₁ i)
    have hdiff_le : ‖p - y‖ ≤ ν₂ := by
      rw [pi_norm_le_iff_of_nonneg hν₂]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs]
      by_cases hpi : 0 ≤ p i
      · simp only [y, hpi, ↓reduceIte]
        by_cases hpn : p i - ν₂ ≤ 0
        · rw [max_eq_right hpn, sub_zero, abs_of_nonneg hpi]; linarith
        · push Not at hpn
          rw [max_eq_left hpn.le, show p i - (p i - ν₂) = ν₂ by ring, abs_of_nonneg hν₂]
      · push Not at hpi
        simp only [y, not_le.mpr hpi, ↓reduceIte]
        by_cases hpn : -p i - ν₂ ≤ 0
        · rw [max_eq_right hpn, neg_zero, sub_zero, abs_of_neg hpi]; linarith
        · push Not at hpn
          rw [max_eq_left hpn.le, show p i - -(-p i - ν₂) = -ν₂ by ring, abs_neg,
            abs_of_nonneg hν₂]
    have h1 : ρ * (∑ i : ι, |y i|) ≤ ρ * ∑ i : ι, ν₁ i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hy_le i) hρ
    have h2 : Γ * ‖p - y‖ ≤ Γ * ν₂ := mul_le_mul_of_nonneg_left hdiff_le hΓ
    linarith

end SymmBudgetDuality

/-! ### Nontrivial `Fin 3` witnesses -/

section BasicWitnesses

/-- Positive and negative `Fin 3` membership and robust counterpart duality witnesses for
`symmBudgetPolytope`, `symmBudgetedUncertaintySet`, and `forall_symmBudget_linear_le_iff`. -/
private theorem fin3_symmBudget_witnesses :
    (![(1 : ℝ), -(1 / 2 : ℝ), 0] ∈ symmBudgetPolytope (Fin 3) 1 (3 / 2 : ℝ)) ∧
      (![(1 : ℝ), -1, 0] ∉ symmBudgetPolytope (Fin 3) 1 (3 / 2 : ℝ)) ∧
      (![(12 : ℝ), 9, 10] ∈
        symmBudgetedUncertaintySet
          (fun _ : Fin 3 ↦ (10 : ℝ)) (fun _ : Fin 3 ↦ (2 : ℝ)) 1 (3 / 2 : ℝ)) ∧
      ((∀ z ∈ symmBudgetPolytope (Fin 3) 1 (3 / 2 : ℝ),
        (2 : ℝ) + ∑ i : Fin 3, (![(4 : ℝ), -2, 1] : Fin 3 → ℝ) i * z i ≤ 7)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_symmBudgetPolytope_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
  · rw [mem_symmBudgetPolytope_iff]
    rintro ⟨_, hsum⟩
    rw [Fin.sum_univ_three] at hsum
    norm_num at hsum
  · rw [mem_symmBudgetedUncertaintySet_iff]
    refine ⟨![1, -(1 / 2 : ℝ), 0], ⟨fun i ↦ by fin_cases i <;> norm_num,
      by rw [Fin.sum_univ_three]; norm_num⟩, fun i ↦ by fin_cases i <;> norm_num⟩
  · rw [forall_symmBudget_linear_le_iff (by norm_num) (by norm_num)]
    refine ⟨![(2 : ℝ), 0, 0], ?_⟩
    have hsum : (∑ i : Fin 3, |(![(2 : ℝ), 0, 0] : Fin 3 → ℝ) i|) = 2 := by
      rw [Fin.sum_univ_three]; norm_num
    have hnorm : ‖(![(4 : ℝ), -2, 1] : Fin 3 → ℝ) - ![2, 0, 0]‖ ≤ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i
      · simp; norm_num
      · simp
      · simp
    nlinarith

end BasicWitnesses

end PaperLib.Optimization
