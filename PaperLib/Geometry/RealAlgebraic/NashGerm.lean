module

public import PaperLib.Geometry.RealAlgebraic.NashOneDim

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Univariate Puiseux Germs, Nash Derivative Growth, and Semialgebraic Cutoffs

Develops the germ-at-`0⁺` and `C^k`-glueing theory for univariate semialgebraic and Nash functions:

1. **Puiseux germs, order, and Nash derivative growth**
   (`TauCeti.IsUnarySemialgebraicOn.isPuiseuxAtZero`,
   `TauCeti.IsUnarySemialgebraicOn.exists_nash_eventually`,
   `TauCeti.IsUnarySemialgebraicOn.exists_nash_and_const_sign_eventually`,
   `TauCeti.IsUnarySemialgebraicOn.exists_puiseux_factorization_of_ne_zero`,
   `TauCeti.semialgebraicOrderRight`, `TauCeti.semialgebraicOrderRightTop`,
   `TauCeti.isGreatest_semialgebraicOrderRight`,
   `TauCeti.IsUnaryNashOn.iteratedDeriv_bound_of_rpow_bound`,
   `TauCeti.IsWeightedContDiffRight`, `TauCeti.IsWeightedNashRight`,
   `TauCeti.contDiffOn_Ioo_zero_extension_of_tendsto_zero`,
   `TauCeti.contDiffOn_Ioo_zero_extension_of_weighted_bound`,
   `TauCeti.contDiffOn_Ioo_zero_extension_left_of_tendsto_zero`,
   `TauCeti.contDiffOn_Ico_zero_of_weighted_bound`,
   `TauCeti.contDiffOn_Ioc_zero_of_weighted_bound`,
   `TauCeti.isUnaryNashOn_iff_contDiffOn_top`, `TauCeti.isUnaryNashOn_tfae`).
2. **Semialgebraic `C^k` cutoff functions** (`TauCeti.exists_semialgebraic_contDiff_cutoff`,
   `TauCeti.exists_semialgebraic_contDiff_cutoff_Icc`).

## Main declarations

- `TauCeti.IsUnarySemialgebraicOn.isPuiseuxAtZero`
- `TauCeti.IsUnarySemialgebraicOn.exists_nash_eventually`
- `TauCeti.IsUnarySemialgebraicOn.exists_nash_and_const_sign_eventually`
- `TauCeti.IsUnarySemialgebraicOn.exists_puiseux_factorization_of_ne_zero`
- `TauCeti.semialgebraicOrderRight`, `TauCeti.semialgebraicOrderRightTop`
- `TauCeti.semialgebraicOrderRight_eq_of_tendsto`,
  `TauCeti.le_semialgebraicOrderRight_of_rpow_bound`, `TauCeti.isGreatest_semialgebraicOrderRight`
- `TauCeti.IsUnaryNashOn.iteratedDeriv_bound_of_rpow_bound`
- `TauCeti.IsWeightedContDiffRight`, `TauCeti.IsWeightedNashRight`,
  `TauCeti.IsUnaryNashOn.isWeightedNashRight_of_rpow_bound`
- `TauCeti.contDiffOn_Ioo_zero_extension_of_tendsto_zero`,
  `TauCeti.contDiffOn_Ioo_zero_extension_of_weighted_bound`,
  `TauCeti.contDiffOn_Ioo_zero_extension_left_of_tendsto_zero`
- `TauCeti.contDiffOn_Ico_zero_of_weighted_bound`,
  `TauCeti.contDiffOn_Ioc_zero_of_weighted_bound`
- `TauCeti.isUnaryNashOn_iff_contDiffOn_top`, `TauCeti.isUnaryNashOn_tfae`
- `TauCeti.exists_semialgebraic_contDiff_cutoff`, `TauCeti.exists_semialgebraic_contDiff_cutoff_Icc`
-/

@[expose] public section

open Filter Polynomial Set Topology

namespace TauCeti

private lemma isSemialgebraic_fin1_Ioo (a b : ℝ) :
    IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ Ioo a b} :=
  isSemialgebraic_fin1_of_isOpenIntervalOrRay (Set.IsOpenIntervalOrRay.Ioo a b)

/-! ### 1. Puiseux Germs and Nash Derivative Growth -/

/-- Every univariate function `f` semialgebraic on `(0, ε)` (for some `ε > 0`) is a convergent
real Puiseux germ at `0⁺` (`Real.IsPuiseuxAtZero f`). -/
theorem IsUnarySemialgebraicOn.isPuiseuxAtZero {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D) :
    Real.IsPuiseuxAtZero f := by
  obtain ⟨ε, hε, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hD
  have hI_sa : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ Ioo 0 ε} := isSemialgebraic_fin1_Ioo 0 ε
  have hf_I : IsUnarySemialgebraicOn f (Ioo 0 ε) := hf.mono hI_sa hIoo
  let S : Set ((Fin 1 ⊕ Unit) → ℝ) :=
    Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
      {x : Fin 1 → ℝ | x 0 ∈ Ioo 0 ε}.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0))
  have hS : IsSemialgebraic S := hf_I.graph
  have hex : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : ℝ, Sum.elim (fun _ : Fin 1 ↦ t) (fun _ ↦ y) ∈ S := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    refine ⟨f t, ?_⟩
    rw [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    exact ⟨ht, rfl⟩
  obtain ⟨y, hy_puis, hy_ev⟩ :=
    Real.exists_puiseux_witness_of_semialgebraic hS (fun _ : Fin 1 ↦ Real.isPuiseuxAtZero_id) hex
  refine Real.isPuiseuxAtZero_congr ?_ hy_puis
  filter_upwards [hy_ev] with t ht
  rw [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn] at ht
  exact ht.2.symm

/-- Every univariate function `f` semialgebraic on a punctured right neighbourhood of `0`
agrees on some `(0, δ)` (`δ > 0`) with a univariate Nash function on `(0, δ)`. -/
theorem IsUnarySemialgebraicOn.exists_nash_eventually {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D) :
    ∃ δ > 0, IsUnaryNashOn f (Ioo 0 δ) := by
  obtain ⟨ε, hε, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hD
  have hI_sa : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ Ioo 0 ε} := isSemialgebraic_fin1_Ioo 0 ε
  have hf_I : IsUnarySemialgebraicOn f (Ioo 0 ε) := hf.mono hI_sa hIoo
  have hf_fin1 : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ Ioo 0 ε} :=
    (isSemialgebraicOn_comp_equiv_iff (Equiv.equivPUnit (Fin 1)).symm).mp hf_I
  obtain ⟨P, ℐ, hP_fin, _, _, _, _, _, hcov, hreg⟩ :=
    hf_fin1.exists_unary_nash_monotonicity_decomposition
  have hδ : ∃ δ > 0, δ ≤ ε ∧ ∀ t ∈ Ioo 0 δ, t ∉ P := by
    by_cases hP_pos : (P ∩ Ioo 0 ε).Nonempty
    · let δ₀ := (hP_fin.inter_of_left (Ioo 0 ε)).toFinset.min' (by simpa)
      have hδ₀_mem : δ₀ ∈ P ∩ Ioo 0 ε :=
        (Set.Finite.mem_toFinset _).mp (Finset.min'_mem _ _)
      refine ⟨δ₀, hδ₀_mem.2.1, hδ₀_mem.2.2.le, fun t ht htP ↦ ?_⟩
      have hmem : t ∈ (hP_fin.inter_of_left (Ioo 0 ε)).toFinset :=
        (Set.Finite.mem_toFinset _).mpr ⟨htP, ht.1, ht.2.trans hδ₀_mem.2.2⟩
      exact not_lt_of_ge (Finset.min'_le _ t hmem) ht.2
    · refine ⟨ε, hε, le_rfl, fun t ht htP ↦ hP_pos ⟨t, htP, ht⟩⟩
  obtain ⟨δ, hδ_pos, hδε, hnotP⟩ := hδ
  refine ⟨δ, hδ_pos, ?_⟩
  have hnash_pt : ∀ t ∈ Ioo 0 δ, IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t) := by
    intro t ht
    have ht_cov : t ∈ P ∪ ⋃₀ ℐ := hcov ▸ ⟨ht.1, ht.2.trans_le hδε⟩
    obtain ⟨J, hJ, htJ⟩ := ht_cov.resolve_left (hnotP t ht)
    exact (hreg J hJ).1 t htJ
  exact (isUnaryNashOn_iff_forall_isNashAt isOpen_Ioo (isSemialgebraic_fin1_Ioo 0 δ)).mpr hnash_pt

/-- Rational valuation of a univariate semialgebraic germ at `0⁺` that is not identically zero
near `0⁺`: returns `q : ℚ` such that `f t / t ^ (q : ℝ) → c ≠ 0` as `t → 0⁺`. -/
noncomputable def semialgebraicOrderRight {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D)
    (hf0 : ¬ f =ᶠ[𝓝[>] 0] 0) : ℚ :=
  Classical.choose ((hf.isPuiseuxAtZero hD).tendsto_div_rpow hf0)

theorem semialgebraicOrderRight_spec {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D)
    (hf0 : ¬ f =ᶠ[𝓝[>] 0] 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun t : ℝ ↦ f t / t ^ (semialgebraicOrderRight hf hD hf0 : ℝ)) (𝓝[>] 0) (𝓝 c) :=
  Classical.choose_spec ((hf.isPuiseuxAtZero hD).tendsto_div_rpow hf0)

private lemma tendsto_rpow_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ ↦ t ^ α) 0 := continuousAt_id.rpow_const (Or.inr hα.le)
  simpa [Real.zero_rpow hα.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma eventually_abs_le_of_tendsto_div_rpow {f : ℝ → ℝ} {α c : ℝ}
    (htend : Tendsto (fun t : ℝ ↦ f t / t ^ α) (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, |f t| ≤ (|c| + 1) * t ^ α := by
  filter_upwards [htend.abs.eventually (ge_mem_nhds (lt_add_one |c|)), self_mem_nhdsWithin]
    with t ht (ht0 : 0 < t)
  rwa [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
    div_le_iff₀ (Real.rpow_pos_of_pos ht0 _)] at ht

private lemma le_of_tendsto_div_rpow_of_rpow_bound {f : ℝ → ℝ} {α lam c C : ℝ} (hc : c ≠ 0)
    (htend : Tendsto (fun t : ℝ ↦ f t / t ^ α) (𝓝[>] 0) (𝓝 c))
    (hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, |f t| ≤ C * t ^ lam) : lam ≤ α := by
  by_contra hlt
  push Not at hlt
  have hpow0 : Tendsto (fun t : ℝ ↦ C * t ^ (lam - α)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_nhdsGT_zero (sub_pos.mpr hlt))
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, |f t / t ^ α| ≤ C * t ^ (lam - α) := by
    filter_upwards [hbound, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 α),
      div_le_iff₀ (Real.rpow_pos_of_pos ht0 α), mul_assoc, ← Real.rpow_add ht0, sub_add_cancel]
    exact ht
  exact (abs_pos.mpr hc).not_ge (le_of_tendsto_of_tendsto htend.abs hpow0 hle)

/-- If a nonzero semialgebraic right-hand germ `f` at `0⁺` satisfies `|f t| ≤ C * t ^ lam`
eventually near `0⁺` for a real exponent `lam : ℝ`, then `lam ≤ semialgebraicOrderRight`. -/
theorem le_semialgebraicOrderRight_of_rpow_bound {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D)
    (hf0 : ¬ f =ᶠ[𝓝[>] 0] 0) {lam C : ℝ}
    (hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, |f t| ≤ C * t ^ lam) :
    lam ≤ (semialgebraicOrderRight hf hD hf0 : ℝ) := by
  obtain ⟨c, hc, htend⟩ := semialgebraicOrderRight_spec hf hD hf0
  exact le_of_tendsto_div_rpow_of_rpow_bound hc htend hbound

/-- Uniqueness of the right-hand Puiseux order: if `f t / t ^ q → c ≠ 0` as `t → 0⁺`, then
`semialgebraicOrderRight hf hD hf0 = q`. -/
theorem semialgebraicOrderRight_eq_of_tendsto {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D)
    (hf0 : ¬ f =ᶠ[𝓝[>] 0] 0) {q : ℚ} {c : ℝ} (hc : c ≠ 0)
    (htend : Tendsto (fun t : ℝ ↦ f t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c)) :
    semialgebraicOrderRight hf hD hf0 = q := by
  have hle1 := le_semialgebraicOrderRight_of_rpow_bound hf hD hf0
    (eventually_abs_le_of_tendsto_div_rpow htend)
  obtain ⟨_, _, htend'⟩ := semialgebraicOrderRight_spec hf hD hf0
  have hle2 := le_of_tendsto_div_rpow_of_rpow_bound hc htend
    (eventually_abs_le_of_tendsto_div_rpow htend')
  exact Rat.cast_injective (le_antisymm hle2 hle1)

/-- Maximum-exponent characterization of `semialgebraicOrderRight`: it is the greatest rational
`q : ℚ` for which `|f t| ≤ C * t ^ q` on some `(0, δ)`. -/
theorem isGreatest_semialgebraicOrderRight {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D)
    (hf0 : ¬ f =ᶠ[𝓝[>] 0] 0) :
    IsGreatest {q : ℚ | ∃ C ≥ 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, |f t| ≤ C * t ^ (q : ℝ)}
      (semialgebraicOrderRight hf hD hf0) := by
  constructor
  · obtain ⟨c, _, htend⟩ := semialgebraicOrderRight_spec hf hD hf0
    obtain ⟨δ, hδ, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_abs_le_of_tendsto_div_rpow htend)
    exact ⟨|c| + 1, by positivity, δ, hδ, hsub⟩
  · rintro q ⟨C, _, δ, hδ, hsub⟩
    exact Rat.cast_le.mp <| le_semialgebraicOrderRight_of_rpow_bound hf hD hf0
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hsub)

/-- Extended right-hand Puiseux order in `WithTop ℚ` of a univariate semialgebraic germ at `0⁺`,
taking the value `⊤` when `f` vanishes identically near `0⁺` and `semialgebraicOrderRight`
otherwise. -/
noncomputable def semialgebraicOrderRightTop {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D) : WithTop ℚ := by
  classical
  exact if hf0 : f =ᶠ[𝓝[>] 0] 0 then ⊤ else (semialgebraicOrderRight hf hD hf0 : WithTop ℚ)

@[simp]
theorem semialgebraicOrderRightTop_of_eventuallyEq_zero {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D)
    (hf0 : f =ᶠ[𝓝[>] 0] 0) :
    semialgebraicOrderRightTop hf hD = ⊤ := by
  classical simp [semialgebraicOrderRightTop, hf0]

@[simp]
theorem semialgebraicOrderRightTop_of_not_eventuallyEq_zero {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D)
    (hf0 : ¬ f =ᶠ[𝓝[>] 0] 0) :
    semialgebraicOrderRightTop hf hD = (semialgebraicOrderRight hf hD hf0 : WithTop ℚ) := by
  classical simp [semialgebraicOrderRightTop, hf0]

theorem semialgebraicOrderRightTop_eq_top_iff {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D) :
    semialgebraicOrderRightTop hf hD = ⊤ ↔ f =ᶠ[𝓝[>] 0] 0 := by
  by_cases hf0 : f =ᶠ[𝓝[>] 0] 0 <;> simp [hf0]

/-- Every univariate function semialgebraic near `0⁺` is Nash and has constant strict sign (or
vanishes identically) on some punctured right neighbourhood `(0, δ)`. -/
theorem IsUnarySemialgebraicOn.exists_nash_and_const_sign_eventually {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D) :
    ∃ δ > 0, IsUnaryNashOn f (Ioo 0 δ) ∧
      ((∀ t ∈ Ioo 0 δ, 0 < f t) ∨ (∀ t ∈ Ioo 0 δ, f t < 0) ∨ (∀ t ∈ Ioo 0 δ, f t = 0)) := by
  obtain ⟨δ₁, hδ₁, hnash⟩ := hf.exists_nash_eventually hD
  have hmk {P : ℝ → Prop} (hP : ∀ᶠ t : ℝ in 𝓝[>] 0, P t) :
      ∃ δ > 0, IsUnaryNashOn f (Ioo 0 δ) ∧ ∀ t ∈ Ioo 0 δ, P t := by
    obtain ⟨δ₂, hδ₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hP
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
      hnash.mono (isSemialgebraic_fin1_Ioo 0 _) (Ioo_subset_Ioo_right (min_le_left _ _)),
      fun t ht ↦ hsub ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩
  rcases (hf.isPuiseuxAtZero hD).eventually_sign_const with h0 | hpos | hneg
  · obtain ⟨δ, hδ, hn, h⟩ := hmk h0; exact ⟨δ, hδ, hn, Or.inr (Or.inr h)⟩
  · obtain ⟨δ, hδ, hn, h⟩ := hmk hpos; exact ⟨δ, hδ, hn, Or.inl h⟩
  · obtain ⟨δ, hδ, hn, h⟩ := hmk hneg; exact ⟨δ, hδ, hn, Or.inr (Or.inl h)⟩

/-- Convergent real Puiseux factorization with nonvanishing analytic factor at `0`: every nonzero
semialgebraic right-hand germ `f` at `0⁺` satisfies `f (t ^ p) = t ^ k * h t` on `(0, ρ)` with
`h` real-analytic on `(-ρ, ρ)`, `h 0 ≠ 0`, and `k / p = semialgebraicOrderRight hf hD hf0`. -/
theorem IsUnarySemialgebraicOn.exists_puiseux_factorization_of_ne_zero {f : ℝ → ℝ} {D : Set ℝ}
    (hf : IsUnarySemialgebraicOn f D) (hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ D)
    (hf0 : ¬ f =ᶠ[𝓝[>] 0] 0) :
    ∃ (p : ℕ) (k : ℤ) (ρ : ℝ) (h : ℝ → ℝ),
      0 < p ∧ 0 < ρ ∧ AnalyticOnNhd ℝ h (Ioo (-ρ) ρ) ∧ h 0 ≠ 0 ∧
        (∀ t ∈ Ioo 0 ρ, f (t ^ p) = t ^ k * h t) ∧
        (k : ℚ) / (p : ℚ) = semialgebraicOrderRight hf hD hf0 := by
  rcases Real.exists_normalized_of_isPuiseuxAtZero (hf.isPuiseuxAtZero hD) with
    hz | ⟨p, hp, k, h, hh_an, hh0, hev⟩
  · exact absurd hz hf0
  · obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.mem_nhds_iff.mp hh_an.eventually_analyticAt
    obtain ⟨ρ₂, hρ₂, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    let ρ : ℝ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    have h_an_Ioo : AnalyticOnNhd ℝ h (Ioo (-ρ) ρ) := fun t ht ↦ hball (by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
        lt_of_lt_of_le ht.2 (min_le_left _ _)⟩)
    have h_fac : ∀ t ∈ Ioo 0 ρ, f (t ^ p) = t ^ k * h t := fun t ht ↦
      hsub ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    have hord : (k : ℚ) / (p : ℚ) = semialgebraicOrderRight hf hD hf0 := by
      refine (semialgebraicOrderRight_eq_of_tendsto hf hD hf0 hh0 ?_).symm
      have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp)
      have htend_inv : Tendsto (fun x : ℝ ↦ x ^ ((p : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_rpow_nhdsGT_zero hp_pos)
          (eventually_nhdsWithin_of_forall fun x hx ↦ Real.rpow_pos_of_pos hx _)
      have hcomp : Tendsto (fun x : ℝ ↦ h (x ^ ((p : ℝ)⁻¹))) (𝓝[>] 0) (𝓝 (h 0)) :=
        (hh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp htend_inv
      refine hcomp.congr' ?_
      filter_upwards [htend_inv.eventually (Ioo_mem_nhdsGT hρ), self_mem_nhdsWithin]
        with x hx (hx0 : 0 < x)
      have hpow : (x ^ ((p : ℝ)⁻¹)) ^ p = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]
      have hzpow : (x ^ ((p : ℝ)⁻¹)) ^ k = x ^ (((k : ℚ) / (p : ℚ) : ℚ) : ℝ) := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
      have heq := h_fac (x ^ ((p : ℝ)⁻¹)) hx
      rw [hpow, hzpow] at heq
      rw [heq, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hx0 _).ne']
    exact ⟨p, k, ρ, h, hp, hρ, h_an_Ioo, hh0, h_fac, hord⟩

/-- **Uniform derivative order drop for univariate Nash functions near `0⁺`**: if `f` is Nash on
`(0, ε)` (`ε > 0`) and `|f t| ≤ C * t ^ lam` near `0⁺` for a real exponent `lam : ℝ`, then there
exists a single radius `δ ∈ (0, ε]` independent of `k : ℕ` such that for every `k : ℕ`,
`|iteratedDeriv k f t| ≤ C_k * t ^ (lam - k)` for all `t ∈ (0, δ)`. -/
theorem IsUnaryNashOn.iteratedDeriv_bound_of_rpow_bound {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : IsUnaryNashOn f (Ioo 0 ε)) {lam : ℝ} {C : ℝ}
    (hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, |f t| ≤ C * t ^ lam) :
    ∃ δ ∈ Ioc 0 ε, ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧
      ∀ t ∈ Ioo 0 δ, |_root_.iteratedDeriv k f t| ≤ C_k * t ^ (lam - (k : ℝ)) := by
  by_cases hf0 : f =ᶠ[𝓝[>] 0] 0
  · obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf0
    refine ⟨min ε δ₀, ⟨lt_min hε hδ₀, min_le_left _ _⟩, fun k ↦ ⟨0, le_rfl, fun t ht ↦ ?_⟩⟩
    have hev : f =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩) hsub
    simp [show _root_.iteratedDeriv k f t = 0 by simpa using (hev.iteratedDeriv k).self_of_nhds]
  · have hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
    obtain ⟨p, k, ρ, h, hp, hρ, hh_an, _, hfac, hord⟩ :=
      hf.2.exists_puiseux_factorization_of_ne_zero hD hf0
    let α : ℝ := (semialgebraicOrderRight hf.2 hD hf0 : ℝ)
    have hlam_le : lam ≤ α := le_semialgebraicOrderRight_of_rpow_bound hf.2 hD hf0 hbound
    have hα_eq : α = (k : ℝ) / (p : ℝ) := by
      simpa [α] using (congrArg (fun q : ℚ ↦ (q : ℝ)) hord).symm
    have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp)
    have hpow_inv {t : ℝ} (ht : 0 ≤ t) : (t ^ p) ^ ((p : ℝ)⁻¹) = t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]
    have hroot_mem : ∀ x ∈ Ioo 0 (ρ ^ p), x ^ ((p : ℝ)⁻¹) ∈ Ioo 0 ρ := fun x hx ↦
      ⟨Real.rpow_pos_of_pos hx.1 _,
        (Real.rpow_lt_rpow hx.1.le hx.2 hp_pos).trans_eq (hpow_inv hρ.le)⟩
    have hrep : ∀ r : ℕ, ∃ h_r : ℝ → ℝ, AnalyticOnNhd ℝ h_r (Ioo (-ρ) ρ) ∧
        ∀ x ∈ Ioo 0 (ρ ^ p),
          _root_.iteratedDeriv r f x = x ^ (α - (r : ℝ)) * h_r (x ^ ((p : ℝ)⁻¹)) := by
      intro r
      induction r with
      | zero =>
        refine ⟨h, hh_an, fun x hx ↦ ?_⟩
        have hpow : (x ^ ((p : ℝ)⁻¹)) ^ p = x := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), Real.rpow_one]
        have hzpow : (x ^ ((p : ℝ)⁻¹)) ^ k = x ^ α := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hx.1.le, hα_eq]; congr 1; ring
        have heq := hfac (x ^ ((p : ℝ)⁻¹)) (hroot_mem x hx)
        rw [hpow, hzpow] at heq; simpa using heq
      | succ r ih =>
        obtain ⟨h_r, hh_r_an, hh_r_eq⟩ := ih
        let h_next : ℝ → ℝ := fun t ↦
          (α - (r : ℝ)) * h_r t + (p : ℝ)⁻¹ * t * _root_.deriv h_r t
        refine ⟨h_next, fun t ht ↦ (analyticAt_const.mul (hh_r_an t ht)).add
            ((analyticAt_const.mul analyticAt_id).mul (hh_r_an t ht).deriv), fun x hx ↦ ?_⟩
        have hev : _root_.iteratedDeriv r f =ᶠ[𝓝 x]
            fun y : ℝ ↦ y ^ (α - (r : ℝ)) * h_r (y ^ ((p : ℝ)⁻¹)) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hh_r_eq
        rw [iteratedDeriv_succ, hev.deriv_eq]
        have hxm := hroot_mem x hx
        have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ (α - (r : ℝ)))
            ((α - (r : ℝ)) * x ^ (α - (r : ℝ) - 1)) x :=
          Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
        have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ ((p : ℝ)⁻¹))
            ((p : ℝ)⁻¹ * x ^ ((p : ℝ)⁻¹ - 1)) x :=
          Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
        have hd_comp : HasDerivAt (fun y : ℝ ↦ h_r (y ^ ((p : ℝ)⁻¹)))
            (_root_.deriv h_r (x ^ ((p : ℝ)⁻¹)) * ((p : ℝ)⁻¹ * x ^ ((p : ℝ)⁻¹ - 1))) x :=
          (hh_r_an _ ⟨by linarith [hxm.1], hxm.2⟩).differentiableAt.hasDerivAt.comp x hd2
        rw [(hd1.fun_mul hd_comp).deriv]
        have hpow_comb : x ^ (α - (r : ℝ)) * x ^ ((p : ℝ)⁻¹ - 1) =
            x ^ (α - (r : ℝ) - 1) * x ^ ((p : ℝ)⁻¹) := by
          rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]; congr 1; ring
        rw [show α - ((r + 1 : ℕ) : ℝ) = α - (r : ℝ) - 1 by push_cast; ring]
        dsimp only [h_next]
        linear_combination (p : ℝ)⁻¹ * _root_.deriv h_r (x ^ ((p : ℝ)⁻¹)) * hpow_comb
    let δ : ℝ := min ε (min 1 ((ρ / 2) ^ p))
    refine ⟨δ, ⟨lt_min hε (lt_min one_pos (pow_pos (half_pos hρ) p)), min_le_left _ _⟩, fun r ↦ ?_⟩
    obtain ⟨h_r, hh_r_an, hh_r_eq⟩ := hrep r
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hh_r_an.continuousOn.mono fun t (ht : t ∈ Icc 0 (ρ / 2)) ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine ⟨max M 0, le_max_right M 0, fun x hx ↦ ?_⟩
    have hx_lt1 : x < 1 := lt_of_lt_of_le hx.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hx_lt_half : x < (ρ / 2) ^ p :=
      lt_of_lt_of_le hx.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hx_lt_rho : x < ρ ^ p :=
      hx_lt_half.trans (pow_lt_pow_left₀ (half_lt_self hρ) (half_pos hρ).le hp.ne')
    have hroot_Icc : x ^ ((p : ℝ)⁻¹) ∈ Icc 0 (ρ / 2) :=
      ⟨(Real.rpow_pos_of_pos hx.1 _).le,
        (Real.rpow_le_rpow hx.1.le hx_lt_half.le hp_pos.le).trans_eq (hpow_inv (half_pos hρ).le)⟩
    have hhr_le : |h_r (x ^ ((p : ℝ)⁻¹))| ≤ max M 0 :=
      (Real.norm_eq_abs _ ▸ hM _ hroot_Icc).trans (le_max_left M 0)
    have hpow_le : x ^ (α - (r : ℝ)) ≤ x ^ (lam - (r : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx_lt1.le (by linarith)
    rw [hh_r_eq x ⟨hx.1, hx_lt_rho⟩, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx.1 _), mul_comm]
    exact (mul_le_mul_of_nonneg_right hhr_le (Real.rpow_pos_of_pos hx.1 _).le).trans
      (mul_le_mul_of_nonneg_left hpow_le (le_max_right M 0))

/-! ### 1b. Weighted `C^m` and Weighted Nash Right-Hand Germ Classes -/

/-- A function `u : ℝ → ℝ` belongs to the weighted `C^m` right-hand germ class `Φ^m_λ` at `0⁺` if
there exist `ε > 0` and `C : ℝ` such that `u` is `C^m` on `(0, ε)` and
`|iteratedDeriv r u t| ≤ C * t ^ (lam - r)` for all `0 ≤ r ≤ m` and `t ∈ (0, ε)`. -/
def IsWeightedContDiffRight (m : ℕ) (lam : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ ε > 0, ContDiffOn ℝ (m : ℕ) u (Ioo 0 ε) ∧
    ∃ C : ℝ, ∀ r ≤ m, ∀ t ∈ Ioo 0 ε, |_root_.iteratedDeriv r u t| ≤ C * t ^ (lam - (r : ℝ))

/-- Definitional equality for `TauCeti.IsWeightedContDiffRight`. -/
theorem isWeightedContDiffRight_def (m : ℕ) (lam : ℝ) (u : ℝ → ℝ) :
    IsWeightedContDiffRight m lam u =
      (∃ ε > 0, ContDiffOn ℝ (m : ℕ) u (Ioo 0 ε) ∧
        ∃ C : ℝ, ∀ r ≤ m, ∀ t ∈ Ioo 0 ε,
          |_root_.iteratedDeriv r u t| ≤ C * t ^ (lam - (r : ℝ))) :=
  rfl

/-- Unfolding characterization of `TauCeti.IsWeightedContDiffRight`. -/
@[simp, grind =]
theorem isWeightedContDiffRight_iff {m : ℕ} {lam : ℝ} {u : ℝ → ℝ} :
    IsWeightedContDiffRight m lam u ↔
      ∃ ε > 0, ContDiffOn ℝ (m : ℕ) u (Ioo 0 ε) ∧
        ∃ C : ℝ, ∀ r ≤ m, ∀ t ∈ Ioo 0 ε, |_root_.iteratedDeriv r u t| ≤ C * t ^ (lam - (r : ℝ)) :=
  Iff.rfl

/-- A function `u : ℝ → ℝ` belongs to the weighted Nash right-hand germ class `Φ^{m,𝒩}_λ` at `0⁺`
if it is univariate Nash on some `(0, ε)` (`ε > 0`) and belongs to
`IsWeightedContDiffRight m lam u`. -/
def IsWeightedNashRight (m : ℕ) (lam : ℝ) (u : ℝ → ℝ) : Prop :=
  (∃ ε > 0, IsUnaryNashOn u (Ioo 0 ε)) ∧ IsWeightedContDiffRight m lam u

/-- Definitional equality for `TauCeti.IsWeightedNashRight`. -/
theorem isWeightedNashRight_def (m : ℕ) (lam : ℝ) (u : ℝ → ℝ) :
    IsWeightedNashRight m lam u =
      ((∃ ε > 0, IsUnaryNashOn u (Ioo 0 ε)) ∧ IsWeightedContDiffRight m lam u) :=
  rfl

/-- Unfolding characterization of `TauCeti.IsWeightedNashRight`. -/
@[simp, grind =]
theorem isWeightedNashRight_iff {m : ℕ} {lam : ℝ} {u : ℝ → ℝ} :
    IsWeightedNashRight m lam u ↔
      (∃ ε > 0, IsUnaryNashOn u (Ioo 0 ε)) ∧ IsWeightedContDiffRight m lam u :=
  Iff.rfl

/-- Any univariate Nash function `u` on `(0, ε)` satisfying `|u t| ≤ C * t ^ lam` near `0⁺` belongs
to the weighted Nash right-hand germ class `IsWeightedNashRight m lam u` for every `m : ℕ`. -/
theorem IsUnaryNashOn.isWeightedNashRight_of_rpow_bound {u : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hu : IsUnaryNashOn u (Ioo 0 ε)) {lam C : ℝ}
    (hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, |u t| ≤ C * t ^ lam) (m : ℕ) :
    IsWeightedNashRight m lam u := by
  refine ⟨⟨ε, hε, hu⟩, ?_⟩
  obtain ⟨δ, hδ_mem, hderiv⟩ := hu.iteratedDeriv_bound_of_rpow_bound hε hbound
  choose C_r hC_r0 hC_r using hderiv
  let M : ℝ := ∑ r ∈ Finset.range (m + 1), C_r r
  refine ⟨δ, hδ_mem.1, (hu.contDiffOn (m : ℕ)).mono (Ioo_subset_Ioo_right hδ_mem.2),
    M, fun r hr t ht ↦ ?_⟩
  have hle : C_r r ≤ M := Finset.single_le_sum (fun j _ ↦ hC_r0 j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  exact (hC_r r t ht).trans
    (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos ht.1 _).le)

/-- Non-vacuity witness: the identity function belongs to `IsWeightedNashRight m 1 id` for every
`m : ℕ`. -/
theorem isWeightedNashRight_id (m : ℕ) : IsWeightedNashRight m 1 id :=
  (isUnaryNashOn_id (isSemialgebraic_fin1_Ioo 0 1)).isWeightedNashRight_of_rpow_bound one_pos
    (C := 1) (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [abs_of_pos ht]) m

/-- Sharpness witness: the identity function does not belong to `IsWeightedContDiffRight m 2 id`. -/
theorem not_isWeightedContDiffRight_id_two (m : ℕ) : ¬ IsWeightedContDiffRight m 2 id := by
  rintro ⟨ε, hε, _, C, hC⟩
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, |t| ≤ C * t ^ (2 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    simpa using hC 0 (Nat.zero_le m) t ht
  have htend : Tendsto (fun t : ℝ ↦ t / t ^ (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [div_self ht.ne']
  have hle := le_of_tendsto_div_rpow_of_rpow_bound one_ne_zero htend hbound
  linarith

/-! ### 1c. Two-Sided and One-Sided Weighted `C^k`-Flatness Extensions -/

/-- **Two-sided zero extension of a flat right-hand `C^k` function**: if `f` is `C^k` on `(0, ε)`
and `iteratedDeriv j f t → 0` as `t → 0⁺` for every `j ≤ k`, then its zero extension
`fun t ↦ if 0 < t then f t else 0` is `C^k` on `(-ε, ε)`, has vanishing derivatives through order
`k` at `0`, and preserves semialgebraicity. -/
theorem contDiffOn_Ioo_zero_extension_of_tendsto_zero {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hcd : ContDiffOn ℝ k f (Ioo 0 ε))
    (hlim : ∀ j ≤ k, Tendsto (_root_.iteratedDeriv j f) (𝓝[>] 0) (𝓝 0)) :
    ContDiffOn ℝ k (fun t : ℝ ↦ if 0 < t then f t else 0) (Ioo (-ε) ε) ∧
      (∀ r ≤ k, _root_.iteratedDeriv r (fun t : ℝ ↦ if 0 < t then f t else 0) 0 = 0) ∧
      (IsUnarySemialgebraicOn f (Ioo 0 ε) →
        IsUnarySemialgebraicOn (fun t : ℝ ↦ if 0 < t then f t else 0) (Ioo (-ε) ε)) := by
  have hmain : ∀ (k : ℕ) (f : ℝ → ℝ), ContDiffOn ℝ k f (Ioo 0 ε) →
      (∀ j ≤ k, Tendsto (_root_.iteratedDeriv j f) (𝓝[>] 0) (𝓝 0)) →
      ContDiffOn ℝ k (fun t : ℝ ↦ if 0 < t then f t else 0) (Ioo (-ε) ε) ∧
        ∀ r ≤ k, _root_.iteratedDeriv r (fun t : ℝ ↦ if 0 < t then f t else 0) 0 = 0 := by
    intro k
    induction k with
    | zero =>
      intro f hcd hlim
      let g : ℝ → ℝ := fun t ↦ if 0 < t then f t else 0
      refine ⟨(contDiffOn_zero (𝕜 := ℝ)).mpr fun t ht ↦ ?_, fun r hr ↦ by
        obtain rfl := Nat.le_zero.mp hr; simp⟩
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · exact (continuousAt_const.congr (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht0)
          fun s hs ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Iio.mp hs).le)).symm)
          ).continuousWithinAt
      · have hg0 : g 0 = 0 := by simp [g]
        have hc0 : ContinuousAt g 0 := by
          rw [ContinuousAt, hg0]
          have hnhds : 𝓝 (0 : ℝ) = 𝓝[≤] 0 ⊔ 𝓝[>] 0 := by
            rw [← nhdsWithin_union, Iic_union_Ioi, nhdsWithin_univ]
          nth_rw 1 [hnhds]
          refine tendsto_sup.mpr ⟨?_, ?_⟩
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ 0)
            simp [g, not_lt.mpr hs]
          · refine (hlim 0 le_rfl).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
            simp [g, hs]
        exact hc0.continuousWithinAt
      · have hopen := isOpen_Ioo.mem_nhds ⟨ht0, ht.2⟩
        exact ((hcd.continuousOn t ⟨ht0, ht.2⟩).continuousAt hopen |>.congr
          (Filter.eventually_of_mem hopen fun s hs ↦
            (ite_eq_left_iff.mpr fun hnot ↦ absurd hs.1 hnot).symm)).continuousWithinAt
    | succ k ih =>
      intro f hcd hlim
      let g : ℝ → ℝ := fun t ↦ if 0 < t then f t else 0
      have hdiff_Ioo : DifferentiableOn ℝ f (Ioo 0 ε) :=
        (hcd.of_le (by norm_cast; omega)).differentiableOn one_ne_zero
      have hg_has_zero : HasDerivAt g 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hnhds : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by
          rw [← nhdsWithin_union, Iio_union_Ioi]
        rw [hnhds]
        refine tendsto_sup.mpr ⟨?_, ?_⟩
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
          simp [g, slope_def_field, not_lt.mpr ht.le]
        · rw [Metric.tendsto_nhdsWithin_nhds]
          intro η hη
          obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hlim 1 (by omega)) (η / 2)
            (by positivity)
          refine ⟨min ε δ₁, lt_min hε hδ₁, fun t (ht_pos : 0 < t) ht_dist ↦ ?_⟩
          have ht_lt : t < min ε δ₁ := by
            simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_dist
          have hft_bound : |f t| ≤ (η / 2) * t := by
            refine le_of_forall_pos_lt_add fun γ hγ ↦ ?_
            obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hlim 0 (by omega)) γ hγ
            let s := min (t / 2) (δ₂ / 2)
            have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
            have hs_lt_t : s < t := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht_pos)
            have hs_lt_δ₂ : s < δ₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂)
            have hfs : |f s| < γ := by
              simpa [Real.dist_eq] using
                hsub₂ hs_pos (by simpa [Real.dist_eq, abs_of_pos hs_pos] using hs_lt_δ₂)
            obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope f hs_lt_t
              (hdiff_Ioo.continuousOn.mono fun u hu ↦
                ⟨hs_pos.trans_le hu.1, hu.2.trans_lt (lt_of_lt_of_le ht_lt (min_le_left _ _))⟩)
              (hdiff_Ioo.mono fun u hu ↦
                ⟨hs_pos.trans hu.1, hu.2.trans (lt_of_lt_of_le ht_lt (min_le_left _ _))⟩)
            have hξ_pos : 0 < ξ := hs_pos.trans hξ.1
            have hderiv_ξ : |_root_.deriv f ξ| < η / 2 := by
              simpa [Real.dist_eq, iteratedDeriv_one] using hsub₁ hξ_pos (by
                simpa [Real.dist_eq, abs_of_pos hξ_pos] using
                  hξ.2.trans (lt_of_lt_of_le ht_lt (min_le_right _ _)))
            have hts_pos : 0 < t - s := sub_pos.mpr hs_lt_t
            have hft_fs : |f t - f s| ≤ (η / 2) * (t - s) := by
              rw [show f t - f s = _root_.deriv f ξ * (t - s) by
                rw [hξ_eq, div_mul_cancel₀ _ hts_pos.ne'], abs_mul, abs_of_pos hts_pos]
              exact mul_le_mul_of_nonneg_right hderiv_ξ.le hts_pos.le
            calc |f t| = |(f t - f s) + f s| := by ring_nf
              _ ≤ |f t - f s| + |f s| := abs_add_le _ _
              _ < (η / 2) * (t - s) + γ := add_lt_add_of_le_of_lt hft_fs hfs
              _ ≤ (η / 2) * t + γ := by gcongr; linarith
          have hslope_eq : _root_.slope g 0 t = f t / t := by simp [g, slope_def_field, ht_pos]
          rw [Real.dist_eq, sub_zero, hslope_eq, abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
          exact lt_of_le_of_lt hft_bound (mul_lt_mul_of_pos_right (half_lt_self hη) ht_pos)
      have hg_has : ∀ t ∈ Ioo (-ε) ε,
          HasDerivAt g (if 0 < t then _root_.deriv f t else 0) t := by
        intro t ht
        rcases lt_trichotomy t 0 with ht0 | rfl | ht0
        · simp only [not_lt.mpr ht0.le, ↓reduceIte]
          exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht0) fun s hs ↦ by
              simp [g, not_lt.mpr (mem_Iio.mp hs).le])
        · simpa using hg_has_zero
        · simp only [ht0, ↓reduceIte]
          have hopen := isOpen_Ioo.mem_nhds ⟨ht0, ht.2⟩
          exact ((hdiff_Ioo t ⟨ht0, ht.2⟩).differentiableAt hopen).hasDerivAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem hopen fun s hs ↦ by simp [g, hs.1])
      obtain ⟨hih_cd, hih_zero⟩ := ih (_root_.deriv f)
        (hcd.deriv_of_isOpen isOpen_Ioo (by norm_cast))
        (fun j hj ↦ by simpa only [iteratedDeriv_succ'] using hlim (j + 1) (by omega))
      refine ⟨?_, fun r hr ↦ ?_⟩
      · rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
        refine ⟨fun t ht ↦ (hg_has t ht).differentiableAt.differentiableWithinAt, by simp,
          hih_cd.congr fun t ht ↦ by
            rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht), (hg_has t ht).deriv]⟩
      · rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          rw [iteratedDeriv_succ']
          have hev : _root_.deriv g =ᶠ[𝓝 0] fun t ↦ if 0 < t then _root_.deriv f t else 0 :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)
              fun t ht ↦ (hg_has t ht).deriv
          rw [(hev.iteratedDeriv r').self_of_nhds]
          exact hih_zero r' (by omega)
  obtain ⟨hcd_ext, hzero_ext⟩ := hmain k f hcd hlim
  refine ⟨hcd_ext, hzero_ext, fun hsa ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ if 0 < t then f t else 0
  have hIoc_sa : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ Ioc (-ε) 0} := by
    have heq : {x : Fin 1 → ℝ | x 0 ∈ Ioc (-ε) 0} =
        {x : Fin 1 → ℝ | x 0 ∈ Ioo (-ε) ε} ∩ {x : Fin 1 → ℝ | x 0 ≤ 0} := by
      ext x; simp only [mem_ofPred_eq, mem_Ioc, mem_inter_iff, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hε⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]
    exact (isSemialgebraic_fin1_Ioo (-ε) ε).inter
      (by simpa using isSemialgebraic_eval_le (MvPolynomial.X 0) (MvPolynomial.C (0 : ℝ)))
  have hp1 : IsUnarySemialgebraicOn g (Ioc (-ε) 0) :=
    (isUnarySemialgebraicOn_const 0 hIoc_sa).congr fun t ht ↦ by simp [g, not_lt.mpr ht.2]
  have hp2 : IsUnarySemialgebraicOn g (Ioo 0 ε) := hsa.congr fun t ht ↦ by simp [g, ht.1]
  refine isUnarySemialgebraicOn_iff.mpr
    (isSemialgebraicOn_def.mpr ⟨isSemialgebraic_fin1_Ioo (-ε) ε, ?_⟩)
  have heq_gr : Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
      {x : Fin 1 → ℝ | x 0 ∈ Ioo (-ε) ε}.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ g (x 0)) =
      (Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
        {x : Fin 1 → ℝ | x 0 ∈ Ioc (-ε) 0}.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ g (x 0))) ∪
      (Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
        {x : Fin 1 → ℝ | x 0 ∈ Ioo 0 ε}.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ g (x 0))) := by
    ext z
    simp only [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn, mem_union, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      by_cases h0 : (z ∘ Sum.inl) 0 ≤ 0
      · exact Or.inl ⟨⟨h1, h0⟩, h⟩
      · exact Or.inr ⟨⟨lt_of_not_ge h0, h2⟩, h⟩
    · rintro (⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩)
      · exact ⟨⟨h1, h2.trans_lt hε⟩, h⟩
      · exact ⟨⟨(neg_lt_zero.mpr hε).trans h1, h2⟩, h⟩
  rw [heq_gr]; exact hp1.graph.union hp2.graph

/-- **Weighted `C^k` flatness extension across `0`**: if `f` is `C^k` on `(0, ε)`, `k < lam`, and
`|iteratedDeriv r f t| ≤ C * t ^ (lam - r)` for all `r ≤ k` on `(0, δ)`, then the zero extension
`fun t ↦ if 0 < t then f t else 0` is `C^k` on `(-ε, ε)`, has vanishing derivatives through order
`k` at `0`, and preserves semialgebraicity. -/
theorem contDiffOn_Ioo_zero_extension_of_weighted_bound {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    {lam : ℝ} (hlam : (k : ℝ) < lam) (hcd : ContDiffOn ℝ k f (Ioo 0 ε))
    (hbound : ∃ C δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ r ≤ k, ∀ t ∈ Ioo 0 δ, |_root_.iteratedDeriv r f t| ≤ C * t ^ (lam - (r : ℝ))) :
    ContDiffOn ℝ k (fun t : ℝ ↦ if 0 < t then f t else 0) (Ioo (-ε) ε) ∧
      (∀ r ≤ k, _root_.iteratedDeriv r (fun t : ℝ ↦ if 0 < t then f t else 0) 0 = 0) ∧
      (IsUnarySemialgebraicOn f (Ioo 0 ε) →
        IsUnarySemialgebraicOn (fun t : ℝ ↦ if 0 < t then f t else 0) (Ioo (-ε) ε)) := by
  obtain ⟨C, δ, hδ, _, hC⟩ := hbound
  refine contDiffOn_Ioo_zero_extension_of_tendsto_zero hε k hcd fun j hj ↦ ?_
  have hexp : 0 < lam - (j : ℝ) := by
    have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    linarith
  have hpow0 : Tendsto (fun t : ℝ ↦ C * t ^ (lam - (j : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_nhdsGT_zero hexp)
  have habs0 : Tendsto (fun t : ℝ ↦ |_root_.iteratedDeriv j f t|) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) (hC j hj)) hpow0
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs0)

/-- **Symmetric two-sided zero extension of a flat left-hand `C^k` function**: if `f` is `C^k` on
`(-ε, 0)` and `iteratedDeriv j f t → 0` as `t → 0⁻` for every `j ≤ k`, then its zero extension
`fun t ↦ if t < 0 then f t else 0` is `C^k` on `(-ε, ε)`, has vanishing derivatives through order
`k` at `0`, and preserves semialgebraicity. -/
theorem contDiffOn_Ioo_zero_extension_left_of_tendsto_zero {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hcd : ContDiffOn ℝ k f (Ioo (-ε) 0))
    (hlim : ∀ j ≤ k, Tendsto (_root_.iteratedDeriv j f) (𝓝[<] 0) (𝓝 0)) :
    ContDiffOn ℝ k (fun t : ℝ ↦ if t < 0 then f t else 0) (Ioo (-ε) ε) ∧
      (∀ r ≤ k, _root_.iteratedDeriv r (fun t : ℝ ↦ if t < 0 then f t else 0) 0 = 0) ∧
      (IsUnarySemialgebraicOn f (Ioo (-ε) 0) →
        IsUnarySemialgebraicOn (fun t : ℝ ↦ if t < 0 then f t else 0) (Ioo (-ε) ε)) := by
  let f_neg : ℝ → ℝ := fun t ↦ f (-t)
  have hcd_neg : ContDiffOn ℝ k f_neg (Ioo 0 ε) :=
    hcd.comp contDiff_neg.contDiffOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hlim_neg : ∀ j ≤ k, Tendsto (_root_.iteratedDeriv j f_neg) (𝓝[>] 0) (𝓝 0) := by
    intro j hj
    have heq : _root_.iteratedDeriv j f_neg =
        fun t ↦ (-1 : ℝ) ^ j * _root_.iteratedDeriv j f (-t) := funext fun t ↦ by
      simpa [f_neg, smul_eq_mul] using iteratedDeriv_comp_neg j f t
    rw [heq]
    have htend : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] 0) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun t ht ↦ neg_lt_zero.mpr ht)
      have hcont : ContinuousAt (fun t : ℝ ↦ -t) 0 := continuous_neg.continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.mul ((hlim j hj).comp htend)
  obtain ⟨hcd_pos, hzero_pos, hsa_pos⟩ :=
    contDiffOn_Ioo_zero_extension_of_tendsto_zero hε k hcd_neg hlim_neg
  let g_pos : ℝ → ℝ := fun s ↦ if 0 < s then f_neg s else 0
  have hcomp_eq : (fun t : ℝ ↦ if t < 0 then f t else 0) = fun t : ℝ ↦ g_pos (-t) :=
    funext fun t ↦ by by_cases ht : t < 0 <;> simp [g_pos, f_neg, ht]
  refine ⟨?_, fun r hr ↦ ?_, fun hsa ↦ ?_⟩
  · rw [hcomp_eq]
    exact hcd_pos.comp contDiff_neg.contDiffOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [hcomp_eq, iteratedDeriv_comp_neg]
    simp [g_pos, hzero_pos r hr]
  · have hsa_neg : IsUnarySemialgebraicOn f_neg (Ioo 0 ε) := by
      refine ((hsa.comp_affine (-1) 0).congr fun t _ ↦ by simp [f_neg]).mono
        (isSemialgebraic_fin1_Ioo 0 ε) fun t ht ↦ ?_
      simp only [mem_ofPred_eq, neg_one_mul, add_zero, mem_Ioo] at ht ⊢
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsa_ext := hsa_pos hsa_neg
    rw [hcomp_eq]
    refine ((hsa_ext.comp_affine (-1) 0).congr fun t _ ↦ by simp [g_pos]).mono
      (isSemialgebraic_fin1_Ioo (-ε) ε) fun t ht ↦ ?_
    simp only [mem_ofPred_eq, neg_one_mul, add_zero, mem_Ioo] at ht ⊢
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Higher-order right-endpoint glueing lemma**: if `f` is `C^k` on `(0, δ)` and for every
`j ≤ k`, `iteratedDeriv j f t → 0` as `t → 0⁺`, then extending `f` by `0` for `t ≤ 0` is `C^k`
on `[0, δ)` (`ContDiffOn ℝ k g (Ico 0 δ)`). -/
theorem contDiffOn_Ico_zero_of_weighted_bound {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    (hcd : ContDiffOn ℝ k f (Ioo 0 δ))
    (hlim : ∀ j ≤ k, Tendsto (_root_.iteratedDeriv j f) (𝓝[>] 0) (𝓝 0)) :
    ContDiffOn ℝ k (fun t : ℝ ↦ if 0 < t then f t else 0) (Ico 0 δ) :=
  (contDiffOn_Ioo_zero_extension_of_tendsto_zero hδ k hcd hlim).1.mono
    fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩

/-- Symmetric left-endpoint glueing lemma on `Ioc (-δ) 0`: extending `f` on `(-δ, 0)` by `0`
for `t ≥ 0` is `C^k` on `Ioc (-δ) 0`. -/
theorem contDiffOn_Ioc_zero_of_weighted_bound {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    (hcd : ContDiffOn ℝ k f (Ioo (-δ) 0))
    (hlim : ∀ j ≤ k, Tendsto (_root_.iteratedDeriv j f) (𝓝[<] 0) (𝓝 0)) :
    ContDiffOn ℝ k (fun t : ℝ ↦ if t < 0 then f t else 0) (Ioc (-δ) 0) :=
  (contDiffOn_Ioo_zero_extension_left_of_tendsto_zero hδ k hcd hlim).1.mono
    fun _ ht ↦ ⟨ht.1, by linarith [ht.2]⟩

private lemma continuousAt_iteratedDeriv_of_contDiffAt {φ : ℝ → ℝ} {n : ℕ} {x₀ : ℝ}
    (hφ : ContDiffAt ℝ n φ x₀) : ContinuousAt (_root_.iteratedDeriv n φ) x₀ := by
  obtain ⟨U, hU, hcd_U⟩ := hφ.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hIoo_sub : Ioo (x₀ - δ / 2) (x₀ + δ / 2) ⊆ U := fun x hx ↦ hball (by
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2])
  have hx₀_mem : x₀ ∈ Ioo (x₀ - δ / 2) (x₀ + δ / 2) := ⟨by linarith, by linarith⟩
  have hIoo_nhds : Ioo (x₀ - δ / 2) (x₀ + δ / 2) ∈ 𝓝 x₀ :=
    isOpen_Ioo.mem_nhds hx₀_mem
  have hcd_Ioo := (hcd_U.mono hIoo_sub).continuousOn_iteratedDerivWithin (m := n) le_rfl
    isOpen_Ioo.uniqueDiffOn
  have hc0 := (hcd_Ioo x₀ hx₀_mem).continuousAt hIoo_nhds
  refine hc0.congr ?_
  filter_upwards [hIoo_nhds] with x hx
  have hx_at : ContDiffAt ℝ n φ x :=
    (hcd_U.mono hIoo_sub x hx).contDiffAt (isOpen_Ioo.mem_nhds hx)
  exact iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn hx_at hx

private lemma analyticAt_right_of_contDiff_of_puiseux {g : ℝ → ℝ} (hg_cd : ContDiffAt ℝ ⊤ g 0)
    (hg_puis : Real.IsPuiseuxAtZero g) :
    ∃ H : ℝ → ℝ, AnalyticAt ℝ H 0 ∧
      (∀ n : ℕ, _root_.iteratedDeriv n H 0 = _root_.iteratedDeriv n g 0) ∧
      ∀ᶠ t : ℝ in 𝓝[≥] 0, g t = H t := by
  have hnhds_ge : 𝓝[≥] (0 : ℝ) = pure 0 ⊔ 𝓝[>] 0 := by rw [← Set.insert_Ioi, nhdsWithin_insert]
  have hpow_zero {k : ℕ} (hk : 0 < k) : Tendsto (fun t : ℝ ↦ t ^ k) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ k) 0 := (continuous_pow k).continuousAt
    simpa [zero_pow hk.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hex_nnreal {r : ENNReal} (hr : 0 < r) : ∃ r' : NNReal, 0 < r' ∧ (r' : ENNReal) < r := by
    rcases eq_or_ne r ⊤ with rfl | hne
    · exact ⟨1, one_pos, ENNReal.coe_lt_top⟩
    · have hpos : 0 < r.toNNReal := ENNReal.toNNReal_pos hr.ne' hne
      exact ⟨r.toNNReal / 2, half_pos hpos,
        lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (half_lt_self hpos)) ENNReal.coe_toNNReal_le_self⟩
  rcases Real.exists_normalized_of_isPuiseuxAtZero hg_puis with h0 |
      ⟨p', hp', m', u', hu'_an, hu'0, hev'⟩
  · have hderiv0 : ∀ n : ℕ, _root_.iteratedDeriv n g 0 = 0 := fun n ↦ by
      have hcont := continuousAt_iteratedDeriv_of_contDiffAt (n := n) (hg_cd.of_le le_top)
      have h0' : _root_.iteratedDeriv n g =ᶠ[𝓝[>] 0] 0 := by
        obtain ⟨ε, hε, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h0
        filter_upwards [Ioo_mem_nhdsGT hε] with t ht
        have hev_t : g =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hIoo
        simpa using (hev_t.iteratedDeriv n).self_of_nhds
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' h0'.symm)
    refine ⟨0, analyticAt_const, fun n ↦ by simp [hderiv0 n], ?_⟩
    change ∀ᶠ t : ℝ in 𝓝[≥] 0, g t = 0
    rw [hnhds_ge]
    exact Filter.eventually_sup.mpr ⟨by simp [show g 0 = 0 by simpa using hderiv0 0], h0⟩
  · have hm0 : 0 ≤ m' := by
      by_contra hm_neg
      push Not at hm_neg
      let r : ℕ := (-m').toNat
      have hr_eq : (r : ℤ) = -m' := Int.toNat_of_nonneg (by omega)
      have htr : Tendsto (fun t : ℝ ↦ t ^ r * g (t ^ p')) (𝓝[>] 0) (𝓝 (0 * g 0)) :=
        (hpow_zero (by omega : 0 < r)).mul ((hg_cd.continuousAt.tendsto).comp (hpow_zero hp'))
      have htr' : Tendsto (fun t : ℝ ↦ t ^ r * g (t ^ p')) (𝓝[>] 0) (𝓝 (u' 0)) := by
        refine (hu'_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [hev', self_mem_nhdsWithin] with t ht ht0
        rw [ht, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ ht0.ne', hr_eq, neg_add_cancel,
          zpow_zero, one_mul]
      rw [zero_mul] at htr
      exact hu'0 (tendsto_nhds_unique htr' htr)
    let d : ℕ := m'.toNat
    have hd : (d : ℤ) = m' := Int.toNat_of_nonneg hm0
    let G : ℝ → ℝ := fun t ↦ t ^ d * u' t
    have hG_an : AnalyticAt ℝ G 0 := (analyticAt_id.pow d).mul hu'_an
    have hG_eq : ∀ᶠ t : ℝ in 𝓝[>] 0, G t = g (t ^ p') :=
      hev'.mono fun t ht ↦ by simpa only [G, ← zpow_natCast, hd] using ht.symm
    obtain ⟨P, r₀, hGP⟩ := hG_an
    have taylor_o_of_cd : ∀ (φ : ℝ → ℝ) (M : ℕ), ContDiffAt ℝ M φ 0 →
        (fun h : ℝ ↦ φ h - ∑ j ∈ Finset.range (M + 1),
          (_root_.iteratedDeriv j φ 0 / (j.factorial : ℝ)) * h ^ j) =o[𝓝 0]
          fun h : ℝ ↦ h ^ M := by
      intro φ M hφ
      obtain ⟨U, hU, hcd_U⟩ := hφ.contDiffOn (m := (M : ℕ)) (by simp) (by simp)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
      have hIoo_sub : Ioo (-δ / 2) (δ / 2) ⊆ U := fun x hx ↦ hball (by
        simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have h0_mem : (0 : ℝ) ∈ Ioo (-δ / 2) (δ / 2) := ⟨by linarith, by linarith⟩
      have hIoo_nhds : Ioo (-δ / 2) (δ / 2) ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0_mem
      have h_tay := taylor_isLittleO (s := Ioo (-δ / 2) (δ / 2)) (convex_Ioo _ _)
        h0_mem (hcd_U.mono hIoo_sub)
      rw [nhdsWithin_eq_nhds.mpr hIoo_nhds] at h_tay
      refine h_tay.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ by simp)
      dsimp only; rw [taylor_within_apply]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hφ_at : ContDiffAt ℝ j φ 0 :=
        ((hcd_U.mono hIoo_sub).of_le (by exact_mod_cast hj_le) 0 h0_mem).contDiffAt hIoo_nhds
      rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn hφ_at h0_mem,
        smul_eq_mul, sub_zero]; ring
    have hcoeff : ∀ N : ℕ,
        _root_.iteratedDeriv N G 0 / (N.factorial : ℝ) =
          if p' ∣ N then _root_.iteratedDeriv (N / p') g 0 / ((N / p').factorial : ℝ) else 0 := by
      intro N
      induction N using Nat.strong_induction_on with
      | ind N ih =>
        let k : ℕ := N / p'
        have hk_gt : N < p' * (k + 1) := by simpa [k, mul_comm] using Nat.lt_mul_div_succ N hp'
        have hk_le : p' * k ≤ N := Nat.mul_div_le N p'
        have hg_o1 := (taylor_o_of_cd g (k + 1) (hg_cd.of_le le_top)).comp_tendsto (hpow_zero hp')
        have h_pow_o : (fun t : ℝ ↦ (t ^ p') ^ (k + 1)) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ N := by
          rw [Asymptotics.isLittleO_iff_tendsto' (by
            filter_upwards [self_mem_nhdsWithin] with t ht htn
            exact absurd htn (pow_ne_zero N (ne_of_gt ht)))]
          refine (hpow_zero (Nat.sub_pos_of_lt hk_gt)).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [← pow_mul, eq_div_iff (pow_ne_zero N (ne_of_gt ht)), ← pow_add,
            Nat.sub_add_cancel hk_gt.le]
        have hg_o : (fun t : ℝ ↦ G t - ∑ j ∈ Finset.range (k + 1),
            (_root_.iteratedDeriv j g 0 / (j.factorial : ℝ)) * (t ^ p') ^ j) =o[𝓝[>] 0]
            fun t : ℝ ↦ t ^ N := by
          refine ((hg_o1.trans h_pow_o).add (h_pow_o.const_mul_left
            (_root_.iteratedDeriv (k + 1) g 0 / ((k + 1).factorial : ℝ)))).congr' ?_
            EventuallyEq.rfl
          filter_upwards [hG_eq] with t ht
          dsimp [Function.comp]; rw [ht, Finset.sum_range_succ]; ring
        have hG_o := (taylor_o_of_cd G N (hGP.analyticAt.contDiffAt.of_le le_top)).mono
          (nhdsWithin_le_nhds (s := Ioi 0))
        let cG (n : ℕ) : ℝ := _root_.iteratedDeriv n G 0 / (n.factorial : ℝ)
        let cg (j : ℕ) : ℝ := _root_.iteratedDeriv j g 0 / (j.factorial : ℝ)
        have hsum_eq : ∀ t : ℝ,
            (∑ j ∈ Finset.range (k + 1), cg j * (t ^ p') ^ j) -
              (∑ n ∈ Finset.range (N + 1), cG n * t ^ n) =
              ((if p' ∣ N then cg k else 0) - cG N) * t ^ N := fun t ↦ by
          have hih_sum : ∑ n ∈ Finset.range N, cG n * t ^ n =
              ∑ n ∈ Finset.range N, (if p' ∣ n then cg (n / p') else 0) * t ^ n :=
            Finset.sum_congr rfl fun n hn ↦ by dsimp [cG, cg]; rw [ih n (Finset.mem_range.mp hn)]
          have hbij : ∑ n ∈ Finset.range (N + 1), (if p' ∣ n then cg (n / p') * t ^ n else 0) =
              ∑ j ∈ Finset.range (k + 1), cg j * (t ^ p') ^ j := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun n _ ↦ n / p') ?_ ?_ ?_ ?_
            · intro n hn
              simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hn ⊢
              exact Nat.div_le_div_right hn.1
            · intro n₁ hn₁ n₂ hn₂ hdiv
              simp only [Finset.mem_filter] at hn₁ hn₂
              rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, hdiv]
            · intro j hj
              refine ⟨p' * j, ?_, Nat.mul_div_right j hp'⟩
              simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hj ⊢
              exact ⟨(Nat.mul_le_mul_left p' hj).trans hk_le, dvd_mul_right p' j⟩
            · intro n hn
              obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hn).2
              rw [Nat.mul_div_right j hp', pow_mul]
          rw [← hbij, Finset.sum_range_succ, Finset.sum_range_succ, hih_sum]
          simp only [ite_mul, zero_mul, k]; split_ifs <;> ring
        have hlim_zero : (fun t : ℝ ↦ ((if p' ∣ N then cg k else 0) - cG N) * t ^ N) =o[𝓝[>] 0]
            fun t : ℝ ↦ t ^ N :=
          (hG_o.sub hg_o).congr' (Eventually.of_forall fun t ↦ by dsimp; rw [← hsum_eq t]; ring)
            EventuallyEq.rfl
        rw [Asymptotics.isLittleO_iff_tendsto' (by
          filter_upwards [self_mem_nhdsWithin] with t ht htn
          exact absurd htn (pow_ne_zero N (ne_of_gt ht)))] at hlim_zero
        have hconst : Tendsto (fun _ : ℝ ↦ (if p' ∣ N then cg k else 0) - cG N) (𝓝[>] 0) (𝓝 0) :=
          hlim_zero.congr' (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            rw [mul_div_cancel_right₀ _ (pow_ne_zero N (ne_of_gt ht))])
        exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)).symm
    let cQ : ℕ → ℝ := fun j ↦ _root_.iteratedDeriv j g 0 / (j.factorial : ℝ)
    let Q : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ cQ
    have hPn1 : ∀ n : ℕ, P n (fun _ ↦ 1) = _root_.iteratedDeriv n G 0 / (n.factorial : ℝ) := by
      intro n
      have hsum := hGP.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ ↦ (1 : ℝ))
      rw [← iteratedDeriv_eq_iteratedFDeriv, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
      rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    have hP_norm : ∀ n : ℕ, ‖P n‖ = |_root_.iteratedDeriv n G 0 / (n.factorial : ℝ)| := fun n ↦ by
      rw [← hPn1 n]
      refine le_antisymm (ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v ↦ ?_) ?_
      · have hv : P n v = (∏ i : Fin n, v i) * P n (fun _ ↦ 1) := by
          conv_lhs => rw [show v = fun i ↦ v i • (1 : ℝ) from funext fun _ ↦ by simp]
          rw [(P n).map_smul_univ]; simp [smul_eq_mul]
        rw [hv, Real.norm_eq_abs, abs_mul, mul_comm, Finset.abs_prod]; rfl
      · have h := (P n).le_opNorm (fun _ : Fin n ↦ (1 : ℝ))
        rwa [Real.norm_eq_abs, Finset.prod_eq_one (fun _ _ ↦ norm_one), mul_one] at h
    have hQ_rad : 0 < Q.radius := by
      obtain ⟨r', hr'0, hr'P⟩ := hex_nnreal (hGP.r_pos.trans_le hGP.r_le)
      have hQ_sum : Summable fun j : ℕ ↦ ‖Q j‖ * ((r' ^ p' : NNReal) : ℝ) ^ j := by
        have hcomp : Summable fun j : ℕ ↦ ‖P (p' * j)‖ * (r' : ℝ) ^ (p' * j) :=
          (P.summable_norm_mul_pow hr'P).comp_injective fun _ _ h ↦ Nat.mul_left_cancel hp' h
        refine hcomp.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (by positivity)) fun j ↦ ?_
        have hPnorm : ‖P (p' * j)‖ = |cQ j| := by
          rw [hP_norm, hcoeff (p' * j),
            ite_eq_left_iff.mpr (fun hnot ↦ absurd (dvd_mul_right p' j) hnot),
            Nat.mul_div_right j hp']
        rw [show ‖Q j‖ = |cQ j| by simp [Q, Real.norm_eq_abs], hPnorm, NNReal.coe_pow, ← pow_mul]
      exact lt_of_lt_of_le (ENNReal.coe_pos.mpr (pow_pos hr'0 p'))
        (Q.le_radius_of_summable_norm hQ_sum)
    let H : ℝ → ℝ := Q.sum
    have hH_fps : HasFPowerSeriesOnBall H Q 0 Q.radius := Q.hasFPowerSeriesOnBall hQ_rad
    have hH_der : ∀ n : ℕ, _root_.iteratedDeriv n H 0 = _root_.iteratedDeriv n g 0 := fun n ↦ by
      have hsum := hH_fps.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ ↦ (1 : ℝ))
      rw [← iteratedDeriv_eq_iteratedFDeriv, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, show Q n (fun _ ↦ (1 : ℝ)) = cQ n by
          simp [Q]] at hsum
      rw [hsum, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    refine ⟨H, hH_fps.analyticAt, hH_der, ?_⟩
    have hG_eq_H : ∀ᶠ t : ℝ in 𝓝[>] 0, G t = H (t ^ p') := by
      obtain ⟨r', hr'0, hr'lt⟩ := hex_nnreal (lt_min hGP.r_pos hQ_rad)
      let r₁ : ℝ := min (r' : ℝ) (1 / 2)
      have hr₁0 : 0 < r₁ := lt_min hr'0 (by norm_num)
      have hr₁P : ENNReal.ofReal r₁ < r₀ :=
        lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp))
          (lt_of_lt_of_le hr'lt (min_le_left _ _))
      have hr₁Q : ENNReal.ofReal (r₁ ^ p') < Q.radius := by
        have hle : r₁ ^ p' ≤ (r' : ℝ) := (pow_le_of_le_one hr₁0.le
          ((min_le_right _ _).trans (by norm_num)) hp'.ne').trans (min_le_left _ _)
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle)
          (by simpa using lt_of_lt_of_le hr'lt (min_le_right _ _))
      filter_upwards [Ioo_mem_nhdsGT hr₁0] with t ht
      have ht_ball : t ∈ Metric.eball (0 : ℝ) r₀ := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_pos ht.1]
        exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hr₁0).mpr ht.2) hr₁P
      have htp_ball : t ^ p' ∈ Metric.eball (0 : ℝ) Q.radius := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (pow_pos ht.1 p')]
        exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff (pow_pos hr₁0 p')).mpr
          (pow_lt_pow_left₀ ht.2 ht.1.le hp'.ne')) hr₁Q
      have hP_term : ∀ n : ℕ, (if p' ∣ n then Q (n / p') (fun _ ↦ t ^ p') else 0) =
          P n (fun _ ↦ t) := fun n ↦ by
        have h1 : P n (fun _ ↦ t) = t ^ n * P n (fun _ ↦ 1) := by
          have hv : (fun _ : Fin n ↦ t) = fun _ ↦ t • (1 : ℝ) := funext fun _ ↦ by simp
          conv_lhs => rw [hv]
          rw [(P n).map_smul_univ]; simp [smul_eq_mul]
        rw [h1, hPn1 n, hcoeff n]
        split_ifs with hdvd
        · obtain ⟨j, rfl⟩ := hdvd; rw [Nat.mul_div_right j hp', pow_mul]; simp [Q, cQ]
        · simp
      have hG_tsum : HasSum (fun n : ℕ ↦ P n (fun _ ↦ t)) (G t) := by
        simpa using hGP.hasSum ht_ball
      have hH_tsum : HasSum (fun j : ℕ ↦ Q j (fun _ ↦ t ^ p')) (H (t ^ p')) := by
        simpa [H] using hH_fps.hasSum htp_ball
      have hH_tsum' : HasSum (fun n : ℕ ↦ if p' ∣ n then Q (n / p') (fun _ ↦ t ^ p') else 0)
          (H (t ^ p')) := by
        have hinj : Function.Injective (fun j : ℕ ↦ p' * j) := fun _ _ h ↦ Nat.mul_left_cancel hp' h
        rw [← hinj.hasSum_iff (f := fun n : ℕ ↦ if p' ∣ n then Q (n / p') (fun _ ↦ t ^ p') else 0)
          fun n hn ↦ by
            simp only [Set.mem_range, not_exists] at hn
            simp [show ¬ p' ∣ n from fun ⟨j, hj⟩ ↦ hn j hj.symm]]
        exact hH_tsum.congr_fun fun j ↦ by simp [Nat.mul_div_right _ hp']
      exact (hG_tsum.congr_fun hP_term).unique hH_tsum'
    have hgt_eq : ∀ᶠ s : ℝ in 𝓝[>] 0, g s = H s := by
      have hp_pos : (0 : ℝ) < (p' : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp')
      have hp_tend_inv : Tendsto (fun s : ℝ ↦ s ^ ((p' : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_rpow_nhdsGT_zero hp_pos)
          (eventually_nhdsWithin_of_forall fun s hs ↦ Real.rpow_pos_of_pos hs _)
      filter_upwards [hp_tend_inv.eventually hG_eq, hp_tend_inv.eventually hG_eq_H,
        self_mem_nhdsWithin] with s h1 h2 hs0
      have hpow : (s ^ ((p' : ℝ)⁻¹)) ^ p' = s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp'.ne'), Real.rpow_one]
      rw [hpow] at h1 h2
      exact h1.symm.trans h2
    change ∀ᶠ t : ℝ in 𝓝[≥] 0, g t = H t
    rw [hnhds_ge]
    exact Filter.eventually_sup.mpr
      ⟨by simp [show g 0 = H 0 by simpa using (hH_der 0).symm], hgt_eq⟩

/-- On an open set `I`, a univariate function is Nash iff it is `C^∞`
(`ContDiffOn ℝ ⊤`) and semialgebraic (`IsUnarySemialgebraicOn`). -/
theorem isUnaryNashOn_iff_contDiffOn_top {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) :
    IsUnaryNashOn f I ↔ ContDiffOn ℝ ⊤ f I ∧ IsUnarySemialgebraicOn f I := by
  constructor
  · intro hf
    exact ⟨(hf.contDiffOn ⊤).of_le le_top, hf.2⟩
  · rintro ⟨hcd, hsa⟩
    refine ⟨fun t₀ ht₀ ↦ ?_, hsa⟩
    obtain ⟨ε, hε, hIoo⟩ := Metric.isOpen_iff.mp hI t₀ ht₀
    let g : ℝ → ℝ := fun h ↦ f (t₀ + h)
    have hg_cd : ContDiffAt ℝ ⊤ g 0 := by
      have hf_cd : ContDiffAt ℝ ⊤ f t₀ := (hcd t₀ ht₀).contDiffAt (hI.mem_nhds ht₀)
      have hadd : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ t₀ + h) 0 := contDiffAt_const.add contDiffAt_id
      have hf_cd0 : ContDiffAt ℝ ⊤ f ((fun h : ℝ ↦ t₀ + h) 0) := by simpa using hf_cd
      exact hf_cd0.comp 0 hadd
    have hg_sa : IsUnarySemialgebraicOn g (Ioo (-ε) ε) := by
      have hsa' := hsa.comp_const_add t₀
      refine hsa'.mono (isSemialgebraic_fin1_Ioo (-ε) ε) fun h hh ↦ ?_
      exact hIoo (by simpa [Real.dist_eq, abs_lt] using hh)
    have hg_puis_r : Real.IsPuiseuxAtZero g :=
      hg_sa.isPuiseuxAtZero (by
        filter_upwards [Ioo_mem_nhdsGT hε] with h hh
        exact ⟨by linarith [hh.1], hh.2⟩)
    let g_neg : ℝ → ℝ := fun h ↦ g (-h)
    have hg_neg_cd : ContDiffAt ℝ ⊤ g_neg 0 := by
      have hneg : ContDiffAt ℝ ⊤ (fun h : ℝ ↦ -h) 0 := contDiffAt_id.neg
      have hg_cd0 : ContDiffAt ℝ ⊤ g ((fun h : ℝ ↦ -h) 0) := by simpa using hg_cd
      exact hg_cd0.comp 0 hneg
    have hg_neg_sa : IsUnarySemialgebraicOn g_neg (Ioo (-ε) ε) := by
      have hsa'' := hg_sa.comp_affine (-1) 0
      refine (hsa''.congr fun h _ ↦ by simp [g_neg]).mono
        (isSemialgebraic_fin1_Ioo (-ε) ε) fun h hh ↦ ?_
      simp only [mem_ofPred_eq, neg_one_mul, add_zero, mem_Ioo] at hh ⊢
      exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have hg_puis_l : Real.IsPuiseuxAtZero g_neg :=
      hg_neg_sa.isPuiseuxAtZero (by
        filter_upwards [Ioo_mem_nhdsGT hε] with h hh
        exact ⟨by linarith [hh.1], hh.2⟩)
    obtain ⟨Hr, hHr_an, hHr_der, hHr_ev⟩ :=
      analyticAt_right_of_contDiff_of_puiseux hg_cd hg_puis_r
    obtain ⟨Hl, hHl_an, hHl_der, hHl_ev⟩ :=
      analyticAt_right_of_contDiff_of_puiseux hg_neg_cd hg_puis_l
    let Hl' : ℝ → ℝ := fun h ↦ Hl (-h)
    have hHl'_an : AnalyticAt ℝ Hl' 0 :=
      hHl_an.comp_of_eq (analyticAt_neg.mpr analyticAt_id) neg_zero
    have hder_eq : ∀ n : ℕ, _root_.iteratedDeriv n Hl' 0 = _root_.iteratedDeriv n Hr 0 := by
      intro n
      have h1 : _root_.iteratedDeriv n Hl' 0 = (-1 : ℝ) ^ n * _root_.iteratedDeriv n Hl 0 := by
        simpa [Hl', smul_eq_mul] using iteratedDeriv_comp_neg n Hl 0
      have h2 : _root_.iteratedDeriv n g_neg 0 = (-1 : ℝ) ^ n * _root_.iteratedDeriv n g 0 := by
        simpa [g_neg, smul_eq_mul] using iteratedDeriv_comp_neg n g 0
      rw [h1, hHl_der n, h2, hHr_der n, ← mul_assoc, ← mul_pow]
      simp
    have heq_H : Hl' =ᶠ[𝓝 0] Hr := by
      have htop : analyticOrderAt (fun h ↦ Hl' h - Hr h) 0 = ⊤ := by
        by_contra hne
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
        have hle : ((n + 1 : ℕ) : ℕ∞) ≤
            analyticOrderAt (fun h ↦ Hl' h - Hr h) 0 := by
          have hiff := natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := n + 1)
            (hHl'_an.sub hHr_an)
          change ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (Hl' - Hr) 0
          rw [hiff]
          intro i _
          change _root_.iteratedDeriv i (fun h ↦ Hl' h - Hr h) 0 = 0
          rw [iteratedDeriv_fun_sub (hHl'_an.contDiffAt) (hHr_an.contDiffAt),
            hder_eq i, sub_self]
        rw [← hn] at hle
        exact absurd hle (by norm_cast; omega)
      have hsub := analyticOrderAt_eq_top.mp htop
      exact hsub.mono fun h hh ↦ sub_eq_zero.mp hh
    have hg_eq_Hr : g =ᶠ[𝓝 0] Hr := by
      have hleft : ∀ᶠ h : ℝ in 𝓝[≤] 0, g h = Hr h := by
        have htend_neg : Tendsto (fun h : ℝ ↦ -h) (𝓝[≤] 0) (𝓝[≥] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hcont : ContinuousAt (fun h : ℝ ↦ -h) 0 := continuous_neg.continuousAt
            simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with h hh
            exact neg_nonneg.mpr hh
        filter_upwards [htend_neg.eventually hHl_ev, heq_H.filter_mono nhdsWithin_le_nhds]
          with h h1 h2
        simpa [g_neg, Hl'] using h1.trans h2
      have hnhds : 𝓝 (0 : ℝ) = 𝓝[≤] 0 ⊔ 𝓝[≥] 0 := by
        rw [← nhdsWithin_union, Iic_union_Ici, nhdsWithin_univ]
      change ∀ᶠ h : ℝ in 𝓝 0, g h = Hr h
      rw [hnhds]
      exact Filter.eventually_sup.mpr ⟨hleft, hHr_ev⟩
    have hg_an : AnalyticAt ℝ g 0 := hHr_an.congr hg_eq_Hr.symm
    have heq_f : f =ᶠ[𝓝 t₀] fun t ↦ g (t - t₀) := Eventually.of_forall fun t ↦ by simp [g]
    exact (hg_an.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self t₀)).congr heq_f.symm

/-- **Four-way characterization of univariate Nash functions**: on an open semialgebraic subset
`I ⊆ ℝ`, a function `f : ℝ → ℝ` is Nash on `I` iff it is `C^∞` and semialgebraic on `I`, iff it is
a Nash germ at every point of `I`, iff it is real-analytic on `I` and satisfies a single nonzero
bivariate polynomial relation on `I`. -/
theorem isUnaryNashOn_tfae {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hI_sa : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ I}) :
    [ IsUnaryNashOn f I,
      ContDiffOn ℝ ⊤ f I ∧ IsUnarySemialgebraicOn f I,
      ∀ t ∈ I, IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t),
      AnalyticOnNhd ℝ f I ∧ ∃ P : Polynomial (MvPolynomial (Fin 1) ℝ), P ≠ 0 ∧
        ∀ t ∈ I, (P.map (MvPolynomial.eval (fun _ : Fin 1 ↦ t))).eval (f t) = 0 ].TFAE := by
  tfae_have 1 ↔ 2 := isUnaryNashOn_iff_contDiffOn_top hI
  tfae_have 1 ↔ 3 := isUnaryNashOn_iff_forall_isNashAt hI hI_sa
  tfae_have 1 → 4 := by
    intro hf
    refine ⟨hf.1, ?_⟩
    obtain ⟨P, hP0, hPrel⟩ := hf.2.exists_ne_zero_polynomial_relation
    exact ⟨P, hP0, fun t ht ↦ hPrel (fun _ ↦ t) ht⟩
  tfae_have 4 → 3 := by
    rintro ⟨han, P, hP0, hPrel⟩ t ht
    refine isNashAt_iff.mpr ⟨?_, P, hP0, ?_⟩
    · let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      exact (han t ht).comp_of_eq (proj0.analyticAt (fun _ ↦ t)) rfl
    · filter_upwards [(hI.preimage (continuous_apply 0)).mem_nhds ht] with x hx
      have hconst : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ congrArg x (Subsingleton.elim 0 i)
      simpa [hconst] using hPrel (x 0) hx
  tfae_finish

private lemma abs_iteratedDeriv_sin_le_one (r : ℕ) (t : ℝ) :
    |_root_.iteratedDeriv r Real.sin t| ≤ 1 := by
  have h4 : ∀ n : ℕ, _root_.iteratedDeriv n Real.sin = Real.sin ∨
      _root_.iteratedDeriv n Real.sin = Real.cos ∨
      _root_.iteratedDeriv n Real.sin = (fun x ↦ -Real.sin x) ∨
      _root_.iteratedDeriv n Real.sin = (fun x ↦ -Real.cos x) := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [iteratedDeriv_succ]
      rcases ih with h | h | h | h
      · exact Or.inr (Or.inl (by rw [h]; exact Real.deriv_sin))
      · exact Or.inr (Or.inr (Or.inl (by rw [h]; ext x; exact Real.deriv_cos)))
      · exact Or.inr (Or.inr (Or.inr (by rw [h]; ext x; exact (Real.hasDerivAt_sin x).neg.deriv)))
      · exact Or.inl (by rw [h]; ext x; simp)
  rcases h4 r with h | h | h | h <;> rw [h]
  · exact Real.abs_sin_le_one t
  · exact Real.abs_cos_le_one t
  · simpa using Real.abs_sin_le_one t
  · simpa using Real.abs_cos_le_one t

/-- Separation witness: `Real.sin` belongs to `IsWeightedContDiffRight m 0` for every `m : ℕ`,
but does not belong to `IsWeightedNashRight m 0`. -/
theorem isWeightedContDiffRight_sin_not_isWeightedNashRight (m : ℕ) :
    IsWeightedContDiffRight m 0 Real.sin ∧ ¬ IsWeightedNashRight m 0 Real.sin := by
  refine ⟨⟨1, one_pos, Real.contDiff_sin.contDiffOn, 1, fun r _ t ht ↦ ?_⟩, ?_⟩
  · have hpow : 1 ≤ t ^ ((0 : ℝ) - (r : ℝ)) := by
      have hle : t ^ (0 : ℝ) ≤ t ^ ((0 : ℝ) - (r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith [Nat.cast_nonneg (α := ℝ) r])
      simpa using hle
    calc |_root_.iteratedDeriv r Real.sin t| ≤ 1 := abs_iteratedDeriv_sin_le_one r t
      _ ≤ 1 * t ^ ((0 : ℝ) - (r : ℝ)) := by linarith
  · rintro ⟨⟨ε, hε, hsin_nash⟩, _⟩
    obtain ⟨P, hP0, hPrel⟩ := hsin_nash.2.exists_ne_zero_polynomial_relation
    let F : ℝ → ℝ := fun t ↦ (P.map (MvPolynomial.eval (fun _ : Fin 1 ↦ t))).eval (Real.sin t)
    have hmv_an : ∀ q : MvPolynomial (Fin 1) ℝ,
        AnalyticOnNhd ℝ (fun t : ℝ ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ t) q) univ := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simpa using (analyticOnNhd_const (v := a))
      | add p q hp hq =>
        intro t ht
        simpa only [MvPolynomial.eval_add] using (hp t ht).fun_add (hq t ht)
      | mul_X p i hp =>
        intro t ht
        have hid : AnalyticAt ℝ (fun x : ℝ ↦ x) t := analyticAt_id
        simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using (hp t ht).fun_mul hid
    have hF_an : AnalyticOnNhd ℝ F univ := by
      have hF_eq : F = fun t ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
          MvPolynomial.eval (fun _ : Fin 1 ↦ t) (P.coeff i) * Real.sin t ^ i := funext fun t ↦ by
        simp [F, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      rw [hF_eq]
      intro t ht
      exact Finset.analyticAt_fun_sum _ fun i _ ↦
        (hmv_an (P.coeff i) t ht).fun_mul (Real.analyticAt_sin.fun_pow i)
    have hF_zero : EqOn F 0 univ :=
      hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _)
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨half_pos hε, half_lt_self hε⟩)
          fun t ht ↦ hPrel (fun _ ↦ t) ht)
    have huniv_sa : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ (univ : Set ℝ)} := by
      simp
    have htfae : IsUnaryNashOn Real.sin univ ↔
        AnalyticOnNhd ℝ Real.sin univ ∧ ∃ Q : Polynomial (MvPolynomial (Fin 1) ℝ), Q ≠ 0 ∧
          ∀ t ∈ (univ : Set ℝ),
            (Q.map (MvPolynomial.eval (fun _ : Fin 1 ↦ t))).eval (Real.sin t) = 0 :=
      (isUnaryNashOn_tfae isOpen_univ huniv_sa).out 1 4
    have hsin_univ : IsUnaryNashOn Real.sin univ :=
      htfae.mpr ⟨fun _ _ ↦ Real.analyticAt_sin, P, hP0, fun t _ ↦ hF_zero (mem_univ t)⟩
    exact analyticOnNhd_sin_not_isUnarySemialgebraic.2 hsin_univ.2

/-! ### 2. Semialgebraic `C^k` Cutoff Construction -/

private lemma contDiff_piecewise_zero_right {f : ℝ → ℝ} {k : ℕ} (hf_an : AnalyticOnNhd ℝ f univ)
    (hf0 : ∀ j ≤ k, _root_.iteratedDeriv j f 0 = 0) :
    ContDiffOn ℝ k (fun t : ℝ ↦ if 0 < t then f t else 0) (Iio 1) := by
  have h1 : ContDiffOn ℝ k (fun t : ℝ ↦ if 0 < t then f t else 0) (Ioo (-1) 1) := by
    refine (contDiffOn_Ioo_zero_extension_of_tendsto_zero one_pos k
      ((hf_an.contDiffOn uniqueDiffOn_univ).mono (subset_univ _)) fun j hj ↦ ?_).1
    have hcont : ContinuousAt (_root_.iteratedDeriv j f) 0 :=
      continuousAt_iteratedDeriv_of_contDiffAt ((hf_an 0 (mem_univ 0)).contDiffAt.of_le le_top)
    simpa [hf0 j hj] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : ContDiffOn ℝ k (fun t : ℝ ↦ if 0 < t then f t else 0) (Iio 0) :=
    (contDiffOn_const (c := (0 : ℝ))).congr fun t ht ↦ by simp [not_lt.mpr (mem_Iio.mp ht).le]
  intro t ht
  by_cases ht0 : t < 0
  · exact ((h2 t ht0).contDiffAt (isOpen_Iio.mem_nhds ht0)).contDiffWithinAt
  · exact ((h1 t ⟨by linarith, ht⟩).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, ht⟩)).contDiffWithinAt

private lemma iteratedDeriv_const_zero_of_pos {r : ℕ} (hr : 1 ≤ r) (c t : ℝ) :
    _root_.iteratedDeriv r (fun _ : ℝ ↦ c) t = 0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [iteratedDeriv_succ']
  simp [deriv_const']

private lemma iteratedDeriv_eq_zero_of_eq_const_Iio {f : ℝ → ℝ} {k r : ℕ} {a c : ℝ}
    (hcd : ContDiff ℝ k f) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hconst : ∀ t < a, f t = c) :
    _root_.iteratedDeriv r f a = 0 := by
  have hcont := hcd.continuous_iteratedDeriv r (by exact_mod_cast hrk)
  refine tendsto_nhds_unique ((hcont.tendsto a).mono_left (nhdsWithin_le_nhds (s := Iio a)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < a)
  have hev : f =ᶠ[𝓝 t] fun _ ↦ c :=
    Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht) fun s hs ↦ hconst s hs
  rw [(hev.iteratedDeriv r).self_of_nhds, iteratedDeriv_const_zero_of_pos hr1]

private lemma iteratedDeriv_eq_zero_of_eq_const_Ioi {f : ℝ → ℝ} {k r : ℕ} {b c : ℝ}
    (hcd : ContDiff ℝ k f) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hconst : ∀ t > b, f t = c) :
    _root_.iteratedDeriv r f b = 0 := by
  have hcont := hcd.continuous_iteratedDeriv r (by exact_mod_cast hrk)
  refine tendsto_nhds_unique ((hcont.tendsto b).mono_left (nhdsWithin_le_nhds (s := Ioi b)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : b < t)
  have hev : f =ᶠ[𝓝 t] fun _ ↦ c :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hconst s hs
  rw [(hev.iteratedDeriv r).self_of_nhds, iteratedDeriv_const_zero_of_pos hr1]

private lemma iteratedDeriv_pow_mul_zero {k j : ℕ} (hj : j < k) {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ j g 0) :
    _root_.iteratedDeriv j (fun t : ℝ ↦ t ^ k * g t) 0 = 0 := by
  rw [iteratedDeriv_fun_mul (f := fun t : ℝ ↦ t ^ k) (g := g) (contDiffAt_id.pow k) hg]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_lt : m < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hj
  have hzero : _root_.iteratedDeriv m (fun t : ℝ ↦ t ^ k) 0 = 0 := by
    rw [iteratedDeriv_fun_pow_zero]; simp [hm_lt.ne]
  simp [hzero]

/-- **Existence of a semialgebraic `C^k` cutoff function**: for every `k : ℕ`, there exists a
globally semialgebraic function `ψ : ℝ → ℝ` which is `C^k` on all of `ℝ`, equals `0` on `(-∞, 0]`,
equals `1` on `[1, ∞)`, satisfies `0 ≤ ψ t ≤ 1`, is strictly increasing on `[0, 1]`, and has
vanishing derivatives of orders `1 ≤ r ≤ k` at `0` and `1`. -/
theorem exists_semialgebraic_contDiff_cutoff (k : ℕ) :
    ∃ ψ : ℝ → ℝ, IsUnarySemialgebraic ψ ∧ ContDiff ℝ k ψ ∧
      (∀ t ≤ 0, ψ t = 0) ∧ (∀ t ≥ 1, ψ t = 1) ∧ (∀ t : ℝ, ψ t ∈ Icc 0 1) ∧
      StrictMonoOn ψ (Icc 0 1) ∧
      (∀ r, 1 ≤ r → r ≤ k → _root_.iteratedDeriv r ψ 0 = 0 ∧ _root_.iteratedDeriv r ψ 1 = 0) := by
  let Q : ℝ[X] := ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) / ((k + j + 1 : ℕ) : ℝ)) *
      Polynomial.X ^ (k + j + 1)
  have hQ0 : Q.eval 0 = 0 := by
    dsimp [Q]; rw [← Polynomial.coe_aeval_eq_eval, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by simp
  have hQ_deriv : Q.derivative = Polynomial.X ^ k * (1 - Polynomial.X) ^ k := by
    have hbinom : (1 - Polynomial.X : ℝ[X]) ^ k = ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * Polynomial.X ^ j := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_pow, one_pow, mul_one, mul_assoc, mul_comm (Polynomial.X ^ j), ← mul_assoc]
      congr 1
      simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_eq_natCast,
        Polynomial.C_1]
    rw [hbinom, Finset.mul_sum]
    simp only [Q, Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : ((k + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc (Polynomial.C _), ← Polynomial.C_mul, show k + j + 1 - 1 = k + j by omega,
      pow_add, div_mul_cancel₀ _ hne]
    ring
  have hQ1_pos : 0 < Q.eval 1 := by
    have hftc : (∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ k) = Q.eval 1 - Q.eval 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Q.eval t)
        (fun t _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 1)
      have hd := Q.hasDerivAt t
      rw [hQ_deriv] at hd
      simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X] using hd
    rw [hQ0, sub_zero] at hftc; rw [← hftc]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (fun t ht ↦ mul_pos (pow_pos ht.1 k) (pow_pos (sub_pos.mpr ht.2) k)) zero_lt_one
  let S : ℝ[X] := Polynomial.C ((Q.eval 1)⁻¹) * Q
  have hS0 : S.eval 0 = 0 := by simp [S, hQ0]
  have hS1 : S.eval 1 = 1 := by simp [S, inv_mul_cancel₀ hQ1_pos.ne']
  have hS_deriv : S.derivative = Polynomial.C ((Q.eval 1)⁻¹) * Polynomial.X ^ k *
      (1 - Polynomial.X) ^ k := by simp [S, hQ_deriv, mul_assoc]
  let ψ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else if t < 1 then S.eval t else 1
  have hψ_sa : IsUnarySemialgebraic ψ := by
    have h1 : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ Iic (0 : ℝ)} := by
      simpa using isSemialgebraic_eval_le (MvPolynomial.X 0) (MvPolynomial.C (0 : ℝ))
    have h3 : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ Ici (1 : ℝ)} := by
      simpa using isSemialgebraic_eval_le (MvPolynomial.C (1 : ℝ)) (MvPolynomial.X 0)
    have hp1 : IsUnarySemialgebraicOn ψ (Iic 0) :=
      (isUnarySemialgebraicOn_const 0 h1).congr fun t ht ↦ by simp [ψ, mem_Iic.mp ht]
    have hp2 : IsUnarySemialgebraicOn ψ (Ioo 0 1) :=
      (isUnarySemialgebraicOn_polynomial_eval S (isSemialgebraic_fin1_Ioo 0 1)).congr fun t ht ↦ by
        simp [ψ, not_le.mpr ht.1, ht.2]
    have hp3 : IsUnarySemialgebraicOn ψ (Ici 1) :=
      (isUnarySemialgebraicOn_const 1 h3).congr fun t ht ↦ by
        simp [ψ, (by linarith [mem_Ici.mp ht] : ¬ t ≤ 0), not_lt.mpr ht]
    refine isUnarySemialgebraic_iff.mpr (isSemialgebraicOn_def.mpr ⟨by simp, ?_⟩)
    have heq_gr : Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
        {x : Fin 1 → ℝ | x 0 ∈ univ}.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ ψ (x 0)) =
        (Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
          {x : Fin 1 → ℝ | x 0 ∈ Iic 0}.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ ψ (x 0))) ∪
        (Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
          {x : Fin 1 → ℝ | x 0 ∈ Ioo 0 1}.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ ψ (x 0))) ∪
        (Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
          {x : Fin 1 → ℝ | x 0 ∈ Ici 1}.graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ ψ (x 0))) := by
      ext z
      simp only [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn, mem_union, mem_univ,
        mem_Iic, mem_Ioo, mem_Ici]
      constructor
      · intro ⟨_, h⟩
        by_cases h0 : (z ∘ Sum.inl) 0 ≤ 0
        · exact Or.inl (Or.inl ⟨h0, h⟩)
        · by_cases h1' : (z ∘ Sum.inl) 0 < 1
          · exact Or.inl (Or.inr ⟨⟨lt_of_not_ge h0, h1'⟩, h⟩)
          · exact Or.inr ⟨le_of_not_gt h1', h⟩
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact ⟨trivial, h⟩
    rw [heq_gr]
    exact (hp1.graph.union hp2.graph).union hp3.graph
  have hψ_cd : ContDiff ℝ k ψ := by
    have hR_an : ∀ R : ℝ[X], AnalyticOnNhd ℝ (fun t ↦ R.eval t) univ :=
      fun R ↦ AnalyticOnNhd.eval_polynomial R
    have hS_an : AnalyticOnNhd ℝ (fun t ↦ S.eval t) univ := hR_an S
    have hpoly_deriv_zero : ∀ j ≤ k, _root_.iteratedDeriv j (fun t ↦ S.eval t) 0 = 0 := by
      intro j hj
      rcases eq_or_ne j 0 with rfl | hj0
      · simpa using hS0
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ S.derivative := by
          rw [hS_deriv]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        rw [iteratedDeriv_succ', show _root_.deriv (fun t ↦ S.eval t) =
          fun t : ℝ ↦ t ^ k * R.eval t from funext fun t ↦ by
            rw [S.deriv, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]]
        exact iteratedDeriv_pow_mul_zero (by omega) (hR_an R 0 (mem_univ 0)).contDiffAt
    have hpoly_deriv_one : ∀ j ≤ k, _root_.iteratedDeriv j (fun t ↦ 1 - S.eval (1 - t)) 0 = 0 := by
      intro j hj
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [hS1]
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        obtain ⟨R, hR⟩ : (1 - Polynomial.X) ^ k ∣ S.derivative := by
          rw [hS_deriv]; exact dvd_mul_left _ _
        have hev_d : _root_.deriv (fun t ↦ 1 - S.eval (1 - t)) =
            fun t : ℝ ↦ t ^ k * R.eval (1 - t) := funext fun t ↦ by
          have hd : HasDerivAt (fun t : ℝ ↦ 1 - S.eval (1 - t)) (S.derivative.eval (1 - t)) t := by
            simpa using ((S.hasDerivAt (1 - t)).comp t
              ((hasDerivAt_const t 1).sub (hasDerivAt_id t))).const_sub 1
          rw [hd.deriv, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_one, Polynomial.eval_X]; simp
        rw [iteratedDeriv_succ', hev_d]
        exact iteratedDeriv_pow_mul_zero (by omega)
          ((hR_an R 1 (mem_univ 1)).comp_of_eq (analyticAt_const.sub analyticAt_id)
            (by simp)).contDiffAt
    have hψ_Iio1 : ContDiffOn ℝ k ψ (Iio 1) := by
      refine (contDiff_piecewise_zero_right hS_an hpoly_deriv_zero).congr fun t ht ↦ ?_
      by_cases h0 : t ≤ 0
      · simp [ψ, h0, not_lt.mpr h0]
      · simp [ψ, h0, not_le.mp h0, mem_Iio.mp ht]
    have hψ_Ioi0 : ContDiffOn ℝ k ψ (Ioi 0) := by
      have h1S_an : AnalyticOnNhd ℝ (fun t ↦ 1 - S.eval (1 - t)) univ := fun t _ ↦
        analyticAt_const.sub ((hS_an (1 - t) (mem_univ _)).comp_of_eq
          (analyticAt_const.sub analyticAt_id) rfl)
      have hc := contDiff_piecewise_zero_right h1S_an hpoly_deriv_one
      have hcomp : ContDiffOn ℝ k
          (fun t : ℝ ↦ 1 - ((fun u : ℝ ↦ if 0 < u then 1 - S.eval (1 - u) else 0) ∘
            (fun t : ℝ ↦ 1 - t)) t) (Ioi 0) :=
        contDiffOn_const.sub (hc.comp (contDiff_const.sub contDiff_id).contDiffOn
          fun t ht ↦ mem_Iio.mpr (by linarith [mem_Ioi.mp ht]))
      refine hcomp.congr fun t ht ↦ ?_
      have hnot0 : ¬ t ≤ 0 := not_le.mpr ht
      simp only [Function.comp_apply]
      by_cases h1 : t < 1
      · simp [ψ, hnot0, h1, sub_pos.mpr h1]
      · simp [ψ, hnot0, h1, (by linarith : ¬ 0 < 1 - t)]
    refine contDiff_of_contDiffOn_union_of_isOpen hψ_Iio1 hψ_Ioi0 ?_ isOpen_Iio isOpen_Ioi
    ext t; simp only [mem_union, mem_Iio, mem_Ioi, mem_univ, iff_true]
    exact lt_or_ge t 1 |>.imp id fun h ↦ zero_lt_one.trans_le h
  have hψ0 : ∀ t ≤ 0, ψ t = 0 := fun t ht ↦ by simp [ψ, ht]
  have hψ1 : ∀ t ≥ 1, ψ t = 1 := fun t ht ↦ by
    simp [ψ, (by linarith : ¬ t ≤ 0), not_lt.mpr ht]
  have hS_strict : StrictMonoOn (fun s ↦ S.eval s) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) S.continuous.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [Polynomial.deriv, hS_deriv]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
    exact mul_pos (mul_pos (inv_pos.mpr hQ1_pos) (pow_pos hs.1 k))
      (pow_pos (sub_pos.mpr hs.2) k)
  have hψ_eq_S : EqOn ψ (fun s ↦ S.eval s) (Icc 0 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [ψ, hS0]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp [ψ, not_le.mpr ht0, hS1]
      · simp [ψ, not_le.mpr ht0, ht1]
  have hψ_strict : StrictMonoOn ψ (Icc 0 1) := fun x hx y hy hxy ↦ by
    rw [hψ_eq_S hx, hψ_eq_S hy]; exact hS_strict hx hy hxy
  refine ⟨ψ, hψ_sa, hψ_cd, hψ0, hψ1, fun t ↦ ?_, hψ_strict, fun r hr1 hrk ↦ ⟨?_, ?_⟩⟩
  · by_cases h0 : t ≤ 0
    · simp [ψ, h0]
    · by_cases h1 : t < 1
      · have ht : t ∈ Icc (0 : ℝ) 1 := ⟨(not_le.mp h0).le, h1.le⟩
        exact ⟨hψ0 0 le_rfl ▸ hψ_strict.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1,
          hψ1 1 le_rfl ▸ hψ_strict.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2⟩
      · simp [ψ, h0, h1]
  · exact iteratedDeriv_eq_zero_of_eq_const_Iio hψ_cd hr1 hrk fun t ht ↦ hψ0 t ht.le
  · exact iteratedDeriv_eq_zero_of_eq_const_Ioi hψ_cd hr1 hrk fun t ht ↦ hψ1 t ht.le

/-- **Affine-scaled semialgebraic `C^k` cutoff on `[a, b]`**: for every `k : ℕ` and `a < b`,
there exists a globally semialgebraic `C^k` function `χ : ℝ → ℝ` with values in `[0, 1]`, equal
to `1` on `(-∞, a]` and `0` on `[b, +∞)`, strictly decreasing on `[a, b]`, and with vanishing
derivatives of orders `1 ≤ r ≤ k` at `a` and `b`. -/
theorem exists_semialgebraic_contDiff_cutoff_Icc (k : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ χ : ℝ → ℝ, IsUnarySemialgebraic χ ∧ ContDiff ℝ k χ ∧
      (∀ t ≤ a, χ t = 1) ∧ (∀ t ≥ b, χ t = 0) ∧ (∀ t : ℝ, χ t ∈ Icc 0 1) ∧
      StrictAntiOn χ (Icc a b) ∧
      (∀ r, 1 ≤ r → r ≤ k → _root_.iteratedDeriv r χ a = 0 ∧ _root_.iteratedDeriv r χ b = 0) := by
  obtain ⟨ψ, hψ_sa, hψ_cd, hψ0, hψ1, hψIcc, hψ_strict, _⟩ := exists_semialgebraic_contDiff_cutoff k
  have hba : 0 < b - a := sub_pos.mpr hab
  let c : ℝ := (b - a)⁻¹
  let d : ℝ := -a * (b - a)⁻¹
  let χ : ℝ → ℝ := fun t ↦ 1 - ψ (c * t + d)
  have hlin : ∀ t : ℝ, c * t + d = (t - a) / (b - a) := fun t ↦ by dsimp [c, d]; ring
  have hχ_cd : ContDiff ℝ k χ :=
    contDiff_const.sub (hψ_cd.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hχa : ∀ t ≤ a, χ t = 1 := fun t ht ↦ by
    have hle : c * t + d ≤ 0 := by
      rw [hlin t]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hba.le
    simp [χ, hψ0 _ hle]
  have hχb : ∀ t ≥ b, χ t = 0 := fun t ht ↦ by
    have hge : 1 ≤ c * t + d := by rw [hlin t, one_le_div hba]; linarith
    simp [χ, hψ1 _ hge]
  refine ⟨χ, (isUnarySemialgebraic_const 1).sub (hψ_sa.comp_affine c d), hχ_cd, hχa, hχb,
    fun t ↦ ?_, fun x hx y hy hxy ↦ ?_, fun r hr1 hrk ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨h0, h1⟩ := hψIcc (c * t + d)
    exact ⟨by dsimp [χ]; linarith, by dsimp [χ]; linarith⟩
  · have hx' : c * x + d ∈ Icc (0 : ℝ) 1 := by
      rw [hlin x]; exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le,
        (div_le_one hba).mpr (by linarith [hx.2])⟩
    have hy' : c * y + d ∈ Icc (0 : ℝ) 1 := by
      rw [hlin y]; exact ⟨div_nonneg (sub_nonneg.mpr hy.1) hba.le,
        (div_le_one hba).mpr (by linarith [hy.2])⟩
    have hlt : c * x + d < c * y + d := by
      rw [hlin x, hlin y]; exact div_lt_div_of_pos_right (by linarith) hba
    have hψ_lt := hψ_strict hx' hy' hlt
    dsimp [χ]; linarith
  · exact iteratedDeriv_eq_zero_of_eq_const_Iio hχ_cd hr1 hrk fun t ht ↦ hχa t ht.le
  · exact iteratedDeriv_eq_zero_of_eq_const_Ioi hχ_cd hr1 hrk fun t ht ↦ hχb t ht.le

end TauCeti
