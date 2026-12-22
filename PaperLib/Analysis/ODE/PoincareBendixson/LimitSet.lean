module

public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Two-Sided Autonomous ODEs, ω-Limit Set Invariance, and Planar Source Repulsion

Foundational limit-set infrastructure for planar Poincaré–Bendixson theory in
`namespace PaperLib.ODE`:

1. **Two-sided autonomous ODE solutions**: `PaperLib.ODE.IsTwoSidedODESol` for curves `η : ℝ → E`
   solving `η'(t) = v(η(t))` in `Ω` for all `t ∈ ℝ`, with `_def`/`_iff`, `.apply_zero`,
   `.mem_domain`, `.hasDerivAt`, `.continuous`, `.mono_domain`, `.shift`, `.neg` (time reversal for
   `-v`), `.to_isGlobalForwardODESol`, global two-sided uniqueness
   `PaperLib.ODE.eqOn_univ_of_isTwoSidedODESol`, periodicity-versus-injectivity dichotomies
   `PaperLib.ODE.periodic_of_eq_of_isTwoSidedODESol`,
   `PaperLib.ODE.periodic_or_injective_of_isTwoSidedODESol`,
   `PaperLib.ODE.injective_or_periodic_of_isTwoSidedODESol`,
   `PaperLib.ODE.periodic_extension_of_isGlobalForwardODESol_eq`, and
   `PaperLib.ODE.periodic_or_injOn_Ici_of_isGlobalForwardODESol`.
2. **Arzelà–Ascoli two-sided ω-limit invariance**:
   `PaperLib.ODE.exists_isTwoSidedODESol_omegaLimitSet` extracts a two-sided solution of `F` in `K`
   through any `p ∈ ODE.omegaLimitSet γ` whose full orbit stays in `ODE.omegaLimitSet γ`, together
   with the precompact topology-and-invariance summary
   `PaperLib.ODE.omegaLimitSet_isCompact_isConnected_invariant`.
3. **Planar unstable source repulsion from ω-limit sets**:
   `PaperLib.ODE.not_mem_omegaLimitSet_of_hasFDerivAt_neg_hurwitz` uses the quadratic Lyapunov
   matrix `ODE.planarHurwitzLyapunov (-M)` and barrier exit comparison to exclude any unstable
   source equilibrium (`(-M).trace < 0`, `0 < (-M).det`) from `ODE.omegaLimitSet γ` when
   `γ 0 ≠ x₀`.
4. **Private active and sharpness witnesses**: periodic unit-circle limit set and unstable planar
   source versus stable sink and saddle counterexamples.

## Main declarations

* `PaperLib.ODE.IsTwoSidedODESol`, `PaperLib.ODE.isTwoSidedODESol_def`,
  `PaperLib.ODE.isTwoSidedODESol_iff`, `PaperLib.ODE.eqOn_univ_of_isTwoSidedODESol`,
  `PaperLib.ODE.periodic_of_eq_of_isTwoSidedODESol`,
  `PaperLib.ODE.periodic_or_injective_of_isTwoSidedODESol`,
  `PaperLib.ODE.injective_or_periodic_of_isTwoSidedODESol`,
  `PaperLib.ODE.periodic_extension_of_isGlobalForwardODESol_eq`,
  `PaperLib.ODE.periodic_or_injOn_Ici_of_isGlobalForwardODESol`.
* `PaperLib.ODE.exists_isTwoSidedODESol_omegaLimitSet`,
  `PaperLib.ODE.omegaLimitSet_isCompact_isConnected_invariant`.
* `PaperLib.ODE.not_mem_omegaLimitSet_of_hasFDerivAt_neg_hurwitz`.

## References

* Lichen Wang, Yuyuan Liu, Ruqiang Guo, Liang Zhang, Linjie Liu, et al., *The paradigm of
  tax-reward and tax-punishment strategies in the advancement of public resource management
  dynamics*, arXiv:2404.00601 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Matrix Metric Set
open scoped NNReal Topology

namespace PaperLib.ODE

open _root_.ODE

/-! ## 1. Two-Sided Autonomous ODE Solutions -/

section TwoSidedSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `η : ℝ → E` is a **two-sided autonomous ODE solution** of $\dot{x} = v(x)$ in `Ω`
with initial value `x₀` if `η 0 = x₀`, `η t ∈ Ω`, and `HasDerivAt η (v (η t)) t` for all
`t : ℝ`. -/
@[expose] def IsTwoSidedODESol (v : E → E) (Ω : Set E) (x₀ : E) (η : ℝ → E) : Prop :=
  η 0 = x₀ ∧ (∀ t : ℝ, η t ∈ Ω) ∧ ∀ t : ℝ, HasDerivAt η (v (η t)) t

/-- Defining equality for `PaperLib.ODE.IsTwoSidedODESol`. -/
theorem isTwoSidedODESol_def (v : E → E) (Ω : Set E) (x₀ : E) (η : ℝ → E) :
    IsTwoSidedODESol v Ω x₀ η =
      (η 0 = x₀ ∧ (∀ t : ℝ, η t ∈ Ω) ∧ ∀ t : ℝ, HasDerivAt η (v (η t)) t) := rfl

/-- Characterization of `PaperLib.ODE.IsTwoSidedODESol`. -/
@[grind =]
theorem isTwoSidedODESol_iff {v : E → E} {Ω : Set E} {x₀ : E} {η : ℝ → E} :
    IsTwoSidedODESol v Ω x₀ η ↔
      η 0 = x₀ ∧ (∀ t : ℝ, η t ∈ Ω) ∧ ∀ t : ℝ, HasDerivAt η (v (η t)) t := Iff.rfl

variable {v : E → E} {Ω Ω' : Set E} {x₀ : E} {η : ℝ → E}

namespace IsTwoSidedODESol

/-- Initial condition `η 0 = x₀` for a two-sided autonomous ODE solution. -/
theorem apply_zero (hη : IsTwoSidedODESol v Ω x₀ η) : η 0 = x₀ := hη.1

/-- Domain membership `η t ∈ Ω` for every `t : ℝ`. -/
theorem mem_domain (hη : IsTwoSidedODESol v Ω x₀ η) (t : ℝ) : η t ∈ Ω := hη.2.1 t

/-- Differential equation `HasDerivAt η (v (η t)) t` for every `t : ℝ`. -/
theorem hasDerivAt (hη : IsTwoSidedODESol v Ω x₀ η) (t : ℝ) :
    HasDerivAt η (v (η t)) t := hη.2.2 t

/-- Every two-sided autonomous ODE solution is continuous on `ℝ`. -/
theorem continuous (hη : IsTwoSidedODESol v Ω x₀ η) : Continuous η :=
  continuous_iff_continuousAt.mpr fun t ↦ (hη.hasDerivAt t).continuousAt

/-- Domain monotonicity for two-sided autonomous ODE solutions. -/
theorem mono_domain (hη : IsTwoSidedODESol v Ω x₀ η) (hsub : Ω ⊆ Ω') :
    IsTwoSidedODESol v Ω' x₀ η :=
  ⟨hη.apply_zero, fun t ↦ hsub (hη.mem_domain t), hη.2.2⟩

/-- Autonomous time translation of a two-sided solution by `s : ℝ` is a two-sided solution
starting at `η s`. -/
theorem shift (hη : IsTwoSidedODESol v Ω x₀ η) (s : ℝ) :
    IsTwoSidedODESol v Ω (η s) (fun t ↦ η (t + s)) := by
  refine ⟨by simp, fun t ↦ hη.mem_domain (t + s), fun t ↦ ?_⟩
  simpa only [one_smul, Function.comp_def] using
    (hη.hasDerivAt (t + s)).scomp t ((hasDerivAt_id' t).add_const s)

/-- Time reversal `t ↦ η (-t)` of a two-sided solution of `v` is a two-sided solution of
`-v`. -/
theorem neg (hη : IsTwoSidedODESol v Ω x₀ η) :
    IsTwoSidedODESol (-v) Ω x₀ (fun t ↦ η (-t)) := by
  refine ⟨by simp [hη.apply_zero], fun t ↦ hη.mem_domain (-t), fun t ↦ ?_⟩
  have hcomp := (hη.hasDerivAt (-t)).scomp t (hasDerivAt_id' t).neg
  simpa only [Function.comp_def, neg_one_smul, Pi.neg_apply] using hcomp

/-- Restricting a two-sided solution to `[0, ∞)` yields a global forward ODE solution. -/
theorem to_isGlobalForwardODESol (hη : IsTwoSidedODESol v Ω x₀ η) :
    IsGlobalForwardODESol v Ω x₀ η :=
  ⟨hη.apply_zero, fun t _ ↦ hη.mem_domain t, fun t _ ↦ (hη.hasDerivAt t).hasDerivWithinAt⟩

end IsTwoSidedODESol

/-- **Global two-sided uniqueness**: if `v` is locally Lipschitz on `Ω`, then any two two-sided
solutions in `Ω` with the same initial state `x₀` coincide on all of `ℝ`. -/
theorem eqOn_univ_of_isTwoSidedODESol {v : E → E} {Ω : Set E} {x₀ : E} {η₁ η₂ : ℝ → E}
    (hv : LocallyLipschitzOn Ω v)
    (h₁ : IsTwoSidedODESol v Ω x₀ η₁) (h₂ : IsTwoSidedODESol v Ω x₀ η₂) :
    EqOn η₁ η₂ univ := by
  have hfwd : EqOn η₁ η₂ (Ici 0) :=
    eqOn_Ici_of_locallyLipschitzOn hv h₁.to_isGlobalForwardODESol h₂.to_isGlobalForwardODESol
  have hv_neg : LocallyLipschitzOn Ω (-v) := fun _ hx ↦
    let ⟨K, s, hs, hlip⟩ := hv hx
    ⟨K, s, hs, hlip.neg⟩
  have hbwd : EqOn (fun t ↦ η₁ (-t)) (fun t ↦ η₂ (-t)) (Ici 0) :=
    eqOn_Ici_of_locallyLipschitzOn hv_neg
      h₁.neg.to_isGlobalForwardODESol h₂.neg.to_isGlobalForwardODESol
  intro t _
  rcases le_total 0 t with ht | ht
  · exact hfwd ht
  · simpa only [neg_neg] using hbwd (neg_nonneg.mpr ht)

/-- If a two-sided solution of a locally Lipschitz field takes equal values at `t₁` and `t₂`, then
it is `(t₂ - t₁)`-periodic on `ℝ`. -/
theorem periodic_of_eq_of_isTwoSidedODESol {v : E → E} {Ω : Set E} {x₀ : E} {η : ℝ → E}
    {t₁ t₂ : ℝ} (hv : LocallyLipschitzOn Ω v) (hη : IsTwoSidedODESol v Ω x₀ η)
    (heq : η t₁ = η t₂) :
    Function.Periodic η (t₂ - t₁) := by
  have hshift : EqOn (fun s ↦ η (s + t₂)) (fun s ↦ η (s + t₁)) univ :=
    eqOn_univ_of_isTwoSidedODESol hv (hη.shift t₂) (by rw [← heq]; exact hη.shift t₁)
  intro x
  have hmem := hshift (mem_univ (x - t₁))
  dsimp only at hmem
  rwa [show x - t₁ + t₂ = x + (t₂ - t₁) by ring, sub_add_cancel] at hmem

/-- **Self-intersection periodicity for two-sided solutions**: if `v` is locally Lipschitz on `Ω`,
`η` is a two-sided solution in `Ω`, and `t₁ < t₂` with `η t₁ = η t₂`, then `t₂ - t₁ > 0` and
`η` is `(t₂ - t₁)`-periodic. -/
theorem periodic_or_injective_of_isTwoSidedODESol {v : E → E} {Ω : Set E} {x₀ : E} {η : ℝ → E}
    {t₁ t₂ : ℝ} (hv : LocallyLipschitzOn Ω v) (hη : IsTwoSidedODESol v Ω x₀ η)
    (hlt : t₁ < t₂) (heq : η t₁ = η t₂) :
    0 < t₂ - t₁ ∧ Function.Periodic η (t₂ - t₁) :=
  ⟨sub_pos.mpr hlt, periodic_of_eq_of_isTwoSidedODESol hv hη heq⟩

/-- **Periodic-or-injective dichotomy for two-sided solutions**: any two-sided solution of a
locally Lipschitz vector field is either globally injective on `ℝ` or periodic with some strictly
positive period `T > 0`. -/
theorem injective_or_periodic_of_isTwoSidedODESol {v : E → E} {Ω : Set E} {x₀ : E} {η : ℝ → E}
    (hv : LocallyLipschitzOn Ω v) (hη : IsTwoSidedODESol v Ω x₀ η) :
    Function.Injective η ∨ ∃ T > 0, Function.Periodic η T := by
  by_cases hinj : Function.Injective η
  · exact Or.inl hinj
  · rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨a, b, heq, hne⟩ := hinj
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact Or.inr ⟨b - a, periodic_or_injective_of_isTwoSidedODESol hv hη hab heq⟩
    · exact Or.inr ⟨a - b, periodic_or_injective_of_isTwoSidedODESol hv hη hba heq.symm⟩

private lemma periodic_floor_mod {T : ℝ} (hT : 0 < T) (t : ℝ) :
    (t + T) - (⌊(t + T) / T⌋ : ℝ) * T = t - (⌊t / T⌋ : ℝ) * T := by
  have hdiv : (t + T) / T = t / T + 1 := by field_simp [hT.ne']
  rw [hdiv, Int.floor_add_one]
  push_cast
  ring

/-- **Periodic extension of a self-intersecting global forward solution**: if `γ` is a global
forward solution of a locally Lipschitz vector field `v` in `Ω` with `0 ≤ t₁ < t₂` and
`γ t₁ = γ t₂`, then `γ` is `(t₂ - t₁)`-periodic from `t₁` onward, extends backward to a periodic
two-sided solution `η` starting at `γ t₁`, and satisfies `ODE.omegaLimitSet γ = Set.range η`. -/
theorem periodic_extension_of_isGlobalForwardODESol_eq {v : E → E} {Ω : Set E} {x₀ : E}
    {γ : ℝ → E} {t₁ t₂ : ℝ} (hv : LocallyLipschitzOn Ω v)
    (hγ : IsGlobalForwardODESol v Ω x₀ γ) (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂)
    (heq : γ t₁ = γ t₂) :
    (∀ t ≥ t₁, γ (t + (t₂ - t₁)) = γ t) ∧
    ∃ η : ℝ → E, IsTwoSidedODESol v Ω (γ t₁) η ∧ Function.Periodic η (t₂ - t₁) ∧
      EqOn (fun t ↦ γ (t₁ + t)) η (Ici 0) ∧ omegaLimitSet γ = Set.range η := by
  set T : ℝ := t₂ - t₁
  have hT : 0 < T := sub_pos.mpr hlt
  have ht₂ : 0 ≤ t₂ := ht₁.trans hlt.le
  let g : ℝ → E := fun s ↦ γ (s + t₁)
  have hg : IsGlobalForwardODESol v Ω (γ t₁) g := hγ.shift ht₁
  have hg₂ : IsGlobalForwardODESol v Ω (γ t₁) (fun s ↦ γ (s + t₂)) := by
    rw [heq]; exact hγ.shift ht₂
  have hshift_eq : EqOn (fun s ↦ γ (s + t₂)) g (Ici 0) :=
    eqOn_Ici_of_locallyLipschitzOn hv hg₂ hg
  have hfwd_per : ∀ t ≥ t₁, γ (t + T) = γ t := fun t ht ↦ by
    have hmem := hshift_eq (sub_nonneg.mpr ht)
    dsimp only [g] at hmem
    rwa [show t - t₁ + t₂ = t + T by dsimp [T]; ring, sub_add_cancel] at hmem
  have hg_per : ∀ s ≥ 0, g (s + T) = g s := fun s hs ↦ by
    dsimp only [g]
    rw [show s + T + t₁ = (s + t₁) + T by ring]
    exact hfwd_per (s + t₁) (by linarith)
  have hg_nat : ∀ (n : ℕ), ∀ s ≥ 0, g (s + (n : ℝ) * T) = g s := fun n ↦ by
    induction n with
    | zero => intro s _; simp
    | succ n ih =>
        intro s hs
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hg_per _ (add_nonneg hs (mul_nonneg (Nat.cast_nonneg n) hT.le)), ih s hs]
  let η : ℝ → E := fun t ↦ g (t - (⌊t / T⌋ : ℝ) * T)
  have hper : Function.Periodic η T := fun t ↦ by
    dsimp only [η]; rw [periodic_floor_mod hT t]
  have hrem_nonneg : ∀ t : ℝ, 0 ≤ t - (⌊t / T⌋ : ℝ) * T := fun t ↦ by
    have hfl : (⌊t / T⌋ : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
    linarith
  have hη_eq_g : ∀ s ≥ 0, η s = g s := fun s hs ↦ by
    have hfl_nn : 0 ≤ ⌊s / T⌋ := Int.floor_nonneg.mpr (div_nonneg hs hT.le)
    let k : ℕ := ⌊s / T⌋.toNat
    have hk : (k : ℝ) = (⌊s / T⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hsum : s - (⌊s / T⌋ : ℝ) * T + (k : ℝ) * T = s := by rw [hk]; ring
    dsimp only [η]
    rw [← hg_nat k _ (hrem_nonneg s), hsum]
  have hη_sol : IsTwoSidedODESol v Ω (γ t₁) η := by
    refine ⟨by rw [hη_eq_g 0 le_rfl]; simp [g],
      fun t ↦ hg.mem_domain (hrem_nonneg t), fun t ↦ ?_⟩
    let m : ℤ := 1 - ⌊t / T⌋
    have hpos : 0 < t + (m : ℝ) * T := by
      have hm_eq : (m : ℝ) = 1 - (⌊t / T⌋ : ℝ) := by push_cast [m]; ring
      rw [hm_eq]
      linarith [hrem_nonneg t]
    have hev : η =ᶠ[𝓝 t] fun u ↦ g (u + (m : ℝ) * T) := by
      filter_upwards [Ioi_mem_nhds (show -(m : ℝ) * T < t by linarith)] with u hu
      have hu_nn : 0 ≤ u + (m : ℝ) * T := by linarith [show -(m : ℝ) * T < u from hu]
      rw [← hper.int_mul m u, hη_eq_g _ hu_nn]
    have hderiv : HasDerivAt (fun u ↦ g (u + (m : ℝ) * T))
        (v (g (t + (m : ℝ) * T))) t := by
      simpa only [one_smul, Function.comp_def] using
        (hg.hasDerivAt hpos).scomp t ((hasDerivAt_id' t).add_const ((m : ℝ) * T))
    have hηt : η t = g (t + (m : ℝ) * T) := by rw [← hper.int_mul m t, hη_eq_g _ hpos.le]
    rw [← hηt] at hderiv
    exact hderiv.congr_of_eventuallyEq hev
  have heqOn : EqOn (fun t ↦ γ (t₁ + t)) η (Ici 0) := fun t ht ↦ by
    dsimp only
    rw [add_comm t₁ t]
    exact (hη_eq_g t ht).symm
  have homega : omegaLimitSet γ = Set.range η := by
    ext y
    constructor
    · intro hy
      rw [mem_omegaLimitSet_iff_exists_seq_ge t₁] at hy
      obtain ⟨s, hs_ge, _, hs_lim⟩ := hy
      let r : ℕ → ℝ := fun k ↦ (s k - t₁) - (⌊(s k - t₁) / T⌋ : ℝ) * T
      have hr_mem : ∀ k, r k ∈ Icc 0 T := fun k ↦ by
        refine ⟨hrem_nonneg _, ?_⟩
        have hlt1 : (s k - t₁) / T < (⌊(s k - t₁) / T⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have hlt2 := (div_lt_iff₀ hT).mp hlt1
        dsimp [r]; linarith
      obtain ⟨rstar, _, φ, _, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hr_mem
      have hη_lim : Tendsto (fun j ↦ η (r (φ j))) atTop (𝓝 (η rstar)) :=
        (hη_sol.continuous.tendsto rstar).comp hφ_lim
      have hη_eq_γ : ∀ k, η (r k) = γ (s k) := fun k ↦ by
        have h1 : η (r k) = η (s k - t₁) := by
          have hsum : r k + (⌊(s k - t₁) / T⌋ : ℤ) * T = s k - t₁ := by dsimp [r]; ring
          rw [← hsum, hper.int_mul]
        rw [h1, hη_eq_g _ (sub_nonneg.mpr (hs_ge k))]
        simp [g]
      have hγ_lim : Tendsto (fun j ↦ η (r (φ j))) atTop (𝓝 y) := by
        simpa only [Function.comp_def, hη_eq_γ] using
          hs_lim.comp (StrictMono.tendsto_atTop ‹StrictMono φ›)
      exact ⟨rstar, tendsto_nhds_unique hη_lim hγ_lim⟩
    · rintro ⟨r, rfl⟩
      rw [mem_omegaLimitSet_iff_exists_seq]
      let r₀ : ℝ := r - (⌊r / T⌋ : ℝ) * T
      have hr₀_nn : 0 ≤ r₀ := hrem_nonneg r
      have hr₀_eq : η r₀ = η r := by
        have hsum : r₀ + (⌊r / T⌋ : ℤ) * T = r := by dsimp [r₀]; ring
        rw [← hsum, hper.int_mul]
      let s : ℕ → ℝ := fun k ↦ t₁ + r₀ + (k : ℝ) * T
      refine ⟨s, ?_, ?_⟩
      · have hlin : Tendsto (fun k : ℕ ↦ (k : ℝ) * T) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const hT
        simpa [s, add_assoc] using tendsto_atTop_add_const_left atTop (t₁ + r₀) hlin
      · have hconst : (γ ∘ s) = fun _ ↦ η r := by
          ext k
          have hnn : 0 ≤ r₀ + (k : ℝ) * T :=
            add_nonneg hr₀_nn (mul_nonneg (Nat.cast_nonneg k) hT.le)
          change γ (t₁ + r₀ + (k : ℝ) * T) = η r
          rw [show t₁ + r₀ + (k : ℝ) * T = (r₀ + (k : ℝ) * T) + t₁ by ring]
          change g (r₀ + (k : ℝ) * T) = η r
          rw [← hη_eq_g _ hnn, hper.nat_mul k r₀, hr₀_eq]
        rw [hconst]
        exact tendsto_const_nhds
  exact ⟨hfwd_per, η, hη_sol, hper, heqOn, homega⟩

/-- **Periodic-or-injective dichotomy for global forward solutions**: if `v` is locally Lipschitz
on `Ω` and `γ` is a global forward solution in `Ω`, then either `γ` is injective on `[0, ∞)`, or
there exist `0 ≤ t₁ < t₂` with `γ t₁ = γ t₂`, forward `(t₂ - t₁)`-periodicity on `[t₁, ∞)`, a
periodic two-sided extension `η`, and `ODE.omegaLimitSet γ = Set.range η`. -/
theorem periodic_or_injOn_Ici_of_isGlobalForwardODESol {v : E → E} {Ω : Set E} {x₀ : E}
    {γ : ℝ → E} (hv : LocallyLipschitzOn Ω v) (hγ : IsGlobalForwardODESol v Ω x₀ γ) :
    InjOn γ (Ici 0) ∨
      ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ γ t₁ = γ t₂ ∧
        (∀ t ≥ t₁, γ (t + (t₂ - t₁)) = γ t) ∧
        ∃ η : ℝ → E, IsTwoSidedODESol v Ω (γ t₁) η ∧ Function.Periodic η (t₂ - t₁) ∧
          EqOn (fun t ↦ γ (t₁ + t)) η (Ici 0) ∧ omegaLimitSet γ = Set.range η := by
  by_cases hinj : InjOn γ (Ici 0)
  · exact Or.inl hinj
  · rw [InjOn] at hinj
    push Not at hinj
    obtain ⟨a, ha, b, hb, heq, hne⟩ := hinj
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact Or.inr ⟨a, b, ha, hab, heq,
        periodic_extension_of_isGlobalForwardODESol_eq hv hγ ha hab heq⟩
    · exact Or.inr ⟨b, a, hb, hba, heq.symm,
        periodic_extension_of_isGlobalForwardODESol_eq hv hγ hb hba heq.symm⟩

end TwoSidedSolutions

/-! ## 2. Arzelà–Ascoli Two-Sided ω-Limit Set Invariance -/

section OmegaLimitInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) :
    |max a 0 - max b 0| ≤ |a - b| := by
  have h1 : max a 0 ≤ max b 0 + |a - b| := max_le
    (by linarith [le_max_left b 0, le_abs_self (a - b)])
    (by linarith [le_max_right b 0, abs_nonneg (a - b)])
  have h2 : max b 0 ≤ max a 0 + |a - b| := max_le
    (by linarith [le_max_left a 0, neg_le_abs (a - b)])
    (by linarith [le_max_right a 0, abs_nonneg (a - b)])
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Two-sided ω-limit set invariance (Arzelà–Ascoli)**: if `K ⊆ E` is compact, `F` is
continuous on `K`, and `γ` is a forward solution staying in `K` on `[0, ∞)`, then for every
`p ∈ ODE.omegaLimitSet γ` there exists a two-sided solution `η : ℝ → E` of `F` inside `K` with
`η 0 = p` whose entire orbit lies in `ODE.omegaLimitSet γ`. -/
theorem exists_isTwoSidedODESol_omegaLimitSet {K : Set E} {F : E → E} {γ : ℝ → E} {p : E}
    (hK : IsCompact K) (hF : ContinuousOn F K) (hγK : ∀ t ≥ 0, γ t ∈ K)
    (hγ : ∀ t ≥ 0, HasDerivWithinAt γ (F (γ t)) (Ici 0) t) (hp : p ∈ omegaLimitSet γ) :
    ∃ η : ℝ → E, IsTwoSidedODESol F K p η ∧ ∀ t : ℝ, η t ∈ omegaLimitSet γ := by
  obtain ⟨s, hs0, hs_top, hs_lim⟩ := (mem_omegaLimitSet_iff_exists_seq_ge 0).mp hp
  obtain ⟨M₀, hM₀⟩ := (hK.image_of_continuousOn hF).isBounded.exists_norm_le
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hF_bd : ∀ z ∈ K, ‖F z‖ ≤ M := fun z hz ↦
    (hM₀ (F z) ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have hγLip : ∀ u ≥ 0, ∀ w ≥ 0, ‖γ w - γ u‖ ≤ M * |w - u| := fun u hu w hw ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ hγ r hr) (fun r hr ↦ hF_bd (γ r) (hγK r hr)) hu hw
  have hcompK : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let u : ℕ → ℚ → K := fun k q ↦ ⟨γ (max (s k + (q : ℝ)) 0), hγK _ (le_max_right _ _)⟩
  obtain ⟨L, φ, hφ, hφ_lim⟩ := CompactSpace.tendsto_subseq u
  let τ : ℕ → ℝ := fun k ↦ s (φ k)
  let g : ℕ → ℝ → E := fun k t ↦ γ (max (τ k + t) 0)
  have hτ0 : ∀ k, 0 ≤ τ k := fun k ↦ hs0 (φ k)
  have hτ_top : Tendsto τ atTop atTop := hs_top.comp hφ.tendsto_atTop
  have hrat : ∀ q : ℚ, Tendsto (fun k ↦ g k (q : ℝ)) atTop (𝓝 (L q : E)) := fun q ↦
    continuous_subtypeVal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) q)
  have hgK : ∀ k t, g k t ∈ K := fun k t ↦ hγK _ (le_max_right _ _)
  have hgLip : ∀ k t₁ t₂, ‖g k t₂ - g k t₁‖ ≤ M * |t₂ - t₁| := fun k t₁ t₂ ↦ by
    have h1 := hγLip (max (τ k + t₁) 0) (le_max_right _ _) (max (τ k + t₂) 0) (le_max_right _ _)
    have h2 : |max (τ k + t₂) 0 - max (τ k + t₁) 0| ≤ |t₂ - t₁| := by
      simpa only [add_sub_add_left_eq_sub] using
        abs_max_zero_sub_max_zero_le (τ k + t₂) (τ k + t₁)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM_nn)
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hconv : ∀ t : ℝ, ∃ y ∈ K, Tendsto (fun k ↦ g k t) atTop (𝓝 y) := by
    intro t
    refine cauchySeq_tendsto_of_isComplete hK.isComplete (fun k ↦ hgK k t)
      (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hrad : 0 < ε / (3 * M') := div_pos hε (mul_pos (by norm_num) hM'_pos)
    obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t hrad)
    have hq_step : ∀ k, dist (g k t) (g k (q : ℝ)) < ε / 3 := fun k ↦ by
      rw [dist_eq_norm]
      calc ‖g k t - g k (q : ℝ)‖ ≤ M * |(q : ℝ) - t| := by
            simpa only [abs_sub_comm] using hgLip k (q : ℝ) t
        _ ≤ M' * |(q : ℝ) - t| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ < M' * (ε / (3 * M')) := by
            refine mul_lt_mul_of_pos_left ?_ hM'_pos
            rw [abs_of_pos (sub_pos.mpr hqt)]; linarith
        _ = ε / 3 := by field_simp [hM'_pos.ne']
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hrat q).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsymm : dist (g n (q : ℝ)) (g n t) < ε / 3 := by rw [dist_comm]; exact hq_step n
    linarith [dist_triangle4 (g m t) (g m (q : ℝ)) (g n (q : ℝ)) (g n t),
      hq_step m, hN m hm n hn, hsymm]
  choose η hηK hη_lim using hconv
  have hη0 : η 0 = p := by
    have h0_eq : (fun k ↦ g k 0) = fun k ↦ (γ ∘ s) (φ k) := by
      ext k; simp only [g, add_zero, max_eq_left (hτ0 k), Function.comp_apply, τ]
    exact tendsto_nhds_unique (hη_lim 0) (h0_eq ▸ hs_lim.comp hφ.tendsto_atTop)
  have hη_omega : ∀ t : ℝ, η t ∈ omegaLimitSet γ := fun t ↦ by
    rw [mem_omegaLimitSet_iff_exists_seq]
    have ht_top : Tendsto (fun k ↦ max (τ k + t) 0) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ le_max_left _ _) (tendsto_atTop_add_const_right atTop t hτ_top)
    exact ⟨fun k ↦ max (τ k + t) 0, ht_top, hη_lim t⟩
  have hη_deriv : ∀ t : ℝ, HasDerivAt η (F (η t)) t := fun t ↦ by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hFδ⟩ := Metric.continuousOn_iff.mp hF (η t) (hηK t) ε hε
    set δ : ℝ := δ₁ / (2 * M')
    have hδ_pos : 0 < δ := div_pos hδ₁ (mul_pos zero_lt_two hM'_pos)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hη_lim t) (δ₁ / 2) (half_pos hδ₁)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hτ_top.eventually_ge_atTop (δ - t))
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun u hu ↦ ?_⟩
    have hu_abs : |u - t| < δ := by simpa only [Real.dist_eq] using hu
    have hbound : ∀ k ≥ max N₁ N₂,
        ‖g k u - g k t - (u - t) • F (η t)‖ ≤ ε * ‖u - t‖ := fun k hk ↦ by
      have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
      have hk2 : N₂ ≤ k := (le_max_right _ _).trans hk
      have hτ_ge : δ - t ≤ τ k := hN₂ k hk2
      have hmaps : MapsTo (fun r ↦ τ k + r) (uIcc t u) (Ici 0) := fun r hr ↦ by
        have hmin : t - δ ≤ min t u :=
          le_min (by linarith [hδ_pos]) (by linarith [(abs_lt.mp hu_abs).1])
        have hr_lo : t - δ ≤ r := hmin.trans hr.1
        change 0 ≤ τ k + r; linarith
      have hg_eq : ∀ r ∈ uIcc t u, g k r = γ (τ k + r) := fun r hr ↦ by
        simp only [g, max_eq_left (show 0 ≤ τ k + r from hmaps hr)]
      let fk : ℝ → E := fun r ↦ g k r - r • F (η t)
      have hfk_d : ∀ r ∈ uIcc t u,
          HasDerivWithinAt fk (F (g k r) - F (η t)) (uIcc t u) r := fun r hr ↦ by
        have hshift : HasDerivWithinAt (fun s ↦ τ k + s) 1 (uIcc t u) r := by
          simpa using ((hasDerivAt_id' r).const_add (τ k)).hasDerivWithinAt
        have hγr : HasDerivWithinAt (fun s ↦ γ (τ k + s)) (F (γ (τ k + r))) (uIcc t u) r := by
          simpa only [Function.comp_def, one_smul] using
            (hγ (τ k + r) (hmaps hr)).scomp r hshift hmaps
        have hgr : HasDerivWithinAt (g k) (F (g k r)) (uIcc t u) r := by
          rw [hg_eq r hr]
          exact hγr.congr (fun s hs ↦ hg_eq s hs) (hg_eq r hr)
        exact hgr.sub (by simpa using ((hasDerivAt_id' r).smul_const (F (η t))).hasDerivWithinAt)
      have hfk_le : ∀ r ∈ uIcc t u, ‖F (g k r) - F (η t)‖ ≤ ε := fun r hr ↦ by
        have hr_dist : |r - t| ≤ δ := by
          rcases le_total t u with htu | hut
          · rw [uIcc_of_le htu] at hr
            exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2, (abs_lt.mp hu_abs).2]⟩
          · rw [uIcc_of_ge hut] at hr
            exact abs_le.mpr ⟨by linarith [hr.1, (abs_lt.mp hu_abs).1], by linarith [hr.2]⟩
        have hdist_lt : dist (g k r) (η t) < δ₁ := by
          have h1 : ‖g k r - g k t‖ ≤ M' * δ := (hgLip k t r).trans <|
            (mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_left hr_dist hM'_pos.le)
          have hMδ : M' * δ = δ₁ / 2 := by dsimp [δ]; field_simp [hM'_pos.ne']
          have h2 : dist (g k t) (η t) < δ₁ / 2 := hN₁ k hk1
          rw [dist_eq_norm] at h2 ⊢
          calc ‖g k r - η t‖ ≤ ‖g k r - g k t‖ + ‖g k t - η t‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < δ₁ / 2 + δ₁ / 2 := by linarith
            _ = δ₁ := add_halves δ₁
        simpa only [dist_eq_norm] using (hFδ (g k r) (hgK k r) hdist_lt).le
      have hmvt := (convex_uIcc t u).norm_image_sub_le_of_norm_hasDerivWithin_le
        hfk_d hfk_le left_mem_uIcc right_mem_uIcc
      have hfk_sub : fk u - fk t = g k u - g k t - (u - t) • F (η t) := by
        simp only [fk, sub_smul]; abel
      rwa [hfk_sub] at hmvt
    have hlim_sub : Tendsto (fun k ↦ ‖g k u - g k t - (u - t) • F (η t)‖)
        atTop (𝓝 ‖η u - η t - (u - t) • F (η t)‖) :=
      (((hη_lim u).sub (hη_lim t)).sub_const _).norm
    exact le_of_tendsto hlim_sub
      (eventually_atTop.mpr ⟨max N₁ N₂, hbound⟩)
  exact ⟨η, ⟨hη0, hηK, hη_deriv⟩, hη_omega⟩

/-- **Precompact ω-limit set geometry and invariance**: if `K ⊆ E` is compact, `F` is
continuous on `K`, and `γ` is a forward solution staying in `K` on `[0, ∞)`, then
`ODE.omegaLimitSet γ` is nonempty, compact, connected, contained in `K`, and two-sided
invariant under `F` inside `K`. -/
theorem omegaLimitSet_isCompact_isConnected_invariant {K : Set E} {F : E → E} {γ : ℝ → E}
    (hK : IsCompact K) (hF : ContinuousOn F K) (hγK : ∀ t ≥ 0, γ t ∈ K)
    (hγ : ∀ t ≥ 0, HasDerivWithinAt γ (F (γ t)) (Ici 0) t) :
    (omegaLimitSet γ).Nonempty ∧ IsCompact (omegaLimitSet γ) ∧
      IsConnected (omegaLimitSet γ) ∧ omegaLimitSet γ ⊆ K ∧
      ∀ p ∈ omegaLimitSet γ, ∃ η : ℝ → E, IsTwoSidedODESol F K p η ∧
        ∀ t : ℝ, η t ∈ omegaLimitSet γ := by
  have hcomp_cl : IsCompact (closure (γ '' Ici 0)) := by
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
    rintro _ ⟨t, ht, rfl⟩
    exact hγK t ht
  have hcont : ContinuousOn γ (Ici 0) := fun t ht ↦ (hγ t ht).continuousWithinAt
  have hsubK : omegaLimitSet γ ⊆ K := fun p hp ↦ by
    rw [omegaLimitSet_eq_iInter_closure] at hp
    exact hK.isClosed.closure_eq ▸
      closure_mono (image_subset_iff.mpr fun t ht ↦ hγK t ht) (mem_iInter.mp hp 0)
  exact ⟨nonempty_omegaLimitSet_of_isCompact_closure hcomp_cl,
    isCompact_omegaLimitSet_of_isCompact_closure hcomp_cl,
    isConnected_omegaLimitSet_of_isCompact_closure hcont hcomp_cl,
    hsubK, fun _ hp ↦ exists_isTwoSidedODESol_omegaLimitSet hK hF hγK hγ hp⟩

end OmegaLimitInvariance

/-! ## 3. Planar Unstable Source Repulsion from ω-Limit Sets -/

section PlanarSourceRepulsion

private lemma prod_norm_sq_le_sum_sq (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  change (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2
  rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private lemma finTwoArrow_symm_prodMatrixCLM (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (prodMatrixCLM M p) =
      M *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm p := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma abs_dotProduct_mulVec_le (Q : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℝ × ℝ) :
    |(ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm p ⬝ᵥ
        (Q *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm q)| ≤
      (|Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1) * ‖p‖ * ‖q‖ := by
  have ht : ∀ a b c : ℝ, |a| ≤ ‖p‖ → |c| ≤ ‖q‖ → |a * (b * c)| ≤ |b| * ‖p‖ * ‖q‖ := by
    intro a b c ha hc; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul ha hc (abs_nonneg c) (norm_nonneg p), abs_nonneg b]
  rw [show (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm p ⬝ᵥ
      (Q *ᵥ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm q) =
      p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2) + p.2 * (Q 1 0 * q.1) + p.2 * (Q 1 1 * q.2) by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  have ha1 := abs_add_le (p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2) + p.2 * (Q 1 0 * q.1))
    (p.2 * (Q 1 1 * q.2))
  nlinarith [ht p.1 (Q 0 0) q.1 (le_max_left _ _) (le_max_left _ _),
    ht p.1 (Q 0 1) q.2 (le_max_left _ _) (le_max_right _ _),
    ht p.2 (Q 1 0) q.1 (le_max_right _ _) (le_max_left _ _),
    ht p.2 (Q 1 1) q.2 (le_max_right _ _) (le_max_right _ _),
    abs_add_le (p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2)) (p.2 * (Q 1 0 * q.1)),
    abs_add_le (p.1 * (Q 0 0 * q.1)) (p.1 * (Q 0 1 * q.2)), norm_nonneg p, norm_nonneg q]

private lemma neg_hurwitz_quadForm_deriv {M : Matrix (Fin 2) (Fin 2) ℝ} {F : ℝ × ℝ → ℝ × ℝ}
    {x₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ (F (γ t)) (Ici t) t) :
    let Q := planarHurwitzLyapunov (-M)
    let w : ℝ → Fin 2 → ℝ := fun s ↦ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (γ s - x₀)
    let e : Fin 2 → ℝ :=
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (F (γ t) - prodMatrixCLM M (γ t - x₀))
    HasDerivWithinAt (fun s ↦ w s ⬝ᵥ (Q *ᵥ w s))
      (2 * (-(-M).trace) * (-M).det * ((γ t - x₀).1 ^ 2 + (γ t - x₀).2 ^ 2) +
        2 * (e ⬝ᵥ (Q *ᵥ w t)))
      (Ici t) t := by
  intro Q w e
  have hw : HasDerivWithinAt w
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (F (γ t))) (Ici t) t := by
    simpa only [w, Function.comp_def, ContinuousLinearEquiv.coe_coe] using
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t
        (hγ.sub_const x₀)
  refine (hasDerivWithinAt_dotProduct_mulVec_finTwo Q hw).congr_deriv ?_
  have hsplit : (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (F (γ t)) = M *ᵥ w t + e := by
    rw [← finTwoArrow_symm_prodMatrixCLM]; simp [e]
  have hlin : (M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ (M *ᵥ w t)) =
      2 * (-(-M).trace) * (-M).det * ((γ t - x₀).1 ^ 2 + (γ t - x₀).2 ^ 2) := by
    have hneg_lin : ((-M) *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ ((-M) *ᵥ w t)) =
        w t ⬝ᵥ ((Q * (-M) + (-M)ᵀ * Q) *ᵥ w t) := by
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hmul : ((-M) *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ ((-M) *ᵥ w t)) =
        -((M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ (M *ᵥ w t))) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [← neg_neg ((M *ᵥ w t) ⬝ᵥ (Q *ᵥ w t) + w t ⬝ᵥ (Q *ᵥ (M *ᵥ w t))), ← hmul, hneg_lin,
      planarHurwitzLyapunov_mul_add_transpose_mul]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, w]
    ring
  have hsym : w t ⬝ᵥ (Q *ᵥ e) = e ⬝ᵥ (Q *ᵥ w t) := by
    have h01 : Q 0 1 = Q 1 0 := by
      simpa using congrFun (congrFun (planarHurwitzLyapunov_transpose (-M)) 1) 0
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]; ring
  rw [hsplit, add_dotProduct, Matrix.mulVec_add, dotProduct_add, hsym]; linarith

/-- **Planar unstable source repulsion from ω-limit sets**: if `F : ℝ × ℝ → ℝ × ℝ` has
equilibrium `F x₀ = 0` and Fréchet derivative `prodMatrixCLM M` at `x₀` such that `-M` is Hurwitz
(`(-M).trace < 0` and `0 < (-M).det`), then no global forward solution `γ` starting at `γ 0 ≠ x₀`
can have `x₀ ∈ ODE.omegaLimitSet γ`. -/
theorem not_mem_omegaLimitSet_of_hasFDerivAt_neg_hurwitz {F : ℝ × ℝ → ℝ × ℝ}
    {Ω : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ} {γ : ℝ → ℝ × ℝ}
    (hf0 : F x₀ = 0) (hf' : HasFDerivAt F (prodMatrixCLM M) x₀)
    (htr : (-M).trace < 0) (hdet : 0 < (-M).det)
    (hγ : IsGlobalForwardODESol F Ω (γ 0) γ) (hγ0 : γ 0 ≠ x₀) :
    x₀ ∉ omegaLimitSet γ := by
  let Q := planarHurwitzLyapunov (-M)
  let gconst : ℝ := (-(-M).trace) * (-M).det
  have hgconst : 0 < gconst := mul_pos (neg_pos.mpr htr) hdet
  let B : ℝ := |Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1
  have hB : 0 < B := by positivity
  let η : ℝ := gconst / (2 * B)
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) (div_pos hgconst (by positivity) : 0 < η))
  let e₂ := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let V : (ℝ × ℝ) → ℝ := fun p ↦ e₂ (p - x₀) ⬝ᵥ (Q *ᵥ e₂ (p - x₀))
  have hV_cont : Continuous V := by
    simp only [V, e₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      ContinuousLinearEquiv.finTwoArrow_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    fun_prop
  have hV_low : ∀ p : ℝ × ℝ, (-M).det * ‖p - x₀‖ ^ 2 ≤ V p := fun p ↦
    (mul_le_mul_of_nonneg_left (prod_norm_sq_le_sum_sq (p - x₀)) hdet.le).trans
      (planarHurwitzLyapunov_quadForm_lower (-M) (e₂ (p - x₀)))
  let dV : (ℝ × ℝ) → ℝ := fun p ↦
    2 * gconst * ((p - x₀).1 ^ 2 + (p - x₀).2 ^ 2) +
      2 * (e₂ (F p - prodMatrixCLM M (p - x₀)) ⬝ᵥ (Q *ᵥ e₂ (p - x₀)))
  have hdV_pos : ∀ p : ℝ × ℝ, ‖p - x₀‖ < ρ → 0 ≤ dV p := fun p hp ↦ by
    have hrem : ‖F p - prodMatrixCLM M (p - x₀)‖ ≤ η * ‖p - x₀‖ := by
      simpa only [hf0, sub_zero] using hρ_ball (y := p) (by rwa [dist_eq_norm])
    have h1 := (abs_le.mp (abs_dotProduct_mulVec_le Q (F p - prodMatrixCLM M (p - x₀)) (p - x₀))).1
    have h2 : 2 * (B * (η * ‖p - x₀‖) * ‖p - x₀‖) = gconst * ‖p - x₀‖ ^ 2 := by
      dsimp [η]; field_simp [hB.ne']
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrem hB.le) (norm_nonneg (p - x₀))
    have h4 : gconst * ‖p - x₀‖ ^ 2 ≤ gconst * ((p - x₀).1 ^ 2 + (p - x₀).2 ^ 2) :=
      mul_le_mul_of_nonneg_left (prod_norm_sq_le_sum_sq (p - x₀)) hgconst.le
    change 0 ≤ 2 * gconst * ((p - x₀).1 ^ 2 + (p - x₀).2 ^ 2) +
      2 * (e₂ (F p - prodMatrixCLM M (p - x₀)) ⬝ᵥ (Q *ᵥ e₂ (p - x₀)))
    nlinarith [sq_nonneg ((p - x₀).1), sq_nonneg ((p - x₀).2)]
  have hV0_pos : 0 < V (γ 0) :=
    (mul_pos hdet (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hγ0)))).trans_le
      (hV_low (γ 0))
  let c₀ : ℝ := min (V (γ 0) / 2) ((-M).det * (ρ / 2) ^ 2)
  have hc₀_pos : 0 < c₀ := lt_min (half_pos hV0_pos) (mul_pos hdet (sq_pos_of_pos (half_pos hρ)))
  have hc₀_le : ∀ t ≥ 0, c₀ ≤ V (γ t) := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ V (γ s) - c₀
    have hg_cont : ContinuousOn g (Ico 0 (t + 1)) :=
      (hV_cont.comp_continuousOn (hγ.continuousOn.mono Ico_subset_Ici_self)).sub continuousOn_const
    have hg0 : 0 ≤ g 0 := by
      dsimp [g, c₀]; linarith [min_le_left (V (γ 0) / 2) ((-M).det * (ρ / 2) ^ 2)]
    have hgd : ∀ s ∈ Ico 0 (t + 1), HasDerivWithinAt g (dV (γ s)) (Ici s) s := fun s hs ↦ by
      have hd := neg_hurwitz_quadForm_deriv (M := M) (x₀ := x₀) (hγ.hasDerivWithinAt_Ici hs.1)
      have hdg : HasDerivWithinAt (fun r ↦ V (γ r)) (dV (γ s)) (Ici s) s :=
        hd.congr_deriv (by dsimp [dV, Q, gconst]; ring)
      exact hdg.sub_const c₀
    have hsign : ∀ s ∈ Ico 0 (t + 1), g s < 0 → 0 ≤ dV (γ s) := fun s _ hlt ↦ by
      have hVs_lt : V (γ s) < c₀ := by dsimp [g] at hlt; linarith
      have hsq_lt : (-M).det * ‖γ s - x₀‖ ^ 2 < (-M).det * (ρ / 2) ^ 2 :=
        (hV_low (γ s)).trans_lt (hVs_lt.trans_le (min_le_right _ _))
      have hnorm_sq : ‖γ s - x₀‖ ^ 2 < (ρ / 2) ^ 2 := (mul_lt_mul_iff_right₀ hdet).mp hsq_lt
      have hnorm_lt : ‖γ s - x₀‖ < ρ :=
        (lt_of_pow_lt_pow_left₀ 2 (half_pos hρ).le hnorm_sq).trans (half_lt_self hρ)
      exact hdV_pos (γ s) hnorm_lt
    have hnn := nonneg_of_hasDerivWithinAt_nonneg_when_neg hg_cont hg0 hgd hsign t ⟨ht, by linarith⟩
    dsimp [g] at hnn; linarith
  intro hx₀
  rw [mem_omegaLimitSet_iff_exists_seq_ge 0] at hx₀
  obtain ⟨s, hs0, _, hs_lim⟩ := hx₀
  have hV_lim : Tendsto (fun k ↦ V (γ (s k))) atTop (𝓝 0) := by
    have hVx₀ : V x₀ = 0 := by simp [V, e₂]
    exact hVx₀ ▸ (hV_cont.tendsto x₀).comp hs_lim
  have h0_ge : c₀ ≤ 0 := ge_of_tendsto hV_lim (Eventually.of_forall fun k ↦ hc₀_le (s k) (hs0 k))
  linarith

end PlanarSourceRepulsion

/-! ## 4. Active and Sharpness Witnesses -/

section Witnesses

private theorem omegaLimitSet_unitCircle_witness :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.2, p.1)
    let γ : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t, Real.sin t)
    let K : Set (ℝ × ℝ) := closedBall 0 1
    IsGlobalForwardODESol F K (1, 0) γ ∧
    Function.Periodic γ (2 * Real.pi) ∧
    (1, 0) ∈ omegaLimitSet γ ∧
    omegaLimitSet γ = Set.range γ ∧
    ∃ η : ℝ → ℝ × ℝ, IsTwoSidedODESol F K (1, 0) η ∧ (∀ t : ℝ, η t ∈ omegaLimitSet γ) ∧
      EqOn η γ univ := by
  intro F γ K
  have hF_lip : LocallyLipschitzOn K F :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simp only [Prod.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, F]
      exact max_le
        (by simpa only [neg_sub_neg, abs_sub_comm] using le_max_right |a.1 - b.1| |a.2 - b.2|)
        (le_max_left |a.1 - b.1| |a.2 - b.2|)).locallyLipschitz.locallyLipschitzOn
  have hγK : ∀ t : ℝ, γ t ∈ K := fun t ↦ by
    rw [mem_closedBall_zero_iff]
    exact max_le (Real.abs_cos_le_one t) (Real.abs_sin_le_one t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (F (γ t)) t := fun t ↦ by
    simpa only [F, γ] using HasDerivAt.prodMk (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
  have hγ_two : IsTwoSidedODESol F K (1, 0) γ :=
    ⟨by simp [γ], hγK, hγ_deriv⟩
  have hγ_fwd : IsGlobalForwardODESol F K (1, 0) γ := hγ_two.to_isGlobalForwardODESol
  have hper : Function.Periodic γ (2 * Real.pi) := fun t ↦ by
    simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hext := periodic_extension_of_isGlobalForwardODESol_eq hF_lip hγ_fwd le_rfl Real.two_pi_pos
    (by simp [γ])
  obtain ⟨-, η₀, hη₀_sol, -, hη₀_eq, homega⟩ := hext
  have hη₀_eq_γ : EqOn η₀ γ univ := eqOn_univ_of_isTwoSidedODESol hF_lip
    (by simpa [γ] using hη₀_sol) hγ_two
  have homega_eq : omegaLimitSet γ = Set.range γ := by
    rw [homega]
    ext p
    constructor <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, by simp [hη₀_eq_γ (mem_univ t)]⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ omegaLimitSet γ := by
    rw [homega_eq]; exact ⟨0, by simp [γ]⟩
  obtain ⟨η, hη_sol, hη_om⟩ := exists_isTwoSidedODESol_omegaLimitSet (isCompact_closedBall 0 1)
    (by fun_prop : Continuous F).continuousOn (fun t _ ↦ hγK t)
    (fun t _ ↦ (hγ_deriv t).hasDerivWithinAt) h10
  exact ⟨hγ_fwd, hper, h10, homega_eq, η, hη_sol, hη_om,
    eqOn_univ_of_isTwoSidedODESol hF_lip hη_sol hγ_two⟩

private theorem not_mem_omegaLimitSet_source_vs_sink_witness :
    let F_src : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 - p.2, p.1 + p.2)
    let γ_src : ℝ → ℝ × ℝ := fun t ↦ (Real.exp t * Real.cos t, Real.exp t * Real.sin t)
    let F_sink : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1, -p.2)
    let γ_sink : ℝ → ℝ × ℝ := fun t ↦ (Real.exp (-t), 0)
    let F_saddle : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
    let γ_saddle : ℝ → ℝ × ℝ := fun t ↦ (0, Real.exp (-t))
    IsGlobalForwardODESol F_src univ (1, 0) γ_src ∧
    (∀ γ : ℝ → ℝ × ℝ, IsGlobalForwardODESol F_src univ (γ 0) γ → γ 0 ≠ (0, 0) →
      (0, 0) ∉ omegaLimitSet γ) ∧
    (0, 0) ∉ omegaLimitSet γ_src ∧
    IsGlobalForwardODESol F_sink univ (1, 0) γ_sink ∧
    (0, 0) ∈ omegaLimitSet γ_sink ∧
    IsGlobalForwardODESol F_saddle univ (0, 1) γ_saddle ∧
    (0, 0) ∈ omegaLimitSet γ_saddle := by
  intro F_src γ_src F_sink γ_sink F_saddle γ_saddle
  let M_src : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 1 else 1)
  have hF_src_clm : F_src = prodMatrixCLM M_src := by
    ext p <;> simp [F_src, M_src, prodMatrixCLM_apply]; ring
  have hsrc_repel : ∀ γ : ℝ → ℝ × ℝ, IsGlobalForwardODESol F_src univ (γ 0) γ →
      γ 0 ≠ (0, 0) → (0, 0) ∉ omegaLimitSet γ := fun γ hγ hne ↦ by
    refine not_mem_omegaLimitSet_of_hasFDerivAt_neg_hurwitz (M := M_src)
      (by simp [F_src]) ?_ ?_ ?_ hγ hne
    · rw [hF_src_clm]; exact (prodMatrixCLM M_src).hasFDerivAt
    · norm_num [M_src, Matrix.trace_fin_two]
    · norm_num [M_src, Matrix.det_fin_two]
  have hγ_src : IsGlobalForwardODESol F_src univ (1, 0) γ_src := by
    refine ⟨by simp [γ_src], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    have h1 : HasDerivAt (fun s ↦ Real.exp s * Real.cos s)
        (Real.exp t * Real.cos t - Real.exp t * Real.sin t) t :=
      (((hasDerivAt_id' t).exp).mul (hasDerivAt_id' t).cos).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ Real.exp s * Real.sin s)
        (Real.exp t * Real.cos t + Real.exp t * Real.sin t) t :=
      (((hasDerivAt_id' t).exp).mul (hasDerivAt_id' t).sin).congr_deriv (by ring)
    exact (HasDerivAt.prodMk h1 h2).hasDerivWithinAt
  have hγ_sink : IsGlobalForwardODESol F_sink univ (1, 0) γ_sink :=
    ⟨by simp [γ_sink], fun _ _ ↦ mem_univ _, fun t _ ↦ by
      simpa [F_sink, γ_sink] using
        (HasDerivAt.prodMk (((hasDerivAt_id' t).neg.exp).congr_deriv (by simp))
          (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt⟩
  have hsink_om : (0, 0) ∈ omegaLimitSet γ_sink := mem_omegaLimitSet_of_tendsto <| by
    simpa [γ_sink, nhds_prod_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.prodMk (tendsto_const_nhds (x := (0 : ℝ)))
  have hγ_saddle : IsGlobalForwardODESol F_saddle univ (0, 1) γ_saddle :=
    ⟨by simp [γ_saddle], fun _ _ ↦ mem_univ _, fun t _ ↦ by
      simpa [F_saddle, γ_saddle] using
        (HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ))
          (((hasDerivAt_id' t).neg.exp).congr_deriv (by simp))).hasDerivWithinAt⟩
  have hsaddle_om : (0, 0) ∈ omegaLimitSet γ_saddle := mem_omegaLimitSet_of_tendsto <| by
    simpa [γ_saddle, nhds_prod_eq] using
      (tendsto_const_nhds (x := (0 : ℝ))).prodMk Real.tendsto_exp_neg_atTop_nhds_zero
  exact ⟨hγ_src, hsrc_repel, hsrc_repel γ_src (by simpa [γ_src] using hγ_src) (by norm_num [γ_src]),
    hγ_sink, hsink_om, hγ_saddle, hsaddle_om⟩

end Witnesses

end PaperLib.ODE
