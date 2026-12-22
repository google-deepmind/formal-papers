module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.GradientFlow.Slope

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Quantitative Ekeland Principles, Metric Completeness, and Palais--Smale Sequences

This module develops quantitative variational principles, completeness characterizations, and
Palais--Smale minimization theory on metric and Banach spaces on top of
`TauCeti.Topology.MetricSpace.Ekeland` and `TauCeti.Analysis.GradientFlow.Slope`:

- **Approximate minimizers and Palais--Smale sequences (`TauCeti.IsApproxMinOn`,
  `TauCeti.IsApproxMin`, `TauCeti.IsPalaisSmaleSeqAt`, `TauCeti.IsPalaisSmaleAt`,
  `TauCeti.IsPalaisSmale`)**: constrained and global $\varepsilon$-minimizers with monotonicity,
  exactness at $\varepsilon = 0$, and existence for $\varepsilon > 0$; smooth Banach Palais--Smale
  sequences, levelwise/global Palais--Smale conditions, subsequence stability, and shift/negation
  invariances.
- **Two-parameter quantitative Ekeland principle (`TauCeti.ekeland_on_isComplete`,
  `TauCeti.ekeland_on_isClosed`, `TauCeti.ekeland_two_param`, `TauCeti.ekeland_sqrt`)**:
  localization on complete and closed subsets with independent tolerance $\varepsilon > 0$ and
  radius $\lambda > 0$ (slope $\varepsilon / \lambda$), plus balanced $\sqrt{\varepsilon}$
  localization on the ambient space.
- **Caristi's fixed-point theorem, Takahashi's minimization theorem, and converse bridges
  (`TauCeti.caristi_setValued`, `TauCeti.caristi_fixedPoint`, `TauCeti.takahashi_minimization`,
  `TauCeti.ekeland_of_caristi`, `TauCeti.takahashi_of_caristi`)**: multivalued and single-valued
  dissipative fixed-point theorems, Takahashi's nonconvex global minimization criterion, and direct
  completeness-free derivations of Ekeland's and Takahashi's principles from Caristi's property.
- **Weston--Sullivan characterization of metric completeness
  (`TauCeti.completeSpace_of_weak_ekeland`, `TauCeti.completeSpace_of_caristi`,
  `TauCeti.completeSpace_iff_ekeland`, `TauCeti.completeSpace_iff_weak_ekeland`,
  `TauCeti.completeSpace_iff_caristi`, `TauCeti.completeSpace_ekeland_caristi_tfae`)**: four-way
  equivalence on any metric space between completeness, Ekeland's principle, the weak
  $1$-Lipschitz Ekeland principle, and Caristi's fixed-point property.
- **Metric-slope and smooth Banach Palais--Smale minimization
  (`TauCeti.ekeland_descendingSlope_le_sqrt`,
  `TauCeti.exists_tendsto_iInf_and_descendingSlope_zero`, `TauCeti.ekeland_norm_fderiv_le_sqrt`,
  `TauCeti.exists_isPalaisSmaleSeqAt_iInf`,
  `TauCeti.exists_isMinOn_and_fderiv_eq_zero_of_isPalaisSmaleAt`)**: control of
  `TauCeti.descendingSlope` and Fréchet derivative norms at Ekeland points, asymptotically critical
  minimizing sequences, global critical-point attainment under the Palais--Smale condition, and
  nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)`, `ℝ`, and `Set.Ioo (0 : ℝ) 1`.

## Main declarations

- `TauCeti.IsApproxMinOn`, `TauCeti.IsApproxMin`: constrained and global $\varepsilon$-minimizers.
- `TauCeti.IsPalaisSmaleSeqAt`, `TauCeti.IsPalaisSmaleAt`, `TauCeti.IsPalaisSmale`: Palais--Smale
  sequences and levelwise/global Palais--Smale compactness conditions on real normed spaces.
- `TauCeti.ekeland_on_isComplete`, `TauCeti.ekeland_on_isClosed`, `TauCeti.ekeland_two_param`,
  `TauCeti.ekeland_sqrt`: quantitative two-parameter and $\sqrt{\varepsilon}$ Ekeland principles.
- `TauCeti.caristi_setValued`, `TauCeti.caristi_fixedPoint`, `TauCeti.takahashi_minimization`,
  `TauCeti.ekeland_of_caristi`, `TauCeti.takahashi_of_caristi`: Caristi--Takahashi--Ekeland cycle.
- `TauCeti.completeSpace_iff_ekeland`, `TauCeti.completeSpace_iff_weak_ekeland`,
  `TauCeti.completeSpace_iff_caristi`, `TauCeti.completeSpace_ekeland_caristi_tfae`:
  Weston--Sullivan metric completeness characterization.
- `TauCeti.ekeland_descendingSlope_le_sqrt`,
  `TauCeti.exists_tendsto_iInf_and_descendingSlope_zero`, `TauCeti.ekeland_norm_fderiv_le_sqrt`,
  `TauCeti.exists_isPalaisSmaleSeqAt_iInf`,
  `TauCeti.exists_isMinOn_and_fderiv_eq_zero_of_isPalaisSmaleAt`: metric-slope and smooth Banach
  Palais--Smale minimization theorems.
- `TauCeti.exists_approxMin_and_not_approxMin_and_not_palaisSmaleSeqAt`,
  `TauCeti.isPalaisSmale_norm_sq_euclidean_fin_two`, `TauCeti.not_isPalaisSmaleAt_exp_neg_zero`,
  `TauCeti.exists_caristi_map_without_fixedPoint_Ioo`, `TauCeti.not_exists_ekeland_point_Ioo`:
  positive, negative, non-compact, and incomplete-space witnesses.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Approximate minimizers -/

section ApproxMin

variable {X : Type*}

/-- A point `x₀` is an *`ε`-minimizer of `φ` on `C`* if `x₀ ∈ C` and `φ x₀ ≤ sInf (φ '' C) + ε`. -/
def IsApproxMinOn (φ : X → ℝ) (C : Set X) (ε : ℝ) (x₀ : X) : Prop :=
  x₀ ∈ C ∧ φ x₀ ≤ sInf (φ '' C) + ε

/-- Definitional equality expanding `IsApproxMinOn φ C ε x₀`. -/
theorem isApproxMinOn_def (φ : X → ℝ) (C : Set X) (ε : ℝ) (x₀ : X) :
    IsApproxMinOn φ C ε x₀ = (x₀ ∈ C ∧ φ x₀ ≤ sInf (φ '' C) + ε) := rfl

/-- Simp characterization of `IsApproxMinOn φ C ε x₀` via membership and the `sInf` bound. -/
@[simp, grind =] theorem isApproxMinOn_iff {φ : X → ℝ} {C : Set X} {ε : ℝ} {x₀ : X} :
    IsApproxMinOn φ C ε x₀ ↔ x₀ ∈ C ∧ φ x₀ ≤ sInf (φ '' C) + ε := Iff.rfl

/-- An `ε`-minimizer of `φ` on `C` belongs to `C`. -/
theorem IsApproxMinOn.mem {φ : X → ℝ} {C : Set X} {ε : ℝ} {x₀ : X} (h : IsApproxMinOn φ C ε x₀) :
    x₀ ∈ C := h.1

/-- An `ε`-minimizer of `φ` on `C` has value at most `sInf (φ '' C) + ε`. -/
theorem IsApproxMinOn.le_sInf_add {φ : X → ℝ} {C : Set X} {ε : ℝ} {x₀ : X}
    (h : IsApproxMinOn φ C ε x₀) : φ x₀ ≤ sInf (φ '' C) + ε := h.2

/-- A point `x₀` is a global *`ε`-minimizer of `φ`* if `φ x₀ ≤ (⨅ z, φ z) + ε`. -/
def IsApproxMin (φ : X → ℝ) (ε : ℝ) (x₀ : X) : Prop := φ x₀ ≤ (⨅ z, φ z) + ε

/-- Definitional equality expanding `IsApproxMin φ ε x₀`. -/
theorem isApproxMin_def (φ : X → ℝ) (ε : ℝ) (x₀ : X) :
    IsApproxMin φ ε x₀ = (φ x₀ ≤ (⨅ z, φ z) + ε) := rfl

/-- Simp characterization of `IsApproxMin φ ε x₀` as `φ x₀ ≤ (⨅ z, φ z) + ε`. -/
@[simp, grind =] theorem isApproxMin_iff {φ : X → ℝ} {ε : ℝ} {x₀ : X} :
    IsApproxMin φ ε x₀ ↔ φ x₀ ≤ (⨅ z, φ z) + ε := Iff.rfl

/-- On `Set.univ`, `TauCeti.IsApproxMinOn` coincides with `TauCeti.IsApproxMin`. -/
theorem isApproxMinOn_univ {φ : X → ℝ} {ε : ℝ} {x₀ : X} :
    IsApproxMinOn φ univ ε x₀ ↔ IsApproxMin φ ε x₀ := by simp [iInf]

/-- Monotonicity of `TauCeti.IsApproxMinOn` in the tolerance `ε`. -/
theorem IsApproxMinOn.mono {φ : X → ℝ} {C : Set X} {ε₁ ε₂ : ℝ} {x₀ : X}
    (h : IsApproxMinOn φ C ε₁ x₀) (hε : ε₁ ≤ ε₂) : IsApproxMinOn φ C ε₂ x₀ :=
  ⟨h.1, h.2.trans (by linarith)⟩

/-- Monotonicity of `TauCeti.IsApproxMin` in the tolerance `ε`. -/
theorem IsApproxMin.mono {φ : X → ℝ} {ε₁ ε₂ : ℝ} {x₀ : X}
    (h : IsApproxMin φ ε₁ x₀) (hε : ε₁ ≤ ε₂) : IsApproxMin φ ε₂ x₀ := h.trans (by linarith)

/-- When `φ` is bounded below on `C`, any `ε`-minimizer of `φ` on `C` forces `0 ≤ ε`. -/
theorem IsApproxMinOn.nonneg {φ : X → ℝ} {C : Set X} {ε : ℝ} {x₀ : X}
    (hbdd : BddBelow (φ '' C)) (h : IsApproxMinOn φ C ε x₀) : 0 ≤ ε := by
  linarith [csInf_le hbdd (mem_image_of_mem φ h.1), h.2]

/-- When `φ` is bounded below, any global `ε`-minimizer of `φ` forces `0 ≤ ε`. -/
theorem IsApproxMin.nonneg {φ : X → ℝ} {ε : ℝ} {x₀ : X}
    (hbdd : BddBelow (range φ)) (h : IsApproxMin φ ε x₀) : 0 ≤ ε :=
  (isApproxMinOn_univ.mpr h).nonneg (by simpa only [image_univ] using hbdd)

/-- When `φ` is bounded below on `C`, `0`-minimizers on `C` are exact minimizers of `φ` on `C`. -/
theorem isApproxMinOn_zero_iff {φ : X → ℝ} {C : Set X} {x₀ : X} (hbdd : BddBelow (φ '' C)) :
    IsApproxMinOn φ C 0 x₀ ↔ x₀ ∈ C ∧ IsMinOn φ C x₀ := by
  rw [isApproxMinOn_iff, add_zero]
  refine ⟨fun ⟨hx₀, hle⟩ ↦ ⟨hx₀, fun z hz ↦ hle.trans (csInf_le hbdd (mem_image_of_mem φ hz))⟩,
    fun ⟨hx₀, hmin⟩ ↦ ⟨hx₀, le_csInf ⟨φ x₀, mem_image_of_mem φ hx₀⟩ ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩; exact hmin hz

/-- When `φ` is bounded below on `C`, `0`-minimizers on `C` attain `sInf (φ '' C)`. -/
theorem isApproxMinOn_zero_iff_eq_sInf {φ : X → ℝ} {C : Set X} {x₀ : X} (hbdd : BddBelow (φ '' C)) :
    IsApproxMinOn φ C 0 x₀ ↔ x₀ ∈ C ∧ φ x₀ = sInf (φ '' C) := by
  rw [isApproxMinOn_iff, add_zero]
  exact ⟨fun ⟨hx₀, hle⟩ ↦ ⟨hx₀, le_antisymm hle (csInf_le hbdd (mem_image_of_mem φ hx₀))⟩,
    fun ⟨hx₀, heq⟩ ↦ ⟨hx₀, heq.le⟩⟩

/-- When `φ` is bounded below, global `0`-minimizers are global minimizers of `φ` on `Set.univ`. -/
theorem isApproxMin_zero_iff {φ : X → ℝ} {x₀ : X} (hbdd : BddBelow (range φ)) :
    IsApproxMin φ 0 x₀ ↔ IsMinOn φ univ x₀ := by
  rw [← isApproxMinOn_univ, isApproxMinOn_zero_iff (by simpa only [image_univ] using hbdd)]; simp

/-- When `φ` is bounded below, global `0`-minimizers attain `⨅ z, φ z`. -/
theorem isApproxMin_zero_iff_eq_iInf {φ : X → ℝ} {x₀ : X} (hbdd : BddBelow (range φ)) :
    IsApproxMin φ 0 x₀ ↔ φ x₀ = ⨅ z, φ z := by
  rw [← isApproxMinOn_univ,
    isApproxMinOn_zero_iff_eq_sInf (by simpa only [image_univ] using hbdd)]; simp [iInf]

/-- Every nonempty subset `C` on which `φ` is bounded below admits an `ε`-minimizer `x₀`
satisfying `sInf (φ '' C) ≤ φ x₀ ≤ sInf (φ '' C) + ε` for every `ε > 0`. -/
theorem exists_isApproxMinOn {φ : X → ℝ} {C : Set X} (hne : C.Nonempty)
    (hbdd : BddBelow (φ '' C)) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀, IsApproxMinOn φ C ε x₀ ∧ sInf (φ '' C) ≤ φ x₀ := by
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (hne.image φ) (lt_add_of_pos_right (sInf (φ '' C)) hε)
  exact ⟨x₀, ⟨hx₀, hlt.le⟩, csInf_le hbdd (mem_image_of_mem φ hx₀)⟩

/-- On a nonempty carrier where `φ` is bounded below, an `ε`-minimizer `x₀` satisfying
`(⨅ z, φ z) ≤ φ x₀ ≤ (⨅ z, φ z) + ε` exists for every `ε > 0`. -/
theorem exists_isApproxMin {φ : X → ℝ} [Nonempty X] (hbdd : BddBelow (range φ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ x₀, IsApproxMin φ ε x₀ ∧ (⨅ z, φ z) ≤ φ x₀ := by
  obtain ⟨_, ⟨x₀, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (range_nonempty φ) (lt_add_of_pos_right (sInf (range φ)) hε)
  exact ⟨x₀, by simpa only [isApproxMin_iff, iInf] using hlt.le, ciInf_le hbdd x₀⟩

end ApproxMin

/-! ### Smooth Banach Palais--Smale condition -/

section PalaisSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sequence `u : ℕ → E` is a *Palais--Smale sequence for `φ` at level `c`* if `φ (u n) → c` and
`‖fderiv ℝ φ (u n)‖ → 0` as `n → ∞`. -/
def IsPalaisSmaleSeqAt (φ : E → ℝ) (c : ℝ) (u : ℕ → E) : Prop :=
  Tendsto (φ ∘ u) atTop (𝓝 c) ∧ Tendsto (fun n ↦ ‖fderiv ℝ φ (u n)‖) atTop (𝓝 0)

/-- Definitional equality expanding `IsPalaisSmaleSeqAt φ c u`. -/
theorem isPalaisSmaleSeqAt_def (φ : E → ℝ) (c : ℝ) (u : ℕ → E) :
    IsPalaisSmaleSeqAt φ c u =
      (Tendsto (φ ∘ u) atTop (𝓝 c) ∧ Tendsto (fun n ↦ ‖fderiv ℝ φ (u n)‖) atTop (𝓝 0)) := rfl

/-- Simp characterization of `IsPalaisSmaleSeqAt φ c u` via value and derivative-norm limits. -/
@[simp, grind =] theorem isPalaisSmaleSeqAt_iff {φ : E → ℝ} {c : ℝ} {u : ℕ → E} :
    IsPalaisSmaleSeqAt φ c u ↔
      Tendsto (φ ∘ u) atTop (𝓝 c) ∧ Tendsto (fun n ↦ ‖fderiv ℝ φ (u n)‖) atTop (𝓝 0) := Iff.rfl

/-- Along a Palais--Smale sequence at level `c`, the values `φ (u n)` converge to `c`. -/
theorem IsPalaisSmaleSeqAt.tendsto_apply {φ : E → ℝ} {c : ℝ} {u : ℕ → E}
    (hu : IsPalaisSmaleSeqAt φ c u) : Tendsto (φ ∘ u) atTop (𝓝 c) := hu.1

/-- Along a Palais--Smale sequence, the operator norms `‖fderiv ℝ φ (u n)‖` converge to `0`. -/
theorem IsPalaisSmaleSeqAt.tendsto_norm_fderiv {φ : E → ℝ} {c : ℝ} {u : ℕ → E}
    (hu : IsPalaisSmaleSeqAt φ c u) : Tendsto (fun n ↦ ‖fderiv ℝ φ (u n)‖) atTop (𝓝 0) := hu.2

/-- Along a Palais--Smale sequence, `fderiv ℝ φ (u n) → 0` in the dual operator-norm topology. -/
theorem IsPalaisSmaleSeqAt.tendsto_fderiv {φ : E → ℝ} {c : ℝ} {u : ℕ → E}
    (hu : IsPalaisSmaleSeqAt φ c u) : Tendsto (fun n ↦ fderiv ℝ φ (u n)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr hu.2

/-- The level of a Palais--Smale sequence is uniquely determined. -/
theorem IsPalaisSmaleSeqAt.level_unique {φ : E → ℝ} {c₁ c₂ : ℝ} {u : ℕ → E}
    (h₁ : IsPalaisSmaleSeqAt φ c₁ u) (h₂ : IsPalaisSmaleSeqAt φ c₂ u) : c₁ = c₂ :=
  tendsto_nhds_unique h₁.1 h₂.1

/-- Every strictly increasing subsequence of a Palais--Smale sequence at level `c` is again a
Palais--Smale sequence at level `c`. -/
theorem IsPalaisSmaleSeqAt.comp_strictMono {φ : E → ℝ} {c : ℝ} {u : ℕ → E}
    (hu : IsPalaisSmaleSeqAt φ c u) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsPalaisSmaleSeqAt φ c (u ∘ σ) := ⟨hu.1.comp hσ.tendsto_atTop, hu.2.comp hσ.tendsto_atTop⟩

/-- A functional `φ : E → ℝ` satisfies the *Palais--Smale condition at level `c`* if every
Palais--Smale sequence for `φ` at level `c` admits a norm-convergent subsequence in `E`. -/
def IsPalaisSmaleAt (φ : E → ℝ) (c : ℝ) : Prop :=
  ∀ u : ℕ → E, IsPalaisSmaleSeqAt φ c u →
    ∃ x₀ : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 x₀)

/-- Definitional equality expanding `IsPalaisSmaleAt φ c`. -/
theorem isPalaisSmaleAt_def (φ : E → ℝ) (c : ℝ) :
    IsPalaisSmaleAt φ c = (∀ u : ℕ → E, IsPalaisSmaleSeqAt φ c u →
      ∃ x₀ : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 x₀)) := rfl

/-- Simp characterization of `IsPalaisSmaleAt φ c` via norm-convergent subsequences. -/
@[simp, grind =] theorem isPalaisSmaleAt_iff {φ : E → ℝ} {c : ℝ} :
    IsPalaisSmaleAt φ c ↔ ∀ u : ℕ → E, IsPalaisSmaleSeqAt φ c u →
      ∃ x₀ : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 x₀) := Iff.rfl

/-- A functional `φ : E → ℝ` satisfies the *global Palais--Smale condition* if it satisfies the
Palais--Smale condition at every real level `c`. -/
def IsPalaisSmale (φ : E → ℝ) : Prop := ∀ c : ℝ, IsPalaisSmaleAt φ c

/-- Definitional equality expanding `IsPalaisSmale φ`. -/
theorem isPalaisSmale_def (φ : E → ℝ) : IsPalaisSmale φ = ∀ c : ℝ, IsPalaisSmaleAt φ c := rfl

/-- Simp characterization of `IsPalaisSmale φ` as `IsPalaisSmaleAt φ c` for all `c : ℝ`. -/
@[simp, grind =] theorem isPalaisSmale_iff {φ : E → ℝ} :
    IsPalaisSmale φ ↔ ∀ c : ℝ, IsPalaisSmaleAt φ c := Iff.rfl

/-- Global `TauCeti.IsPalaisSmale` implies `TauCeti.IsPalaisSmaleAt` at every level `c`. -/
theorem IsPalaisSmale.isPalaisSmaleAt {φ : E → ℝ} (h : IsPalaisSmale φ) (c : ℝ) :
    IsPalaisSmaleAt φ c := h c

/-- Shifting `φ` by an additive constant `a` shifts Palais--Smale levels by `a`. -/
theorem isPalaisSmaleSeqAt_add_const {φ : E → ℝ} {c a : ℝ} {u : ℕ → E} :
    IsPalaisSmaleSeqAt (fun x ↦ φ x + a) (c + a) u ↔ IsPalaisSmaleSeqAt φ c u := by
  rw [isPalaisSmaleSeqAt_iff, isPalaisSmaleSeqAt_iff]
  refine and_congr ?_ (by simp only [fderiv_add_const])
  exact ⟨fun h ↦ by simpa only [Function.comp_def, add_sub_cancel_right] using h.sub_const a,
    fun h ↦ by simpa only [Function.comp_def] using h.add_const a⟩

/-- Shifting `φ` by an additive constant `a` shifts the levelwise Palais--Smale condition by `a`. -/
theorem isPalaisSmaleAt_add_const {φ : E → ℝ} {c a : ℝ} :
    IsPalaisSmaleAt (fun x ↦ φ x + a) (c + a) ↔ IsPalaisSmaleAt φ c := by
  simp only [isPalaisSmaleAt_iff, isPalaisSmaleSeqAt_add_const]

/-- The global Palais--Smale condition is invariant under adding a constant to `φ`. -/
theorem isPalaisSmale_add_const {φ : E → ℝ} {a : ℝ} :
    IsPalaisSmale (fun x ↦ φ x + a) ↔ IsPalaisSmale φ := by
  rw [isPalaisSmale_iff, isPalaisSmale_iff]
  refine ⟨fun h c ↦ isPalaisSmaleAt_add_const.mp (h (c + a)), fun h c ↦ ?_⟩
  simpa only [sub_add_cancel] using isPalaisSmaleAt_add_const (a := a).mpr (h (c - a))

/-- Negating `φ` reflects Palais--Smale levels across `0`. -/
theorem isPalaisSmaleSeqAt_neg {φ : E → ℝ} {c : ℝ} {u : ℕ → E} :
    IsPalaisSmaleSeqAt (fun x ↦ -φ x) (-c) u ↔ IsPalaisSmaleSeqAt φ c u := by
  rw [isPalaisSmaleSeqAt_iff, isPalaisSmaleSeqAt_iff]
  have hfderiv : (fun n ↦ ‖fderiv ℝ (fun x ↦ -φ x) (u n)‖) = fun n ↦ ‖fderiv ℝ φ (u n)‖ := by
    ext n; change ‖fderiv ℝ (-φ) (u n)‖ = ‖fderiv ℝ φ (u n)‖; rw [fderiv_neg, norm_neg]
  refine and_congr ?_ (by rw [hfderiv])
  exact ⟨fun h ↦ by simpa only [Function.comp_def, neg_neg] using h.neg,
    fun h ↦ by simpa only [Function.comp_def] using h.neg⟩

/-- Negating `φ` reflects the levelwise Palais--Smale condition across `0`. -/
theorem isPalaisSmaleAt_neg {φ : E → ℝ} {c : ℝ} :
    IsPalaisSmaleAt (fun x ↦ -φ x) (-c) ↔ IsPalaisSmaleAt φ c := by
  simp only [isPalaisSmaleAt_iff, isPalaisSmaleSeqAt_neg]

/-- The global Palais--Smale condition is invariant under negation of `φ`. -/
theorem isPalaisSmale_neg {φ : E → ℝ} :
    IsPalaisSmale (fun x ↦ -φ x) ↔ IsPalaisSmale φ := by
  rw [isPalaisSmale_iff, isPalaisSmale_iff]
  exact ⟨fun h c ↦ isPalaisSmaleAt_neg.mp (h (-c)),
    fun h c ↦ by simpa only [neg_neg] using isPalaisSmaleAt_neg (φ := φ) (c := -c).mpr (h (-c))⟩

end PalaisSmale

/-! ### Quantitative two-parameter Ekeland variational principle -/

section QuantitativeEkeland

/-- **Quantitative two-parameter Ekeland variational principle on a complete subset.** Given `C`
complete in `X`, `φ` lower semicontinuous and bounded below on `C`, `ε > 0`, `lam > 0`, and
`x₀ ∈ C` with `φ x₀ ≤ sInf (φ '' C) + ε`, there exists `y ∈ C` within distance `lam` of `x₀`
strictly minimizing `z ↦ φ z + (ε / lam) * dist z y` over `C`. -/
theorem ekeland_on_isComplete {X : Type*} [MetricSpace X] {C : Set X} (hC : IsComplete C)
    {φ : X → ℝ} (hφ : LowerSemicontinuousOn φ C) (hbdd : BddBelow (φ '' C))
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ : X} (hx₀ : x₀ ∈ C)
    (hmin : φ x₀ ≤ sInf (φ '' C) + ε) :
    ∃ y ∈ C, φ y + (ε / lam) * dist y x₀ ≤ φ x₀ ∧ dist y x₀ ≤ lam ∧
      ∀ z ∈ C, z ≠ y → φ y < φ z + (ε / lam) * dist z y := by
  have : CompleteSpace C := hC.completeSpace_coe
  have hφ_sub : LowerSemicontinuous (C.domRestrict φ) := lowerSemicontinuous_restrict_iff.mpr hφ
  have hbdd_sub : BddBelow (range (C.domRestrict φ)) := by rwa [C.range_domRestrict φ]
  have hslope : 0 < ε / lam := div_pos hε hlam
  obtain ⟨⟨y, hyC⟩, hle, hstrict⟩ := hφ_sub.exists_add_mul_dist_le_and_lt_add_mul_dist
    hbdd_sub hslope ⟨x₀, hx₀⟩
  simp only [domRestrict_apply, Subtype.dist_eq] at hle hstrict
  have hy_inf : sInf (φ '' C) ≤ φ y := csInf_le hbdd (mem_image_of_mem φ hyC)
  have hdist : dist y x₀ ≤ lam := by
    refine le_of_mul_le_mul_left ?_ hslope; rw [div_mul_cancel₀ ε hlam.ne']; linarith
  exact ⟨y, hyC, hle, hdist, fun z hz hzy ↦ hstrict ⟨z, hz⟩ (Subtype.coe_ne_coe.mp hzy)⟩

/-- **Quantitative two-parameter Ekeland variational principle on a closed subset.** Let `C` be
closed in a complete metric space `X` and `φ : X → ℝ` be lower semicontinuous and bounded below on
`C`. For `ε > 0`, `lam > 0`, and `x₀ ∈ C` with `φ x₀ ≤ sInf (φ '' C) + ε`, there exists `y ∈ C`
with `φ y + (ε / lam) * dist y x₀ ≤ φ x₀`, `dist y x₀ ≤ lam`, and
`φ y < φ z + (ε / lam) * dist z y` for all `z ∈ C` with `z ≠ y`. -/
theorem ekeland_on_isClosed {X : Type*} [MetricSpace X] [CompleteSpace X] {C : Set X}
    (hC : IsClosed C) {φ : X → ℝ} (hφ : LowerSemicontinuousOn φ C) (hbdd : BddBelow (φ '' C))
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ : X} (hx₀ : x₀ ∈ C)
    (hmin : φ x₀ ≤ sInf (φ '' C) + ε) :
    ∃ y ∈ C, φ y + (ε / lam) * dist y x₀ ≤ φ x₀ ∧ dist y x₀ ≤ lam ∧
      ∀ z ∈ C, z ≠ y → φ y < φ z + (ε / lam) * dist z y :=
  ekeland_on_isComplete hC.isComplete hφ hbdd hε hlam hx₀ hmin

/-- Dot-notation wrapper for `TauCeti.ekeland_on_isClosed` starting from `TauCeti.IsApproxMinOn`. -/
theorem IsApproxMinOn.exists_ekeland {X : Type*} [MetricSpace X] [CompleteSpace X] {C : Set X}
    {φ : X → ℝ} {ε lam : ℝ} {x₀ : X} (hmin : IsApproxMinOn φ C ε x₀) (hC : IsClosed C)
    (hφ : LowerSemicontinuousOn φ C) (hbdd : BddBelow (φ '' C)) (hε : 0 < ε) (hlam : 0 < lam) :
    ∃ y ∈ C, φ y + (ε / lam) * dist y x₀ ≤ φ x₀ ∧ dist y x₀ ≤ lam ∧
      ∀ z ∈ C, z ≠ y → φ y < φ z + (ε / lam) * dist z y :=
  ekeland_on_isClosed hC hφ hbdd hε hlam hmin.1 hmin.2

/-- **Whole-space two-parameter Ekeland variational principle.** On a complete metric space `X`,
every global `ε`-minimizer `x₀` of a lower semicontinuous bounded-below function `φ : X → ℝ` admits
`y` within distance `lam` strictly minimizing `z ↦ φ z + (ε / lam) * dist z y`. -/
theorem ekeland_two_param {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ)) {ε lam : ℝ} (hε : 0 < ε)
    (hlam : 0 < lam) {x₀ : X} (hmin : φ x₀ ≤ (⨅ z, φ z) + ε) :
    ∃ y, φ y + (ε / lam) * dist y x₀ ≤ φ x₀ ∧ dist y x₀ ≤ lam ∧
      ∀ z, z ≠ y → φ y < φ z + (ε / lam) * dist z y := by
  obtain ⟨y, -, hle, hdist, hstrict⟩ :=
    ekeland_on_isClosed isClosed_univ (lowerSemicontinuousOn_univ_iff.mpr hφ)
      (by simpa only [image_univ] using hbdd) hε hlam (mem_univ x₀)
      (by simpa only [image_univ, iInf] using hmin)
  exact ⟨y, hle, hdist, fun z hzy ↦ hstrict z (mem_univ z) hzy⟩

/-- **Balanced `√ε`-localization Ekeland theorem.** On a complete metric space `X`, given a lower
semicontinuous bounded-below function `φ : X → ℝ`, `ε > 0`, and `x₀` with `φ x₀ ≤ (⨅ z, φ z) + ε`,
there exists `y` with `φ y ≤ φ x₀`, `dist y x₀ ≤ √ε`, and `φ y < φ z + √ε * dist z y` for all
`z ≠ y`. -/
theorem ekeland_sqrt {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ)) {ε : ℝ} (hε : 0 < ε) {x₀ : X}
    (hmin : φ x₀ ≤ (⨅ z, φ z) + ε) :
    ∃ y, φ y ≤ φ x₀ ∧ dist y x₀ ≤ √ε ∧ ∀ z, z ≠ y → φ y < φ z + √ε * dist z y := by
  have hsqrt : 0 < √ε := Real.sqrt_pos.mpr hε
  obtain ⟨y, hle, hdist, hstrict⟩ := ekeland_two_param hφ hbdd hε hsqrt hmin
  rw [Real.div_sqrt] at hle
  exact ⟨y, by nlinarith [hsqrt.le, @dist_nonneg _ _ y x₀], hdist, fun z hzy ↦ by
    simpa only [Real.div_sqrt] using hstrict z hzy⟩

/-- Dot-notation wrapper for `TauCeti.ekeland_sqrt` starting from `TauCeti.IsApproxMin`. -/
theorem IsApproxMin.exists_ekeland_sqrt {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → ℝ} {ε : ℝ} {x₀ : X} (hmin : IsApproxMin φ ε x₀) (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (range φ)) (hε : 0 < ε) :
    ∃ y, φ y ≤ φ x₀ ∧ dist y x₀ ≤ √ε ∧ ∀ z, z ≠ y → φ y < φ z + √ε * dist z y :=
  ekeland_sqrt hφ hbdd hε hmin

end QuantitativeEkeland

/-! ### Caristi's fixed-point theorem, Takahashi's minimization theorem, and converse bridges -/

section CaristiTakahashi

private lemma lowerSemicontinuous_const_mul_nonneg {X : Type*} [TopologicalSpace X] {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) {c : ℝ} (hc : 0 ≤ c) : LowerSemicontinuous (fun x ↦ c * φ x) :=
  (continuous_const.mul continuous_id).comp_lowerSemicontinuous hφ fun _ _ hxy ↦
    mul_le_mul_of_nonneg_left hxy hc

/-- **Set-valued Caristi fixed-point theorem.** Let `φ : X → ℝ` be lower semicontinuous and bounded
below on a complete metric space `X`. If `F : X → Set X` admits for every `x` a point `w ∈ F x`
with `dist x w ≤ φ x - φ w`, then from every `x₀ : X` one reaches `x_star ∈ F x_star` satisfying
`φ x_star + dist x_star x₀ ≤ φ x₀`. -/
theorem caristi_setValued {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ)) {F : X → Set X}
    (hF : ∀ x, ∃ w ∈ F x, dist x w ≤ φ x - φ w) (x₀ : X) :
    ∃ x_star, x_star ∈ F x_star ∧ φ x_star + dist x_star x₀ ≤ φ x₀ := by
  obtain ⟨x_star, hle, hstrict⟩ := hφ.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd one_pos x₀
  simp only [one_mul] at hle hstrict
  obtain ⟨w, hwF, hdist⟩ := hF x_star
  have hwx : w = x_star := by
    by_contra hne; have hlt := hstrict w hne; rw [dist_comm] at hdist; linarith
  exact ⟨x_star, hwx ▸ hwF, hle⟩

/-- **Single-valued Caristi fixed-point theorem.** Let `φ : X → ℝ` be lower semicontinuous and
bounded below on a complete metric space `X`. Every dissipative map `T : X → X` satisfying
`dist x (T x) ≤ φ x - φ (T x)` for all `x` admits, from every `x₀`, a fixed point `x_star` with
`T x_star = x_star` and `φ x_star + dist x_star x₀ ≤ φ x₀`. -/
theorem caristi_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ)) {T : X → X}
    (hT : ∀ x, dist x (T x) ≤ φ x - φ (T x)) (x₀ : X) :
    ∃ x_star, T x_star = x_star ∧ φ x_star + dist x_star x₀ ≤ φ x₀ := by
  obtain ⟨x_star, hx_mem, hle⟩ :=
    caristi_setValued hφ hbdd (F := fun x ↦ {T x}) (fun x ↦ ⟨T x, rfl, hT x⟩) x₀
  exact ⟨x_star, hx_mem.symm, hle⟩

/-- **Takahashi's nonconvex minimization theorem.** Let `φ : X → ℝ` be lower semicontinuous and
bounded below on a nonempty complete metric space `X`. If there exists `γ > 0` such that every
non-minimal point `x` (`⨅ z, φ z < φ x`) admits `w ≠ x` with `φ w + γ * dist w x ≤ φ x`, then `φ`
attains its global minimum on `X`. -/
theorem takahashi_minimization {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ)) {γ : ℝ} (hγ : 0 < γ)
    (htak : ∀ x, ⨅ z, φ z < φ x → ∃ w, w ≠ x ∧ φ w + γ * dist w x ≤ φ x) :
    ∃ x_star, IsMinOn φ univ x_star ∧ φ x_star = ⨅ z, φ z := by
  let ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x_star, -, hstrict⟩ := hφ.exists_add_mul_dist_le_and_lt_add_mul_dist hbdd hγ x₀
  have hle : φ x_star ≤ ⨅ z, φ z := by
    by_contra! hgt; obtain ⟨w, hne, hw⟩ := htak x_star hgt; linarith [hstrict w hne]
  have heq : φ x_star = ⨅ z, φ z := le_antisymm hle (ciInf_le hbdd x_star)
  exact ⟨x_star, fun z _ ↦ heq.trans_le (ciInf_le hbdd z), heq⟩

/-- **Direct converse bridge (Caristi implies Ekeland).** On any metric space `X` (without assuming
completeness), Caristi's localized fixed-point theorem directly implies Ekeland's principle. -/
theorem ekeland_of_caristi {X : Type*} [MetricSpace X]
    (hcar : ∀ (ψ : X → ℝ), LowerSemicontinuous ψ → BddBelow (range ψ) →
      ∀ (T : X → X), (∀ x, dist x (T x) ≤ ψ x - ψ (T x)) →
      ∀ x₀ : X, ∃ x_star, T x_star = x_star ∧ ψ x_star + dist x_star x₀ ≤ ψ x₀)
    {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ)) {ε : ℝ} (hε : 0 < ε)
    (x₀ : X) : ∃ y, φ y + ε * dist y x₀ ≤ φ x₀ ∧ ∀ z, z ≠ y → φ y < φ z + ε * dist z y := by
  classical by_contra! hno
  have hstep (x : X) : ∃ w : X, φ w + ε * dist w x ≤ φ x ∧
      (φ x + ε * dist x x₀ ≤ φ x₀ → w ≠ x) := by
    by_cases hx : φ x + ε * dist x x₀ ≤ φ x₀
    · obtain ⟨w, hne, hw⟩ := hno x hx; exact ⟨w, hw, fun _ ↦ hne⟩
    · exact ⟨x, by simp, fun h ↦ (hx h).elim⟩
  choose T hT_le hT_ne using hstep
  set ψ : X → ℝ := fun x ↦ ε⁻¹ * φ x; have hε_inv : 0 < ε⁻¹ := inv_pos.mpr hε
  obtain ⟨B, hB⟩ := hbdd
  have hψ_bdd : BddBelow (range ψ) := ⟨ε⁻¹ * B, by
    rintro _ ⟨x, rfl⟩; exact mul_le_mul_of_nonneg_left (hB (mem_range_self x)) hε_inv.le⟩
  have hT_car (x : X) : dist x (T x) ≤ ψ x - ψ (T x) := by
    rw [dist_comm]
    calc dist (T x) x = ε⁻¹ * (ε * dist (T x) x) := by rw [inv_mul_cancel_left₀ hε.ne']
      _ ≤ ε⁻¹ * (φ x - φ (T x)) := mul_le_mul_of_nonneg_left (by linarith [hT_le x]) hε_inv.le
      _ = ψ x - ψ (T x) := by simp only [ψ, mul_sub]
  obtain ⟨x_star, hfix, hloc⟩ :=
    hcar ψ (lowerSemicontinuous_const_mul_nonneg hφ hε_inv.le) hψ_bdd T hT_car x₀
  have hx_cone : φ x_star + ε * dist x_star x₀ ≤ φ x₀ := calc
    φ x_star + ε * dist x_star x₀ = ε * (ψ x_star + dist x_star x₀) := by
      simp only [ψ, mul_add, mul_inv_cancel_left₀ hε.ne']
    _ ≤ ε * ψ x₀ := mul_le_mul_of_nonneg_left hloc hε.le
    _ = φ x₀ := mul_inv_cancel_left₀ hε.ne' (φ x₀)
  exact hT_ne x_star hx_cone hfix

/-- **Direct converse bridge (Caristi implies Takahashi).** On any metric space `X` (without
assuming completeness), Caristi's fixed-point theorem directly implies Takahashi's nonconvex
minimization theorem. -/
theorem takahashi_of_caristi {X : Type*} [MetricSpace X]
    (hcar : ∀ (ψ : X → ℝ), LowerSemicontinuous ψ → BddBelow (range ψ) →
      ∀ (T : X → X), (∀ x, dist x (T x) ≤ ψ x - ψ (T x)) → ∃ x_star, T x_star = x_star)
    {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ)) {γ : ℝ} (hγ : 0 < γ)
    (htak : ∀ x, ⨅ z, φ z < φ x → ∃ w, w ≠ x ∧ φ w + γ * dist w x ≤ φ x) :
    ∃ x_star, IsMinOn φ univ x_star ∧ φ x_star = ⨅ z, φ z := by
  classical by_contra! hno
  have hgt (x : X) : ⨅ z, φ z < φ x := lt_of_le_of_ne (ciInf_le hbdd x) fun heq ↦
    hno x (fun z _ ↦ heq.symm.trans_le (ciInf_le hbdd z)) heq.symm
  choose T hT_ne hT_le using fun x ↦ htak x (hgt x)
  set ψ : X → ℝ := fun x ↦ γ⁻¹ * φ x; have hγ_inv : 0 < γ⁻¹ := inv_pos.mpr hγ
  obtain ⟨B, hB⟩ := hbdd
  have hψ_bdd : BddBelow (range ψ) := ⟨γ⁻¹ * B, by
    rintro _ ⟨x, rfl⟩; exact mul_le_mul_of_nonneg_left (hB (mem_range_self x)) hγ_inv.le⟩
  have hT_car (x : X) : dist x (T x) ≤ ψ x - ψ (T x) := by
    rw [dist_comm]
    calc dist (T x) x = γ⁻¹ * (γ * dist (T x) x) := by rw [inv_mul_cancel_left₀ hγ.ne']
      _ ≤ γ⁻¹ * (φ x - φ (T x)) := mul_le_mul_of_nonneg_left (by linarith [hT_le x]) hγ_inv.le
      _ = ψ x - ψ (T x) := by simp only [ψ, mul_sub]
  obtain ⟨x_star, hfix⟩ :=
    hcar ψ (lowerSemicontinuous_const_mul_nonneg hφ hγ_inv.le) hψ_bdd T hT_car
  exact hT_ne x_star hfix

end CaristiTakahashi

/-! ### Weston--Sullivan characterization of metric completeness -/

section MetricCompletenessTFAE

private theorem exists_cauchy_limit_dist_profile {X : Type*} [MetricSpace X] {u : ℕ → X}
    (hu : CauchySeq u) : ∃ φ : X → ℝ, (∀ x, Tendsto (fun n ↦ dist x (u n)) atTop (𝓝 (φ x))) ∧
      (∀ x, 0 ≤ φ x) ∧ LipschitzWith 1 φ ∧ Tendsto (fun m ↦ φ (u m)) atTop (𝓝 0) := by
  have hcauchy (x : X) : CauchySeq (fun n ↦ dist x (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢; intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq, dist_comm x (u m), dist_comm x (u n)]
    exact (abs_dist_sub_le (u m) (u n) x).trans_lt (hN m hm n hn)
  choose φ hφ_lim using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hφ_nonneg (x : X) : 0 ≤ φ x := ge_of_tendsto' (hφ_lim x) (fun _ ↦ dist_nonneg)
  have hφ_lip : LipschitzWith 1 φ := by
    refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_
    simp only [NNReal.coe_one, one_mul]
    exact le_of_tendsto' ((hφ_lim x).dist (hφ_lim z)) fun n ↦
      Real.dist_eq (dist x (u n)) (dist z (u n)) ▸ abs_dist_sub_le x z (u n)
  have hφ_u : Tendsto (fun m ↦ φ (u m)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (δ / 2) (half_pos hδ)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hle : φ (u m) ≤ δ / 2 :=
      le_of_tendsto (hφ_lim (u m)) (eventually_atTop.mpr ⟨N, fun n hn ↦ (hN m hm n hn).le⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ_nonneg (u m))]; linarith
  exact ⟨φ, hφ_lim, hφ_nonneg, hφ_lip, hφ_u⟩

/-- **Sullivan--Weston completeness criterion (weak Ekeland form).** If every `1`-Lipschitz
nonnegative function on `X` satisfies the unlocalized strict Ekeland inequality for `ε ∈ (0, 1)`,
then `X` is complete. -/
theorem completeSpace_of_weak_ekeland {X : Type*} [MetricSpace X]
    (hweak : ∀ (φ : X → ℝ), LipschitzWith 1 φ → (∀ x, 0 ≤ φ x) →
      ∀ ε ∈ Ioo (0 : ℝ) 1, X → ∃ y : X, ∀ z : X, z ≠ y → φ y < φ z + ε * dist z y) :
    CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨φ, hφ_lim, hφ_nonneg, hφ_lip, hφ_u⟩ := exists_cauchy_limit_dist_profile hu
  obtain ⟨y, hy⟩ := hweak φ hφ_lip hφ_nonneg (1 / 2) ⟨by norm_num, by norm_num⟩ (u 0)
  have hy_all (z : X) : φ y ≤ φ z + (1 / 2) * dist y z := by
    rcases eq_or_ne z y with rfl | hzy; · simp
    rw [dist_comm]; exact (hy z hzy).le
  have hy_lim : Tendsto (fun m ↦ φ (u m) + (1 / 2) * dist y (u m)) atTop
      (𝓝 (0 + (1 / 2) * φ y)) := hφ_u.add ((hφ_lim y).const_mul (1 / 2))
  have hy_le : φ y ≤ 0 + (1 / 2) * φ y := ge_of_tendsto' hy_lim fun m ↦ hy_all (u m)
  have hy_zero : φ y = 0 := by linarith [hφ_nonneg y]
  exact ⟨y, tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm, hy_zero] using hφ_lim y)⟩

/-- **Weston's completeness criterion (Caristi form).** If every dissipative map with respect to a
lower semicontinuous nonnegative potential on `X` admits a fixed point whenever `X` is inhabited,
then `X` is complete. -/
theorem completeSpace_of_caristi {X : Type*} [MetricSpace X]
    (hcar : ∀ (ψ : X → ℝ), LowerSemicontinuous ψ → (∀ x, 0 ≤ ψ x) →
      ∀ (T : X → X), (∀ x, dist x (T x) ≤ ψ x - ψ (T x)) → X → ∃ x_star : X, T x_star = x_star) :
    CompleteSpace X := by
  classical refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨φ, hφ_lim, hφ_nonneg, hφ_lip, hφ_u⟩ := exists_cauchy_limit_dist_profile hu
  by_contra! hnot
  have hφ_pos (x : X) : 0 < φ x := lt_of_le_of_ne (hφ_nonneg x) fun hzero ↦ hnot x
    (tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm, ← hzero] using hφ_lim x))
  have hexists_idx (x : X) :
      ∃ m : ℕ, φ (u m) ≤ (1 / 4) * φ x ∧ dist x (u m) ≤ (3 / 2) * φ x := by
    have h₁ := hφ_u.eventually (gt_mem_nhds (by linarith [hφ_pos x] : (0 : ℝ) < (1 / 4) * φ x))
    have h₂ := (hφ_lim x).eventually (gt_mem_nhds (by linarith [hφ_pos x] : φ x < (3 / 2) * φ x))
    exact ((h₁.and h₂).mono fun m hm ↦ ⟨hm.1.le, hm.2.le⟩).exists
  choose idx hidx_φ hidx_dist using hexists_idx
  set T : X → X := fun x ↦ u (idx x); set ψ : X → ℝ := fun x ↦ 2 * φ x
  have hψ_lsc : LowerSemicontinuous ψ := (hφ_lip.continuous.const_mul 2).lowerSemicontinuous
  have hψ_nonneg (x : X) : 0 ≤ ψ x := mul_nonneg zero_le_two (hφ_nonneg x)
  have hT_car (x : X) : dist x (T x) ≤ ψ x - ψ (T x) := by
    simp only [T, ψ]; linarith [hidx_φ x, hidx_dist x]
  obtain ⟨x_star, hfix⟩ := hcar ψ hψ_lsc hψ_nonneg T hT_car (u 0)
  have hcontr : φ (T x_star) ≤ (1 / 4) * φ x_star := hidx_φ x_star
  rw [hfix] at hcontr; linarith [hφ_pos x_star]

/-- **Weston--Sullivan characterization (`CompleteSpace X ↔` Ekeland's variational principle).** -/
theorem completeSpace_iff_ekeland {X : Type*} [MetricSpace X] : CompleteSpace X ↔
    ∀ (φ : X → ℝ), LowerSemicontinuous φ → BddBelow (range φ) → ∀ ε > 0, ∀ x₀ : X,
      ∃ y : X, φ y + ε * dist y x₀ ≤ φ x₀ ∧ ∀ z : X, z ≠ y → φ y < φ z + ε * dist z y := by
  refine ⟨fun hcomp φ hφ hbdd ε hε x₀ ↦
    @LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist X _ hcomp φ hφ hbdd ε hε x₀,
    fun hek ↦ completeSpace_of_weak_ekeland fun φ hlip hnn ε hε x₀ ↦ ?_⟩
  obtain ⟨y, -, hy⟩ :=
    hek φ hlip.continuous.lowerSemicontinuous ⟨0, forall_mem_range.mpr hnn⟩ ε hε.1 x₀
  exact ⟨y, hy⟩

/-- **Weston--Sullivan characterization (`CompleteSpace X ↔` weak `1`-Lipschitz Ekeland).** -/
theorem completeSpace_iff_weak_ekeland {X : Type*} [MetricSpace X] : CompleteSpace X ↔
    ∀ (φ : X → ℝ), LipschitzWith 1 φ → (∀ x, 0 ≤ φ x) →
      ∀ ε ∈ Ioo (0 : ℝ) 1, X → ∃ y : X, ∀ z : X, z ≠ y → φ y < φ z + ε * dist z y := by
  refine ⟨fun hcomp φ hlip hnn ε hε x₀ ↦ ?_, completeSpace_of_weak_ekeland⟩
  obtain ⟨y, -, hy⟩ :=
    @LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist X _ hcomp φ
      hlip.continuous.lowerSemicontinuous ⟨0, forall_mem_range.mpr hnn⟩ ε hε.1 x₀
  exact ⟨y, hy⟩

/-- **Weston--Sullivan characterization (`CompleteSpace X ↔` Caristi's fixed-point property).** -/
theorem completeSpace_iff_caristi {X : Type*} [MetricSpace X] : CompleteSpace X ↔
    ∀ (ψ : X → ℝ), LowerSemicontinuous ψ → (∀ x, 0 ≤ ψ x) →
      ∀ (T : X → X), (∀ x, dist x (T x) ≤ ψ x - ψ (T x)) → X → ∃ x_star : X, T x_star = x_star := by
  refine ⟨fun hcomp ψ hψ hnn T hT x₀ ↦ ?_, completeSpace_of_caristi⟩
  obtain ⟨x_star, hfix, -⟩ :=
    @caristi_fixedPoint X _ hcomp ψ hψ ⟨0, forall_mem_range.mpr hnn⟩ T hT x₀
  exact ⟨x_star, hfix⟩

/-- Pairwise equivalence between Ekeland's variational principle and the weak `1`-Lipschitz Ekeland
principle on any metric space. -/
theorem ekeland_iff_weak_ekeland {X : Type*} [MetricSpace X] :
    (∀ (φ : X → ℝ), LowerSemicontinuous φ → BddBelow (range φ) →
      ∀ ε > 0, ∀ x₀ : X,
        ∃ y : X, φ y + ε * dist y x₀ ≤ φ x₀ ∧ ∀ z : X, z ≠ y → φ y < φ z + ε * dist z y) ↔
    (∀ (φ : X → ℝ), LipschitzWith 1 φ → (∀ x, 0 ≤ φ x) →
      ∀ ε ∈ Ioo (0 : ℝ) 1, X → ∃ y : X, ∀ z : X, z ≠ y → φ y < φ z + ε * dist z y) :=
  completeSpace_iff_ekeland.symm.trans completeSpace_iff_weak_ekeland

/-- Pairwise equivalence between Ekeland's variational principle and Caristi's fixed-point property
on any metric space. -/
theorem ekeland_iff_caristi {X : Type*} [MetricSpace X] :
    (∀ (φ : X → ℝ), LowerSemicontinuous φ → BddBelow (range φ) →
      ∀ ε > 0, ∀ x₀ : X,
        ∃ y : X, φ y + ε * dist y x₀ ≤ φ x₀ ∧ ∀ z : X, z ≠ y → φ y < φ z + ε * dist z y) ↔
    (∀ (ψ : X → ℝ), LowerSemicontinuous ψ → (∀ x, 0 ≤ ψ x) →
      ∀ (T : X → X), (∀ x, dist x (T x) ≤ ψ x - ψ (T x)) →
        X → ∃ x_star : X, T x_star = x_star) :=
  completeSpace_iff_ekeland.symm.trans completeSpace_iff_caristi

/-- Pairwise equivalence between the weak `1`-Lipschitz Ekeland principle and Caristi's fixed-point
property on any metric space. -/
theorem weak_ekeland_iff_caristi {X : Type*} [MetricSpace X] :
    (∀ (φ : X → ℝ), LipschitzWith 1 φ → (∀ x, 0 ≤ φ x) →
      ∀ ε ∈ Ioo (0 : ℝ) 1, X → ∃ y : X, ∀ z : X, z ≠ y → φ y < φ z + ε * dist z y) ↔
    (∀ (ψ : X → ℝ), LowerSemicontinuous ψ → (∀ x, 0 ≤ ψ x) →
      ∀ (T : X → X), (∀ x, dist x (T x) ≤ ψ x - ψ (T x)) →
        X → ∃ x_star : X, T x_star = x_star) :=
  completeSpace_iff_weak_ekeland.symm.trans completeSpace_iff_caristi

/-- **Weston--Sullivan characterization of metric completeness (`List.TFAE`).** -/
theorem completeSpace_ekeland_caristi_tfae (X : Type*) [MetricSpace X] : List.TFAE [
    CompleteSpace X,
    ∀ (φ : X → ℝ), LowerSemicontinuous φ → BddBelow (range φ) → ∀ ε > 0, ∀ x₀ : X,
      ∃ y : X, φ y + ε * dist y x₀ ≤ φ x₀ ∧ ∀ z : X, z ≠ y → φ y < φ z + ε * dist z y,
    ∀ (φ : X → ℝ), LipschitzWith 1 φ → (∀ x, 0 ≤ φ x) →
      ∀ ε ∈ Ioo (0 : ℝ) 1, X → ∃ y : X, ∀ z : X, z ≠ y → φ y < φ z + ε * dist z y,
    ∀ (ψ : X → ℝ), LowerSemicontinuous ψ → (∀ x, 0 ≤ ψ x) → ∀ (T : X → X),
      (∀ x, dist x (T x) ≤ ψ x - ψ (T x)) → X → ∃ x_star : X, T x_star = x_star] := by
  tfae_have 1 ↔ 2 := completeSpace_iff_ekeland
  tfae_have 1 ↔ 3 := completeSpace_iff_weak_ekeland
  tfae_have 1 ↔ 4 := completeSpace_iff_caristi
  tfae_finish

end MetricCompletenessTFAE

/-! ### Metric-slope and smooth Banach Palais--Smale minimization -/

section PalaisSmaleMinimization

private lemma tendsto_inv_add_one_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private lemma tendsto_const_add_inv_sq_nat (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c + (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 c) := by
  have hsq : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_inv_add_one_nat.pow 2
  simpa only [add_zero] using (tendsto_const_nhds (x := c)).add hsq

/-- At any point `y` satisfying `φ y ≤ φ z + γ * dist z y` for all `z ≠ y` (`0 ≤ γ`), the
descending slope `TauCeti.descendingSlope` is at most `ENNReal.ofReal γ`. -/
theorem descendingSlope_le_of_forall_ne_le_add_mul_dist {X : Type*} [MetricSpace X] {φ : X → ℝ}
    {y : X} {γ : ℝ} (hγ : 0 ≤ γ) (h : ∀ z, z ≠ y → φ y ≤ φ z + γ * dist z y) :
    descendingSlope (fun x ↦ (φ x : EReal)) y ≤ ENNReal.ofReal γ := by
  refine descendingSlope_le_of_eventually_le ?_
  filter_upwards [self_mem_nhdsWithin] with z hzy
  rw [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, ← ENNReal.ofReal_mul hγ]
  refine ENNReal.ofReal_le_ofReal ?_
  have hz := h z hzy; rw [dist_comm] at hz; linarith

/-- **Metric-slope Ekeland localization.** On a complete metric space `X`, given `φ : X → ℝ` lower
semicontinuous and bounded below, `ε > 0`, and `x₀` with `φ x₀ ≤ (⨅ z, φ z) + ε`, there exists `y`
with `φ y ≤ φ x₀`, `dist y x₀ ≤ √ε`, and `descendingSlope (fun x ↦ (φ x : EReal)) y ≤ ofReal √ε`. -/
theorem ekeland_descendingSlope_le_sqrt {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ)) {ε : ℝ} (hε : 0 < ε) {x₀ : X}
    (hmin : φ x₀ ≤ (⨅ z, φ z) + ε) :
    ∃ y, φ y ≤ φ x₀ ∧ dist y x₀ ≤ √ε ∧
      descendingSlope (fun x ↦ (φ x : EReal)) y ≤ ENNReal.ofReal √ε := by
  obtain ⟨y, hle, hdist, hstrict⟩ := ekeland_sqrt hφ hbdd hε hmin
  exact ⟨y, hle, hdist,
    descendingSlope_le_of_forall_ne_le_add_mul_dist (Real.sqrt_nonneg ε) fun z hzy ↦
      (hstrict z hzy).le⟩

/-- **Existence of an asymptotically slope-stationary minimizing sequence.** Every lower
semicontinuous bounded-below `φ : X → ℝ` on a nonempty complete metric space `X` admits `u : ℕ → X`
with `φ (u n) → ⨅ z, φ z` and `TauCeti.descendingSlope (fun x ↦ (φ x : EReal)) (u n) → 0`. -/
theorem exists_tendsto_iInf_and_descendingSlope_zero {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ)) :
    ∃ u : ℕ → X, Tendsto (φ ∘ u) atTop (𝓝 (⨅ z, φ z)) ∧
      Tendsto (fun n ↦ descendingSlope (fun x ↦ (φ x : EReal)) (u n)) atTop (𝓝 0) := by
  have hstep (n : ℕ) : ∃ y : X, φ y ≤ (⨅ z, φ z) + (((n : ℝ) + 1)⁻¹) ^ 2 ∧
      descendingSlope (fun x ↦ (φ x : EReal)) y ≤ ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
    have hinv : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨x₀, hx₀, -⟩ := exists_isApproxMin hbdd (sq_pos_of_pos hinv)
    obtain ⟨y, hle, -, hslope⟩ := ekeland_descendingSlope_le_sqrt hφ hbdd (sq_pos_of_pos hinv) hx₀
    rw [Real.sqrt_sq hinv.le] at hslope; exact ⟨y, hle.trans hx₀, hslope⟩
  choose u hu_val hu_slope using hstep
  have hofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_inv_add_one_nat
  exact ⟨u,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_add_inv_sq_nat (⨅ z, φ z)) (fun n ↦ ciInf_le hbdd (u n)) hu_val,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal
      (fun _ ↦ bot_le) hu_slope⟩

/-- On a real normed space `E`, if `φ : E → ℝ` is Fréchet differentiable at `y` and satisfies
`φ y ≤ φ z + γ * dist z y` for all `z ≠ y` (`0 ≤ γ`), then `‖fderiv ℝ φ y‖ ≤ γ`. -/
theorem norm_fderiv_le_of_forall_ne_le_add_mul_dist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {y : E} (hf : DifferentiableAt ℝ φ y) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ z, z ≠ y → φ y ≤ φ z + γ * dist z y) : ‖fderiv ℝ φ y‖ ≤ γ := by
  have hslope := descendingSlope_le_of_forall_ne_le_add_mul_dist hγ h
  have hnorm : ENNReal.ofReal ‖fderiv ℝ φ y‖ ≤ ENNReal.ofReal γ := by
    rw [ofReal_norm]; exact hf.hasFDerivAt.descendingSlope_eq.symm.trans_le hslope
  exact (ENNReal.ofReal_le_ofReal_iff hγ).mp hnorm

/-- **Two-parameter smooth Banach Ekeland localization.** For `φ : E → ℝ` everywhere Fréchet
differentiable and bounded below on a real Banach space `E`, `ε > 0`, `lam > 0`, and
`φ x₀ ≤ (⨅ z, φ z) + ε`, there exists `y : E` with `φ y + (ε / lam) * ‖y - x₀‖ ≤ φ x₀`,
`‖y - x₀‖ ≤ lam`, and `‖fderiv ℝ φ y‖ ≤ ε / lam`. -/
theorem ekeland_norm_fderiv_le_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} (hφ : Differentiable ℝ φ) (hbdd : BddBelow (range φ))
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ : E} (hmin : φ x₀ ≤ (⨅ z, φ z) + ε) :
    ∃ y : E, φ y + (ε / lam) * ‖y - x₀‖ ≤ φ x₀ ∧ ‖y - x₀‖ ≤ lam ∧
      ‖fderiv ℝ φ y‖ ≤ ε / lam := by
  obtain ⟨y, hle, hdist, hstrict⟩ :=
    ekeland_two_param hφ.continuous.lowerSemicontinuous hbdd hε hlam hmin
  rw [dist_eq_norm] at hle hdist
  exact ⟨y, hle, hdist, norm_fderiv_le_of_forall_ne_le_add_mul_dist (hφ y) (div_pos hε hlam).le
    fun z hzy ↦ (hstrict z hzy).le⟩

/-- **Balanced `√ε` smooth Banach Ekeland localization.** For `φ : E → ℝ` everywhere Fréchet
differentiable and bounded below on a real Banach space `E`, `ε > 0`, and `φ x₀ ≤ (⨅ z, φ z) + ε`,
there exists `y : E` with `φ y ≤ φ x₀`, `‖y - x₀‖ ≤ √ε`, and `‖fderiv ℝ φ y‖ ≤ √ε`. -/
theorem ekeland_norm_fderiv_le_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} (hφ : Differentiable ℝ φ) (hbdd : BddBelow (range φ))
    {ε : ℝ} (hε : 0 < ε) {x₀ : E} (hmin : φ x₀ ≤ (⨅ z, φ z) + ε) :
    ∃ y : E, φ y ≤ φ x₀ ∧ ‖y - x₀‖ ≤ √ε ∧ ‖fderiv ℝ φ y‖ ≤ √ε := by
  obtain ⟨y, hle, hdist, hstrict⟩ :=
    ekeland_sqrt hφ.continuous.lowerSemicontinuous hbdd hε hmin
  rw [dist_eq_norm] at hdist
  exact ⟨y, hle, hdist, norm_fderiv_le_of_forall_ne_le_add_mul_dist (hφ y) (Real.sqrt_nonneg ε)
    fun z hzy ↦ (hstrict z hzy).le⟩

/-- **Existence of a Palais--Smale sequence at the infimum level.** Every everywhere Fréchet
differentiable bounded-below functional `φ : E → ℝ` on a real Banach space `E` admits a
Palais--Smale sequence at level `⨅ z, φ z`. -/
theorem exists_isPalaisSmaleSeqAt_iInf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} (hφ : Differentiable ℝ φ) (hbdd : BddBelow (range φ)) :
    ∃ u : ℕ → E, IsPalaisSmaleSeqAt φ (⨅ z, φ z) u := by
  have hstep (n : ℕ) : ∃ y : E, φ y ≤ (⨅ z, φ z) + (((n : ℝ) + 1)⁻¹) ^ 2 ∧
      ‖fderiv ℝ φ y‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    have hinv : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨x₀, hx₀, -⟩ := exists_isApproxMin hbdd (sq_pos_of_pos hinv)
    obtain ⟨y, hle, -, hdf⟩ := ekeland_norm_fderiv_le_sqrt hφ hbdd (sq_pos_of_pos hinv) hx₀
    rw [Real.sqrt_sq hinv.le] at hdf; exact ⟨y, hle.trans hx₀, hdf⟩
  choose u hu_val hu_df using hstep
  exact ⟨u,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_add_inv_sq_nat (⨅ z, φ z)) (fun n ↦ ciInf_le hbdd (u n)) hu_val,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_add_one_nat
      (fun _ ↦ norm_nonneg _) hu_df⟩

/-- **Smooth Banach Palais--Smale minimization theorem.** Let `φ : E → ℝ` be everywhere Fréchet
differentiable and bounded below on a real Banach space `E`. If `φ` satisfies `IsPalaisSmaleAt` at
level `⨅ z, φ z`, then `φ` attains its global minimum at a critical point `x_star`. -/
theorem exists_isMinOn_and_fderiv_eq_zero_of_isPalaisSmaleAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ : Differentiable ℝ φ)
    (hbdd : BddBelow (range φ)) (hps : IsPalaisSmaleAt φ (⨅ z, φ z)) :
    ∃ x_star : E, IsMinOn φ univ x_star ∧ φ x_star = ⨅ z, φ z ∧ fderiv ℝ φ x_star = 0 := by
  obtain ⟨u, hu⟩ := exists_isPalaisSmaleSeqAt_iInf hφ hbdd
  obtain ⟨x_star, σ, hσ, hlim⟩ := hps u hu
  have heq : φ x_star = ⨅ z, φ z :=
    tendsto_nhds_unique ((hφ.continuous.tendsto x_star).comp hlim) (hu.1.comp hσ.tendsto_atTop)
  have hmin : IsMinOn φ univ x_star := fun z _ ↦ heq.trans_le (ciInf_le hbdd z)
  exact ⟨x_star, hmin, heq, (hmin.isLocalMin univ_mem).fderiv_eq_zero⟩

/-- Global `TauCeti.IsPalaisSmale` specialization of
`TauCeti.exists_isMinOn_and_fderiv_eq_zero_of_isPalaisSmaleAt`. -/
theorem IsPalaisSmale.exists_isMinOn_and_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hps : IsPalaisSmale φ)
    (hφ : Differentiable ℝ φ) (hbdd : BddBelow (range φ)) :
    ∃ x_star : E, IsMinOn φ univ x_star ∧ φ x_star = ⨅ z, φ z ∧ fderiv ℝ φ x_star = 0 :=
  exists_isMinOn_and_fderiv_eq_zero_of_isPalaisSmaleAt hφ hbdd (hps (⨅ z, φ z))

end PalaisSmaleMinimization

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive and negative non-tautology witnesses on any nontrivial real inner product space `E` for
`TauCeti.IsApproxMinOn`, `TauCeti.IsApproxMin`, and `TauCeti.IsPalaisSmaleSeqAt`. -/
theorem exists_approxMin_and_not_approxMin_and_not_palaisSmaleSeqAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (φ : E → ℝ) (C : Set E) (ε : ℝ) (x₁ x₂ : E) (u₁ u₂ : ℕ → E),
      Differentiable ℝ φ ∧ 0 < ε ∧ x₁ ∈ C ∧ x₂ ∈ C ∧
        IsApproxMinOn φ C ε x₁ ∧ ¬ IsApproxMinOn φ C ε x₂ ∧
        IsApproxMin φ ε x₁ ∧ ¬ IsApproxMin φ ε x₂ ∧ IsPalaisSmaleSeqAt φ 0 u₁ ∧
        Tendsto (φ ∘ u₂) atTop (𝓝 (φ x₂)) ∧ ∀ c, ¬ IsPalaisSmaleSeqAt φ c u₂ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let φ : E → ℝ := fun x ↦ ‖x‖ ^ 2; let C : Set E := Metric.closedBall 0 ‖v₀‖
  have hv₀_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  have h0C : (0 : E) ∈ C := Metric.mem_closedBall_self (norm_nonneg v₀)
  have hvC : v₀ ∈ C := by simp [C]
  have hsInf : sInf (φ '' C) = 0 := le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact sq_nonneg ‖z‖⟩ ⟨0, h0C, by simp [φ]⟩)
    (le_csInf ⟨0, 0, h0C, by simp [φ]⟩ (by rintro _ ⟨z, _, rfl⟩; exact sq_nonneg ‖z‖))
  have hiInf : (⨅ z, φ z) = 0 := le_antisymm
    ((ciInf_le ⟨0, forall_mem_range.mpr fun z ↦ sq_nonneg ‖z‖⟩ 0).trans_eq (by simp))
    (le_ciInf fun z ↦ sq_nonneg ‖z‖)
  have hdf (x : E) : fderiv ℝ φ x = (2 : ℕ) • innerSL ℝ x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv
  have hdf_ne : ‖fderiv ℝ φ v₀‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ by
    have hv : ((2 : ℕ) • innerSL ℝ v₀) v₀ = 0 := by rw [← hdf v₀, h0]; rfl
    have hv' : (2 : ℝ) * ‖v₀‖ ^ 2 = 0 := by simpa [real_inner_self_eq_norm_sq] using hv
    linarith
  exact ⟨φ, C, ‖v₀‖ ^ 2 / 2, 0, v₀, fun _ ↦ 0, fun _ ↦ v₀,
    Differentiable.norm_sq ℝ differentiable_id, half_pos hv₀_pos, h0C, hvC,
    ⟨h0C, by change ‖(0 : E)‖ ^ 2 ≤ _; rw [hsInf, zero_add, norm_zero, sq, mul_zero]; positivity⟩,
    fun h ↦ by linarith [h.2, hsInf, show φ v₀ = ‖v₀‖ ^ 2 from rfl],
    isApproxMin_iff.mpr
      (by change ‖(0 : E)‖ ^ 2 ≤ _; rw [hiInf, zero_add, norm_zero, sq, mul_zero]; positivity),
    fun h ↦ by rw [isApproxMin_iff, hiInf] at h; linarith [show φ v₀ = ‖v₀‖ ^ 2 from rfl],
    ⟨by simp [Function.comp_def, φ], by simp [hdf 0]⟩,
    tendsto_const_nhds, fun _ hps ↦ hdf_ne (tendsto_nhds_unique tendsto_const_nhds hps.2)⟩

/-- Concrete negative witness for `TauCeti.IsApproxMin` on `ℝ`: `x ↦ x ^ 2` at `1` is not a
`(1 / 2)`-minimizer since its global infimum is `0`. -/
theorem not_isApproxMin_sq_one_half : ¬ IsApproxMin (fun x : ℝ ↦ x ^ 2) (1 / 2) 1 := by
  have hiInf : (⨅ x : ℝ, x ^ 2) = 0 :=
    le_antisymm ((ciInf_le ⟨0, forall_mem_range.mpr sq_nonneg⟩ (0 : ℝ)).trans_eq (by norm_num))
      (le_ciInf sq_nonneg)
  rw [isApproxMin_iff, hiInf]
  norm_num

/-- Concrete negative witness for `TauCeti.IsApproxMinOn` on `ℝ`: `x ↦ x ^ 2` at `1` is not a
`(1 / 2)`-minimizer on `Set.univ`. -/
theorem not_isApproxMinOn_sq_univ_one_half :
    ¬ IsApproxMinOn (fun x : ℝ ↦ x ^ 2) univ (1 / 2) 1 :=
  fun h ↦ not_isApproxMin_sq_one_half (isApproxMinOn_univ.mp h)

/-- On a proper real normed space, every functional with bounded sublevel sets satisfies the global
Palais--Smale condition. -/
theorem isPalaisSmale_of_bounded_sublevels {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {φ : E → ℝ} (hcoerc : ∀ c : ℝ, ∃ R : ℝ, ∀ x : E, φ x ≤ c → ‖x‖ ≤ R) :
    IsPalaisSmale φ := by
  intro c u hu
  obtain ⟨R, hR⟩ := hcoerc (c + 1)
  have hev : ∀ᶠ n in atTop, u n ∈ Metric.closedBall (0 : E) R := by
    filter_upwards [hu.1.eventually (gt_mem_nhds (lt_add_one c))] with n hn
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR (u n) hn.le
  obtain ⟨x₀, -, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq' hev.frequently
  exact ⟨x₀, σ, hσ, hlim⟩

/-- **Positive nontrivial Palais--Smale witness.** The squared Euclidean norm `x ↦ ‖x‖ ^ 2` on
`EuclideanSpace ℝ (Fin 2)` satisfies the global Palais--Smale condition. -/
theorem isPalaisSmale_norm_sq_euclidean_fin_two :
    IsPalaisSmale (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
  refine isPalaisSmale_of_bounded_sublevels fun c ↦ ⟨max 1 c, fun x hx ↦ ?_⟩
  rcases le_total ‖x‖ 1 with hle | hge
  · exact hle.trans (le_max_left 1 c)
  · exact ((by nlinarith : ‖x‖ ≤ ‖x‖ ^ 2).trans hx).trans (le_max_right 1 c)

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` simultaneously satisfying smoothness,
boundedness below, the global Palais--Smale condition, and non-constancy. -/
theorem exists_differentiable_bddBelow_isPalaisSmale_euclidean_fin_two :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ, Differentiable ℝ φ ∧ BddBelow (range φ) ∧
      IsPalaisSmale φ ∧ ∃ x : EuclideanSpace ℝ (Fin 2), φ x ≠ ⨅ z, φ z := by
  have hbdd : BddBelow (range fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) :=
    ⟨0, forall_mem_range.mpr fun z ↦ sq_nonneg ‖z‖⟩
  refine ⟨fun x ↦ ‖x‖ ^ 2, Differentiable.norm_sq ℝ differentiable_id, hbdd,
    isPalaisSmale_norm_sq_euclidean_fin_two, ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have he₀ : e₀ ≠ 0 := by
    intro h0; have hval := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0; norm_num [e₀] at hval
  have hinf : (⨅ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2) = 0 :=
    le_antisymm (by simpa using ciInf_le hbdd (0 : EuclideanSpace ℝ (Fin 2)))
      (le_ciInf fun z ↦ sq_nonneg ‖z‖)
  exact ⟨e₀, hinf ▸ (sq_pos_of_pos (norm_pos_iff.mpr he₀)).ne'⟩

/-- **Negative Palais--Smale sequence witness.** On `ℝ`, `x ↦ Real.exp (-x)` admits `u n = (n : ℝ)`
as a Palais--Smale sequence at its infimum level `0`. -/
theorem isPalaisSmaleSeqAt_exp_neg_natCast :
    IsPalaisSmaleSeqAt (fun x : ℝ ↦ Real.exp (-x)) 0 (fun n : ℕ ↦ (n : ℝ)) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  refine ⟨hexp, ?_⟩
  have hnorm_eq (x : ℝ) : ‖fderiv ℝ (fun y : ℝ ↦ Real.exp (-y)) x‖ = Real.exp (-x) := by
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * -1) x :=
      (hasDerivAt_neg x).exp
    rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs,
      mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos (-x))]
  simpa only [hnorm_eq] using hexp

/-- The infimum of `x ↦ Real.exp (-x)` over `ℝ` equals `0`. -/
theorem iInf_exp_neg : (⨅ x : ℝ, Real.exp (-x)) = 0 := by
  have hbdd : BddBelow (range fun x : ℝ ↦ Real.exp (-x)) :=
    ⟨0, forall_mem_range.mpr fun x ↦ (Real.exp_pos (-x)).le⟩
  exact le_antisymm
    (ge_of_tendsto' isPalaisSmaleSeqAt_exp_neg_natCast.1 fun n ↦ ciInf_le hbdd (n : ℝ))
    (le_ciInf fun x ↦ (Real.exp_pos (-x)).le)

/-- **Failure of the Palais--Smale condition at the infimum.** Although `x ↦ Real.exp (-x)` is
smooth and bounded below on `ℝ` with infimum `0`, it fails `IsPalaisSmaleAt` at level `0`. -/
theorem not_isPalaisSmaleAt_exp_neg_zero : ¬ IsPalaisSmaleAt (fun x : ℝ ↦ Real.exp (-x)) 0 := by
  intro hps
  obtain ⟨x₀, σ, hσ, hlim⟩ := hps (fun n : ℕ ↦ (n : ℝ)) isPalaisSmaleSeqAt_exp_neg_natCast
  have hcont : Tendsto (fun k ↦ Real.exp (-(σ k : ℝ))) atTop (𝓝 (Real.exp (-x₀))) :=
    ((Real.continuous_exp.comp continuous_neg).tendsto x₀).comp hlim
  have hzero : Tendsto (fun k ↦ Real.exp (-(σ k : ℝ))) atTop (𝓝 0) :=
    isPalaisSmaleSeqAt_exp_neg_natCast.1.comp hσ.tendsto_atTop
  exact Real.exp_ne_zero (-x₀) (tendsto_nhds_unique hcont hzero)

/-- The functional `x ↦ Real.exp (-x)` fails the global Palais--Smale condition on `ℝ`. -/
theorem not_isPalaisSmale_exp_neg : ¬ IsPalaisSmale (fun x : ℝ ↦ Real.exp (-x)) :=
  fun h ↦ not_isPalaisSmaleAt_exp_neg_zero (h 0)

/-- The smooth bounded-below functional `x ↦ Real.exp (-x)` admits no global minimizer on `ℝ`. -/
theorem not_exists_isMinOn_exp_neg :
    ¬ ∃ x_star : ℝ, IsMinOn (fun x : ℝ ↦ Real.exp (-x)) univ x_star := by
  rintro ⟨x_star, hmin⟩
  have hle : Real.exp (-x_star) ≤ Real.exp (-(x_star + 1)) := hmin (mem_univ (x_star + 1))
  linarith [Real.exp_lt_exp.mpr (by linarith : -(x_star + 1) < -x_star)]

/-- **Incomplete-space Caristi counterexample.** On `Set.Ioo (0 : ℝ) 1`, the continuous nonnegative
potential `ψ x = x` and halving map `T x = x / 2` satisfy `dist x (T x) ≤ ψ x - ψ (T x)` identically
yet admit no fixed point. -/
theorem exists_caristi_map_without_fixedPoint_Ioo :
    ∃ (ψ : Ioo (0 : ℝ) 1 → ℝ) (T : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1),
      LowerSemicontinuous ψ ∧ (∀ x, 0 ≤ ψ x) ∧
        (∀ x, dist x (T x) ≤ ψ x - ψ (T x)) ∧ ∀ x, T x ≠ x := by
  refine ⟨fun x ↦ (x : ℝ), fun x ↦ ⟨(x : ℝ) / 2, by constructor <;> linarith [x.property.1,
    x.property.2]⟩,
    continuous_subtypeVal.lowerSemicontinuous, fun x ↦ x.property.1.le, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Subtype.dist_eq, Real.dist_eq]; exact (abs_of_pos (by linarith [x.property.1])).le
  · have hval : (x : ℝ) / 2 = (x : ℝ) := Subtype.ext_iff.mp hx; linarith [x.property.1]

/-- **Incomplete-space Ekeland counterexample.** On `Set.Ioo (0 : ℝ) 1`, `φ x = x` (`1`-Lipschitz
and nonnegative) admits no Ekeland point for any slope `ε ∈ Set.Ioo 0 1`. -/
theorem not_exists_ekeland_point_Ioo {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    LipschitzWith 1 (fun x : Ioo (0 : ℝ) 1 ↦ (x : ℝ)) ∧
      (∀ x : Ioo (0 : ℝ) 1, 0 ≤ (x : ℝ)) ∧
      ¬ ∃ y : Ioo (0 : ℝ) 1, ∀ z : Ioo (0 : ℝ) 1, z ≠ y →
        (y : ℝ) < (z : ℝ) + ε * dist z y := by
  refine ⟨LipschitzWith.subtypeVal _, fun x ↦ x.property.1.le, ?_⟩
  rintro ⟨y, hy⟩
  let z : Ioo (0 : ℝ) 1 := ⟨(y : ℝ) / 2, by constructor <;> linarith [y.property.1, y.property.2]⟩
  have hzy : z ≠ y := by
    intro heq; have hval : (y : ℝ) / 2 = (y : ℝ) := Subtype.ext_iff.mp heq; linarith [y.property.1]
  have hlt := hy z hzy
  rw [Subtype.dist_eq, Real.dist_eq] at hlt
  have habs : |(y : ℝ) / 2 - (y : ℝ)| = (y : ℝ) / 2 := by
    rw [show (y : ℝ) / 2 - (y : ℝ) = -((y : ℝ) / 2) by ring, abs_neg,
      abs_of_pos (half_pos y.property.1)]
  change (y : ℝ) < (y : ℝ) / 2 + ε * |(y : ℝ) / 2 - (y : ℝ)| at hlt
  rw [habs] at hlt; nlinarith [y.property.1, hε.2]

/-- Witness that `Set.Ioo (0 : ℝ) 1` is a nontrivial incomplete metric space, deduced directly from
the Weston--Sullivan characterization `TauCeti.completeSpace_iff_caristi`. -/
theorem not_completeSpace_Ioo_zero_one :
    Nontrivial (Ioo (0 : ℝ) 1) ∧ ¬ CompleteSpace (Ioo (0 : ℝ) 1) := by
  refine ⟨⟨⟨1 / 3, by norm_num⟩, ⟨2 / 3, by norm_num⟩, fun h ↦ by
    have hval := Subtype.ext_iff.mp h; norm_num at hval⟩, ?_⟩
  rw [completeSpace_iff_caristi]; push Not
  obtain ⟨ψ, T, hψ, hnn, hcar, hnofix⟩ := exists_caristi_map_without_fixedPoint_Ioo
  exact ⟨ψ, hψ, hnn, T, hcar, ⟨1 / 2, by norm_num⟩, hnofix⟩

end Witnesses

end TauCeti
