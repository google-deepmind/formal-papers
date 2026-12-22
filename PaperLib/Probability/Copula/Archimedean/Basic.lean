module

public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Dependence.Copula.SurvivalSklar

import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Midpoint.Continuity

/-!
# Finite Archimedean Generators, Truncated Pseudo-Inverses, and Schweizer–Sklar Theorem

This module develops finite Archimedean pre-generators and generators `φ : ℝ → ℝ` on `[0, 1]`,
their truncated pseudo-inverses `φ^{[-1]}` on `[0, ∞)`, the pseudo-inverse Galois calculus and
convexity transfer, commutative associative monoid laws and positive scalar invariance for the
generated binary operation `C_φ(u, v) = φ^{[-1]}(φ(u) + φ(v))`, the Schweizer–Sklar convexity
characterization of bivariate copulas, bundled finite Archimedean copulas
`Copula.ofFiniteArchimedean`, and canonical interior zero divisors.

## Main declarations

* `ProbabilityTheory.IsFiniteArchimedeanPreGenerator`,
  `ProbabilityTheory.IsFiniteArchimedeanGenerator`, `ProbabilityTheory.archimedeanPseudoInv`,
  `ProbabilityTheory.archimedeanPseudoInvUnit`, `ProbabilityTheory.archimedeanOp`,
  `ProbabilityTheory.archimedeanOpUnit`: finite Archimedean pre-generators and generators,
  truncated pseudo-inverse, and generated binary operation.
* `ProbabilityTheory.archimedeanPseudoInv_le_iff`,
  `ProbabilityTheory.convexOn_iff_convexOn_archimedeanPseudoInv`,
  `ProbabilityTheory.archimedeanOp_assoc`, `ProbabilityTheory.archimedeanOp_smul`: pseudo-inverse
  Galois connection, convexity transfer, commutative monoid laws, and positive scale invariance.
* `ProbabilityTheory.isCopula_archimedeanOp_iff`,
  `ProbabilityTheory.isCopula_archimedeanOp_iff_isFiniteArchimedeanGenerator`,
  `ProbabilityTheory.Copula.ofFiniteArchimedean`, `ProbabilityTheory.archimedeanZeroDivisor`:
  Schweizer–Sklar convexity characterization, bundled finite Archimedean copulas, and canonical
  interior zero divisor.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Finite Archimedean Pre-Generators, Generators, and Truncated Pseudo-Inverses -/

/-- Predicate asserting that `φ : ℝ → ℝ` is a **finite Archimedean pre-generator** on `[0, 1]`:
`φ 1 = 0`, `φ` is continuous on `Set.Icc 0 1`, and `φ` is strictly decreasing on `Set.Icc 0 1`. -/
def IsFiniteArchimedeanPreGenerator (φ : ℝ → ℝ) : Prop :=
  φ 1 = 0 ∧ ContinuousOn φ (Set.Icc 0 1) ∧ StrictAntiOn φ (Set.Icc 0 1)

/-- Defining characterization of `IsFiniteArchimedeanPreGenerator`. -/
@[simp, grind =] theorem isFiniteArchimedeanPreGenerator_iff {φ : ℝ → ℝ} :
    IsFiniteArchimedeanPreGenerator φ ↔
      φ 1 = 0 ∧ ContinuousOn φ (Set.Icc 0 1) ∧ StrictAntiOn φ (Set.Icc 0 1) := Iff.rfl

/-- Predicate asserting that `φ : ℝ → ℝ` is a **finite Archimedean generator** on `[0, 1]`:
a finite Archimedean pre-generator that is convex on `Set.Icc 0 1`. -/
def IsFiniteArchimedeanGenerator (φ : ℝ → ℝ) : Prop :=
  IsFiniteArchimedeanPreGenerator φ ∧ ConvexOn ℝ (Set.Icc 0 1) φ

/-- Defining characterization of `IsFiniteArchimedeanGenerator`. -/
@[simp, grind =] theorem isFiniteArchimedeanGenerator_iff {φ : ℝ → ℝ} :
    IsFiniteArchimedeanGenerator φ ↔
      IsFiniteArchimedeanPreGenerator φ ∧ ConvexOn ℝ (Set.Icc 0 1) φ := Iff.rfl

/-- Every finite Archimedean generator is a finite Archimedean pre-generator. -/
theorem IsFiniteArchimedeanGenerator.isFiniteArchimedeanPreGenerator {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanGenerator φ) : IsFiniteArchimedeanPreGenerator φ := hφ.1

/-- Every finite Archimedean generator is convex on `Set.Icc 0 1`. -/
theorem IsFiniteArchimedeanGenerator.convexOn {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanGenerator φ) : ConvexOn ℝ (Set.Icc 0 1) φ := hφ.2

/-- The **truncated pseudo-inverse** `φ^{[-1]}(s) = inf {u ∈ [0, 1] | φ(u) ≤ s}` of `φ : ℝ → ℝ`. -/
def archimedeanPseudoInv (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  sInf {u ∈ Set.Icc (0 : ℝ) 1 | φ u ≤ s}

/-- Definitional unfolding of `archimedeanPseudoInv`. -/
theorem archimedeanPseudoInv_def (φ : ℝ → ℝ) (s : ℝ) :
    archimedeanPseudoInv φ s = sInf {u ∈ Set.Icc (0 : ℝ) 1 | φ u ≤ s} := (rfl)

/-- The **finite Archimedean binary operation** `C_φ(u, v) = φ^{[-1]}(φ(u) + φ(v))` on
`unitInterval`. -/
def archimedeanOp (φ : ℝ → ℝ) (u v : unitInterval) : ℝ :=
  archimedeanPseudoInv φ (φ u + φ v)

/-- Definitional unfolding of `archimedeanOp`. -/
theorem archimedeanOp_def (φ : ℝ → ℝ) (u v : unitInterval) :
    archimedeanOp φ u v = archimedeanPseudoInv φ (φ u + φ v) := (rfl)

/-! ### 2. Pseudo-Inverse Galois Calculus and Commutative Monoid Laws -/

namespace IsFiniteArchimedeanPreGenerator

/-- A finite Archimedean pre-generator vanishes at `1`. -/
theorem map_one {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) : φ 1 = 0 := hφ.1

/-- Continuity of a finite Archimedean pre-generator on `[0, 1]`. -/
theorem continuousOn {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) :
    ContinuousOn φ (Set.Icc 0 1) := hφ.2.1

/-- Strict decrease of a finite Archimedean pre-generator on `[0, 1]`. -/
theorem strictAntiOn {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) :
    StrictAntiOn φ (Set.Icc 0 1) := hφ.2.2

/-- Antitonicity of a finite Archimedean pre-generator on `[0, 1]`. -/
theorem antitoneOn {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) :
    AntitoneOn φ (Set.Icc 0 1) := hφ.strictAntiOn.antitoneOn

/-- Strict positivity `0 < φ 0` for any finite Archimedean pre-generator `φ`. -/
theorem pos_zero {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) : 0 < φ 0 := by
  linarith [hφ.strictAntiOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one, hφ.map_one]

/-- For every `u ∈ [0, 1]`, `φ u ∈ [0, φ 0]`. -/
theorem apply_mem_Icc {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : φ u ∈ Set.Icc 0 (φ 0) :=
  ⟨hφ.map_one ▸ hφ.antitoneOn hu ⟨zero_le_one, le_rfl⟩ hu.2,
   hφ.antitoneOn ⟨le_rfl, zero_le_one⟩ hu hu.1⟩

/-- Nonnegativity `0 ≤ φ u` on `[0, 1]`. -/
theorem apply_nonneg {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ φ u := (hφ.apply_mem_Icc hu).1

/-- Upper bound `φ u ≤ φ 0` on `[0, 1]`. -/
theorem apply_le_zero {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : φ u ≤ φ 0 := (hφ.apply_mem_Icc hu).2

/-- A finite Archimedean pre-generator maps `[0, 1]` onto `[0, φ 0]`. -/
theorem image_Icc {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) :
    φ '' Set.Icc 0 1 = Set.Icc 0 (φ 0) := by
  simpa [hφ.map_one] using hφ.continuousOn.image_Icc_of_antitoneOn zero_le_one hφ.antitoneOn

end IsFiniteArchimedeanPreGenerator

private theorem archimedeanSublevel_bddBelow (φ : ℝ → ℝ) (s : ℝ) :
    BddBelow {u ∈ Set.Icc (0 : ℝ) 1 | φ u ≤ s} :=
  ⟨0, fun _ hu ↦ hu.1.1⟩

private theorem archimedeanSublevel_nonempty {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanPreGenerator φ) {s : ℝ} (hs : 0 ≤ s) :
    Set.Nonempty {u ∈ Set.Icc (0 : ℝ) 1 | φ u ≤ s} :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by linarith [hφ.map_one]⟩

/-- For a finite Archimedean pre-generator `φ` and `s ≥ 0`, `archimedeanPseudoInv φ s ∈ [0, 1]`. -/
theorem archimedeanPseudoInv_mem_Icc {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ)
    {s : ℝ} (hs : 0 ≤ s) : archimedeanPseudoInv φ s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [archimedeanPseudoInv_def]
  exact ⟨le_csInf (archimedeanSublevel_nonempty hφ hs) fun _ hu ↦ hu.1.1,
    csInf_le (archimedeanSublevel_bddBelow φ s) ⟨⟨zero_le_one, le_rfl⟩, by simpa [hφ.map_one]⟩⟩

/-- Nonnegativity of `archimedeanPseudoInv φ s` for `s ≥ 0`. -/
theorem archimedeanPseudoInv_nonneg {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ archimedeanPseudoInv φ s := (archimedeanPseudoInv_mem_Icc hφ hs).1

/-- Upper bound `archimedeanPseudoInv φ s ≤ 1` for `s ≥ 0`. -/
theorem archimedeanPseudoInv_le_one {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ)
    {s : ℝ} (hs : 0 ≤ s) : archimedeanPseudoInv φ s ≤ 1 := (archimedeanPseudoInv_mem_Icc hφ hs).2

/-- The truncated pseudo-inverse bundled into `unitInterval` for `s ≥ 0`. -/
def archimedeanPseudoInvUnit (φ : ℝ → ℝ) (hφ : IsFiniteArchimedeanPreGenerator φ)
    (s : ℝ) (hs : 0 ≤ s) : unitInterval :=
  ⟨archimedeanPseudoInv φ s, archimedeanPseudoInv_mem_Icc hφ hs⟩

/-- Coercion of `archimedeanPseudoInvUnit` to `ℝ`. -/
@[simp, grind =] theorem coe_archimedeanPseudoInvUnit (φ : ℝ → ℝ)
    (hφ : IsFiniteArchimedeanPreGenerator φ) (s : ℝ) (hs : 0 ≤ s) :
    (archimedeanPseudoInvUnit φ hφ s hs : ℝ) = archimedeanPseudoInv φ s := (rfl)

/-- Boundary value `φ^{[-1]}(0) = 1`. -/
@[grind =] theorem archimedeanPseudoInv_zero {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanPreGenerator φ) : archimedeanPseudoInv φ 0 = 1 := by
  apply le_antisymm (archimedeanPseudoInv_le_one hφ le_rfl)
  rw [archimedeanPseudoInv_def]
  refine le_csInf (archimedeanSublevel_nonempty hφ le_rfl) fun u ⟨hu, hle⟩ ↦ ?_
  by_contra hlt; push Not at hlt
  linarith [hφ.strictAntiOn hu ⟨zero_le_one, le_rfl⟩ hlt, hφ.map_one]

/-- Exact left-inversion `φ^{[-1]}(φ u) = u` on `[0, 1]`. -/
theorem archimedeanPseudoInv_apply_self {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanPreGenerator φ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    archimedeanPseudoInv φ (φ u) = u := by
  rw [archimedeanPseudoInv_def]
  exact le_antisymm (csInf_le (archimedeanSublevel_bddBelow φ (φ u)) ⟨hu, le_rfl⟩)
    (le_csInf ⟨u, hu, le_rfl⟩ fun _ ⟨hv, hvu⟩ ↦ (hφ.strictAntiOn.le_iff_ge hv hu).mp hvu)

/-- Truncated vanishing `φ^{[-1]}(s) = 0` for `s ≥ φ 0`. -/
theorem archimedeanPseudoInv_eq_zero_of_ge {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ)
    {s : ℝ} (hs : φ 0 ≤ s) : archimedeanPseudoInv φ s = 0 := by
  refine le_antisymm ?_ (archimedeanPseudoInv_nonneg hφ (hφ.pos_zero.le.trans hs))
  rw [archimedeanPseudoInv_def]
  exact csInf_le (archimedeanSublevel_bddBelow φ s) ⟨⟨le_rfl, zero_le_one⟩, hs⟩

/-- Truncated right-inversion `φ(φ^{[-1]}(s)) = min s (φ 0)` for all `s ≥ 0`. -/
theorem apply_archimedeanPseudoInv {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ)
    {s : ℝ} (hs : 0 ≤ s) : φ (archimedeanPseudoInv φ s) = min s (φ 0) := by
  rcases le_or_gt s (φ 0) with hs0 | hs0
  · obtain ⟨u, hu, rfl⟩ : s ∈ φ '' Set.Icc 0 1 := by rw [hφ.image_Icc]; exact ⟨hs, hs0⟩
    rw [archimedeanPseudoInv_apply_self hφ hu, min_eq_left hs0]
  · rw [archimedeanPseudoInv_eq_zero_of_ge hφ hs0.le, min_eq_right hs0.le]

/-- **Galois connection** for the truncated pseudo-inverse: for `s ≥ 0` and `u ∈ [0, 1]`,
`φ^{[-1]}(s) ≤ u ↔ φ u ≤ s`. -/
theorem archimedeanPseudoInv_le_iff {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ)
    {s u : ℝ} (hs : 0 ≤ s) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    archimedeanPseudoInv φ s ≤ u ↔ φ u ≤ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hanti := hφ.antitoneOn (archimedeanPseudoInv_mem_Icc hφ hs) hu h
    rw [apply_archimedeanPseudoInv hφ hs] at hanti; exact (le_min_iff.mp hanti).1
  · rw [archimedeanPseudoInv_def]; exact csInf_le (archimedeanSublevel_bddBelow φ s) ⟨hu, h⟩

/-- Antitonicity of `archimedeanPseudoInv φ` on `[0, ∞)`. -/
theorem antitoneOn_archimedeanPseudoInv {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) :
    AntitoneOn (archimedeanPseudoInv φ) (Set.Ici 0) := fun s₁ hs₁ _ hs₂ hs ↦ by
  rw [archimedeanPseudoInv_le_iff hφ hs₂ (archimedeanPseudoInv_mem_Icc hφ hs₁),
    apply_archimedeanPseudoInv hφ hs₁]
  exact (min_le_left s₁ (φ 0)).trans hs

/-- Strict decrease of `archimedeanPseudoInv φ` on `[0, φ 0]`. -/
theorem strictAntiOn_archimedeanPseudoInv {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) :
    StrictAntiOn (archimedeanPseudoInv φ) (Set.Icc 0 (φ 0)) := fun _ hs₁ _ hs₂ hlt ↦ by
  refine lt_of_le_of_ne (antitoneOn_archimedeanPseudoInv hφ hs₁.1 hs₂.1 hlt.le) fun heq ↦ hlt.ne ?_
  have hval := congrArg φ heq
  rw [apply_archimedeanPseudoInv hφ hs₁.1, apply_archimedeanPseudoInv hφ hs₂.1,
    min_eq_left hs₁.2, min_eq_left hs₂.2] at hval
  exact hval.symm

/-- Continuity of `archimedeanPseudoInv φ` on `[0, ∞)`. -/
theorem continuousOn_archimedeanPseudoInv {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) :
    ContinuousOn (archimedeanPseudoInv φ) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun s ↦ -archimedeanPseudoInv φ s
  have hg_cont_Icc : ContinuousOn g (Set.Icc 0 (φ 0)) := by
    have hg_strict : StrictMonoOn g (Set.Icc 0 (φ 0)) :=
      fun _ hs₁ _ hs₂ hs ↦ neg_lt_neg (strictAntiOn_archimedeanPseudoInv hφ hs₁ hs₂ hs)
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · refine (hg_strict.continuousWithinAt_right_of_exists_between (Icc_mem_nhdsGE hφ.pos_zero)
        fun b hb ↦ ?_).mono Icc_subset_Ici_self
      have hb' : -b < 1 := by dsimp [g] at hb; rw [archimedeanPseudoInv_zero hφ] at hb; linarith
      have hu_mem : max (-b) 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_right _ _, max_le hb'.le zero_le_one⟩
      refine ⟨φ (max (-b) 0), hφ.apply_mem_Icc hu_mem, ?_⟩
      dsimp [g]; rw [archimedeanPseudoInv_zero hφ, archimedeanPseudoInv_apply_self hφ hu_mem]
      exact ⟨neg_lt_neg (max_lt hb' zero_lt_one), by linarith [le_max_left (-b) 0]⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · refine (hg_strict.continuousWithinAt_left_of_exists_between (Icc_mem_nhdsLE hφ.pos_zero)
          fun b hb ↦ ?_).mono Icc_subset_Iic_self
        have hb' : 0 < -b := by
          dsimp [g] at hb; rw [archimedeanPseudoInv_eq_zero_of_ge hφ le_rfl] at hb; linarith
        have hu_mem : min (-b) 1 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_min hb'.le zero_le_one, min_le_right _ _⟩
        refine ⟨φ (min (-b) 1), hφ.apply_mem_Icc hu_mem, ?_⟩
        dsimp [g]
        rw [archimedeanPseudoInv_eq_zero_of_ge hφ le_rfl, archimedeanPseudoInv_apply_self hφ hu_mem]
        exact ⟨by linarith [min_le_left (-b) 1], neg_lt_neg (lt_min hb' zero_lt_one)⟩
      · refine (hg_strict.continuousAt_of_exists_between (Icc_mem_nhds hs_pos hs_lt)
          (fun b hb ↦ ?_) (fun b hb ↦ ?_)).continuousWithinAt
        · have hlt1 : archimedeanPseudoInv φ s < 1 :=
            lt_of_le_of_ne (archimedeanPseudoInv_le_one hφ hs.1) fun h1 ↦ by
              have := congrArg φ h1
              rw [apply_archimedeanPseudoInv hφ hs.1, min_eq_left hs.2, hφ.map_one] at this
              linarith
          have hu_gt : archimedeanPseudoInv φ s < min (-b) 1 :=
            lt_min (by dsimp [g] at hb; linarith) hlt1
          have hu_mem : min (-b) 1 ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨(archimedeanPseudoInv_nonneg hφ hs.1).trans hu_gt.le, min_le_right _ _⟩
          refine ⟨φ (min (-b) 1), hφ.apply_mem_Icc hu_mem, ?_⟩
          dsimp [g]; rw [archimedeanPseudoInv_apply_self hφ hu_mem]
          exact ⟨by linarith [min_le_left (-b) 1], neg_lt_neg hu_gt⟩
        · have hpos0 : 0 < archimedeanPseudoInv φ s :=
            lt_of_le_of_ne' (archimedeanPseudoInv_nonneg hφ hs.1) fun h0 ↦ by
              have := congrArg φ h0
              rw [apply_archimedeanPseudoInv hφ hs.1, min_eq_left hs.2] at this; linarith
          have hu_lt : max (-b) 0 < archimedeanPseudoInv φ s :=
            max_lt (by dsimp [g] at hb; linarith) hpos0
          have hu_mem : max (-b) 0 ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_max_right _ _, hu_lt.le.trans (archimedeanPseudoInv_le_one hφ hs.1)⟩
          refine ⟨φ (max (-b) 0), hφ.apply_mem_Icc hu_mem, ?_⟩
          dsimp [g]; rw [archimedeanPseudoInv_apply_self hφ hu_mem]
          exact ⟨neg_lt_neg hu_lt, by linarith [le_max_left (-b) 0]⟩
  have hg_Ici : ContinuousOn g (Set.Ici (φ 0)) := continuousOn_const.congr fun s hs ↦ by
    dsimp [g]; rw [archimedeanPseudoInv_eq_zero_of_ge hφ hs, neg_zero]
  have hg_cont : ContinuousOn g (Set.Ici 0) := fun s hs ↦ by
    rcases lt_trichotomy s (φ 0) with hlt | rfl | hgt
    · exact (hg_cont_Icc s ⟨hs, hlt.le⟩).mono_of_mem_nhdsWithin
        (by filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hlt)] with _ h1 h2
            exact ⟨h1, h2⟩)
    · rw [show Set.Ici (0 : ℝ) = Set.Icc 0 (φ 0) ∪ Set.Ici (φ 0) by
        ext x; simp only [mem_Ici, mem_union, mem_Icc]
        exact ⟨fun hx ↦ (le_total x (φ 0)).imp (⟨hx, ·⟩) id,
          fun h ↦ h.elim And.left (hφ.pos_zero.le.trans ·)⟩]
      exact (hg_cont_Icc (φ 0) ⟨hφ.pos_zero.le, le_rfl⟩).union (hg_Ici (φ 0) le_rfl)
    · exact (hg_Ici s hgt.le).mono_of_mem_nhdsWithin
        (by filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds hgt)] with _ hx; exact hx)
  rw [show archimedeanPseudoInv φ = fun s ↦ -g s from funext fun _ ↦ (neg_neg _).symm]
  exact hg_cont.neg

/-- **Convexity transfer** between a finite Archimedean pre-generator `φ` on `[0, 1]` and its
truncated pseudo-inverse `archimedeanPseudoInv φ` on `[0, ∞)`. -/
theorem convexOn_iff_convexOn_archimedeanPseudoInv {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanPreGenerator φ) :
    ConvexOn ℝ (Set.Icc 0 1) φ ↔ ConvexOn ℝ (Set.Ici 0) (archimedeanPseudoInv φ) := by
  refine ⟨fun hconv ↦ ⟨convex_Ici 0, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩,
    fun hconv ↦ ⟨convex_Icc 0 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩⟩
  · have hu₁ := archimedeanPseudoInv_mem_Icc hφ hs₁
    have hu₂ := archimedeanPseudoInv_mem_Icc hφ hs₂
    rw [archimedeanPseudoInv_le_iff hφ (add_nonneg (smul_nonneg ha hs₁) (smul_nonneg hb hs₂))
      ((convex_Icc 0 1) hu₁ hu₂ ha hb hab)]
    calc φ (a • archimedeanPseudoInv φ s₁ + b • archimedeanPseudoInv φ s₂)
        ≤ a • φ (archimedeanPseudoInv φ s₁) + b • φ (archimedeanPseudoInv φ s₂) :=
          hconv.2 hu₁ hu₂ ha hb hab
      _ = a • min s₁ (φ 0) + b • min s₂ (φ 0) := by
          rw [apply_archimedeanPseudoInv hφ hs₁, apply_archimedeanPseudoInv hφ hs₂]
      _ ≤ a • s₁ + b • s₂ := add_le_add (smul_le_smul_of_nonneg_left (min_le_left _ _) ha)
          (smul_le_smul_of_nonneg_left (min_le_left _ _) hb)
  · have hs₁ := hφ.apply_mem_Icc hu₁
    have hs₂ := hφ.apply_mem_Icc hu₂
    have hcs := (convex_Icc 0 (φ 0)) hs₁ hs₂ ha hb hab
    have hle : archimedeanPseudoInv φ (a • φ u₁ + b • φ u₂) ≤ a • u₁ + b • u₂ := by
      simpa [archimedeanPseudoInv_apply_self hφ hu₁, archimedeanPseudoInv_apply_self hφ hu₂] using
        hconv.2 hs₁.1 hs₂.1 ha hb hab
    have hanti := hφ.antitoneOn (archimedeanPseudoInv_mem_Icc hφ hcs.1)
      ((convex_Icc 0 1) hu₁ hu₂ ha hb hab) hle
    rwa [apply_archimedeanPseudoInv hφ hcs.1, min_eq_left hcs.2] at hanti

/-- For any finite Archimedean pre-generator `φ`, `archimedeanOp φ u v ∈ [0, 1]`. -/
theorem archimedeanOp_mem_Icc {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ)
    (u v : unitInterval) : archimedeanOp φ u v ∈ Set.Icc (0 : ℝ) 1 :=
  archimedeanPseudoInv_mem_Icc hφ (add_nonneg (hφ.apply_nonneg u.property)
      (hφ.apply_nonneg v.property))

/-- Bundled `unitInterval`-valued finite Archimedean binary operation. -/
def archimedeanOpUnit (φ : ℝ → ℝ) (hφ : IsFiniteArchimedeanPreGenerator φ)
    (u v : unitInterval) : unitInterval := ⟨archimedeanOp φ u v, archimedeanOp_mem_Icc hφ u v⟩

/-- Coercion of `archimedeanOpUnit` to `ℝ`. -/
@[simp, grind =] theorem coe_archimedeanOpUnit (φ : ℝ → ℝ) (hφ : IsFiniteArchimedeanPreGenerator φ)
    (u v : unitInterval) : (archimedeanOpUnit φ hφ u v : ℝ) = archimedeanOp φ u v := (rfl)

/-- Groundedness `C_φ(u, 0) = 0`. -/
@[grind =] theorem archimedeanOp_zero_right {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanPreGenerator φ) (u : unitInterval) : archimedeanOp φ u 0 = 0 := by
  rw [archimedeanOp_def, Icc.coe_zero]
  exact archimedeanPseudoInv_eq_zero_of_ge hφ (by linarith [hφ.apply_nonneg u.property])

/-- Groundedness `C_φ(0, v) = 0`. -/
@[grind =] theorem archimedeanOp_zero_left {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanPreGenerator φ) (v : unitInterval) : archimedeanOp φ 0 v = 0 := by
  rw [archimedeanOp_def, Icc.coe_zero]
  exact archimedeanPseudoInv_eq_zero_of_ge hφ (by linarith [hφ.apply_nonneg v.property])

/-- Right identity `C_φ(u, 1) = u`. -/
@[grind =] theorem archimedeanOp_one_right {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanPreGenerator φ) (u : unitInterval) : archimedeanOp φ u 1 = u := by
  rw [archimedeanOp_def, Icc.coe_one, hφ.map_one, add_zero, archimedeanPseudoInv_apply_self hφ
      u.property]

/-- Left identity `C_φ(1, v) = v`. -/
@[grind =] theorem archimedeanOp_one_left {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanPreGenerator φ) (v : unitInterval) : archimedeanOp φ 1 v = v := by
  rw [archimedeanOp_def, Icc.coe_one, hφ.map_one, zero_add, archimedeanPseudoInv_apply_self hφ
      v.property]

/-- Commutativity `C_φ(u, v) = C_φ(v, u)`. -/
theorem archimedeanOp_comm (φ : ℝ → ℝ) (u v : unitInterval) :
    archimedeanOp φ u v = archimedeanOp φ v u := by
  rw [archimedeanOp_def, archimedeanOp_def, add_comm]

/-- Left three-fold formula `C_φ(C_φ(u, v), w) = φ^{[-1]}(φ u + φ v + φ w)`. -/
theorem archimedeanOp_assoc_left {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ)
    (u v w : unitInterval) :
    archimedeanOp φ (archimedeanOpUnit φ hφ u v) w = archimedeanPseudoInv φ (φ u + φ v + φ w) := by
  rw [archimedeanOp_def, coe_archimedeanOpUnit, archimedeanOp_def,
    apply_archimedeanPseudoInv hφ (add_nonneg (hφ.apply_nonneg u.property)
        (hφ.apply_nonneg v.property))]
  rcases le_or_gt (φ u + φ v) (φ 0) with hle | hgt
  · rw [min_eq_left hle]
  · rw [min_eq_right hgt.le,
      archimedeanPseudoInv_eq_zero_of_ge hφ (by linarith [hφ.apply_nonneg w.property]),
      archimedeanPseudoInv_eq_zero_of_ge hφ (by linarith [hφ.apply_nonneg w.property])]

/-- Right three-fold formula `C_φ(u, C_φ(v, w)) = φ^{[-1]}(φ u + φ v + φ w)`. -/
theorem archimedeanOp_assoc_right {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ)
    (u v w : unitInterval) :
    archimedeanOp φ u (archimedeanOpUnit φ hφ v w) = archimedeanPseudoInv φ (φ u + φ v + φ w) := by
  rw [archimedeanOp_comm, archimedeanOp_assoc_left hφ v w u]; congr 1; ring

/-- Associativity `C_φ(C_φ(u, v), w) = C_φ(u, C_φ(v, w))` on `unitInterval`. -/
theorem archimedeanOp_assoc {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ)
    (u v w : unitInterval) :
    archimedeanOpUnit φ hφ (archimedeanOpUnit φ hφ u v) w =
      archimedeanOpUnit φ hφ u (archimedeanOpUnit φ hφ v w) :=
  Subtype.ext ((archimedeanOp_assoc_left hφ u v w).trans (archimedeanOp_assoc_right hφ u v w).symm)

/-- Positive scalar multiples preserve `IsFiniteArchimedeanPreGenerator`. -/
theorem IsFiniteArchimedeanPreGenerator.const_smul {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanPreGenerator φ) {c : ℝ} (hc : 0 < c) :
    IsFiniteArchimedeanPreGenerator (c • φ) :=
  ⟨by simp [hφ.map_one], hφ.continuousOn.const_smul c,
   fun _ hu _ hv huv ↦ mul_lt_mul_of_pos_left (hφ.strictAntiOn hu hv huv) hc⟩

/-- Positive scalar multiples preserve `IsFiniteArchimedeanGenerator`. -/
theorem IsFiniteArchimedeanGenerator.const_smul {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanGenerator φ) {c : ℝ} (hc : 0 < c) :
    IsFiniteArchimedeanGenerator (c • φ) := ⟨hφ.1.const_smul hc, hφ.2.smul hc.le⟩

/-- Rescaling law `(c • φ)^{[-1]}(s) = φ^{[-1]}(s / c)` for `c > 0`. -/
theorem archimedeanPseudoInv_smul (φ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    archimedeanPseudoInv (c • φ) s = archimedeanPseudoInv φ (s / c) := by
  rw [archimedeanPseudoInv_def, archimedeanPseudoInv_def]; congr 1; ext u
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, and_congr_right_iff]
  exact fun _ ↦ by rw [mul_comm, le_div_iff₀ hc]

/-- Positive scalar invariance `C_{c • φ} = C_φ` of the generated Archimedean operation. -/
@[simp, grind =] theorem archimedeanOp_smul (φ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    archimedeanOp (c • φ) = archimedeanOp φ := by
  ext u v; rw [archimedeanOp_def, archimedeanOp_def, archimedeanPseudoInv_smul φ hc]
  simp only [Pi.smul_apply, smul_eq_mul]; congr 1; field_simp [hc.ne']

/-! ### 3. Schweizer–Sklar Convexity Characterization and Zero Divisors -/

private theorem convex_four_point_nonneg {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Ici 0) η)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    0 ≤ η (a₁ + b₁) - η (a₁ + b₂) - η (a₂ + b₁) + η (a₂ + b₂) := by
  rcases eq_or_lt_of_le ha with rfl | ha_lt
  · ring_nf; exact le_rfl
  rcases eq_or_lt_of_le hb with rfl | hb_lt
  · ring_nf; exact le_rfl
  have hx0 : a₁ + b₁ ∈ Set.Ici (0 : ℝ) := add_nonneg ha₁ hb₁
  have hw0 : a₂ + b₂ ∈ Set.Ici (0 : ℝ) := add_nonneg (ha₁.trans ha) (hb₁.trans hb)
  have h1 := hη.secant_mono_aux1 hx0 hw0 (by linarith : a₁ + b₁ < a₁ + b₂) (by linarith)
  have h2 := hη.secant_mono_aux1 hx0 hw0 (by linarith : a₁ + b₁ < a₂ + b₁) (by linarith)
  nlinarith

/-- **Schweizer–Sklar convexity theorem**: for any finite Archimedean pre-generator `φ` on
`[0, 1]`, the generated operation `archimedeanOp φ` is a bivariate copula if and only if `φ` is
convex on `Set.Icc 0 1`. -/
theorem isCopula_archimedeanOp_iff {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) :
    IsCopula (archimedeanOp φ) ↔ ConvexOn ℝ (Set.Icc 0 1) φ := by
  rw [isCopula_iff, convexOn_iff_convexOn_archimedeanPseudoInv hφ]
  refine ⟨fun hcop ↦ ?_, fun hconv ↦ ?_⟩
  · let η := archimedeanPseudoInv φ
    have hmid_lt : ∀ {s t : ℝ}, s ∈ Set.Icc 0 (φ 0) → t ∈ Set.Icc 0 (φ 0) → s < t →
        η ((s + t) / 2) ≤ (η s + η t) / 2 := fun {s t} hs ht hst ↦ by
      let d := (t - s) / 2
      have hd_mem : d ∈ Set.Icc 0 (φ 0) :=
        ⟨by dsimp [d]; linarith, by dsimp [d]; linarith [hs.1, ht.2]⟩
      have hsd_mem : s + d ∈ Set.Icc 0 (φ 0) :=
        ⟨by dsimp [d]; linarith [hs.1], by dsimp [d]; linarith [ht.2]⟩
      have hu12 : archimedeanPseudoInvUnit φ hφ (s + d) hsd_mem.1 ≤
          archimedeanPseudoInvUnit φ hφ s hs.1 := Subtype.coe_le_coe.mp
        (antitoneOn_archimedeanPseudoInv hφ hs.1 hsd_mem.1 (by dsimp [d]; linarith))
      have hv12 : archimedeanPseudoInvUnit φ hφ d hd_mem.1 ≤ 1 := unitInterval.le_one'
      have hrect := hcop.2.2.2.2 hu12 hv12
      simp only [archimedeanOp_def, coe_archimedeanPseudoInvUnit, Icc.coe_one, hφ.map_one,
        apply_archimedeanPseudoInv hφ hs.1, apply_archimedeanPseudoInv hφ hsd_mem.1,
        apply_archimedeanPseudoInv hφ hd_mem.1, min_eq_left hs.2, min_eq_left hsd_mem.2,
        min_eq_left hd_mem.2, add_zero] at hrect
      rw [show s + d + d = t by dsimp [d]; ring,
        show s + d = (s + t) / 2 by dsimp [d]; ring] at hrect
      dsimp [η]; linarith
    have hconv_Icc : ConvexOn ℝ (Set.Icc 0 (φ 0)) η :=
      TauCeti.convexOn_of_midpoint (convex_Icc 0 (φ 0))
        ((continuousOn_archimedeanPseudoInv hφ).mono Icc_subset_Ici_self).upperSemicontinuousOn
        fun s hs t ht ↦ by
          rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul, ← div_eq_inv_mul]
          rcases lt_trichotomy s t with hlt | rfl | hgt
          · exact hmid_lt hs ht hlt
          · ring_nf; exact le_rfl
          · simpa [add_comm] using hmid_lt ht hs hgt
    have hext : ∀ {s t : ℝ}, 0 ≤ s → s < t → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        η (a * s + b * t) ≤ a * η s + b * η t := fun {s t} hs hst a b ha hb hab ↦ by
      rcases le_or_gt t (φ 0) with ht0 | ht0
      · simpa [smul_eq_mul] using
          hconv_Icc.2 ⟨hs, hst.le.trans ht0⟩ ⟨hs.trans hst.le, ht0⟩ ha hb hab
      · let m := a * s + b * t
        rcases le_or_gt (φ 0) m with hm_ge | hm_lt
        · dsimp [η]; rw [archimedeanPseudoInv_eq_zero_of_ge hφ hm_ge]
          exact add_nonneg (mul_nonneg ha (archimedeanPseudoInv_nonneg hφ hs))
            (mul_nonneg hb (archimedeanPseudoInv_nonneg hφ (hs.trans hst.le)))
        · rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            have : m = t := by dsimp [m]; rw [hb1]; ring
            linarith
          · rcases eq_or_lt_of_le hb with rfl | hb_pos
            · rw [show a = 1 by linarith]; simp
            · have hs_lt_m : s < m := by dsimp [m]; nlinarith
              have hs_lt_phi : s < φ 0 := hs_lt_m.trans hm_lt
              let μ := (m - s) / (φ 0 - s)
              have hden : 0 < φ 0 - s := sub_pos.mpr hs_lt_phi
              have hμ0 : 0 ≤ μ := div_nonneg (sub_nonneg.mpr hs_lt_m.le) hden.le
              have hμ1 : 0 ≤ 1 - μ := by dsimp [μ]; rw [sub_nonneg, div_le_one hden]; linarith
              have hstep :=
                hconv_Icc.2 ⟨hs, hs_lt_phi.le⟩ ⟨hφ.pos_zero.le, le_rfl⟩ hμ1 hμ0 (by ring)
              rw [show (1 - μ) • s + μ • φ 0 = m by
                simp only [smul_eq_mul]; dsimp [μ]; field_simp [hden.ne']; ring] at hstep
              simp only [smul_eq_mul] at hstep
              have hb_le_μ : b ≤ μ := by
                have hb_eq : b = (m - s) / (t - s) := by
                  have hsub : m - s = b * (t - s) := by
                    have ha_eq : a = 1 - b := by linarith
                    dsimp [m]; rw [ha_eq]; ring
                  rw [hsub, mul_div_cancel_right₀ b (sub_pos.mpr hst).ne']
                rw [hb_eq]
                exact div_le_div_of_nonneg_left (sub_nonneg.mpr hs_lt_m.le) hden (by linarith)
              have hη0 : η (φ 0) = 0 := archimedeanPseudoInv_eq_zero_of_ge hφ le_rfl
              have hηt : η t = 0 := archimedeanPseudoInv_eq_zero_of_ge hφ ht0.le
              calc η m ≤ (1 - μ) * η s + μ * η (φ 0) := hstep
                _ = (1 - μ) * η s := by rw [hη0]; ring
                _ ≤ (1 - b) * η s := mul_le_mul_of_nonneg_right (by linarith)
                      (archimedeanPseudoInv_nonneg hφ hs)
                _ = a * η s + b * η t := by rw [hηt, show 1 - b = a by linarith]; ring
    refine ⟨convex_Ici 0, fun s hs t ht a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact hext hs hlt a b ha hb hab
    · rw [show a * s + b * s = s by linear_combination s * hab,
        show a * η s + b * η s = η s by linear_combination η s * hab]
    · simpa [add_comm] using hext ht hgt b a hb ha (by linarith)
  · refine ⟨archimedeanOp_zero_right hφ, archimedeanOp_zero_left hφ, archimedeanOp_one_right hφ,
      archimedeanOp_one_left hφ, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
    simp only [archimedeanOp_def]
    exact convex_four_point_nonneg hconv (hφ.apply_nonneg u₂.property)
        (hφ.antitoneOn u₁.property u₂.property hu)
      (hφ.apply_nonneg v₂.property) (hφ.antitoneOn v₁.property v₂.property hv)

/-- Reformulation of Schweizer–Sklar: for a finite Archimedean pre-generator `φ`, `archimedeanOp φ`
is a bivariate copula iff `φ` is a finite Archimedean generator. -/
theorem isCopula_archimedeanOp_iff_isFiniteArchimedeanGenerator {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanPreGenerator φ) :
    IsCopula (archimedeanOp φ) ↔ IsFiniteArchimedeanGenerator φ := by
  rw [isFiniteArchimedeanGenerator_iff, isCopula_archimedeanOp_iff hφ, and_iff_right hφ]

namespace Copula

/-- Bundled **finite Archimedean copula** generated by a finite Archimedean generator `φ`. -/
def ofFiniteArchimedean (φ : ℝ → ℝ) (hφ : IsFiniteArchimedeanGenerator φ) : Copula :=
  ofIsCopula (archimedeanOp φ) ((isCopula_archimedeanOp_iff hφ.1).mpr hφ.2)

/-- Pointwise evaluation of `Copula.ofFiniteArchimedean`. -/
@[simp, grind =] theorem ofFiniteArchimedean_apply (φ : ℝ → ℝ) (hφ : IsFiniteArchimedeanGenerator φ)
    (u v : unitInterval) : ofFiniteArchimedean φ hφ u v = archimedeanOp φ u v := by
  simp [ofFiniteArchimedean]

/-- Every finite Archimedean copula is symmetric (`C_φ^⊤ = C_φ`). -/
@[simp] theorem swap_ofFiniteArchimedean (φ : ℝ → ℝ) (hφ : IsFiniteArchimedeanGenerator φ) :
    (ofFiniteArchimedean φ hφ).swap = ofFiniteArchimedean φ hφ := by
  ext u v; simp [archimedeanOp_comm]

end Copula

/-- The canonical interior zero divisor `u_⋆ = φ^{[-1]}(φ(0) / 2) ∈ unitInterval` of a finite
Archimedean pre-generator `φ`. -/
def archimedeanZeroDivisor (φ : ℝ → ℝ) (hφ : IsFiniteArchimedeanPreGenerator φ) : unitInterval :=
  archimedeanPseudoInvUnit φ hφ (φ 0 / 2) (half_pos hφ.pos_zero).le

/-- Coercion of `archimedeanZeroDivisor` to `ℝ`. -/
@[simp, grind =] theorem coe_archimedeanZeroDivisor (φ : ℝ → ℝ)
    (hφ : IsFiniteArchimedeanPreGenerator φ) :
    (archimedeanZeroDivisor φ hφ : ℝ) = archimedeanPseudoInv φ (φ 0 / 2) := (rfl)

/-- For any finite Archimedean pre-generator `φ`, `archimedeanZeroDivisor φ hφ ∈ (0, 1)`. -/
theorem archimedeanZeroDivisor_mem_Ioo {φ : ℝ → ℝ} (hφ : IsFiniteArchimedeanPreGenerator φ) :
    (archimedeanZeroDivisor φ hφ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos := hφ.pos_zero
  have hmem : φ 0 / 2 ∈ Set.Icc 0 (φ 0) := ⟨(half_pos hpos).le, half_le_self hpos.le⟩
  rw [coe_archimedeanZeroDivisor]; refine ⟨?_, ?_⟩
  · have hlt := strictAntiOn_archimedeanPseudoInv hφ hmem ⟨hpos.le, le_rfl⟩ (half_lt_self hpos)
    rwa [archimedeanPseudoInv_eq_zero_of_ge hφ le_rfl] at hlt
  · have hlt := strictAntiOn_archimedeanPseudoInv hφ ⟨le_rfl, hpos.le⟩ hmem (half_pos hpos)
    rwa [archimedeanPseudoInv_zero hφ] at hlt

/-- Interior zero-divisor identity `C_φ(u_⋆, u_⋆) = 0`. -/
@[simp, grind =] theorem archimedeanOp_archimedeanZeroDivisor {φ : ℝ → ℝ}
    (hφ : IsFiniteArchimedeanPreGenerator φ) :
    archimedeanOp φ (archimedeanZeroDivisor φ hφ) (archimedeanZeroDivisor φ hφ) = 0 := by
  have hpos := hφ.pos_zero
  rw [archimedeanOp_def, coe_archimedeanZeroDivisor,
    apply_archimedeanPseudoInv hφ (half_pos hpos).le, min_eq_left (half_le_self hpos.le),
    add_halves]
  exact archimedeanPseudoInv_eq_zero_of_ge hφ le_rfl

end ProbabilityTheory
