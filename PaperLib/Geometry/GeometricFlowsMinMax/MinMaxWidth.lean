module

public import PaperLib.Analysis.Variational.Ekeland
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Sweepout Min-Max Widths and the Ambrosetti--Rabinowitz Mountain Pass Theorem

This module develops sweepout min-max width theory, topological linking obstructions, and
quantitative Palais--Smale critical-point theory for mountain-pass path families on real normed and
Hilbert spaces on top of `PaperLib.Analysis.Variational.Ekeland` and
`Mathlib.Topology.ContinuousMap.Compact`:

- **Sweepout suprema, min-max widths, and mountain-pass path spaces (`TauCeti.sweepoutSup`,
  `TauCeti.minMaxWidth`, `TauCeti.mountainPassPaths`, `TauCeti.mountainPassLevel`)**: slice suprema,
  min-max widths, compact attainment, and `TauCeti.mountainPassLevel_eq_minMaxWidth`.
- **Min-max width calculus, linking obstructions, and sphere separation (`TauCeti.minMaxWidth_mono`,
  `TauCeti.minMaxWidth_anti`, `TauCeti.minMaxWidth_add_const`, `TauCeti.minMaxWidth_const_mul`,
  `TauCeti.sweepoutSup_comp_le`, `TauCeti.minMaxWidth_le_image_comp`,
  `TauCeti.minMaxWidth_image_comp_eq`, `TauCeti.le_minMaxWidth_of_intersects`,
  `TauCeti.mountainPassSegment`, `TauCeti.exists_norm_sub_eq_of_mem_mountainPassPaths`,
  `TauCeti.le_mountainPassLevel_of_sphere_le`)**: monotonicity, affine covariance, deformation
  invariance, linking lower bounds, and intermediate-value sphere intersection.
- **Quantitative min-max Palais--Smale existence and Ambrosetti--Rabinowitz theorem
  (`TauCeti.exists_approx_critical_of_lt_mountainPassLevel`,
  `TauCeti.exists_isPalaisSmaleSeqAt_mountainPassLevel`,
  `TauCeti.ambrosetti_rabinowitz_mountain_pass`)**: quantitative $\varepsilon$-critical localization
  via `TauCeti.ekeland_on_isClosed` and Riesz-gradient cutoff deformations on $C([0, 1], H)$.
- **Coercive double-well attainment vs. Brezis--Nirenberg counterexample
  (`TauCeti.doubleWellPotential`, `TauCeti.brezisNirenbergPotential`)**: smooth planar witnesses on
  `EuclideanSpace ℝ (Fin 2)` separating saddle attainment from Palais--Smale failure.

## Main declarations

- `TauCeti.sweepoutSup`, `TauCeti.minMaxWidth`, `TauCeti.mountainPassPaths`,
  `TauCeti.mountainPassLevel`, `TauCeti.mountainPassSegment`.
- `TauCeti.minMaxWidth_mono`, `TauCeti.minMaxWidth_anti`, `TauCeti.minMaxWidth_add_const`,
  `TauCeti.minMaxWidth_const_mul`, `TauCeti.sweepoutSup_comp_le`,
  `TauCeti.minMaxWidth_le_image_comp`, `TauCeti.le_minMaxWidth_of_intersects`,
  `TauCeti.le_mountainPassLevel_of_sphere_le`.
- `TauCeti.exists_approx_critical_of_lt_mountainPassLevel`,
  `TauCeti.exists_isPalaisSmaleSeqAt_mountainPassLevel`,
  `TauCeti.ambrosetti_rabinowitz_mountain_pass`.
- `TauCeti.doubleWellPotential`, `TauCeti.brezisNirenbergPotential`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

/-! ### Sweepout slice suprema, min-max widths, and mountain-pass path classes -/

section SweepoutDefs
variable {K X : Type*}

/-- The *sweepout supremum* `TauCeti.sweepoutSup φ γ := sSup (Set.range (φ ∘ γ))`. -/
noncomputable def sweepoutSup (φ : X → ℝ) (γ : K → X) : ℝ := sSup (range (φ ∘ γ))

theorem sweepoutSup_def (φ : X → ℝ) (γ : K → X) : sweepoutSup φ γ = sSup (range (φ ∘ γ)) := rfl

/-- Indexed-supremum representation `TauCeti.sweepoutSup φ γ = ⨆ t, φ (γ t)`. -/
theorem sweepoutSup_eq_iSup (φ : X → ℝ) (γ : K → X) : sweepoutSup φ γ = ⨆ t : K, φ (γ t) :=
  sSup_range.symm

/-- Every slice energy `φ (γ t)` is at most `sweepoutSup φ γ` when `φ ∘ γ` is bounded above. -/
theorem le_sweepoutSup {φ : X → ℝ} {γ : K → X} (hbdd : BddAbove (range (φ ∘ γ))) (t : K) :
    φ (γ t) ≤ sweepoutSup φ γ := le_csSup hbdd (mem_range_self t)

/-- On nonempty `K`, `sweepoutSup φ γ ≤ c` whenever `φ (γ t) ≤ c` for all `t : K`. -/
theorem sweepoutSup_le [Nonempty K] {φ : X → ℝ} {γ : K → X} {c : ℝ} (h : ∀ t : K, φ (γ t) ≤ c) :
    sweepoutSup φ γ ≤ c := csSup_le (range_nonempty (φ ∘ γ)) (forall_mem_range.mpr h)

/-- Universal upper-bound characterization of `TauCeti.sweepoutSup` on nonempty `K`. -/
theorem sweepoutSup_le_iff [Nonempty K] {φ : X → ℝ} {γ : K → X} (hbdd : BddAbove (range (φ ∘ γ)))
    {c : ℝ} : sweepoutSup φ γ ≤ c ↔ ∀ t : K, φ (γ t) ≤ c :=
  ⟨fun h t ↦ (le_sweepoutSup hbdd t).trans h, sweepoutSup_le⟩

@[simp] theorem sweepoutSup_const [Nonempty K] (φ : X → ℝ) (x : X) :
    sweepoutSup φ (fun _ : K ↦ x) = φ x := by
  let ⟨t₀⟩ := ‹Nonempty K›; exact le_antisymm (sweepoutSup_le fun _ ↦ le_rfl)
    (le_sweepoutSup (φ := φ) (γ := fun _ : K ↦ x) ⟨φ x, forall_mem_range.mpr fun _ ↦ le_rfl⟩ t₀)

@[simp] theorem sweepoutSup_const_left [Nonempty K] (c : ℝ) (γ : K → X) :
    sweepoutSup (fun _ : X ↦ c) γ = c := by
  let ⟨t₀⟩ := ‹Nonempty K›; exact le_antisymm (sweepoutSup_le fun _ ↦ le_rfl)
    (le_sweepoutSup (φ := fun _ : X ↦ c) (γ := γ) ⟨c, forall_mem_range.mpr fun _ ↦ le_rfl⟩ t₀)

/-- The *min-max width* `TauCeti.minMaxWidth φ P := sInf (TauCeti.sweepoutSup φ '' P)`. -/
noncomputable def minMaxWidth (φ : X → ℝ) (P : Set (K → X)) : ℝ := sInf (sweepoutSup φ '' P)

theorem minMaxWidth_def (φ : X → ℝ) (P : Set (K → X)) :
    minMaxWidth φ P = sInf (sweepoutSup φ '' P) := rfl

@[simp, grind =] theorem minMaxWidth_singleton (φ : X → ℝ) (γ : K → X) :
    minMaxWidth φ {γ} = sweepoutSup φ γ := by rw [minMaxWidth_def, image_singleton, csInf_singleton]

/-- Every `γ ∈ P` bounds `minMaxWidth φ P` from above when `sweepoutSup φ '' P` is bounded below. -/
theorem minMaxWidth_le_sweepoutSup {φ : X → ℝ} {P : Set (K → X)} {γ : K → X} (hγ : γ ∈ P)
    (hbdd : BddBelow (sweepoutSup φ '' P)) : minMaxWidth φ P ≤ sweepoutSup φ γ :=
  csInf_le hbdd (mem_image_of_mem _ hγ)

/-- On nonempty `P`, `c ≤ minMaxWidth φ P` whenever `c ≤ sweepoutSup φ γ` for all `γ ∈ P`. -/
theorem le_minMaxWidth {φ : X → ℝ} {P : Set (K → X)} (hP : P.Nonempty) {c : ℝ}
    (h : ∀ γ ∈ P, c ≤ sweepoutSup φ γ) : c ≤ minMaxWidth φ P :=
  le_csInf (hP.image _) (forall_mem_image.mpr h)

/-- Lower-bound characterization of `TauCeti.minMaxWidth` on nonempty bounded-below `P`. -/
theorem le_minMaxWidth_iff {φ : X → ℝ} {P : Set (K → X)} (hP : P.Nonempty)
    (hbdd : BddBelow (sweepoutSup φ '' P)) {c : ℝ} :
    c ≤ minMaxWidth φ P ↔ ∀ γ ∈ P, c ≤ sweepoutSup φ γ :=
  ⟨fun hc _ hγ ↦ hc.trans (minMaxWidth_le_sweepoutSup hγ hbdd), le_minMaxWidth hP⟩

end SweepoutDefs

section CompactSweepouts
/-- For continuous `φ` and `γ : C(K, X)` on compact `K`, `range (φ ∘ γ)` is bounded above. -/
theorem bddAbove_range_comp_of_compact {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] {φ : X → ℝ} (hφ : Continuous φ) (γ : C(K, X)) :
    BddAbove (range (φ ∘ γ)) := (isCompact_range (hφ.comp γ.continuous)).bddAbove

/-- On compact nonempty `K`, every `γ : C(K, X)` attains `sweepoutSup φ γ` for continuous `φ`. -/
theorem exists_eq_sweepoutSup_of_compact {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] [TopologicalSpace X] {φ : X → ℝ} (hφ : Continuous φ) (γ : C(K, X)) :
    ∃ t : K, IsMaxOn (φ ∘ γ) univ t ∧ φ (γ t) = sweepoutSup φ γ := by
  obtain ⟨t, -, ht⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty (hφ.comp γ.continuous).continuousOn
  exact ⟨t, ht, le_antisymm (le_sweepoutSup (bddAbove_range_comp_of_compact hφ γ) t)
    (sweepoutSup_le fun s ↦ ht (mem_univ s))⟩

/-- On compact nonempty `K` and pseudo-metric `X`, `sweepoutSup φ` is continuous on `C(K, X)`. -/
theorem continuous_sweepoutSup {K X : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [PseudoMetricSpace X] {φ : X → ℝ} (hφ : Continuous φ) :
    Continuous (fun γ : C(K, X) ↦ sweepoutSup φ γ) := by
  rw [Metric.continuous_iff]; intro γ₀ ε hε
  choose δ hδ_pos hδ_spec using fun t : K ↦
    Metric.continuousAt_iff.mp hφ.continuousAt (ε / 3) (by positivity)
  let U : K → Set K := fun t ↦ {s : K | dist (γ₀ s) (γ₀ t) < δ t / 2}
  have hU_open (t : K) : IsOpen (U t) :=
    isOpen_lt (γ₀.continuous.dist continuous_const) continuous_const
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open fun t _ ↦ mem_iUnion.mpr
    ⟨t, by change dist (γ₀ t) (γ₀ t) < δ t / 2; rw [dist_self]; exact half_pos (hδ_pos t)⟩
  have hF_ne : F.Nonempty := by
    let ⟨t₀⟩ := ‹Nonempty K›; obtain ⟨t, htF, -⟩ := mem_iUnion₂.mp (hF_cov (mem_univ t₀))
    exact ⟨t, htF⟩
  refine ⟨F.inf' hF_ne (fun t ↦ δ t / 2),
    (Finset.lt_inf'_iff hF_ne).mpr fun t _ ↦ half_pos (hδ_pos t), fun γ hγ_dist ↦ ?_⟩
  have hclose (s : K) : |φ (γ s) - φ (γ₀ s)| ≤ 2 * (ε / 3) := by
    obtain ⟨t, htF, hsU⟩ := mem_iUnion₂.mp (hF_cov (mem_univ s))
    have hd₀ : dist (γ₀ s) (γ₀ t) < δ t / 2 := hsU
    have hd₁ : dist (γ s) (γ₀ t) < δ t :=
      calc dist (γ s) (γ₀ t) ≤ dist (γ s) (γ₀ s) + dist (γ₀ s) (γ₀ t) := dist_triangle _ _ _
        _ ≤ dist γ γ₀ + dist (γ₀ s) (γ₀ t) := add_le_add (ContinuousMap.dist_apply_le_dist s) le_rfl
        _ < F.inf' hF_ne (fun t ↦ δ t / 2) + δ t / 2 := add_lt_add hγ_dist hd₀
        _ ≤ δ t := (add_le_add (Finset.inf'_le _ htF) le_rfl).trans_eq (add_halves (δ t))
    have h₁ := hδ_spec t hd₁; have h₂ := hδ_spec t (hd₀.trans (half_lt_self (hδ_pos t)))
    rw [Real.dist_eq] at h₁ h₂
    linarith [abs_sub_le (φ (γ s)) (φ (γ₀ t)) (φ (γ₀ s)), abs_sub_comm (φ (γ₀ t)) (φ (γ₀ s))]
  have hle₁ : sweepoutSup φ γ ≤ sweepoutSup φ γ₀ + 2 * (ε / 3) := sweepoutSup_le fun s ↦ by
    linarith [(abs_le.mp (hclose s)).2, le_sweepoutSup (bddAbove_range_comp_of_compact hφ γ₀) s]
  have hle₂ : sweepoutSup φ γ₀ ≤ sweepoutSup φ γ + 2 * (ε / 3) := sweepoutSup_le fun s ↦ by
    linarith [(abs_le.mp (hclose s)).1, le_sweepoutSup (bddAbove_range_comp_of_compact hφ γ) s]
  rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩

end CompactSweepouts

section MountainPassDefs
variable {X : Type*} [TopologicalSpace X]

/-- Continuous paths `γ : C(Set.Icc (0 : ℝ) 1, X)` satisfying `γ 0 = x₀` and `γ 1 = x₁`. -/
def mountainPassPaths (x₀ x₁ : X) : Set C(Icc (0 : ℝ) 1, X) :=
  {γ | γ ⟨0, by simp⟩ = x₀ ∧ γ ⟨1, by simp⟩ = x₁}

theorem mountainPassPaths_def (x₀ x₁ : X) : mountainPassPaths x₀ x₁ =
    {γ : C(Icc (0 : ℝ) 1, X) | γ ⟨0, by simp⟩ = x₀ ∧ γ ⟨1, by simp⟩ = x₁} := rfl

@[simp, grind =] theorem mem_mountainPassPaths_iff {x₀ x₁ : X} {γ : C(Icc (0 : ℝ) 1, X)} :
    γ ∈ mountainPassPaths x₀ x₁ ↔ γ ⟨0, by simp⟩ = x₀ ∧ γ ⟨1, by simp⟩ = x₁ := Iff.rfl

/-- The constant path at `x` belongs to `TauCeti.mountainPassPaths x x`. -/
theorem const_mem_mountainPassPaths (x : X) :
    ContinuousMap.const (Icc (0 : ℝ) 1) x ∈ mountainPassPaths x x := ⟨rfl, rfl⟩

/-- In a Hausdorff space `X`, `mountainPassPaths x₀ x₁` is closed in `C(Set.Icc (0 : ℝ) 1, X)`. -/
theorem isClosed_mountainPassPaths [T2Space X] (x₀ x₁ : X) : IsClosed (mountainPassPaths x₀ x₁) :=
  (isClosed_eq (continuous_eval_const _) continuous_const).inter
    (isClosed_eq (continuous_eval_const _) continuous_const)

/-- Endpoint lower bound `max (φ x₀) (φ x₁) ≤ sweepoutSup φ γ` on `mountainPassPaths x₀ x₁`. -/
theorem max_le_sweepoutSup_of_mem_mountainPassPaths {φ : X → ℝ} (hφ : Continuous φ)
    {x₀ x₁ : X} {γ : C(Icc (0 : ℝ) 1, X)} (hγ : γ ∈ mountainPassPaths x₀ x₁) :
    max (φ x₀) (φ x₁) ≤ sweepoutSup φ γ := by
  rw [mem_mountainPassPaths_iff] at hγ
  have hbdd := bddAbove_range_comp_of_compact hφ γ
  exact max_le (by simpa only [Function.comp_apply, hγ.1] using le_sweepoutSup hbdd ⟨0, by simp⟩)
    (by simpa only [Function.comp_apply, hγ.2] using le_sweepoutSup hbdd ⟨1, by simp⟩)

/-- For continuous `φ`, `sweepoutSup φ` is bounded below on `mountainPassPaths x₀ x₁`. -/
theorem bddBelow_image_sweepoutSup_mountainPassPaths {φ : X → ℝ} (hφ : Continuous φ) (x₀ x₁ : X) :
    BddBelow ((fun γ : C(Icc (0 : ℝ) 1, X) ↦ sweepoutSup φ γ) '' mountainPassPaths x₀ x₁) :=
  ⟨max (φ x₀) (φ x₁), by
    rintro _ ⟨_, hγ, rfl⟩; exact max_le_sweepoutSup_of_mem_mountainPassPaths hφ hγ⟩

/-- The *mountain-pass min-max value* `TauCeti.mountainPassLevel φ x₀ x₁`. -/
noncomputable def mountainPassLevel (φ : X → ℝ) (x₀ x₁ : X) : ℝ :=
  sInf ((fun γ : C(Icc (0 : ℝ) 1, X) ↦ sweepoutSup φ γ) '' mountainPassPaths x₀ x₁)

theorem mountainPassLevel_def (φ : X → ℝ) (x₀ x₁ : X) : mountainPassLevel φ x₀ x₁ =
    sInf ((fun γ : C(Icc (0 : ℝ) 1, X) ↦ sweepoutSup φ γ) '' mountainPassPaths x₀ x₁) := rfl

/-- Bridge identifying `mountainPassLevel φ x₀ x₁` with `minMaxWidth` on coerced paths. -/
theorem mountainPassLevel_eq_minMaxWidth (φ : X → ℝ) (x₀ x₁ : X) :
    mountainPassLevel φ x₀ x₁ = minMaxWidth φ
      (((↑) : C(Icc (0 : ℝ) 1, X) → Icc (0 : ℝ) 1 → X) '' mountainPassPaths x₀ x₁) := by
  rw [mountainPassLevel_def, minMaxWidth_def, image_image]

/-- Pathwise upper bound `mountainPassLevel φ x₀ x₁ ≤ sweepoutSup φ γ` for continuous `φ`. -/
theorem mountainPassLevel_le_sweepoutSup {φ : X → ℝ} (hφ : Continuous φ) {x₀ x₁ : X}
    {γ : C(Icc (0 : ℝ) 1, X)} (hγ : γ ∈ mountainPassPaths x₀ x₁) :
    mountainPassLevel φ x₀ x₁ ≤ sweepoutSup φ γ :=
  csInf_le (bddBelow_image_sweepoutSup_mountainPassPaths hφ x₀ x₁) (mem_image_of_mem _ hγ)

end MountainPassDefs

/-! ### Min-max width calculus, linking obstructions, and sphere separation -/

section MinMaxCalculus
variable {K X : Type*}

/-- Pointwise monotonicity `φ₁ ≤ φ₂` implies `sweepoutSup φ₁ γ ≤ sweepoutSup φ₂ γ`. -/
theorem sweepoutSup_mono [Nonempty K] {φ₁ φ₂ : X → ℝ} {γ : K → X} (hφ : ∀ x, φ₁ x ≤ φ₂ x)
    (hbdd : BddAbove (range (φ₂ ∘ γ))) : sweepoutSup φ₁ γ ≤ sweepoutSup φ₂ γ :=
  sweepoutSup_le fun t ↦ (hφ (γ t)).trans (le_sweepoutSup hbdd t)

/-- Shifting `φ` by `a` shifts `sweepoutSup φ γ` by `a` when `φ ∘ γ` is bounded above. -/
theorem sweepoutSup_add_const [Nonempty K] {φ : X → ℝ} {γ : K → X}
    (hbdd : BddAbove (range (φ ∘ γ))) (a : ℝ) :
    sweepoutSup (fun x ↦ φ x + a) γ = sweepoutSup φ γ + a := by
  obtain ⟨B, hB⟩ := hbdd
  have hbdd_add : BddAbove (range ((fun x ↦ φ x + a) ∘ γ)) :=
    ⟨B + a, forall_mem_range.mpr fun t ↦ by
      have hBt : φ (γ t) ≤ B := hB (mem_range_self t); change φ (γ t) + a ≤ B + a; linarith⟩
  refine le_antisymm (sweepoutSup_le fun t ↦ add_le_add (le_sweepoutSup ⟨B, hB⟩ t) le_rfl) ?_
  have hsub : sweepoutSup φ γ ≤ sweepoutSup (fun x ↦ φ x + a) γ - a := sweepoutSup_le fun t ↦ by
    have ht : φ (γ t) + a ≤ sweepoutSup (fun x ↦ φ x + a) γ := le_sweepoutSup hbdd_add t; linarith
  linarith

/-- Scaling `φ` by `b ≥ 0` scales `sweepoutSup φ γ` by `b` when `φ ∘ γ` is bounded above. -/
theorem sweepoutSup_const_mul [Nonempty K] {φ : X → ℝ} {γ : K → X}
    (hbdd : BddAbove (range (φ ∘ γ))) {b : ℝ} (hb : 0 ≤ b) :
    sweepoutSup (fun x ↦ b * φ x) γ = b * sweepoutSup φ γ := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp only [zero_mul, sweepoutSup_const_left]
  · obtain ⟨B, hB⟩ := hbdd
    have hbdd_mul : BddAbove (range ((fun x ↦ b * φ x) ∘ γ)) := ⟨b * B, forall_mem_range.mpr
      fun t ↦ mul_le_mul_of_nonneg_left (hB (mem_range_self t)) hb_pos.le⟩
    refine le_antisymm
      (sweepoutSup_le fun t ↦ mul_le_mul_of_nonneg_left (le_sweepoutSup ⟨B, hB⟩ t) hb_pos.le) ?_
    have hdiv : sweepoutSup φ γ ≤ b⁻¹ * sweepoutSup (fun x ↦ b * φ x) γ := sweepoutSup_le fun t ↦ by
      have ht := mul_le_mul_of_nonneg_left (le_sweepoutSup hbdd_mul t) (inv_pos.mpr hb_pos).le
      simpa only [Function.comp_apply, inv_mul_cancel_left₀ hb_pos.ne'] using ht
    simpa only [mul_inv_cancel_left₀ hb_pos.ne'] using mul_le_mul_of_nonneg_left hdiv hb_pos.le

/-- Pointwise monotonicity of `TauCeti.minMaxWidth` in the functional `φ`. -/
theorem minMaxWidth_mono [Nonempty K] {φ₁ φ₂ : X → ℝ} {P : Set (K → X)} (hP : P.Nonempty)
    (hφ : ∀ x, φ₁ x ≤ φ₂ x) (hbdd₂ : ∀ γ ∈ P, BddAbove (range (φ₂ ∘ γ)))
    (hbdd₁ : BddBelow (sweepoutSup φ₁ '' P)) : minMaxWidth φ₁ P ≤ minMaxWidth φ₂ P :=
  le_minMaxWidth hP fun γ hγ ↦
    (minMaxWidth_le_sweepoutSup hγ hbdd₁).trans (sweepoutSup_mono hφ (hbdd₂ γ hγ))

/-- Anti-monotonicity of `TauCeti.minMaxWidth`: enlarging `P₁` to `P₂` decreases the width. -/
theorem minMaxWidth_anti {φ : X → ℝ} {P₁ P₂ : Set (K → X)} (hP₁ : P₁.Nonempty) (hsub : P₁ ⊆ P₂)
    (hbdd₂ : BddBelow (sweepoutSup φ '' P₂)) : minMaxWidth φ P₂ ≤ minMaxWidth φ P₁ :=
  csInf_le_csInf hbdd₂ (hP₁.image _) (image_mono hsub)

/-- Additive-shift covariance `minMaxWidth (φ + a) P = minMaxWidth φ P + a`. -/
theorem minMaxWidth_add_const [Nonempty K] {φ : X → ℝ} {P : Set (K → X)} (hP : P.Nonempty)
    (hbdd_sup : ∀ γ ∈ P, BddAbove (range (φ ∘ γ))) (hbdd_inf : BddBelow (sweepoutSup φ '' P))
    (a : ℝ) : minMaxWidth (fun x ↦ φ x + a) P = minMaxWidth φ P + a := by
  obtain ⟨L, hL⟩ := hbdd_inf
  have hbdd_inf_add : BddBelow (sweepoutSup (fun x ↦ φ x + a) '' P) := ⟨L + a, by
    rintro _ ⟨γ, hγ, rfl⟩; rw [sweepoutSup_add_const (hbdd_sup γ hγ) a]
    exact add_le_add (hL (mem_image_of_mem _ hγ)) le_rfl⟩
  refine le_antisymm ?_ (le_minMaxWidth hP fun γ hγ ↦ by
    rw [sweepoutSup_add_const (hbdd_sup γ hγ) a]
    exact add_le_add (minMaxWidth_le_sweepoutSup hγ ⟨L, hL⟩) le_rfl)
  have hle : minMaxWidth (fun x ↦ φ x + a) P - a ≤ minMaxWidth φ P :=
    le_minMaxWidth hP fun γ hγ ↦ by
      have h := minMaxWidth_le_sweepoutSup hγ hbdd_inf_add
      rw [sweepoutSup_add_const (hbdd_sup γ hγ) a] at h; linarith
  linarith

/-- Nonnegative scalar covariance `minMaxWidth (b • φ) P = b * minMaxWidth φ P` for `b ≥ 0`. -/
theorem minMaxWidth_const_mul [Nonempty K] {φ : X → ℝ} {P : Set (K → X)} (hP : P.Nonempty)
    (hbdd_sup : ∀ γ ∈ P, BddAbove (range (φ ∘ γ))) (hbdd_inf : BddBelow (sweepoutSup φ '' P))
    {b : ℝ} (hb : 0 ≤ b) : minMaxWidth (fun x ↦ b * φ x) P = b * minMaxWidth φ P := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hzero : sweepoutSup (fun _ : X ↦ (0 : ℝ)) '' P = {0} := by
      ext y; simp only [mem_image, sweepoutSup_const_left, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ by obtain ⟨γ, hγ⟩ := hP; exact ⟨γ, hγ, hy.symm⟩⟩
    rw [zero_mul, show (fun x : X ↦ (0 : ℝ) * φ x) = fun _ ↦ 0 from funext fun _ ↦ zero_mul _,
      minMaxWidth_def, hzero, csInf_singleton]
  · obtain ⟨L, hL⟩ := hbdd_inf
    have hbdd_inf_mul : BddBelow (sweepoutSup (fun x ↦ b * φ x) '' P) := ⟨b * L, by
      rintro _ ⟨γ, hγ, rfl⟩; rw [sweepoutSup_const_mul (hbdd_sup γ hγ) hb_pos.le]
      exact mul_le_mul_of_nonneg_left (hL (mem_image_of_mem _ hγ)) hb_pos.le⟩
    refine le_antisymm ?_ (le_minMaxWidth hP fun γ hγ ↦ by
      rw [sweepoutSup_const_mul (hbdd_sup γ hγ) hb_pos.le]
      exact mul_le_mul_of_nonneg_left (minMaxWidth_le_sweepoutSup hγ ⟨L, hL⟩) hb_pos.le)
    have hdiv : b⁻¹ * minMaxWidth (fun x ↦ b * φ x) P ≤ minMaxWidth φ P :=
      le_minMaxWidth hP fun γ hγ ↦ by
        have h := mul_le_mul_of_nonneg_left
          (minMaxWidth_le_sweepoutSup hγ hbdd_inf_mul) (inv_pos.mpr hb_pos).le
        rwa [sweepoutSup_const_mul (hbdd_sup γ hγ) hb_pos.le,
          inv_mul_cancel_left₀ hb_pos.ne'] at h
    simpa only [mul_inv_cancel_left₀ hb_pos.ne'] using mul_le_mul_of_nonneg_left hdiv hb_pos.le

/-- Energy-decreasing post-composition `φ (Ψ x) ≤ φ x` does not increase `TauCeti.sweepoutSup`. -/
theorem sweepoutSup_comp_le [Nonempty K] {φ : X → ℝ} {Ψ : X → X} {γ : K → X}
    (hΨ : ∀ x, φ (Ψ x) ≤ φ x) (hbdd : BddAbove (range (φ ∘ γ))) :
    sweepoutSup φ (Ψ ∘ γ) ≤ sweepoutSup φ γ :=
  sweepoutSup_le fun t ↦ (hΨ (γ t)).trans (le_sweepoutSup hbdd t)

/-- Stability `γ ∈ P → Ψ ∘ γ ∈ P` implies `minMaxWidth φ P ≤ minMaxWidth φ ((Ψ ∘ ·) '' P)`. -/
theorem minMaxWidth_le_image_comp {φ : X → ℝ} {P : Set (K → X)} {Ψ : X → X} (hP : P.Nonempty)
    (hstab : ∀ γ ∈ P, Ψ ∘ γ ∈ P) (hbdd : BddBelow (sweepoutSup φ '' P)) :
    minMaxWidth φ P ≤ minMaxWidth φ ((fun γ ↦ Ψ ∘ γ) '' P) :=
  minMaxWidth_anti (hP.image _) (image_subset_iff.mpr hstab) hbdd

/-- Under `φ (Ψ x) ≤ φ x`, `(Ψ ∘ ·) '' P` has min-max width at most `minMaxWidth φ P`. -/
theorem minMaxWidth_image_comp_le [Nonempty K] {φ : X → ℝ} {P : Set (K → X)} {Ψ : X → X}
    (hP : P.Nonempty) (hΨ : ∀ x, φ (Ψ x) ≤ φ x) (hbdd_sup : ∀ γ ∈ P, BddAbove (range (φ ∘ γ)))
    (hbdd_inf : BddBelow (sweepoutSup φ '' ((fun γ ↦ Ψ ∘ γ) '' P))) :
    minMaxWidth φ ((fun γ ↦ Ψ ∘ γ) '' P) ≤ minMaxWidth φ P :=
  le_minMaxWidth hP fun γ hγ ↦
    (minMaxWidth_le_sweepoutSup (mem_image_of_mem (fun η ↦ Ψ ∘ η) hγ) hbdd_inf).trans
      (sweepoutSup_comp_le hΨ (hbdd_sup γ hγ))

/-- Deformation invariance of `minMaxWidth` under an energy-decreasing self-map stabilizing `P`. -/
theorem minMaxWidth_image_comp_eq [Nonempty K] {φ : X → ℝ} {P : Set (K → X)} {Ψ : X → X}
    (hP : P.Nonempty) (hΨ : ∀ x, φ (Ψ x) ≤ φ x) (hstab : ∀ γ ∈ P, Ψ ∘ γ ∈ P)
    (hbdd_sup : ∀ γ ∈ P, BddAbove (range (φ ∘ γ))) (hbdd_inf : BddBelow (sweepoutSup φ '' P)) :
    minMaxWidth φ ((fun γ ↦ Ψ ∘ γ) '' P) = minMaxWidth φ P :=
  le_antisymm (minMaxWidth_image_comp_le hP hΨ hbdd_sup
    (hbdd_inf.mono (image_mono (image_subset_iff.mpr hstab))))
    (minMaxWidth_le_image_comp hP hstab hbdd_inf)

/-- **Topological linking lower bound.** If `P` is nonempty, every `γ ∈ P` intersects `S ⊆ X` and
has bounded-above energy `φ ∘ γ`, and `α ≤ φ x` on `S`, then `α ≤ minMaxWidth φ P`. -/
theorem le_minMaxWidth_of_intersects {φ : X → ℝ} {P : Set (K → X)} {S : Set X} {α : ℝ}
    (hP : P.Nonempty) (hlink : ∀ γ ∈ P, ∃ t : K, γ t ∈ S)
    (hbdd : ∀ γ ∈ P, BddAbove (range (φ ∘ γ))) (hS : ∀ x ∈ S, α ≤ φ x) :
    α ≤ minMaxWidth φ P :=
  le_minMaxWidth hP fun γ hγ ↦ by
    obtain ⟨t, ht⟩ := hlink γ hγ; exact (hS (γ t) ht).trans (le_sweepoutSup (hbdd γ hγ) t)

end MinMaxCalculus

section SphereIntersection
/-- **Mountain-pass sphere intersection.** Every `γ ∈ mountainPassPaths x₀ x₁` in a normed additive
group `E` intersects `{x | ‖x - x₀‖ = r}` for every `0 ≤ r ≤ ‖x₁ - x₀‖`. -/
theorem exists_norm_sub_eq_of_mem_mountainPassPaths {E : Type*} [NormedAddCommGroup E]
    {x₀ x₁ : E} {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ ‖x₁ - x₀‖) {γ : C(Icc (0 : ℝ) 1, E)}
    (hγ : γ ∈ mountainPassPaths x₀ x₁) : ∃ t : Icc (0 : ℝ) 1, ‖γ t - x₀‖ = r := by
  rw [mem_mountainPassPaths_iff] at hγ
  let f : ℝ → ℝ := fun s ↦ ‖γ (projIcc (0 : ℝ) 1 zero_le_one s) - x₀‖
  have hf_cont : Continuous f :=
    ((γ.continuous.comp continuous_projIcc).sub continuous_const).norm
  have hf₀ : f 0 = 0 := by
    change ‖γ (projIcc (0 : ℝ) 1 zero_le_one 0) - x₀‖ = 0
    rw [projIcc_left, hγ.1, sub_self, norm_zero]
  have hf₁ : f 1 = ‖x₁ - x₀‖ := by
    change ‖γ (projIcc (0 : ℝ) 1 zero_le_one 1) - x₀‖ = ‖x₁ - x₀‖; rw [projIcc_right, hγ.2]
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn
    (by rw [hf₀, hf₁]; exact ⟨hr₀, hr₁⟩)
  exact ⟨⟨s, hs⟩, by simpa only [f, projIcc_of_mem zero_le_one hs] using hfs⟩

end SphereIntersection

section SphereSeparation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine segment `t ↦ (1 - t) • x₀ + t • x₁` in `C(Set.Icc (0 : ℝ) 1, E)`. -/
def mountainPassSegment (x₀ x₁ : E) : C(Icc (0 : ℝ) 1, E) where
  toFun t := (1 - (t : ℝ)) • x₀ + (t : ℝ) • x₁
  continuous_toFun := ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
    (continuous_subtypeVal.smul continuous_const)

theorem mountainPassSegment_def (x₀ x₁ : E) : mountainPassSegment x₀ x₁ =
    ⟨fun t : Icc (0 : ℝ) 1 ↦ (1 - (t : ℝ)) • x₀ + (t : ℝ) • x₁,
      ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
        (continuous_subtypeVal.smul continuous_const)⟩ := rfl

@[simp, grind =] theorem mountainPassSegment_apply (x₀ x₁ : E) (t : Icc (0 : ℝ) 1) :
    mountainPassSegment x₀ x₁ t = (1 - (t : ℝ)) • x₀ + (t : ℝ) • x₁ := rfl

/-- At `t = 0`, `mountainPassSegment x₀ x₁` evaluates to `x₀`. -/
theorem mountainPassSegment_zero (x₀ x₁ : E) :
    mountainPassSegment x₀ x₁ ⟨0, by simp⟩ = x₀ := by simp

/-- At `t = 1`, `mountainPassSegment x₀ x₁` evaluates to `x₁`. -/
theorem mountainPassSegment_one (x₀ x₁ : E) :
    mountainPassSegment x₀ x₁ ⟨1, by simp⟩ = x₁ := by simp

/-- The affine segment `mountainPassSegment x₀ x₁` belongs to `mountainPassPaths x₀ x₁`. -/
theorem mountainPassSegment_mem_mountainPassPaths (x₀ x₁ : E) :
    mountainPassSegment x₀ x₁ ∈ mountainPassPaths x₀ x₁ := by simp

/-- On any real normed space `E`, `mountainPassPaths x₀ x₁` is nonempty. -/
theorem mountainPassPaths_nonempty (x₀ x₁ : E) : (mountainPassPaths x₀ x₁).Nonempty :=
  ⟨mountainPassSegment x₀ x₁, mountainPassSegment_mem_mountainPassPaths x₀ x₁⟩

/-- Endpoint lower bound `max (φ x₀) (φ x₁) ≤ mountainPassLevel φ x₀ x₁` for continuous `φ`. -/
theorem max_le_mountainPassLevel {φ : E → ℝ} (hφ : Continuous φ) (x₀ x₁ : E) :
    max (φ x₀) (φ x₁) ≤ mountainPassLevel φ x₀ x₁ :=
  le_csInf ((mountainPassPaths_nonempty x₀ x₁).image _)
    (forall_mem_image.mpr fun _ hγ ↦ max_le_sweepoutSup_of_mem_mountainPassPaths hφ hγ)

/-- Segment upper bound `mountainPassLevel φ x₀ x₁ ≤ sweepoutSup φ (mountainPassSegment x₀ x₁)`. -/
theorem mountainPassLevel_le_sweepoutSup_segment {φ : E → ℝ} (hφ : Continuous φ) (x₀ x₁ : E) :
    mountainPassLevel φ x₀ x₁ ≤ sweepoutSup φ (mountainPassSegment x₀ x₁) :=
  mountainPassLevel_le_sweepoutSup hφ (mountainPassSegment_mem_mountainPassPaths x₀ x₁)

/-- **Mountain-pass sphere-barrier lower bound.** If `φ : E → ℝ` is continuous, `0 ≤ r ≤ ‖x₁ - x₀‖`,
and `α ≤ φ x` whenever `‖x - x₀‖ = r`, then `α ≤ mountainPassLevel φ x₀ x₁`. -/
theorem le_mountainPassLevel_of_sphere_le {φ : E → ℝ} (hφ : Continuous φ) {x₀ x₁ : E}
    {r α : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ ‖x₁ - x₀‖) (hsphere : ∀ x : E, ‖x - x₀‖ = r → α ≤ φ x) :
    α ≤ mountainPassLevel φ x₀ x₁ := by
  rw [mountainPassLevel_eq_minMaxWidth]
  refine le_minMaxWidth_of_intersects (S := {x : E | ‖x - x₀‖ = r})
    ((mountainPassPaths_nonempty x₀ x₁).image _) ?_ ?_ (fun x hx ↦ hsphere x hx)
  · rintro _ ⟨γ, hγ, rfl⟩; exact exists_norm_sub_eq_of_mem_mountainPassPaths hr₀ hr₁ hγ
  · rintro _ ⟨γ, -, rfl⟩; exact bddAbove_range_comp_of_compact hφ γ

end SphereSeparation

/-! ### Quantitative min-max Palais--Smale existence and Ambrosetti--Rabinowitz theorem -/

section MountainPassTheorem
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_sub_eq_neg_mul_inner_riesz {φ : H → ℝ} (hφ : Differentiable ℝ φ)
    (x w : H) {h : ℝ} (hh : 0 < h) : ∃ s ∈ Ioo (0 : ℝ) h,
      φ (x - h • w) - φ x =
        -h * ⟪(InnerProductSpace.toDual ℝ H).symm (fderiv ℝ φ (x - s • w)), w⟫ := by
  let f : ℝ → ℝ := fun s ↦ φ (x - s • w)
  let f' : ℝ → ℝ := fun s ↦ fderiv ℝ φ (x - s • w) (-w)
  have hf_deriv (s : ℝ) : HasDerivAt f (f' s) s := by
    refine (hφ (x - s • w)).hasFDerivAt.comp_hasDerivAt s ?_
    convert (hasDerivAt_const s x).sub ((hasDerivAt_id s).smul_const w) using 1 <;> [rfl; simp]
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope f f' hh
    (fun r _ ↦ (hf_deriv r).continuousAt.continuousWithinAt) (fun r _ ↦ hf_deriv r)
  rw [sub_zero] at hslope
  have hmul : f' s * h = f h - f 0 := (eq_div_iff hh.ne').mp hslope
  have hf0 : f 0 = φ x := by simp [f]
  have hfs : f' s = -⟪(InnerProductSpace.toDual ℝ H).symm (fderiv ℝ φ (x - s • w)), w⟫ := by
    simp only [f', ContinuousLinearMap.map_neg, InnerProductSpace.toDual_symm_apply]
  rw [hf0, hfs] at hmul; exact ⟨s, hs, by change f h - φ x = _; linarith⟩

private lemma exists_high_slice_small_grad_of_ekeland {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ x₁ : H} {δ : ℝ} (hδ : 0 < δ) {γ : C(Icc (0 : ℝ) 1, H)}
    (hγ_mem : γ ∈ mountainPassPaths x₀ x₁) (hend : max (φ x₀) (φ x₁) < sweepoutSup φ γ - 2 * δ ^ 2)
    (hek : ∀ γ' ∈ mountainPassPaths x₀ x₁, sweepoutSup φ γ ≤ sweepoutSup φ γ' + δ * dist γ' γ) :
    ∃ t : Icc (0 : ℝ) 1, sweepoutSup φ γ - δ ^ 2 ≤ φ (γ t) ∧ ‖fderiv ℝ φ (γ t)‖ ≤ 2 * δ := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hφ_cont : Continuous φ := hφ.continuous
  let grad : H → H := fun x ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ φ x)
  have hgrad_cont : Continuous grad :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hgrad_norm (x : H) : ‖grad x‖ = ‖fderiv ℝ φ x‖ :=
    (InnerProductSpace.toDual ℝ H).symm.norm_map (fderiv ℝ φ x)
  by_contra! hgt
  have hgt_grad (t : Icc (0 : ℝ) 1) (ht : sweepoutSup φ γ - δ ^ 2 ≤ φ (γ t)) :
      2 * δ < ‖grad (γ t)‖ := (hgrad_norm (γ t)).symm ▸ hgt t ht
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  let η : Icc (0 : ℝ) 1 → ℝ := fun t ↦
    max 0 (min 1 ((φ (γ t) - (sweepoutSup φ γ - 2 * δ ^ 2)) / δ ^ 2))
  have hη_cont : Continuous η := continuous_const.max (continuous_const.min
    (((hφ_cont.comp γ.continuous).sub continuous_const).div_const (δ ^ 2)))
  let denom : Icc (0 : ℝ) 1 → ℝ := fun t ↦ max δ ‖grad (γ t)‖
  have hdenom_pos (t : Icc (0 : ℝ) 1) : 0 < denom t := hδ.trans_le (le_max_left _ _)
  let v : Icc (0 : ℝ) 1 → H := fun t ↦ (η t / denom t) • grad (γ t)
  have hv_cont : Continuous v :=
    (hη_cont.div (continuous_const.max (hgrad_cont.comp γ.continuous).norm)
      fun t ↦ (hdenom_pos t).ne').smul (hgrad_cont.comp γ.continuous)
  have hv_norm (t : Icc (0 : ℝ) 1) : ‖v t‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (le_max_left _ _) (hdenom_pos t).le),
      div_mul_eq_mul_div, div_le_one (hdenom_pos t)]
    exact (mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left _ _))
      (norm_nonneg _)).trans (by simpa only [one_mul] using le_max_right δ ‖grad (γ t)‖)
  have hη_end_zero {t : Icc (0 : ℝ) 1} (ht : φ (γ t) ≤ max (φ x₀) (φ x₁)) : v t = 0 := by
    have hneg := div_nonpos_of_nonpos_of_nonneg
      (show φ (γ t) - (sweepoutSup φ γ - 2 * δ ^ 2) ≤ 0 by linarith) hδ2.le
    have hη0 : η t = 0 := le_antisymm (max_le le_rfl ((min_le_right _ _).trans hneg))
      (le_max_left _ _)
    simp [v, hη0]
  rw [mem_mountainPassPaths_iff] at hγ_mem
  have hv₀ : v ⟨0, by simp⟩ = 0 := hη_end_zero (by rw [hγ_mem.1]; exact le_max_left _ _)
  have hv₁ : v ⟨1, by simp⟩ = 0 := hη_end_zero (by rw [hγ_mem.2]; exact le_max_right _ _)
  let F : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, H) := ⟨fun p ↦ grad (γ p.1 - (p.2 : ℝ) • v p.1),
    hgrad_cont.comp ((γ.continuous.comp continuous_fst).sub
      ((continuous_subtypeVal.comp continuous_snd).smul (hv_cont.comp continuous_fst)))⟩
  let M : ℝ := max 1 ‖F‖
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨η_uc, hη_uc, huc⟩ := F.uniform_continuity (δ / 2) (half_pos hδ)
  let h : ℝ := min 1 (min (η_uc / 2) (min (δ ^ 2 / (4 * M)) (δ / 6)))
  have hh_pos : 0 < h :=
    lt_min zero_lt_one (lt_min (half_pos hη_uc) (lt_min (by positivity) (by positivity)))
  have hh_le_one : h ≤ 1 := min_le_left _ _
  have hh_lt_uc : h < η_uc :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη_uc))
  have hMh : M * h ≤ δ ^ 2 / 4 := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hM_pos.le).trans_eq
    (by field_simp)
  have hδh : (3 / 2) * δ * h ≤ δ ^ 2 / 4 := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    (by positivity)).trans_eq (by ring)
  let γ_h : C(Icc (0 : ℝ) 1, H) :=
    ⟨fun t ↦ γ t - h • v t, γ.continuous.sub (continuous_const.smul hv_cont)⟩
  have hγh_mem : γ_h ∈ mountainPassPaths x₀ x₁ := by
    rw [mem_mountainPassPaths_iff]; refine ⟨?_, ?_⟩
    · change γ ⟨0, by simp⟩ - h • v ⟨0, by simp⟩ = x₀; rw [hv₀, hγ_mem.1, smul_zero, sub_zero]
    · change γ ⟨1, by simp⟩ - h • v ⟨1, by simp⟩ = x₁; rw [hv₁, hγ_mem.2, smul_zero, sub_zero]
  have hγh_dist : dist γ_h γ ≤ h := (ContinuousMap.dist_le hh_pos.le).mpr fun t ↦ by
    rw [dist_eq_norm]
    calc ‖γ_h t - γ t‖ = ‖-(h • v t)‖ := by
          change ‖(γ t - h • v t) - γ t‖ = _; rw [sub_sub_cancel_left]
      _ = h * ‖v t‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
      _ ≤ h := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hv_norm t) hh_pos.le
  have hslice (t : Icc (0 : ℝ) 1) : φ (γ_h t) ≤ sweepoutSup φ γ - (3 / 2) * δ * h := by
    obtain ⟨s, hs, hmvt⟩ := exists_sub_eq_neg_mul_inner_riesz hφ_diff (γ t) (v t) hh_pos
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans hh_le_one⟩
    by_cases ht : sweepoutSup φ γ - δ ^ 2 ≤ φ (γ t)
    · have hge : 1 ≤ (φ (γ t) - (sweepoutSup φ γ - 2 * δ ^ 2)) / δ ^ 2 :=
        (le_div_iff₀ hδ2).mpr (by linarith)
      have hη1 : η t = 1 :=
        (max_eq_right_of_lt ((min_eq_left hge).symm ▸ zero_lt_one)).trans (min_eq_left hge)
      have hgn : 2 * δ < ‖grad (γ t)‖ := hgt_grad t ht
      have hden : denom t = ‖grad (γ t)‖ := max_eq_right (by linarith)
      have hinner_t : 2 * δ < ⟪grad (γ t), v t⟫ := by
        have hpos_g : 0 < ‖grad (γ t)‖ := by linarith
        have heq : ⟪grad (γ t), v t⟫ = ‖grad (γ t)‖ := by
          simp only [v, hη1, hden, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
        linarith
      have hp_dist : dist ((t, ⟨s, hs_mem⟩) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)
          (t, ⟨0, by simp⟩) < η_uc := by
        rw [Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq, sub_zero,
          abs_of_pos hs.1, max_eq_right hs.1.le]; exact hs.2.trans hh_lt_uc
      have hdiff_grad : ‖grad (γ t - s • v t) - grad (γ t)‖ < δ / 2 := by
        simpa only [F, ContinuousMap.coe_mk, zero_smul, sub_zero, dist_eq_norm] using huc hp_dist
      have hcs : |⟪grad (γ t - s • v t) - grad (γ t), v t⟫| ≤ δ / 2 :=
        (abs_real_inner_le_norm _ _).trans
          (by simpa only [mul_one] using
            mul_le_mul hdiff_grad.le (hv_norm t) (norm_nonneg _) (by positivity))
      have hinner_s : (3 / 2) * δ ≤ ⟪grad (γ t - s • v t), v t⟫ := by
        have hsub : ⟪grad (γ t - s • v t), v t⟫ =
            ⟪grad (γ t), v t⟫ + ⟪grad (γ t - s • v t) - grad (γ t), v t⟫ := by
          rw [inner_sub_left, add_sub_cancel]
        linarith [(abs_le.mp hcs).1]
      have hφ_le := le_sweepoutSup (bddAbove_range_comp_of_compact hφ_cont γ) t
      have hstep := mul_le_mul_of_nonneg_left hinner_s hh_pos.le
      change φ (γ t - h • v t) ≤ _; linarith
    · push Not at ht
      have hF_norm : ‖grad (γ t - s • v t)‖ ≤ M :=
        (F.norm_coe_le_norm (t, ⟨s, hs_mem⟩)).trans (le_max_right 1 ‖F‖)
      have hcs : |⟪grad (γ t - s • v t), v t⟫| ≤ M :=
        (abs_real_inner_le_norm _ _).trans
          (by simpa only [mul_one] using mul_le_mul hF_norm (hv_norm t) (norm_nonneg _) hM_pos.le)
      have hstep : -h * ⟪grad (γ t - s • v t), v t⟫ ≤ M * h := by
        nlinarith [(abs_le.mp hcs).1, hh_pos]
      change φ (γ t - h • v t) ≤ _; linarith
  have hsup_le : sweepoutSup φ γ_h ≤ sweepoutSup φ γ - (3 / 2) * δ * h := sweepoutSup_le hslice
  nlinarith [hek γ_h hγh_mem, mul_le_mul_of_nonneg_left hγh_dist hδ.le]

/-- **Quantitative strict min-max `ε`-critical theorem.** Let `H` be a complete real inner product
space and `φ : H → ℝ` be `C¹`. If `max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁`, then for every
`ε > 0` there exists `x : H` with `|φ x - mountainPassLevel φ x₀ x₁| ≤ ε` and
`‖fderiv ℝ φ x‖ ≤ ε`. -/
theorem exists_approx_critical_of_lt_mountainPassLevel {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ x₁ : H} (hc : max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : H, |φ x - mountainPassLevel φ x₀ x₁| ≤ ε ∧ ‖fderiv ℝ φ x‖ ≤ ε := by
  set c := mountainPassLevel φ x₀ x₁; set Γ := mountainPassPaths x₀ x₁
  let S : C(Icc (0 : ℝ) 1, H) → ℝ := fun γ ↦ sweepoutSup φ γ
  have hgap : 0 < c - max (φ x₀) (φ x₁) := sub_pos.mpr hc
  let δ : ℝ := min (1 / 2) (min (ε / 2) ((c - max (φ x₀) (φ x₁)) / 4))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hε) (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have h2δ_le : 2 * δ ≤ ε := by
    linarith [(min_le_right (1 / 2) (min (ε / 2) ((c - max (φ x₀) (φ x₁)) / 4))).trans
      (min_le_left _ _)]
  have hδ_gap : δ ≤ (c - max (φ x₀) (φ x₁)) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδ2_le_ε : δ ^ 2 ≤ ε := by nlinarith
  have h2δ2_lt : 2 * δ ^ 2 < c - max (φ x₀) (φ x₁) := by nlinarith
  have hbdd : BddBelow (S '' Γ) := bddBelow_image_sweepoutSup_mountainPassPaths hφ.continuous x₀ x₁
  obtain ⟨γ₀, hγ₀_approx, -⟩ := exists_isApproxMinOn (mountainPassPaths_nonempty x₀ x₁) hbdd hδ2_pos
  obtain ⟨γ, hγ_mem, hγ_le, -, hγ_strict⟩ := hγ₀_approx.exists_ekeland
    (isClosed_mountainPassPaths x₀ x₁)
    ((continuous_sweepoutSup hφ.continuous).lowerSemicontinuous.lowerSemicontinuousOn Γ)
    hbdd hδ2_pos hδ
  have hdiv : δ ^ 2 / δ = δ := by rw [sq, mul_div_cancel_right₀ δ hδ.ne']
  have hSγ_upper : S γ ≤ c + δ ^ 2 := by
    have h₁ : S γ₀ ≤ c + δ ^ 2 := hγ₀_approx.le_sInf_add
    linarith [mul_nonneg (show 0 ≤ δ ^ 2 / δ by positivity) (dist_nonneg (x := γ) (y := γ₀))]
  have hSγ_lower : c ≤ S γ := mountainPassLevel_le_sweepoutSup hφ.continuous hγ_mem
  have hek : ∀ γ' ∈ Γ, S γ ≤ S γ' + δ * dist γ' γ := fun γ' hγ' ↦ by
    rcases eq_or_ne γ' γ with rfl | hne
    · simp
    · have hst := hγ_strict γ' hγ' hne; rw [hdiv] at hst; exact hst.le
  obtain ⟨t, ht_high, ht_grad⟩ :=
    exists_high_slice_small_grad_of_ekeland hφ hδ hγ_mem (by linarith) hek
  have ht_upper : φ (γ t) ≤ S γ := le_sweepoutSup (bddAbove_range_comp_of_compact hφ.continuous γ) t
  exact ⟨γ t, abs_le.mpr ⟨by linarith, by linarith⟩, ht_grad.trans h2δ_le⟩

/-- **Strict min-max Palais--Smale existence theorem.** Every `C¹` functional `φ : H → ℝ` with
`max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁` admits a Palais--Smale sequence at that level. -/
theorem exists_isPalaisSmaleSeqAt_mountainPassLevel {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ x₁ : H} (hc : max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁) :
    ∃ u : ℕ → H, IsPalaisSmaleSeqAt φ (mountainPassLevel φ x₀ x₁) u := by
  choose u hu_val hu_df using fun n : ℕ ↦
    exists_approx_critical_of_lt_mountainPassLevel hφ hc (ε := ((n : ℝ) + 1)⁻¹)
      (inv_pos.mpr (by positivity))
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  refine ⟨u, isPalaisSmaleSeqAt_iff.mpr ⟨?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) hu_df⟩⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa only [Function.comp_apply, Real.norm_eq_abs] using hu_val n)

/-- Under a strict sphere barrier `max (φ x₀) (φ x₁) < α ≤ φ` on `{x | ‖x - x₀‖ = r}`, `φ` satisfies
`α ≤ mountainPassLevel φ x₀ x₁` and admits a Palais--Smale sequence at that level. -/
theorem exists_isPalaisSmaleSeqAt_of_sphere_barrier {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ x₁ : H} {r α : ℝ} (hr₀ : 0 < r) (hr₁ : r < ‖x₁ - x₀‖)
    (hα : max (φ x₀) (φ x₁) < α) (hsphere : ∀ x : H, ‖x - x₀‖ = r → α ≤ φ x) :
    α ≤ mountainPassLevel φ x₀ x₁ ∧
      ∃ u : ℕ → H, IsPalaisSmaleSeqAt φ (mountainPassLevel φ x₀ x₁) u := by
  have hle := le_mountainPassLevel_of_sphere_le hφ.continuous hr₀.le hr₁.le hsphere
  exact ⟨hle, exists_isPalaisSmaleSeqAt_mountainPassLevel hφ (hα.trans_le hle)⟩

/-- Under `max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁` and `IsPalaisSmaleAt` at that level, `φ`
attains a critical point distinct from `x₀` and `x₁` at `mountainPassLevel φ x₀ x₁`. -/
theorem exists_critical_mountainPassLevel_of_isPalaisSmaleAt {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ x₁ : H} (hc : max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁)
    (hps : IsPalaisSmaleAt φ (mountainPassLevel φ x₀ x₁)) :
    ∃ x_star : H, φ x_star = mountainPassLevel φ x₀ x₁ ∧ fderiv ℝ φ x_star = 0 ∧
      x_star ≠ x₀ ∧ x_star ≠ x₁ := by
  obtain ⟨u, hu⟩ := exists_isPalaisSmaleSeqAt_mountainPassLevel hφ hc
  obtain ⟨x_star, σ, hσ, hlim⟩ := isPalaisSmaleAt_iff.mp hps u hu
  have hval : φ x_star = mountainPassLevel φ x₀ x₁ :=
    tendsto_nhds_unique ((hφ.continuous.tendsto x_star).comp hlim)
      (hu.tendsto_apply.comp hσ.tendsto_atTop)
  have hdf : fderiv ℝ φ x_star = 0 :=
    tendsto_nhds_unique (((hφ.continuous_fderiv one_ne_zero).tendsto x_star).comp hlim)
      (hu.tendsto_fderiv.comp hσ.tendsto_atTop)
  exact ⟨x_star, hval, hdf,
    fun h ↦ by subst h; linarith [le_max_left (φ x_star) (φ x₁)],
    fun h ↦ by subst h; linarith [le_max_right (φ x₀) (φ x_star)]⟩

/-- **Ambrosetti--Rabinowitz mountain pass theorem.** Let `H` be a complete real inner product space
and `φ : H → ℝ` be `C¹`. Suppose `0 < r < ‖x₁ - x₀‖`, `max (φ x₀) (φ x₁) < α`,
`∀ x, ‖x - x₀‖ = r → α ≤ φ x`, and `IsPalaisSmaleAt φ (mountainPassLevel φ x₀ x₁)`. Then
`α ≤ mountainPassLevel φ x₀ x₁` and `φ` attains a critical point `x_star` at
`mountainPassLevel φ x₀ x₁` with `x_star ≠ x₀` and `x_star ≠ x₁`. -/
theorem ambrosetti_rabinowitz_mountain_pass {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ) {x₀ x₁ : H}
    {r α : ℝ} (hr₀ : 0 < r) (hr₁ : r < ‖x₁ - x₀‖) (hα : max (φ x₀) (φ x₁) < α)
    (hsphere : ∀ x : H, ‖x - x₀‖ = r → α ≤ φ x)
    (hps : IsPalaisSmaleAt φ (mountainPassLevel φ x₀ x₁)) :
    α ≤ mountainPassLevel φ x₀ x₁ ∧
      ∃ x_star : H, φ x_star = mountainPassLevel φ x₀ x₁ ∧ fderiv ℝ φ x_star = 0 ∧
        x_star ≠ x₀ ∧ x_star ≠ x₁ := by
  have hle := le_mountainPassLevel_of_sphere_le hφ.continuous hr₀.le hr₁.le hsphere
  exact ⟨hle, exists_critical_mountainPassLevel_of_isPalaisSmaleAt hφ (hα.trans_le hle) hps⟩

/-- Global `IsPalaisSmale` specialization of `TauCeti.ambrosetti_rabinowitz_mountain_pass`. -/
theorem IsPalaisSmale.ambrosetti_rabinowitz_mountain_pass {φ : H → ℝ} (hps : IsPalaisSmale φ)
    (hφ : ContDiff ℝ 1 φ) {x₀ x₁ : H} {r α : ℝ} (hr₀ : 0 < r) (hr₁ : r < ‖x₁ - x₀‖)
    (hα : max (φ x₀) (φ x₁) < α) (hsphere : ∀ x : H, ‖x - x₀‖ = r → α ≤ φ x) :
    α ≤ mountainPassLevel φ x₀ x₁ ∧
      ∃ x_star : H, φ x_star = mountainPassLevel φ x₀ x₁ ∧ fderiv ℝ φ x_star = 0 ∧
        x_star ≠ x₀ ∧ x_star ≠ x₁ :=
  TauCeti.ambrosetti_rabinowitz_mountain_pass hφ hr₀ hr₁ hα hsphere
    (hps.isPalaisSmaleAt (mountainPassLevel φ x₀ x₁))

end MountainPassTheorem

/-! ### Coercive double-well witness vs. Brezis--Nirenberg non-compact counterexample -/

section MountainPassWitnesses
/-- Planar double-well saddle potential `φ(x, y) = (x² - 1)² + y²` on `EuclideanSpace ℝ (Fin 2)`. -/
def doubleWellPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2

@[simp, grind =] theorem doubleWellPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    doubleWellPotential x = (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2 := rfl

/-- Left global-minimum well `(-1, 0)` of `TauCeti.doubleWellPotential`. -/
noncomputable def doubleWellLeft : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]

theorem doubleWellLeft_def : doubleWellLeft = WithLp.toLp 2 ![-1, 0] := rfl

@[simp, grind =] theorem doubleWellLeft_zero : doubleWellLeft 0 = -1 := rfl

@[simp, grind =] theorem doubleWellLeft_one : doubleWellLeft 1 = 0 := rfl

/-- Right global-minimum well `(1, 0)` of `TauCeti.doubleWellPotential`. -/
noncomputable def doubleWellRight : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

theorem doubleWellRight_def : doubleWellRight = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =] theorem doubleWellRight_zero : doubleWellRight 0 = 1 := rfl

@[simp, grind =] theorem doubleWellRight_one : doubleWellRight 1 = 0 := rfl

/-- `TauCeti.doubleWellPotential` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_doubleWellPotential : ContDiff ℝ ∞ doubleWellPotential :=
  (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).sub contDiff_const).pow 2)).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)

/-- `TauCeti.doubleWellPotential` satisfies the global Palais--Smale condition. -/
theorem isPalaisSmale_doubleWellPotential : IsPalaisSmale doubleWellPotential := by
  refine isPalaisSmale_of_bounded_sublevels fun c ↦ ⟨max 0 c + 2, fun x hx ↦ ?_⟩
  let C : ℝ := max 0 c
  have hC₀ : 0 ≤ C := le_max_left 0 c
  have hleC : (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2 ≤ C := hx.trans (le_max_right 0 c)
  have hx0_sq : x 0 ^ 2 ≤ C + 2 := by nlinarith [sq_nonneg (x 0 ^ 2 - 1 - 1 / 2), sq_nonneg (x 1)]
  have hnorm_sq : ‖x‖ ^ 2 ≤ (C + 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith [sq_nonneg (x 0 ^ 2 - 1)]
  nlinarith [norm_nonneg x]

/-- Endpoint and saddle values of `TauCeti.doubleWellPotential`. -/
theorem doubleWellPotential_left : doubleWellPotential doubleWellLeft = 0 := by simp

/-- `doubleWellPotential` vanishes at `doubleWellRight = (1, 0)`. -/
theorem doubleWellPotential_right : doubleWellPotential doubleWellRight = 0 := by simp

/-- At the saddle `0`, `doubleWellPotential 0 = 1`. -/
theorem doubleWellPotential_zero : doubleWellPotential 0 = 1 := by simp

/-- The Euclidean distance between `doubleWellRight` and `doubleWellLeft` equals `2`. -/
theorem norm_doubleWellRight_sub_doubleWellLeft : ‖doubleWellRight - doubleWellLeft‖ = 2 := by
  have hsq : ‖doubleWellRight - doubleWellLeft‖ ^ 2 = 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (doubleWellRight - doubleWellLeft)]

/-- Sharp sphere barrier: `1 ≤ doubleWellPotential x` whenever `‖x - doubleWellLeft‖ = 1`. -/
theorem one_le_doubleWellPotential_of_norm_sub_eq_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - doubleWellLeft‖ = 1) : 1 ≤ doubleWellPotential x := by
  have hsq : (x 0 + 1) ^ 2 + x 1 ^ 2 = 1 := by
    have h₁ : ‖x - doubleWellLeft‖ ^ 2 = 1 := by rw [hx]; ring
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h₁; simpa [sub_neg_eq_add] using h₁
  let u : ℝ := x 0 + 1
  have hu_le : u ≤ 1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (u - 1)]
  have hu2 : 1 ≤ (u - 2) ^ 2 := by nlinarith
  have hid : doubleWellPotential x = 1 + u ^ 2 * ((u - 2) ^ 2 - 1) := by
    rw [doubleWellPotential_apply, show x 0 = u - 1 by simp [u],
      show x 1 ^ 2 = 1 - u ^ 2 by linarith]
    ring
  rw [hid]; nlinarith [sq_nonneg u]

/-- Sphere barrier `1 / 4 ≤ doubleWellPotential x` on `‖x - doubleWellLeft‖ = 1`. -/
theorem one_fourth_le_doubleWellPotential_of_norm_sub_eq_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - doubleWellLeft‖ = 1) : 1 / 4 ≤ doubleWellPotential x :=
  (by norm_num : (1 / 4 : ℝ) ≤ 1).trans (one_le_doubleWellPotential_of_norm_sub_eq_one hx)

/-- Exact value `mountainPassLevel doubleWellPotential doubleWellLeft doubleWellRight = 1`. -/
theorem mountainPassLevel_doubleWellPotential :
    mountainPassLevel doubleWellPotential doubleWellLeft doubleWellRight = 1 := by
  refine le_antisymm ?_ (le_mountainPassLevel_of_sphere_le contDiff_doubleWellPotential.continuous
    zero_le_one (by rw [norm_doubleWellRight_sub_doubleWellLeft]; norm_num)
    fun _ hx ↦ one_le_doubleWellPotential_of_norm_sub_eq_one hx)
  refine (mountainPassLevel_le_sweepoutSup_segment contDiff_doubleWellPotential.continuous
    doubleWellLeft doubleWellRight).trans (sweepoutSup_le fun t ↦ ?_)
  have ht₀ : 0 ≤ (t : ℝ) := t.property.1; have ht₁ : (t : ℝ) ≤ 1 := t.property.2
  have hcoord₀ : (mountainPassSegment doubleWellLeft doubleWellRight t) 0 = 2 * (t : ℝ) - 1 := by
    simp [mountainPassSegment_apply]; ring
  have hcoord₁ : (mountainPassSegment doubleWellLeft doubleWellRight t) 1 = 0 := by
    simp [mountainPassSegment_apply]
  change doubleWellPotential (mountainPassSegment doubleWellLeft doubleWellRight t) ≤ 1
  simp only [doubleWellPotential_apply, hcoord₀, hcoord₁]
  set u : ℝ := (2 * (t : ℝ) - 1) ^ 2
  have hu₀ : 0 ≤ u := sq_nonneg _; have hu₁ : u ≤ 1 := by simp only [u]; nlinarith
  nlinarith

private lemma hasFDerivAt_doubleWellPotential (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt doubleWellPotential
      ((4 * x 0 * (x 0 ^ 2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hp₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  convert (((hp₀.pow 2).sub_const 1).pow 2).add (hp₁.pow 2) using 1
  · ext v; simp
  · ext v; simp [smul_eq_mul]; ring

/-- The saddle point `0` is a critical point of `doubleWellPotential` attaining level `1`. -/
@[simp] theorem fderiv_doubleWellPotential_zero : fderiv ℝ doubleWellPotential 0 = 0 := by
  rw [(hasFDerivAt_doubleWellPotential 0).fderiv]; ext v; simp

/-- Critical points of `doubleWellPotential` are `0`, `doubleWellLeft`, and `doubleWellRight`. -/
theorem fderiv_doubleWellPotential_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    fderiv ℝ doubleWellPotential x = 0 ↔
      x = 0 ∨ x = doubleWellLeft ∨ x = doubleWellRight := by
  rw [(hasFDerivAt_doubleWellPotential x).fderiv]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> { ext v; simp }⟩
  have h₀ := DFunLike.congr_fun h (WithLp.toLp 2 ![1, 0])
  have h₁ := DFunLike.congr_fun h (WithLp.toLp 2 ![0, 1])
  simp only [add_apply, smul_apply, zero_apply, EuclideanSpace.coe_proj, smul_eq_mul] at h₀ h₁
  change 4 * x 0 * (x 0 ^ 2 - 1) * 1 + 2 * x 1 * 0 = 0 at h₀
  change 4 * x 0 * (x 0 ^ 2 - 1) * 0 + 2 * x 1 * 1 = 0 at h₁
  have hx1 : x 1 = 0 := by linarith
  have hx0_prod : x 0 * (x 0 + 1) * (x 0 - 1) = 0 := by linear_combination h₀ / 4
  rcases mul_eq_zero.mp hx0_prod with hprod | hx0_one
  · rcases mul_eq_zero.mp hprod with hx0_zero | hx0_neg
    · left; ext i; fin_cases i <;> simp [hx0_zero, hx1]
    · right; left; ext i; fin_cases i <;> simp [show x 0 = -1 by linarith, hx1]
  · right; right; ext i; fin_cases i <;> simp [show x 0 = 1 by linarith, hx1]

/-- **Brezis--Nirenberg polynomial potential** `ψ(x, y) = x² + (1 - x)³ y²` on `ℝ²`. -/
def brezisNirenbergPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 + (1 - x 0) ^ 3 * x 1 ^ 2

@[simp, grind =] theorem brezisNirenbergPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    brezisNirenbergPotential x = x 0 ^ 2 + (1 - x 0) ^ 3 * x 1 ^ 2 := rfl

/-- Second mountain-pass endpoint `z₁ = (2, 2)` for `TauCeti.brezisNirenbergPotential`. -/
noncomputable def brezisNirenbergEndpoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]

theorem brezisNirenbergEndpoint_def : brezisNirenbergEndpoint = WithLp.toLp 2 ![2, 2] := rfl

@[simp, grind =] theorem brezisNirenbergEndpoint_zero : brezisNirenbergEndpoint 0 = 2 := rfl

@[simp, grind =] theorem brezisNirenbergEndpoint_one : brezisNirenbergEndpoint 1 = 2 := rfl

/-- `TauCeti.brezisNirenbergPotential` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_brezisNirenbergPotential : ContDiff ℝ ∞ brezisNirenbergPotential := by
  have hp₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)
  have hp₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ∞)
  exact (hp₀.pow 2).add (((contDiff_const.sub hp₀).pow 3).mul (hp₁.pow 2))

/-- `brezisNirenbergPotential` vanishes at `z₀ = 0`. -/
theorem brezisNirenbergPotential_zero : brezisNirenbergPotential 0 = 0 := by simp

/-- `brezisNirenbergPotential` vanishes at `brezisNirenbergEndpoint = (2, 2)`. -/
theorem brezisNirenbergPotential_endpoint :
    brezisNirenbergPotential brezisNirenbergEndpoint = 0 := by
  norm_num [brezisNirenbergPotential_apply]

/-- Distance separation `1 / 2 < ‖brezisNirenbergEndpoint - 0‖`. -/
theorem half_lt_norm_brezisNirenbergEndpoint : (1 / 2 : ℝ) < ‖brezisNirenbergEndpoint - 0‖ := by
  have hsq : ‖brezisNirenbergEndpoint - 0‖ ^ 2 = 8 := by
    rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (brezisNirenbergEndpoint - 0)]

/-- Sphere barrier `1 / 32 ≤ brezisNirenbergPotential x` whenever `‖x - 0‖ = 1 / 2`. -/
theorem one_div_thirty_two_le_brezisNirenbergPotential_of_norm_sub_eq_half
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x - 0‖ = 1 / 2) :
    1 / 32 ≤ brezisNirenbergPotential x := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 / 4 := by
    have h₁ : ‖x - 0‖ ^ 2 = 1 / 4 := by rw [hx]; norm_num
    rwa [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h₁
  have hsub : 1 / 2 ≤ 1 - x 0 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 - 1 / 2)]
  have hcube : (1 / 8 : ℝ) ≤ (1 - x 0) ^ 3 :=
    (by norm_num : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3).trans_le
      (pow_le_pow_left₀ (by norm_num) hsub 3)
  rw [brezisNirenbergPotential_apply]
  calc (1 / 32 : ℝ) = (1 / 8) * (x 0 ^ 2 + x 1 ^ 2) := by linarith
    _ ≤ x 0 ^ 2 + (1 / 8) * x 1 ^ 2 := by nlinarith [sq_nonneg (x 0)]
    _ ≤ x 0 ^ 2 + (1 - x 0) ^ 3 * x 1 ^ 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hcube (sq_nonneg (x 1)))

/-- Lower bound `1 / 32 ≤ mountainPassLevel brezisNirenbergPotential 0 brezisNirenbergEndpoint`. -/
theorem one_div_thirty_two_le_mountainPassLevel_brezisNirenbergPotential :
    1 / 32 ≤ mountainPassLevel brezisNirenbergPotential 0 brezisNirenbergEndpoint :=
  le_mountainPassLevel_of_sphere_le contDiff_brezisNirenbergPotential.continuous (by norm_num)
    half_lt_norm_brezisNirenbergEndpoint.le
    fun _ hx ↦ one_div_thirty_two_le_brezisNirenbergPotential_of_norm_sub_eq_half hx

private lemma hasFDerivAt_brezisNirenbergPotential (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt brezisNirenbergPotential
      ((2 * x 0 - 3 * (1 - x 0) ^ 2 * x 1 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * (1 - x 0) ^ 3 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hp₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  convert (hp₀.pow 2).add ((((hasFDerivAt_const 1 x).sub hp₀).pow 3).mul (hp₁.pow 2)) using 1
  · ext v; simp
  · ext v; simp [smul_eq_mul]; ring

/-- The origin `0` is the **unique** critical point of `TauCeti.brezisNirenbergPotential`. -/
@[simp] theorem fderiv_brezisNirenbergPotential_eq_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    fderiv ℝ brezisNirenbergPotential x = 0 ↔ x = 0 := by
  rw [(hasFDerivAt_brezisNirenbergPotential x).fderiv]
  refine ⟨fun h ↦ ?_, fun hx ↦ by subst hx; ext v; simp⟩
  have h₀ := DFunLike.congr_fun h (WithLp.toLp 2 ![1, 0])
  have h₁ := DFunLike.congr_fun h (WithLp.toLp 2 ![0, 1])
  simp only [add_apply, smul_apply, zero_apply, EuclideanSpace.coe_proj, smul_eq_mul] at h₀ h₁
  change (2 * x 0 - 3 * (1 - x 0) ^ 2 * x 1 ^ 2) * 1 + 2 * (1 - x 0) ^ 3 * x 1 * 0 = 0 at h₀
  change (2 * x 0 - 3 * (1 - x 0) ^ 2 * x 1 ^ 2) * 0 + 2 * (1 - x 0) ^ 3 * x 1 * 1 = 0 at h₁
  have hprod : (1 - x 0) ^ 3 * x 1 = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hcube | hx1
  · have hx0_eq : x 0 = 1 := by linarith [eq_zero_of_pow_eq_zero hcube]
    rw [hx0_eq] at h₀; norm_num at h₀
  · rw [hx1] at h₀; have hx0 : x 0 = 0 := by linarith
    ext i; fin_cases i <;> simp [hx0, hx1]

/-- `TauCeti.brezisNirenbergPotential` admits **no** critical point at its mountain-pass level. -/
theorem not_exists_critical_at_mountainPassLevel_brezisNirenbergPotential :
    ¬ ∃ x : EuclideanSpace ℝ (Fin 2),
      brezisNirenbergPotential x =
        mountainPassLevel brezisNirenbergPotential 0 brezisNirenbergEndpoint ∧
      fderiv ℝ brezisNirenbergPotential x = 0 := by
  rintro ⟨x, hval, hdf⟩; rw [fderiv_brezisNirenbergPotential_eq_zero_iff.mp hdf] at hval
  linarith [brezisNirenbergPotential_zero,
    one_div_thirty_two_le_mountainPassLevel_brezisNirenbergPotential]

/-- `TauCeti.brezisNirenbergPotential` fails `IsPalaisSmaleAt` at its mountain-pass level. -/
theorem not_isPalaisSmaleAt_brezisNirenbergPotential :
    ¬ IsPalaisSmaleAt brezisNirenbergPotential
      (mountainPassLevel brezisNirenbergPotential 0 brezisNirenbergEndpoint) := by
  intro hps
  obtain ⟨-, x_star, hval, hdf, -, -⟩ := ambrosetti_rabinowitz_mountain_pass
    (contDiff_brezisNirenbergPotential.of_le (by simp)) (r := 1 / 2) (α := 1 / 32)
    (by norm_num) half_lt_norm_brezisNirenbergEndpoint
    (by simp only [brezisNirenbergPotential_zero, brezisNirenbergPotential_endpoint, max_self]
        norm_num)
    (fun _ hx ↦ one_div_thirty_two_le_brezisNirenbergPotential_of_norm_sub_eq_half hx) hps
  exact not_exists_critical_at_mountainPassLevel_brezisNirenbergPotential ⟨x_star, hval, hdf⟩

/-- `TauCeti.brezisNirenbergPotential` fails the global Palais--Smale condition. -/
theorem not_isPalaisSmale_brezisNirenbergPotential :
    ¬ IsPalaisSmale brezisNirenbergPotential :=
  fun h ↦ not_isPalaisSmaleAt_brezisNirenbergPotential
    (h.isPalaisSmaleAt (mountainPassLevel brezisNirenbergPotential 0 brezisNirenbergEndpoint))

end MountainPassWitnesses

end TauCeti
