module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# H∞ Frequency-Grid Certificates, Katz Bounds, and Boyd–Balakrishnan Peak Regularity

Frequency-domain $H_\infty$ norm and finite-grid discretization, stacked-channel interchange,
stability-barrier optimization equivalence, zero-integrability Katz first-order interval peak
certificates, exact two-segment arc-length geometry, unconditional Boyd–Balakrishnan $C^2$
regularity at local maxima of finite maxima of real-analytic functions, certified global grid
upper bounds, interval-splitting refinement monotonicity, and approximate local minimality.

## Main declarations

- `hInftyNorm`, `hInftyGridNorm`, `stackedChannelNorm`, `stackedHInftyNorm`,
  `stackedHInftyGridNorm`, `stackedHInftyGridNorm_eq_sup_freq`, `stackedHInftyNorm_eq_sSup_channel`,
  `hInftyBarrierObj`, `isMinOn_hInftyBarrierObj_iff`, `isLocalMin_hInftyBarrierObj_iff`.
- `IsFirstOrderBound`, `katzCertBound`, `katz_peak_le`, `katz_peak_lt`, `katz_interval_cert`,
  `katz_interval_cert_iff_step_le`, `katz_rule_cert`, `brokenLineLength`,
  `sqrt_le_brokenLineLength`, `brokenLineLength_minimizer`, `arcLength_integral_le`,
  `arcLength_chord_le`, `contDiffOn_one_arcLength_bounds`.
- `finMaxFun`, `finite_not_analyticAt_finMaxFun`, `finite_not_analyticAt_sqrt_finMaxFun`,
  `boydBalakrishnan_contDiffAt_two`, `boydBalakrishnan_sqrt_contDiffAt_two`,
  `boydBalakrishnan_eventually_contDiffAt_two`, `coalescingPeak`, `isLocalMax_coalescingPeak_zero`,
  `contDiffAt_two_coalescingPeak_zero`, `not_differentiableAt_second_deriv_coalescingPeak_zero`.
- `certified_grid_upper_bound`, `certified_grid_hInftyNorm_le`,
  `certified_grid_hInftyNorm_le_gridNorm_add`, `max_katzCertBound_split_le`,
  `max_katzCertBound_split_lt_iff`, `max_katzCertBound_midpoint_le`,
  `max_katzCertBound_midpoint_lt_of_eq`, `IsApproxLocalMin`, `approx_local_min_of_certified_grid`,
  `approx_local_min_of_approx_certified_grid`, `certified_grid_localMin_chain`.
- `[Nontrivial]` witnesses `isFirstOrderBound_linear`, `not_isFirstOrderBound_linear`,
  `isApproxLocalMin_sq_zero`, `not_isApproxLocalMin_stepDrop`.

## References

* P. Apkarian, D. Noll, L. Ravanbod, *Non-smooth optimization for robust control of
  infinite-dimensional systems*, arXiv:1804.11320 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section
open scoped Topology

namespace RobustControl

/-! ## Section 1: H∞ Norm, Finite-Grid Approximation, Stacked Channels, and Stability Barrier -/

section HInftyNormAndGrid

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Frequency-domain $H_\infty$ norm `sup_{ω : ℝ} ‖G ω‖`. -/
def hInftyNorm (G : ℝ → E) : ℝ := sSup (Set.range fun ω ↦ ‖G ω‖)

@[simp, grind =] theorem hInftyNorm_def (G : ℝ → E) :
    hInftyNorm G = sSup (Set.range fun ω ↦ ‖G ω‖) := rfl

/-- The continuous $H_\infty$ norm is nonnegative. -/
theorem hInftyNorm_nonneg (G : ℝ → E) : 0 ≤ hInftyNorm G :=
  Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ h ▸ norm_nonneg _

/-- Pointwise norm bound by the continuous $H_\infty$ norm when bounded above. -/
theorem norm_le_hInftyNorm {G : ℝ → E} (hbd : BddAbove (Set.range fun ω ↦ ‖G ω‖)) (ω : ℝ) :
    ‖G ω‖ ≤ hInftyNorm G := le_csSup hbd ⟨ω, rfl⟩

theorem hInftyNorm_le_iff {G : ℝ → E} (hbd : BddAbove (Set.range fun ω ↦ ‖G ω‖)) {γ : ℝ}
    (hγ : 0 ≤ γ) : hInftyNorm G ≤ γ ↔ ∀ ω : ℝ, ‖G ω‖ ≤ γ :=
  ⟨fun h ω ↦ (norm_le_hInftyNorm hbd ω).trans h, fun h ↦ Real.sSup_le (fun _ ⟨ω, hω⟩ ↦ hω ▸ h ω) hγ⟩

/-- Finite-grid approximation of the $H_\infty$ norm on `Ω : Finset ℝ` (`0` when `Ω = ∅`). -/
def hInftyGridNorm (G : ℝ → E) (Ω : Finset ℝ) : ℝ :=
  if h : Ω.Nonempty then Ω.sup' h (fun ω ↦ ‖G ω‖) else 0

theorem hInftyGridNorm_def (G : ℝ → E) (Ω : Finset ℝ) :
    hInftyGridNorm G Ω = if h : Ω.Nonempty then Ω.sup' h (fun ω ↦ ‖G ω‖) else 0 := rfl

@[simp] theorem hInftyGridNorm_empty (G : ℝ → E) : hInftyGridNorm G ∅ = 0 := by
  simp [hInftyGridNorm]

@[simp] theorem hInftyGridNorm_singleton (G : ℝ → E) (ω : ℝ) : hInftyGridNorm G {ω} = ‖G ω‖ := by
  simp [hInftyGridNorm]

theorem hInftyGridNorm_of_nonempty (G : ℝ → E) {Ω : Finset ℝ} (h : Ω.Nonempty) :
    hInftyGridNorm G Ω = Ω.sup' h (fun ω ↦ ‖G ω‖) := by simp [hInftyGridNorm, h]

theorem hInftyGridNorm_nonneg (G : ℝ → E) (Ω : Finset ℝ) : 0 ≤ hInftyGridNorm G Ω := by
  by_cases h : Ω.Nonempty
  · have ⟨ω, hω⟩ := h; rw [hInftyGridNorm_of_nonempty G h]
    exact (norm_nonneg (G ω)).trans (Finset.le_sup' (fun t ↦ ‖G t‖) hω)
  · simp [hInftyGridNorm, h]

theorem norm_le_hInftyGridNorm (G : ℝ → E) {Ω : Finset ℝ} {ω : ℝ} (hω : ω ∈ Ω) :
    ‖G ω‖ ≤ hInftyGridNorm G Ω :=
  hInftyGridNorm_of_nonempty G ⟨ω, hω⟩ ▸ Finset.le_sup' (fun t ↦ ‖G t‖) hω

theorem hInftyGridNorm_le_iff (G : ℝ → E) (Ω : Finset ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    hInftyGridNorm G Ω ≤ γ ↔ ∀ ω ∈ Ω, ‖G ω‖ ≤ γ := by
  by_cases h : Ω.Nonempty
  · rw [hInftyGridNorm_of_nonempty G h, Finset.sup'_le_iff]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, hInftyGridNorm_empty]; simp [hγ]

/-- Monotonicity of the finite-grid $H_\infty$ norm under grid enlargement. -/
theorem hInftyGridNorm_mono (G : ℝ → E) {Ω₁ Ω₂ : Finset ℝ} (hsub : Ω₁ ⊆ Ω₂) :
    hInftyGridNorm G Ω₁ ≤ hInftyGridNorm G Ω₂ :=
  (hInftyGridNorm_le_iff G Ω₁ (hInftyGridNorm_nonneg G Ω₂)).mpr fun _ hω ↦
    norm_le_hInftyGridNorm G (hsub hω)

/-- Every finite-grid $H_\infty$ norm lower-bounds the continuous $H_\infty$ norm. -/
theorem hInftyGridNorm_le_hInftyNorm {G : ℝ → E} (hbd : BddAbove (Set.range fun ω ↦ ‖G ω‖))
    (Ω : Finset ℝ) : hInftyGridNorm G Ω ≤ hInftyNorm G :=
  (hInftyGridNorm_le_iff G Ω (hInftyNorm_nonneg G)).mpr fun ω _ ↦ norm_le_hInftyNorm hbd ω

/-- Attainment of `hInftyGridNorm` at a grid frequency on any nonempty grid. -/
theorem exists_mem_eq_hInftyGridNorm (G : ℝ → E) {Ω : Finset ℝ} (h : Ω.Nonempty) :
    ∃ ω ∈ Ω, ‖G ω‖ = hInftyGridNorm G Ω :=
  let ⟨ω, hω, heq⟩ := Finset.exists_mem_eq_sup' h (fun t ↦ ‖G t‖)
  ⟨ω, hω, heq.symm.trans (hInftyGridNorm_of_nonempty G h).symm⟩

section StackedAndBarrier
variable {κ P : Type*}

/-- Pointwise stacked-channel norm `max_{i ∈ K} ‖G i ω‖` (`0` when `K = ∅`). -/
def stackedChannelNorm (K : Finset κ) (G : κ → ℝ → E) (ω : ℝ) : ℝ :=
  if h : K.Nonempty then K.sup' h (fun i ↦ ‖G i ω‖) else 0

/-- Stacked-channel continuous $H_\infty$ norm `max_{i ∈ K} hInftyNorm (G i)`. -/
def stackedHInftyNorm (K : Finset κ) (G : κ → ℝ → E) : ℝ :=
  if h : K.Nonempty then K.sup' h (fun i ↦ hInftyNorm (G i)) else 0

/-- Stacked-channel finite-grid $H_\infty$ norm `max_{i ∈ K} hInftyGridNorm (G i) Ω`. -/
def stackedHInftyGridNorm (K : Finset κ) (G : κ → ℝ → E) (Ω : Finset ℝ) : ℝ :=
  if h : K.Nonempty then K.sup' h (fun i ↦ hInftyGridNorm (G i) Ω) else 0

@[simp] theorem stackedChannelNorm_empty (G : κ → ℝ → E) (ω : ℝ) :
    stackedChannelNorm (∅ : Finset κ) G ω = 0 := by simp [stackedChannelNorm]

@[simp] theorem stackedChannelNorm_singleton (i : κ) (G : κ → ℝ → E) (ω : ℝ) :
    stackedChannelNorm {i} G ω = ‖G i ω‖ := by simp [stackedChannelNorm]

@[simp] theorem stackedHInftyNorm_empty (G : κ → ℝ → E) :
    stackedHInftyNorm (∅ : Finset κ) G = 0 := by simp [stackedHInftyNorm]

@[simp] theorem stackedHInftyGridNorm_empty (G : κ → ℝ → E) (Ω : Finset ℝ) :
    stackedHInftyGridNorm (∅ : Finset κ) G Ω = 0 := by simp [stackedHInftyGridNorm]

theorem stackedChannelNorm_nonneg (K : Finset κ) (G : κ → ℝ → E) (ω : ℝ) :
    0 ≤ stackedChannelNorm K G ω := by
  by_cases h : K.Nonempty
  · have ⟨i, hi⟩ := h; simp only [stackedChannelNorm, h, dite_true]
    exact (norm_nonneg (G i ω)).trans (Finset.le_sup' (fun j ↦ ‖G j ω‖) hi)
  · simp [stackedChannelNorm, h]

theorem norm_le_stackedChannelNorm {K : Finset κ} {G : κ → ℝ → E} {i : κ} (hi : i ∈ K) (ω : ℝ) :
    ‖G i ω‖ ≤ stackedChannelNorm K G ω := by
  have hK : K.Nonempty := ⟨i, hi⟩
  simp only [stackedChannelNorm, hK, dite_true]; exact Finset.le_sup' (fun j ↦ ‖G j ω‖) hi

theorem stackedChannelNorm_le_iff (K : Finset κ) (G : κ → ℝ → E) (ω : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    stackedChannelNorm K G ω ≤ γ ↔ ∀ i ∈ K, ‖G i ω‖ ≤ γ := by
  by_cases h : K.Nonempty
  · simp only [stackedChannelNorm, h, dite_true, Finset.sup'_le_iff]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, stackedChannelNorm_empty]; simp [hγ]

/-- Interchange of finite maxima over channels `K` and grid frequencies `Ω`. -/
theorem stackedHInftyGridNorm_eq_sup_freq (K : Finset κ) (G : κ → ℝ → E) {Ω : Finset ℝ}
    (hΩ : Ω.Nonempty) :
    stackedHInftyGridNorm K G Ω = Ω.sup' hΩ (fun ω ↦ stackedChannelNorm K G ω) := by
  by_cases hK : K.Nonempty
  · simp only [stackedHInftyGridNorm, hK, dite_true]
    refine le_antisymm (Finset.sup'_le hK _ fun i hi ↦ ?_) (Finset.sup'_le hΩ _ fun ω hω ↦ ?_)
    · rw [hInftyGridNorm_of_nonempty (G i) hΩ]
      exact Finset.sup'_le hΩ _ fun ω hω ↦ (norm_le_stackedChannelNorm hi ω).trans
        (Finset.le_sup' (fun t ↦ stackedChannelNorm K G t) hω)
    · simp only [stackedChannelNorm, hK, dite_true]
      exact Finset.sup'_le hK _ fun i hi ↦ (norm_le_hInftyGridNorm (G i) hω).trans
        (Finset.le_sup' (fun j ↦ hInftyGridNorm (G j) Ω) hi)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hK]

/-- Interchange of finite channel maximum and continuous frequency supremum. -/
theorem stackedHInftyNorm_eq_sSup_channel (K : Finset κ) (G : κ → ℝ → E)
    (hbd : ∀ i ∈ K, BddAbove (Set.range fun ω ↦ ‖G i ω‖)) :
    stackedHInftyNorm K G = sSup (Set.range fun ω ↦ stackedChannelNorm K G ω) := by
  by_cases hK : K.Nonempty
  · have hnonneg : 0 ≤ stackedHInftyNorm K G := by
      have ⟨i, hi⟩ := hK; simp only [stackedHInftyNorm, hK, dite_true]
      exact (hInftyNorm_nonneg (G i)).trans (Finset.le_sup' (fun j ↦ hInftyNorm (G j)) hi)
    have hpt : ∀ ω, stackedChannelNorm K G ω ≤ stackedHInftyNorm K G := fun ω ↦
      (stackedChannelNorm_le_iff K G ω hnonneg).mpr fun i hi ↦ by
        simp only [stackedHInftyNorm, hK, dite_true]
        exact (norm_le_hInftyNorm (hbd i hi) ω).trans (Finset.le_sup' (fun j ↦ hInftyNorm (G j)) hi)
    have hbd_st : BddAbove (Set.range fun ω ↦ stackedChannelNorm K G ω) :=
      ⟨stackedHInftyNorm K G, by rintro _ ⟨ω, rfl⟩; exact hpt ω⟩
    have hs0 : 0 ≤ sSup (Set.range fun ω ↦ stackedChannelNorm K G ω) :=
      Real.sSup_nonneg fun _ ⟨_, hω⟩ ↦ hω ▸ stackedChannelNorm_nonneg K G _
    refine le_antisymm ?_ (Real.sSup_le (fun _ ⟨_, hω⟩ ↦ hω ▸ hpt _) hnonneg)
    simp only [stackedHInftyNorm, hK, dite_true]
    exact Finset.sup'_le hK _ fun i hi ↦ (hInftyNorm_le_iff (hbd i hi) hs0).mpr fun ω ↦
      (norm_le_stackedChannelNorm hi ω).trans (le_csSup hbd_st ⟨ω, rfl⟩)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hK]

theorem stackedHInftyGridNorm_le_stackedHInftyNorm (K : Finset κ) (G : κ → ℝ → E) (Ω : Finset ℝ)
    (hbd : ∀ i ∈ K, BddAbove (Set.range fun ω ↦ ‖G i ω‖)) :
    stackedHInftyGridNorm K G Ω ≤ stackedHInftyNorm K G := by
  by_cases hK : K.Nonempty
  · simp only [stackedHInftyGridNorm, stackedHInftyNorm, hK, dite_true]
    exact Finset.sup'_le hK _ fun i hi ↦ (hInftyGridNorm_le_hInftyNorm (hbd i hi) Ω).trans
      (Finset.le_sup' (fun j ↦ hInftyNorm (G j)) hi)
  · simp [stackedHInftyGridNorm, stackedHInftyNorm, hK]

/-- Stability-barrier objective taking value `val x` on stabilizing parameters and `⊤` otherwise. -/
def hInftyBarrierObj (isStable : P → Prop) (val : P → ℝ) (x : P) : WithTop ℝ :=
  @ite _ (isStable x) (Classical.propDecidable _) (val x : WithTop ℝ) ⊤

theorem hInftyBarrierObj_of_stable {isStable : P → Prop} {val : P → ℝ} {x : P} (hx : isStable x) :
    hInftyBarrierObj isStable val x = (val x : WithTop ℝ) := by simp [hInftyBarrierObj, hx]

theorem hInftyBarrierObj_of_not_stable {isStable : P → Prop} {val : P → ℝ} {x : P}
    (hx : ¬ isStable x) : hInftyBarrierObj isStable val x = ⊤ := by simp [hInftyBarrierObj, hx]

theorem hInftyBarrierObj_le_iff {isStable : P → Prop} {val : P → ℝ} {x : P} (hx : isStable x)
    (y : P) : hInftyBarrierObj isStable val x ≤ hInftyBarrierObj isStable val y ↔
      (isStable y → val x ≤ val y) := by
  rw [hInftyBarrierObj_of_stable hx]
  by_cases hy : isStable y
  · rw [hInftyBarrierObj_of_stable hy, WithTop.coe_le_coe]; exact ⟨fun h _ ↦ h, fun h ↦ h hy⟩
  · rw [hInftyBarrierObj_of_not_stable hy]; simp [hy]

/-- Global minimality of `hInftyBarrierObj` at a stabilizing parameter characterizes constrained
minimality over `{y | isStable y}`. -/
theorem isMinOn_hInftyBarrierObj_iff {isStable : P → Prop} {val : P → ℝ} {x : P} (hx : isStable x) :
    (∀ y : P, hInftyBarrierObj isStable val x ≤ hInftyBarrierObj isStable val y) ↔
      (∀ y : P, isStable y → val x ≤ val y) := by simp_rw [hInftyBarrierObj_le_iff hx]

/-- Local minimality of `hInftyBarrierObj` at a stabilizing parameter characterizes constrained
local minimality over `{y | isStable y}`. -/
theorem isLocalMin_hInftyBarrierObj_iff [TopologicalSpace P] {isStable : P → Prop} {val : P → ℝ}
    {x : P} (hx : isStable x) :
    IsLocalMin (hInftyBarrierObj isStable val) x ↔ ∀ᶠ y in 𝓝 x, isStable y → val x ≤ val y := by
  change (∀ᶠ y in 𝓝 x, hInftyBarrierObj isStable val x ≤ hInftyBarrierObj isStable val y) ↔ _
  simp_rw [hInftyBarrierObj_le_iff hx]

theorem isLocalMin_hInftyBarrierObj_hInftyNorm_iff [TopologicalSpace P] {isStable : P → Prop}
    {G : P → ℝ → E} {x : P} (hx : isStable x) :
    IsLocalMin (hInftyBarrierObj isStable (fun p ↦ hInftyNorm (G p))) x ↔
      ∀ᶠ y in 𝓝 x, isStable y → hInftyNorm (G x) ≤ hInftyNorm (G y) :=
  isLocalMin_hInftyBarrierObj_iff hx

theorem isLocalMin_hInftyBarrierObj_hInftyGridNorm_iff [TopologicalSpace P] {isStable : P → Prop}
    {G : P → ℝ → E} {Ω : Finset ℝ} {x : P} (hx : isStable x) :
    IsLocalMin (hInftyBarrierObj isStable (fun p ↦ hInftyGridNorm (G p) Ω)) x ↔
      ∀ᶠ y in 𝓝 x, isStable y → hInftyGridNorm (G x) Ω ≤ hInftyGridNorm (G y) Ω :=
  isLocalMin_hInftyBarrierObj_iff hx
end StackedAndBarrier
end HInftyNormAndGrid

/-! ## Section 2: First-Order Bounds, Katz Interval Certificate, and Geometric Arc Length -/

section KatzCertificate

/-- First-order derivative bound `|φ'(ω)| ≤ M` on `[a, b]` with zero integrability assumptions. -/
def IsFirstOrderBound (φ : ℝ → ℝ) (a b M : ℝ) : Prop :=
  ∀ ω ∈ Set.Icc a b, ∃ d : ℝ, HasDerivWithinAt φ d (Set.Icc a b) ω ∧ |d| ≤ M

@[simp, grind =] theorem isFirstOrderBound_iff (φ : ℝ → ℝ) (a b M : ℝ) :
    IsFirstOrderBound φ a b M ↔
      ∀ ω ∈ Set.Icc a b, ∃ d : ℝ, HasDerivWithinAt φ d (Set.Icc a b) ω ∧ |d| ≤ M := Iff.rfl

theorem IsFirstOrderBound.of_hasDerivAt {φ : ℝ → ℝ} {a b M : ℝ}
    (h : ∀ ω ∈ Set.Icc a b, ∃ d : ℝ, HasDerivAt φ d ω ∧ |d| ≤ M) :
    IsFirstOrderBound φ a b M :=
  fun ω hω ↦ let ⟨d, hd, hle⟩ := h ω hω; ⟨d, hd.hasDerivWithinAt, hle⟩

theorem IsFirstOrderBound.mono_bound {φ : ℝ → ℝ} {a b M M' : ℝ} (hMM' : M ≤ M')
    (h : IsFirstOrderBound φ a b M) : IsFirstOrderBound φ a b M' := fun ω hω ↦
  let ⟨d, hd, hle⟩ := h ω hω; ⟨d, hd, hle.trans hMM'⟩

theorem IsFirstOrderBound.mono_interval {φ : ℝ → ℝ} {a a' b b' M : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (h : IsFirstOrderBound φ a b M) : IsFirstOrderBound φ a' b' M := fun ω hω ↦
  let hsub := Set.Icc_subset_Icc ha hb; let ⟨d, hd, hle⟩ := h ω (hsub hω); ⟨d, hd.mono hsub, hle⟩

private theorem IsFirstOrderBound.abs_sub_le {φ : ℝ → ℝ} {a b M : ℝ}
    (hbound : IsFirstOrderBound φ a b M) {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |φ x - φ y| ≤ M * |x - y| := by
  classical
  let f' : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc a b then (hbound t ht).choose else 0
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := f')
      (fun t ht ↦ by simpa only [f', ht, dite_true] using (hbound t ht).choose_spec.1)
      (fun t ht ↦ by
        simpa only [f', ht, dite_true, Real.norm_eq_abs] using (hbound t ht).choose_spec.2) hy hx

/-- Katz interval upper-bound functional `(φ a + φ b) / 2 + (M / 2) * (b - a)`. -/
def katzCertBound (φ : ℝ → ℝ) (a b M : ℝ) : ℝ := (φ a + φ b) / 2 + (M / 2) * (b - a)

@[simp, grind =] theorem katzCertBound_def (φ : ℝ → ℝ) (a b M : ℝ) :
    katzCertBound φ a b M = (φ a + φ b) / 2 + (M / 2) * (b - a) := rfl

/-- Zero-integrability Katz peak bound: `φ ω ≤ (φ a + φ b) / 2 + (M / 2) * (b - a)`. -/
theorem katz_peak_le {φ : ℝ → ℝ} {a b M ω : ℝ} (hab : a ≤ b)
    (hbound : IsFirstOrderBound φ a b M) (hω : ω ∈ Set.Icc a b) :
    φ ω ≤ (φ a + φ b) / 2 + (M / 2) * (b - a) := by
  have h1 := hbound.abs_sub_le hω ⟨le_rfl, hab⟩; have h2 := hbound.abs_sub_le ⟨hab, le_rfl⟩ hω
  rw [abs_of_nonneg (sub_nonneg.mpr hω.1)] at h1; rw [abs_of_nonneg (sub_nonneg.mpr hω.2)] at h2
  linarith [le_abs_self (φ ω - φ a), neg_le_abs (φ b - φ ω)]

/-- Strict Katz interval certificate `φ ω < γ + ϑ` on `[a, b]` under
`M (b - a) < 2γ + 2ϑ - φ a - φ b`. -/
theorem katz_peak_lt {φ : ℝ → ℝ} {a b M γ ϑ ω : ℝ} (hab : a ≤ b)
    (hbound : IsFirstOrderBound φ a b M)
    (hstep : M * (b - a) < 2 * γ + 2 * ϑ - φ a - φ b) (hω : ω ∈ Set.Icc a b) : φ ω < γ + ϑ := by
  linarith [katz_peak_le hab hbound hω]

/-- Non-strict Katz interval certificate `φ ω ≤ γ + ϑ` for all `ω ∈ [a, b]`. -/
theorem katz_interval_cert {φ : ℝ → ℝ} {a b M γ ϑ : ℝ} (hab : a ≤ b)
    (hbound : IsFirstOrderBound φ a b M)
    (hcert : (φ a + φ b) / 2 + (M / 2) * (b - a) ≤ γ + ϑ) :
    ∀ ω ∈ Set.Icc a b, φ ω ≤ γ + ϑ := fun _ hω ↦ (katz_peak_le hab hbound hω).trans hcert

/-- Equivalence between the Katz interval bound and the maximum admissible step size `b - a`. -/
theorem katz_interval_cert_iff_step_le {φ : ℝ → ℝ} {a b M γ ϑ : ℝ} (hM : 0 < M) :
    (φ a + φ b) / 2 + (M / 2) * (b - a) ≤ γ + ϑ ↔
      b - a ≤ 2 * (γ + ϑ - (φ a + φ b) / 2) / M := by
  rw [le_div_iff₀ hM]; constructor <;> intro h <;> linarith

/-- Endpoint-maximum Katz step rule certifying `φ ω ≤ max (φ a) (φ b) + ϑ` on `[a, b]`. -/
theorem katz_rule_cert {φ : ℝ → ℝ} {a b M ϑ : ℝ} (hab : a ≤ b)
    (hbound : IsFirstOrderBound φ a b M)
    (hrule : M * (b - a) ≤ 2 * max (φ a) (φ b) + 2 * ϑ - φ a - φ b) :
    ∀ ω ∈ Set.Icc a b, φ ω ≤ max (φ a) (φ b) + ϑ := katz_interval_cert hab hbound (by linarith)

/-! ### Exact Two-Segment Polygon Minimum and C¹ Arc-Length Formula -/

/-- Total Euclidean length `√(A² + x²) + √(B² + (Δ - x)²)` of the two-segment polygonal path. -/
def brokenLineLength (A B Δ x : ℝ) : ℝ :=
  Real.sqrt (A ^ 2 + x ^ 2) + Real.sqrt (B ^ 2 + (Δ - x) ^ 2)

@[simp, grind =] theorem brokenLineLength_def (A B Δ x : ℝ) :
    brokenLineLength A B Δ x = Real.sqrt (A ^ 2 + x ^ 2) + Real.sqrt (B ^ 2 + (Δ - x) ^ 2) := rfl

/-- Exact minimum lower bound `√((A + B)² + Δ²) ≤ brokenLineLength A B Δ x`. -/
theorem sqrt_le_brokenLineLength (A B Δ x : ℝ) :
    Real.sqrt ((A + B) ^ 2 + Δ ^ 2) ≤ brokenLineLength A B Δ x := by
  have h1 : 0 ≤ A ^ 2 + x ^ 2 := by positivity
  have h2 : 0 ≤ B ^ 2 + (Δ - x) ^ 2 := by positivity
  have hcs : A * B + x * (Δ - x) ≤
      Real.sqrt (A ^ 2 + x ^ 2) * Real.sqrt (B ^ 2 + (Δ - x) ^ 2) :=
    (Real.sqrt_mul h1 _).symm ▸
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (A * (Δ - x) - B * x)])
  refine Real.sqrt_le_iff.mpr ⟨by rw [brokenLineLength_def]; positivity, ?_⟩
  rw [brokenLineLength_def, add_sq (Real.sqrt _), Real.sq_sqrt h1, Real.sq_sqrt h2]; nlinarith

/-- Minimum attainment of `brokenLineLength A B Δ x` at `x = A * Δ / (A + B)` when `0 < A + B`. -/
theorem brokenLineLength_minimizer {A B Δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ)
    (hAB : 0 < A + B) :
    A * Δ / (A + B) ∈ Set.Icc 0 Δ ∧
      brokenLineLength A B Δ (A * Δ / (A + B)) = Real.sqrt ((A + B) ^ 2 + Δ ^ 2) := by
  have hne : A + B ≠ 0 := hAB.ne'
  refine ⟨⟨by positivity, (div_le_iff₀ hAB).mpr (by nlinarith)⟩, ?_⟩
  rw [brokenLineLength_def, show Δ - A * Δ / (A + B) = B * Δ / (A + B) by field_simp [hne]; ring,
    show A ^ 2 + (A * Δ / (A + B)) ^ 2 = (A / (A + B)) ^ 2 * ((A + B) ^ 2 + Δ ^ 2) by
      field_simp [hne],
    show B ^ 2 + (B * Δ / (A + B)) ^ 2 = (B / (A + B)) ^ 2 * ((A + B) ^ 2 + Δ ^ 2) by
      field_simp [hne],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_sq (by positivity), ← add_mul, show A / (A + B) + B / (A + B) = 1 by field_simp [hne],
    one_mul]

/-- Arc-length upper bound `∫ t in a..b, √(1 + φ'(t)²) ≤ √(1 + M²) * (b - a)`. -/
theorem arcLength_integral_le {φ' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ' (Set.Icc a b)) (hbound : ∀ t ∈ Set.Icc a b, |φ' t| ≤ M) :
    ∫ t in a..b, Real.sqrt (1 + (φ' t) ^ 2) ≤ Real.sqrt (1 + M ^ 2) * (b - a) := by
  have hint : IntervalIntegrable (fun t ↦ Real.sqrt (1 + (φ' t) ^ 2)) MeasureTheory.volume a b :=
    (continuousOn_const.add (hcont.pow 2)).sqrt.intervalIntegrable_of_Icc hab
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
    intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun t ht ↦
      Real.sqrt_le_sqrt <| by
        have hsq : (φ' t) ^ 2 ≤ M ^ 2 :=
          sq_abs (φ' t) ▸ sq_le_sq' (by linarith [abs_nonneg (φ' t), hbound t ht]) (hbound t ht)
        linarith

/-- Two-segment chord bound `√((2 φ(ω) - φ(a) - φ(b))² + (b - a)²) ≤ √(1 + M²) * (b - a)`. -/
theorem arcLength_chord_le {φ : ℝ → ℝ} {a b M ω : ℝ} (hab : a ≤ b)
    (hbound : IsFirstOrderBound φ a b M) (hω : ω ∈ Set.Icc a b) :
    Real.sqrt ((2 * φ ω - φ a - φ b) ^ 2 + (b - a) ^ 2) ≤ Real.sqrt (1 + M ^ 2) * (b - a) := by
  have hupper := katz_peak_le hab hbound hω
  have hlower := katz_peak_le hab (φ := fun t ↦ -φ t)
    (fun t ht ↦ let ⟨d, hd, hle⟩ := hbound t ht; ⟨-d, hd.neg, by simpa only [abs_neg] using hle⟩) hω
  have habs : |2 * φ ω - φ a - φ b| ≤ M * (b - a) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : (2 * φ ω - φ a - φ b) ^ 2 ≤ (M * (b - a)) ^ 2 :=
    sq_abs (2 * φ ω - φ a - φ b) ▸
      sq_le_sq' (by nlinarith [abs_nonneg (2 * φ ω - φ a - φ b)]) habs
  rw [show Real.sqrt (1 + M ^ 2) * (b - a) = Real.sqrt ((1 + M ^ 2) * (b - a) ^ 2) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (sub_nonneg.mpr hab)]]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- `ContDiffOn ℝ 1` specialization yielding both arc-length integral and chord bounds. -/
theorem contDiffOn_one_arcLength_bounds {φ : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcd : ContDiffOn ℝ 1 φ (Set.Icc a b))
    (hbound : ∀ t ∈ Set.Icc a b, |derivWithin φ (Set.Icc a b) t| ≤ M) :
    (∫ t in a..b, Real.sqrt (1 + (derivWithin φ (Set.Icc a b) t) ^ 2) ≤
      Real.sqrt (1 + M ^ 2) * (b - a)) ∧
    (∀ ω ∈ Set.Icc a b,
      Real.sqrt ((2 * φ ω - φ a - φ b) ^ 2 + (b - a) ^ 2) ≤ Real.sqrt (1 + M ^ 2) * (b - a)) := by
  by_cases heq : a = b
  · subst heq; refine ⟨by simp, fun ω hω ↦ ?_⟩
    obtain rfl : ω = a := le_antisymm hω.2 hω.1
    rw [show 2 * φ ω - φ ω - φ ω = 0 by ring]; simp
  · exact ⟨arcLength_integral_le hab
      (hcd.continuousOn_derivWithin (uniqueDiffOn_Icc (lt_of_le_of_ne hab heq)) le_rfl) hbound,
      fun ω hω ↦ arcLength_chord_le hab (fun t ht ↦ ⟨derivWithin φ (Set.Icc a b) t,
        (hcd.differentiableOn (by decide) t ht).hasDerivWithinAt, hbound t ht⟩) hω⟩
end KatzCertificate

/-! ## Section 3: Boyd–Balakrishnan Theorem 2.3 — Finiteness & Unconditional C² Peak Regularity -/

section BoydBalakrishnan
variable {ι : Type*}

/-- Finite pointwise maximum `ω ↦ max_{i ∈ s} f i ω` over a nonempty index set `s`. -/
def finMaxFun (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ → ℝ) (ω : ℝ) : ℝ :=
  s.sup' hs (fun i ↦ f i ω)

@[simp, grind =] theorem finMaxFun_def (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ → ℝ) (ω : ℝ) :
    finMaxFun s hs f ω = s.sup' hs (fun i ↦ f i ω) := rfl

theorem le_finMaxFun {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ → ℝ) {i : ι} (hi : i ∈ s)
    (ω : ℝ) : f i ω ≤ finMaxFun s hs f ω := Finset.le_sup' (fun j ↦ f j ω) hi

theorem finMaxFun_le_iff {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ → ℝ) (ω c : ℝ) :
    finMaxFun s hs f ω ≤ c ↔ ∀ i ∈ s, f i ω ≤ c := Finset.sup'_le_iff hs (fun i ↦ f i ω)

theorem exists_mem_finMaxFun_eq {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ → ℝ) (ω : ℝ) :
    ∃ i ∈ s, f i ω = finMaxFun s hs f ω :=
  let ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ f j ω); ⟨i, hi, heq.symm⟩

private theorem analyticAt_sqrt_of_pos {g : ℝ → ℝ} {x : ℝ} (hg : AnalyticAt ℝ g x)
    (hpos : 0 < g x) : AnalyticAt ℝ (fun t ↦ Real.sqrt (g t)) x :=
  ((analyticAt_const (v := (1 / 2 : ℝ))).mul (hg.log hpos)).rexp'.congr <| by
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hpos)] with t ht
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]; rfl

private theorem finite_eq_locus_of_not_eqOn {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f (Set.Icc a b)) (hg : AnalyticOnNhd ℝ g (Set.Icc a b))
    (hne : ¬ Set.EqOn f g (Set.Icc a b)) : {ω ∈ Set.Icc a b | f ω = g ω}.Finite := by
  by_contra hinf
  obtain ⟨ω₀, hω₀, hacc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc (fun _ h ↦ h.1)
  have hfreq : ∃ᶠ ω in 𝓝[≠] ω₀, f ω = g ω := by
    rw [accPt_iff_frequently] at hacc; rw [Filter.frequently_iff] at hacc ⊢
    intro U hU; obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
    obtain ⟨x, hxV, hne', hxS⟩ := hacc hV; exact ⟨x, hVU ⟨hxV, hne'⟩, hxS.2⟩
  exact hne (hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_Icc hω₀ hfreq)

/-- Finiteness of the non-analyticity set of a finite maximum of real-analytic functions on a
compact interval `[a, b]`. -/
theorem finite_not_analyticAt_finMaxFun {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) (Set.Icc a b)) :
    {ω ∈ Set.Icc a b | ¬ AnalyticAt ℝ (finMaxFun s hs f) ω}.Finite := by
  classical
  let bad := (s ×ˢ s).filter (fun p ↦ ¬ Set.EqOn (f p.1) (f p.2) (Set.Icc a b))
  let B : Set ℝ := ({a, b} : Set ℝ) ∪ ⋃ p ∈ bad, {ω ∈ Set.Icc a b | f p.1 ω = f p.2 ω}
  have hB : B.Finite := (Set.toFinite _).union <| bad.finite_toSet.biUnion fun p hp ↦
    have hp' := Finset.mem_filter.mp hp; have hm := Finset.mem_product.mp hp'.1
    finite_eq_locus_of_not_eqOn (hf p.1 hm.1) (hf p.2 hm.2) hp'.2
  refine hB.subset fun ω₀ ⟨hω₀, hnot⟩ ↦ ?_
  by_contra hnotB
  have hIoo : ω₀ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hω₀.1 fun h ↦ hnotB (Or.inl (Or.inl h.symm)),
     lt_of_le_of_ne hω₀.2 fun h ↦ hnotB (Or.inl (Or.inr h))⟩
  obtain ⟨i₀, hi₀, heq₀⟩ := exists_mem_finMaxFun_eq hs f ω₀
  have hle_ev : ∀ j ∈ s, ∀ᶠ ω in 𝓝 ω₀, f j ω ≤ f i₀ ω := fun j hj ↦ by
    rcases lt_or_eq_of_le (heq₀ ▸ le_finMaxFun hs f hj ω₀) with hlt | heq
    · exact (((hf i₀ hi₀ ω₀ hω₀).continuousAt.sub (hf j hj ω₀ hω₀).continuousAt).eventually
        (lt_mem_nhds (sub_pos.mpr hlt))).mono fun _ hω ↦ (sub_pos.mp hω).le
    · have heqOn : Set.EqOn (f i₀) (f j) (Set.Icc a b) := by
        by_contra hneqOn
        exact hnotB (Or.inr (Set.mem_biUnion (x := (i₀, j))
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₀, hj⟩, hneqOn⟩) ⟨hω₀, heq.symm⟩))
      exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hIoo) fun _ hω ↦
        (heqOn (Set.Ioo_subset_Icc_self hω)).ge
  exact hnot <| (hf i₀ hi₀ ω₀ hω₀).congr <|
    ((Filter.eventually_all_finset s).mpr hle_ev).mono fun ω hω ↦
      (le_antisymm ((finMaxFun_le_iff hs f ω (f i₀ ω)).mpr hω) (le_finMaxFun hs f hi₀ ω)).symm

/-- Finiteness of the non-analyticity set of `ω ↦ √(finMaxFun s hs f ω)` on the positive locus. -/
theorem finite_not_analyticAt_sqrt_finMaxFun {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) (Set.Icc a b)) :
    {ω ∈ Set.Icc a b |
      0 < finMaxFun s hs f ω ∧ ¬ AnalyticAt ℝ (fun t ↦ Real.sqrt (finMaxFun s hs f t)) ω}.Finite :=
  (finite_not_analyticAt_finMaxFun hs hf).subset fun _ ⟨hIcc, hpos, hnot⟩ ↦
    ⟨hIcc, fun han ↦ hnot (analyticAt_sqrt_of_pos han hpos)⟩

/-! ### Piecewise C² Gluing and Unconditional Local-Maximum C² Regularity -/

private theorem hasDerivAt_of_piecewise_eq {u v g : ℝ → ℝ} {ω₀ d δ : ℝ} (hδ : 0 < δ)
    (hu : HasDerivAt u d ω₀) (hv : HasDerivAt v d ω₀)
    (hL : ∀ x ∈ Set.Ioc (ω₀ - δ) ω₀, g x = u x) (hR : ∀ x ∈ Set.Ico ω₀ (ω₀ + δ), g x = v x) :
    HasDerivAt g d ω₀ := by
  rw [hasDerivAt_iff_tendsto_slope, show 𝓝[≠] ω₀ = 𝓝[<] ω₀ ⊔ 𝓝[>] ω₀ by
    rw [← nhdsWithin_union, Set.Iio_union_Ioi], Filter.tendsto_sup]
  have hIoo : Set.Ioo (ω₀ - δ) (ω₀ + δ) ∈ 𝓝 ω₀ := Ioo_mem_nhds (by linarith) (by linarith)
  refine ⟨((hasDerivAt_iff_tendsto_slope.mp hu).mono_left
      (nhdsWithin_mono ω₀ fun _ hx ↦ ne_of_lt hx)).congr' ?_,
    ((hasDerivAt_iff_tendsto_slope.mp hv).mono_left
      (nhdsWithin_mono ω₀ fun _ hx ↦ ne_of_gt hx)).congr' ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with x hx hlt
    simp only [slope_def_field, hL ω₀ ⟨by linarith, le_rfl⟩, hL x ⟨hx.1, hlt.le⟩]
  · filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with x hx hgt
    simp only [slope_def_field, hR ω₀ ⟨le_rfl, by linarith⟩, hR x ⟨hgt.le, hx.2⟩]

private theorem continuousAt_of_piecewise_eq {u v g : ℝ → ℝ} {ω₀ δ : ℝ} (hδ : 0 < δ)
    (hu : ContinuousAt u ω₀) (hv : ContinuousAt v ω₀)
    (hL : ∀ x ∈ Set.Ioc (ω₀ - δ) ω₀, g x = u x) (hR : ∀ x ∈ Set.Ico ω₀ (ω₀ + δ), g x = v x) :
    ContinuousAt g ω₀ := by
  have hIoo : Set.Ioo (ω₀ - δ) (ω₀ + δ) ∈ 𝓝 ω₀ := Ioo_mem_nhds (by linarith) (by linarith)
  rw [ContinuousAt, ← nhdsWithin_univ, ← Set.Iic_union_Ici (a := ω₀), nhdsWithin_union,
    Filter.tendsto_sup]
  refine ⟨?_, ?_⟩
  · rw [hL ω₀ ⟨by linarith, le_rfl⟩]; exact hu.continuousWithinAt.tendsto.congr' <| by
      filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with x hx hle
      exact (hL x ⟨hx.1, hle⟩).symm
  · rw [hR ω₀ ⟨le_rfl, by linarith⟩]; exact hv.continuousWithinAt.tendsto.congr' <| by
      filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with x hx hge
      exact (hR x ⟨hge, hx.2⟩).symm

private theorem deriv_piecewise_eq {u v g : ℝ → ℝ} {ω₀ δ : ℝ} (hδ : 0 < δ)
    (h1 : deriv u ω₀ = deriv v ω₀)
    (hu : ∀ x ∈ Set.Ioo (ω₀ - δ) (ω₀ + δ), HasDerivAt u (deriv u x) x)
    (hv : ∀ x ∈ Set.Ioo (ω₀ - δ) (ω₀ + δ), HasDerivAt v (deriv v x) x)
    (hleft : ∀ x ∈ Set.Ioc (ω₀ - δ) ω₀, g x = u x)
    (hright : ∀ x ∈ Set.Ico ω₀ (ω₀ + δ), g x = v x) :
    (∀ x ∈ Set.Ioo (ω₀ - δ) (ω₀ + δ), HasDerivAt g (deriv g x) x) ∧
    (∀ x ∈ Set.Ioc (ω₀ - δ) ω₀, deriv g x = deriv u x) ∧
    (∀ x ∈ Set.Ico ω₀ (ω₀ + δ), deriv g x = deriv v x) := by
  have hdg0 := hasDerivAt_of_piecewise_eq hδ (hu ω₀ ⟨by linarith, by linarith⟩)
    (h1 ▸ hv ω₀ ⟨by linarith, by linarith⟩) hleft hright
  have heqL : ∀ x ∈ Set.Ioo (ω₀ - δ) ω₀, g =ᶠ[𝓝 x] u := fun x hx ↦
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨_, isOpen_Ioo.mem_nhds hx, fun t ht ↦ hleft t ⟨ht.1, ht.2.le⟩⟩
  have heqR : ∀ x ∈ Set.Ioo ω₀ (ω₀ + δ), g =ᶠ[𝓝 x] v := fun x hx ↦
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨_, isOpen_Ioo.mem_nhds hx, fun t ht ↦ hright t ⟨ht.1.le, ht.2⟩⟩
  have hL : ∀ x ∈ Set.Ioc (ω₀ - δ) ω₀, deriv g x = deriv u x := fun x hx ↦
    (eq_or_lt_of_le hx.2).elim (fun h ↦ h ▸ hdg0.deriv) (fun hlt ↦ (heqL x ⟨hx.1, hlt⟩).deriv_eq)
  have hR : ∀ x ∈ Set.Ico ω₀ (ω₀ + δ), deriv g x = deriv v x := fun x hx ↦
    (eq_or_lt_of_le hx.1).elim (fun h ↦ by rw [← h, hdg0.deriv, h1])
      (fun hgt ↦ (heqR x ⟨hgt, hx.2⟩).deriv_eq)
  refine ⟨fun x hx ↦ ?_, hL, hR⟩
  rcases lt_trichotomy x ω₀ with hlt | rfl | hgt
  · rw [hL x ⟨hx.1, hlt.le⟩]; exact (hu x hx).congr_of_eventuallyEq (heqL x ⟨hx.1, hlt⟩)
  · rwa [hdg0.deriv]
  · rw [hR x ⟨hgt.le, hx.2⟩]; exact (hv x hx).congr_of_eventuallyEq (heqR x ⟨hgt, hx.2⟩)

private theorem contDiffAt_deriv_of_succ {u : ℝ → ℝ} {ω₀ : ℝ} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u ω₀) : ContDiffAt ℝ n (deriv u) ω₀ :=
  let ⟨_, ⟨_, hs, hsf⟩, hf'⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := n)).mp hu
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp ω₀ hf').congr_of_eventuallyEq
    (by filter_upwards [hs] with x hx; exact (hsf x hx).hasDerivAt.deriv)

private theorem contDiffAt_two_deriv_props {u : ℝ → ℝ} {ω₀ : ℝ} (hu : ContDiffAt ℝ 2 u ω₀) :
    HasDerivAt u (deriv u ω₀) ω₀ ∧ HasDerivAt (deriv u) (deriv (deriv u) ω₀) ω₀ ∧
      ContinuousAt (deriv (deriv u)) ω₀ :=
  have h1 : ContDiffAt ℝ 1 (deriv u) ω₀ := contDiffAt_deriv_of_succ (n := 1) hu
  ⟨(hu.differentiableAt (by decide)).hasDerivAt, (h1.differentiableAt (by decide)).hasDerivAt,
    (contDiffAt_deriv_of_succ (n := 0) h1).continuousAt⟩

private theorem contDiffAt_two_of_piecewise_eq {u v g : ℝ → ℝ} {ω₀ δ : ℝ} (hδ : 0 < δ)
    (hu : ContDiffAt ℝ 2 u ω₀) (hv : ContDiffAt ℝ 2 v ω₀)
    (h1 : deriv u ω₀ = deriv v ω₀) (h2 : deriv (deriv u) ω₀ = deriv (deriv v) ω₀)
    (hL : ∀ x ∈ Set.Ioc (ω₀ - δ) ω₀, g x = u x) (hR : ∀ x ∈ Set.Ico ω₀ (ω₀ + δ), g x = v x) :
    ContDiffAt ℝ 2 g ω₀ := by
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp
    ((hu.eventually (by decide)).and (hv.eventually (by decide)))
  set δ' := min δ r; have hδ' : 0 < δ' := lt_min hδ hrpos
  have hcd : ∀ x ∈ Set.Ioo (ω₀ - δ') (ω₀ + δ'), ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 v x :=
    fun x hx ↦ hr (y := x) (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, min_le_right δ r], by linarith [hx.2, min_le_right δ r]⟩)
  obtain ⟨hdg, hdgL, hdgR⟩ := deriv_piecewise_eq hδ' h1
    (fun x hx ↦ (contDiffAt_two_deriv_props (hcd x hx).1).1)
    (fun x hx ↦ (contDiffAt_two_deriv_props (hcd x hx).2).1)
    (fun x hx ↦ hL x ⟨by linarith [hx.1, min_le_left δ r], hx.2⟩)
    (fun x hx ↦ hR x ⟨hx.1, by linarith [hx.2, min_le_left δ r]⟩)
  obtain ⟨hddg, hddgL, hddgR⟩ := deriv_piecewise_eq hδ' h2
    (fun x hx ↦ (contDiffAt_two_deriv_props (hcd x hx).1).2.1)
    (fun x hx ↦ (contDiffAt_two_deriv_props (hcd x hx).2).2.1) hdgL hdgR
  have hddg_c := continuousAt_of_piecewise_eq hδ' (contDiffAt_two_deriv_props hu).2.2
    (contDiffAt_two_deriv_props hv).2.2 hddgL hddgR
  let smul1 := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have hIoo : Set.Ioo (ω₀ - δ') (ω₀ + δ') ∈ 𝓝 ω₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hc1 : ContDiffAt ℝ 1 (deriv g) ω₀ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr ⟨fun x ↦ smul1 (deriv (deriv g) x),
      ⟨_, hIoo, fun x hx ↦ (hddg x hx).hasFDerivAt⟩,
      contDiffAt_zero.mpr ⟨_, hIoo, fun x hx ↦
        (smul1.continuous.continuousAt.comp <| by
          rcases lt_trichotomy x ω₀ with hlt | rfl | hgt
          · exact (contDiffAt_two_deriv_props (hcd x hx).1).2.2.congr <|
              Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, isOpen_Ioo.mem_nhds ⟨hx.1, hlt⟩,
                fun t ht ↦ (hddgL t ⟨ht.1, ht.2.le⟩).symm⟩
          · exact hddg_c
          · exact (contDiffAt_two_deriv_props (hcd x hx).2).2.2.congr <|
              Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, isOpen_Ioo.mem_nhds ⟨hgt, hx.2⟩,
                fun t ht ↦ (hddgR t ⟨ht.1.le, ht.2⟩).symm⟩).continuousWithinAt⟩⟩
  exact (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ⟨fun x ↦ smul1 (deriv g x),
    ⟨_, hIoo, fun x hx ↦ (hdg x hx).hasFDerivAt⟩, smul1.contDiff.contDiffAt.comp ω₀ hc1⟩

private theorem eventually_pos_punctured_of_second_deriv_pos {h : ℝ → ℝ} {ω₀ : ℝ}
    (hh : ContDiffAt ℝ 2 h ω₀) (h0 : h ω₀ = 0) (h1 : deriv h ω₀ = 0)
    (h2 : 0 < deriv (deriv h) ω₀) : ∀ᶠ ω in 𝓝[≠] ω₀, 0 < h ω := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((hh.eventually (by decide)).and
    ((contDiffAt_two_deriv_props hh).2.2.eventually (lt_mem_nhds h2)))
  have hp : ∀ t ∈ Set.Ioo (ω₀ - δ) (ω₀ + δ), HasDerivAt h (deriv h t) t ∧
      HasDerivAt (deriv h) (deriv (deriv h) t) t ∧ 0 < deriv (deriv h) t := fun t ht ↦
    have hbt := hball (y := t)
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    ⟨(contDiffAt_two_deriv_props hbt.1).1, (contDiffAt_two_deriv_props hbt.1).2.1, hbt.2⟩
  have hdh : StrictMonoOn (deriv h) (Set.Ioo (ω₀ - δ) (ω₀ + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht ↦ (hp t ht).2.1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hp t (interior_subset ht)).2.2)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Ioo_mem_nhds (by linarith : ω₀ - δ < ω₀) (by linarith : ω₀ < ω₀ + δ)]
    with x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [strictAntiOn_of_deriv_neg (convex_Ioc (ω₀ - δ) ω₀)
      (fun t ht ↦ (hp t ⟨ht.1, by linarith [ht.2]⟩).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        linarith [hdh ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, by linarith⟩ ht.2])
      ⟨hx.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt]
  · linarith [strictMonoOn_of_deriv_pos (convex_Ico ω₀ (ω₀ + δ))
      (fun t ht ↦ (hp t ⟨by linarith [ht.1], ht.2⟩).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        linarith [hdh ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1])
      ⟨le_rfl, by linarith⟩ ⟨hgt.le, hx.2⟩ hgt]

private theorem finset_sup'_eq_branch_on_Ioo {A : Finset ι} (hA : A.Nonempty) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (hcont : ∀ i ∈ A, ContinuousOn (f i) (Set.Ioo a b))
    (hsep : ∀ i ∈ A, ∀ j ∈ A,
      (∀ ω ∈ Set.Ioo a b, f i ω = f j ω) ∨ (∀ ω ∈ Set.Ioo a b, f i ω ≠ f j ω)) :
    ∃ i₀ ∈ A, ∀ ω ∈ Set.Ioo a b, A.sup' hA (fun i ↦ f i ω) = f i₀ ω := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨i₀, hi₀, heq₀⟩ := Finset.exists_mem_eq_sup' hA (fun i ↦ f i ((a + b) / 2))
  refine ⟨i₀, hi₀, fun ω hω ↦ le_antisymm (Finset.sup'_le hA _ fun j hj ↦ ?_)
    (Finset.le_sup' (fun i ↦ f i ω) hi₀)⟩
  by_contra hgt
  rcases hsep i₀ hi₀ j hj with heq | hne
  · linarith [heq ω hω]
  · have hlt : f j ((a + b) / 2) - f i₀ ((a + b) / 2) < 0 :=
      sub_neg.mpr <| lt_of_le_of_ne (heq₀ ▸ Finset.le_sup' (fun i ↦ f i ((a + b) / 2)) hj)
        (hne _ hmid).symm
    have hsub : Set.uIcc ((a + b) / 2) ω ⊆ Set.Ioo a b := fun t ht ↦ by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      intermediate_value_uIcc (((hcont j hj).sub (hcont i₀ hi₀)).mono hsub)
        (Set.Icc_subset_uIcc ⟨hlt.le, (sub_pos.mpr (lt_of_not_ge hgt)).le⟩)
    exact hne c (hsub hc_mem) (sub_eq_zero.mp hc_eq).symm

/-- Unconditional Boyd–Balakrishnan $C^2$ peak regularity: at every local maximum `ω₀` of a finite
maximum `finMaxFun s hs f` of real-analytic branches, `finMaxFun s hs f` is `ContDiffAt ℝ 2`. -/
theorem boydBalakrishnan_contDiffAt_two {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ → ℝ} {ω₀ : ℝ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) ω₀) (hmax : IsLocalMax (finMaxFun s hs f) ω₀) :
    ContDiffAt ℝ 2 (finMaxFun s hs f) ω₀ := by
  classical
  set g := finMaxFun s hs f; let A := s.filter (fun i ↦ f i ω₀ = g ω₀)
  have hA : A.Nonempty :=
    let ⟨i₀, hi₀, heq⟩ := exists_mem_finMaxFun_eq hs f ω₀; ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, heq⟩⟩
  have hA_sub : A ⊆ s := Finset.filter_subset _ _
  have hderiv_zero : ∀ i ∈ A, deriv (f i) ω₀ = 0 := fun i hi ↦
    have hi_m := Finset.mem_filter.mp hi
    IsLocalMax.deriv_eq_zero <| hmax.mono fun ω hω ↦
      (le_finMaxFun hs f hi_m.1 ω).trans (hω.trans_eq hi_m.2.symm)
  let m₂ := A.sup' hA (fun i ↦ deriv (deriv (f i)) ω₀)
  let A₂ := A.filter (fun i ↦ deriv (deriv (f i)) ω₀ = m₂)
  have hA₂ : A₂.Nonempty :=
    let ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hA (fun i ↦ deriv (deriv (f i)) ω₀)
    ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, heq.symm⟩⟩
  have hA₂_sub : A₂ ⊆ A := Finset.filter_subset _ _
  have hA₂_le : ∀ k ∈ s, ∀ᶠ ω in 𝓝 ω₀, f k ω ≤ A₂.sup' hA₂ (fun i ↦ f i ω) := fun k hk ↦ by
    obtain ⟨i₀, hi₀⟩ := hA₂; have hi₀A := hA₂_sub hi₀; have hi₀_m := Finset.mem_filter.mp hi₀A
    by_cases hkA : k ∈ A
    · by_cases hk₂ : k ∈ A₂
      · exact Filter.Eventually.of_forall fun ω ↦ Finset.le_sup' (fun i ↦ f i ω) hk₂
      · have hlt₂ : deriv (deriv (f k)) ω₀ < deriv (deriv (f i₀)) ω₀ := by
          rw [(Finset.mem_filter.mp hi₀).2]
          exact lt_of_le_of_ne (Finset.le_sup' (fun i ↦ deriv (deriv (f i)) ω₀) hkA) fun heq ↦
            hk₂ (Finset.mem_filter.mpr ⟨hkA, heq⟩)
        have hcd_i₀ : ContDiffAt ℝ 2 (f i₀) ω₀ := (hf i₀ hi₀_m.1).contDiffAt.of_le le_top
        have hcd_k : ContDiffAt ℝ 2 (f k) ω₀ := (hf k hk).contDiffAt.of_le le_top
        have hp_i₀ := contDiffAt_two_deriv_props hcd_i₀
        have hp_k := contDiffAt_two_deriv_props hcd_k
        have hd1_ev : deriv (fun ω ↦ f i₀ ω - f k ω) =ᶠ[𝓝 ω₀]
            fun ω ↦ deriv (f i₀) ω - deriv (f k) ω :=
          ((hcd_i₀.eventually (by decide)).and (hcd_k.eventually (by decide))).mono fun _ ⟨h1, h2⟩ ↦
            ((contDiffAt_two_deriv_props h1).1.fun_sub (contDiffAt_two_deriv_props h2).1).deriv
        have hpunc := eventually_pos_punctured_of_second_deriv_pos (hcd_i₀.sub hcd_k)
          (by rw [hi₀_m.2, (Finset.mem_filter.mp hkA).2, sub_self])
          (by rw [(hp_i₀.1.fun_sub hp_k.1).deriv, hderiv_zero i₀ hi₀A, hderiv_zero k hkA, sub_self])
          (by rw [hd1_ev.deriv_eq, (hp_i₀.2.1.fun_sub hp_k.2.1).deriv]; linarith)
        rw [eventually_nhdsWithin_iff] at hpunc
        filter_upwards [hpunc] with ω hω
        rcases eq_or_ne ω ω₀ with rfl | hne
        · rw [(Finset.mem_filter.mp hkA).2, ← hi₀_m.2]; exact Finset.le_sup' (fun i ↦ f i ω) hi₀
        · exact (sub_pos.mp (hω hne)).le.trans (Finset.le_sup' (fun i ↦ f i ω) hi₀)
    · have hlt : f k ω₀ < f i₀ ω₀ := lt_of_le_of_ne (hi₀_m.2.symm ▸ le_finMaxFun hs f hk ω₀)
        fun heq ↦ hkA (Finset.mem_filter.mpr ⟨hk, heq.trans hi₀_m.2⟩)
      filter_upwards [((hf i₀ hi₀_m.1).continuousAt.sub (hf k hk).continuousAt).eventually
        (lt_mem_nhds (sub_pos.mpr hlt))] with ω hω
      exact (sub_pos.mp hω).le.trans (Finset.le_sup' (fun i ↦ f i ω) hi₀)
  have hA₂_ev : ∀ᶠ ω in 𝓝 ω₀, g ω = A₂.sup' hA₂ (fun i ↦ f i ω) :=
    ((Filter.eventually_all_finset s).mpr hA₂_le).mono fun ω hall ↦ le_antisymm
      ((finMaxFun_le_iff hs f ω _).mpr hall)
      (Finset.sup'_le hA₂ _ fun i hi ↦ le_finMaxFun hs f (hA_sub (hA₂_sub hi)) ω)
  have hcont_ev : ∀ᶠ ω in 𝓝 ω₀, ∀ i ∈ A₂, ContinuousAt (f i) ω :=
    (Filter.eventually_all_finset A₂).mpr fun i hi ↦
      ((hf i (hA_sub (hA₂_sub hi))).eventually_analyticAt).mono fun _ ha ↦ ha.continuousAt
  have hsep_ev : ∀ᶠ ω in 𝓝 ω₀, ∀ p ∈ A₂ ×ˢ A₂,
      if (∀ᶠ t in 𝓝 ω₀, f p.1 t = f p.2 t) then f p.1 ω = f p.2 ω
      else ω ≠ ω₀ → f p.1 ω ≠ f p.2 ω :=
    (Filter.eventually_all_finset (A₂ ×ˢ A₂)).mpr fun p hp ↦ by
      have hp' := Finset.mem_product.mp hp
      rcases (hf p.1 (hA_sub (hA₂_sub hp'.1))).eventually_eq_or_eventually_ne
        (hf p.2 (hA_sub (hA₂_sub hp'.2))) with heq | hne
      · exact heq.mono fun _ h ↦ by simpa [heq] using h
      · have hnot : ¬ (∀ᶠ t in 𝓝 ω₀, f p.1 t = f p.2 t) := fun heq ↦
          let ⟨_, h1, h2⟩ := ((heq.filter_mono nhdsWithin_le_nhds).and hne).exists; h2 h1
        rw [eventually_nhdsWithin_iff] at hne; exact hne.mono fun _ h ↦ by simpa [hnot] using h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((hA₂_ev.and hcont_ev).and hsep_ev)
  have hB : ∀ ω ∈ Set.Ioo (ω₀ - δ) (ω₀ + δ), dist ω ω₀ < δ := fun ω hω ↦ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hsep : ∀ i ∈ A₂, ∀ j ∈ A₂, (∀ ω ∈ Set.Ioo (ω₀ - δ) (ω₀ + δ), f i ω = f j ω) ∨
      (∀ ω ∈ Set.Ioo (ω₀ - δ) (ω₀ + δ), ω ≠ ω₀ → f i ω ≠ f j ω) := fun i hi j hj ↦
    have hp := Finset.mem_product.mpr ⟨hi, hj⟩
    (em (∀ᶠ t in 𝓝 ω₀, f i t = f j t)).imp
      (fun heq ω hω ↦ by simpa [heq] using (hball (hB ω hω)).2 (i, j) hp)
      (fun hne ω hω ↦ by simpa [hne] using (hball (hB ω hω)).2 (i, j) hp)
  obtain ⟨iL, hiL, hLo⟩ := finset_sup'_eq_branch_on_Ioo hA₂ (by linarith : ω₀ - δ < ω₀)
    (fun i hi ω hω ↦ ((hball (hB ω ⟨hω.1, by linarith [hω.2]⟩)).1.2 i hi).continuousWithinAt)
    (fun i hi j hj ↦ (hsep i hi j hj).imp (fun h ω hω ↦ h ω ⟨hω.1, by linarith [hω.2]⟩)
      (fun h ω hω ↦ h ω ⟨hω.1, by linarith [hω.2]⟩ (ne_of_lt hω.2)))
  obtain ⟨iR, hiR, hRo⟩ := finset_sup'_eq_branch_on_Ioo hA₂ (by linarith : ω₀ < ω₀ + δ)
    (fun i hi ω hω ↦ ((hball (hB ω ⟨by linarith [hω.1], hω.2⟩)).1.2 i hi).continuousWithinAt)
    (fun i hi j hj ↦ (hsep i hi j hj).imp (fun h ω hω ↦ h ω ⟨by linarith [hω.1], hω.2⟩)
      (fun h ω hω ↦ h ω ⟨by linarith [hω.1], hω.2⟩ (ne_of_gt hω.1)))
  exact contDiffAt_two_of_piecewise_eq hδ
    ((hf iL (hA_sub (hA₂_sub hiL))).contDiffAt.of_le le_top)
    ((hf iR (hA_sub (hA₂_sub hiR))).contDiffAt.of_le le_top)
    (by rw [hderiv_zero iL (hA₂_sub hiL), hderiv_zero iR (hA₂_sub hiR)])
    (by rw [(Finset.mem_filter.mp hiL).2, (Finset.mem_filter.mp hiR).2])
    (fun ω hω ↦ (eq_or_lt_of_le hω.2).elim
      (fun hEq ↦ by rw [hEq, (Finset.mem_filter.mp (hA₂_sub hiL)).2])
      (fun hlt ↦ by rw [(hball (hB ω ⟨hω.1, by linarith⟩)).1.1, hLo ω ⟨hω.1, hlt⟩]))
    (fun ω hω ↦ (eq_or_lt_of_le hω.1).elim
      (fun hEq ↦ by rw [← hEq, (Finset.mem_filter.mp (hA₂_sub hiR)).2])
      (fun hgt ↦ by rw [(hball (hB ω ⟨by linarith, hω.2⟩)).1.1, hRo ω ⟨hgt, hω.2⟩]))

/-- Square-root Boyd–Balakrishnan $C^2$ peak regularity at any strictly positive local maximum of a
finite maximum of real-analytic branches. -/
theorem boydBalakrishnan_sqrt_contDiffAt_two {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ → ℝ}
    {ω₀ : ℝ} (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) ω₀) (hmax : IsLocalMax (finMaxFun s hs f) ω₀)
    (hpos : 0 < finMaxFun s hs f ω₀) :
    ContDiffAt ℝ 2 (fun ω ↦ Real.sqrt (finMaxFun s hs f ω)) ω₀ :=
  (boydBalakrishnan_contDiffAt_two hs hf hmax).sqrt hpos.ne'

/-- Neighborhood $C^2$ regularity and vanishing first derivative at any local maximum of a finite
maximum of real-analytic branches. -/
theorem boydBalakrishnan_eventually_contDiffAt_two {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {ω₀ : ℝ} (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) ω₀)
    (hmax : IsLocalMax (finMaxFun s hs f) ω₀) :
    (∀ᶠ ω in 𝓝 ω₀, ContDiffAt ℝ 2 (finMaxFun s hs f) ω) ∧ deriv (finMaxFun s hs f) ω₀ = 0 :=
  ⟨(boydBalakrishnan_contDiffAt_two hs hf hmax).eventually (by decide), hmax.deriv_eq_zero⟩

/-! ### Sharpness Witness: Coalescing Peak is C² but Not C³ -/

/-- Canonical coalescing peak `ω ↦ max (1 - ω² + ω³) (1 - ω² - ω³) = 1 - ω² + |ω|³`. -/
def coalescingPeak (ω : ℝ) : ℝ := max (1 - ω ^ 2 + ω ^ 3) (1 - ω ^ 2 - ω ^ 3)

@[simp, grind =] theorem coalescingPeak_def (ω : ℝ) :
    coalescingPeak ω = max (1 - ω ^ 2 + ω ^ 3) (1 - ω ^ 2 - ω ^ 3) := rfl

/-- Explicit absolute-value formula `coalescingPeak ω = 1 - ω² + |ω|³`. -/
theorem coalescingPeak_eq_add_abs (ω : ℝ) : coalescingPeak ω = 1 - ω ^ 2 + |ω| ^ 3 := by
  rw [coalescingPeak_def]; rcases le_total 0 ω with h | h
  · rw [abs_of_nonneg h, max_eq_left (by nlinarith [pow_nonneg h 3])]
  · rw [abs_of_nonpos h, max_eq_right (by nlinarith [pow_nonneg (neg_nonneg.mpr h) 3])]; ring

/-- `coalescingPeak` attains a local maximum at `0`. -/
theorem isLocalMax_coalescingPeak_zero : IsLocalMax coalescingPeak 0 := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with ω hω
  rw [coalescingPeak_eq_add_abs, coalescingPeak_eq_add_abs]
  have habs : |ω| ≤ 1 := abs_le.mpr ⟨hω.1.le, hω.2.le⟩; have hsq : |ω| ^ 2 = ω ^ 2 := sq_abs ω
  simp only [sq, abs_zero, zero_pow (by decide : 3 ≠ 0), add_zero]
  nlinarith [abs_nonneg ω, sq_nonneg ω]

/-- `coalescingPeak` is $C^2$ at `0` despite its two active cubic branches coalescing at `0`. -/
theorem contDiffAt_two_coalescingPeak_zero : ContDiffAt ℝ 2 coalescingPeak 0 := by
  let f : Fin 2 → ℝ → ℝ := fun i ω ↦ if i = 0 then 1 - ω ^ 2 + ω ^ 3 else 1 - ω ^ 2 - ω ^ 3
  have hfun : finMaxFun Finset.univ Finset.univ_nonempty f = coalescingPeak := by
    funext ω; simp [finMaxFun_def, coalescingPeak_def, Fin.univ_succ, f]
  rw [← hfun]
  exact boydBalakrishnan_contDiffAt_two Finset.univ_nonempty (fun i _ ↦ by
    fin_cases i
    · exact ((analyticAt_const.sub (analyticAt_id.pow 2)).add (analyticAt_id.pow 3))
    · exact ((analyticAt_const.sub (analyticAt_id.pow 2)).sub (analyticAt_id.pow 3)))
    (hfun.symm ▸ isLocalMax_coalescingPeak_zero)

private theorem second_deriv_coalescingPeak_of_sign {c ω : ℝ}
    (hc : c = 1 ∨ c = -1) (hsign : 0 < c * ω) :
    deriv (deriv coalescingPeak) ω = -2 + 6 * c * ω := by
  have hd1 : deriv coalescingPeak =ᶠ[𝓝 ω] fun t : ℝ ↦ -2 * t + 3 * c * t ^ 2 := by
    filter_upwards [(continuous_const_mul c).continuousAt.eventually (lt_mem_nhds hsign)] with t ht
    have heqt : coalescingPeak =ᶠ[𝓝 t] fun s : ℝ ↦ 1 - s ^ 2 + c * s ^ 3 := by
      filter_upwards [(continuous_const_mul c).continuousAt.eventually (lt_mem_nhds ht)] with s hs
      rw [coalescingPeak_def]; rcases hc with rfl | rfl
      · rw [one_mul]; exact max_eq_left (by nlinarith [pow_pos (by linarith : 0 < s) 3])
      · rw [neg_one_mul, ← sub_eq_add_neg]
        exact max_eq_right (by nlinarith [pow_nonneg (neg_nonneg.mpr (by linarith : s ≤ 0)) 3])
    rw [heqt.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 + c * s ^ 3) (-2 * t + 3 * c * t ^ 2) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).fun_add
        ((hasDerivAt_pow 3 t).const_mul c) using 1; ring
    exact hd.deriv
  rw [hd1.deriv_eq]
  have hd2 : HasDerivAt (fun s : ℝ ↦ -2 * s + 3 * c * s ^ 2) (-2 + 6 * c * ω) ω := by
    convert ((hasDerivAt_id' ω).const_mul (-2)).fun_add
      ((hasDerivAt_pow 2 ω).const_mul (3 * c)) using 1; ring
  exact hd2.deriv

/-- Sharpness of $C^2$ peak regularity: `deriv (deriv coalescingPeak)` is not differentiable at
`0`. -/
theorem not_differentiableAt_second_deriv_coalescingPeak_zero :
    ¬ DifferentiableAt ℝ (deriv (deriv coalescingPeak)) 0 := by
  intro hdiff
  have hpos : ∀ ω > 0, deriv (deriv coalescingPeak) ω = -2 + 6 * ω := fun ω hω ↦ by
    simpa using second_deriv_coalescingPeak_of_sign (Or.inl rfl) (by linarith)
  have hneg : ∀ ω < 0, deriv (deriv coalescingPeak) ω = -2 - 6 * ω := fun ω hω ↦ by
    linarith [second_deriv_coalescingPeak_of_sign (Or.inr rfl) (by linarith)]
  have h0 : deriv (deriv coalescingPeak) 0 = -2 := by
    have hlin : Filter.Tendsto (fun ω : ℝ ↦ -2 + 6 * ω) (𝓝[>] (0 : ℝ)) (𝓝 (-2 + 6 * 0)) :=
      (continuous_const.add (continuous_const_mul 6)).continuousAt.continuousWithinAt.tendsto
    rw [mul_zero, add_zero] at hlin
    exact tendsto_nhds_unique
      (contDiffAt_two_deriv_props contDiffAt_two_coalescingPeak_zero).2.2.continuousWithinAt.tendsto
      (hlin.congr' (by filter_upwards [self_mem_nhdsWithin] with ω hω; exact (hpos ω hω).symm))
  have hslope := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
  have hR6 : Filter.Tendsto (slope (deriv (deriv coalescingPeak)) 0) (𝓝[>] (0 : ℝ)) (𝓝 6) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with ω hω
      simp only [slope_def_field, hpos ω hω, h0, sub_zero]; field_simp [ne_of_gt hω]; ring
  have hL6 : Filter.Tendsto (slope (deriv (deriv coalescingPeak)) 0) (𝓝[<] (0 : ℝ)) (𝓝 (-6)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with ω hω
      simp only [slope_def_field, hneg ω hω, h0, sub_zero]; field_simp [ne_of_lt hω]; ring
  linarith [tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)) hR6,
    tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)) hL6]

end BoydBalakrishnan

/-! ## Section 4: Certified Grid Upper Bounds, Refinement, and Approximate Local Minimality -/

section CertifiedGrid

/-- Partition of `[ω 0, ω (Fin.last n)]` into adjacent subintervals `[ω k.castSucc, ω k.succ]`. -/
theorem exists_grid_interval {n : ℕ} (hn : 0 < n) {ω : Fin (n + 1) → ℝ}
    (hmono : ∀ k : Fin n, ω k.castSucc ≤ ω k.succ) {t : ℝ}
    (ht : t ∈ Set.Icc (ω 0) (ω (Fin.last n))) :
    ∃ k : Fin n, t ∈ Set.Icc (ω k.castSucc) (ω k.succ) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => exact ⟨0, ht⟩
    | succ m' =>
      by_cases hle : t ≤ ω (Fin.last (m' + 1)).castSucc
      · let ⟨k, hk⟩ := ih (Nat.succ_pos m') (ω := fun i ↦ ω i.castSucc)
          (fun k ↦ hmono k.castSucc) ⟨ht.1, hle⟩; exact ⟨k.castSucc, hk⟩
      · exact ⟨Fin.last (m' + 1), le_of_not_ge hle, ht.2⟩

/-- Zero-integrability certified upper bound `φ t ≤ γ + ϑ` across `[ω 0, ω (Fin.last n)]`. -/
theorem certified_grid_upper_bound {n : ℕ} (hn : 0 < n) {φ : ℝ → ℝ} {ω : Fin (n + 1) → ℝ}
    {M : Fin n → ℝ} {γ ϑ : ℝ} (hmono : ∀ k : Fin n, ω k.castSucc ≤ ω k.succ)
    (hbound : ∀ k : Fin n, IsFirstOrderBound φ (ω k.castSucc) (ω k.succ) (M k))
    (hcert : ∀ k : Fin n,
      (φ (ω k.castSucc) + φ (ω k.succ)) / 2 + (M k / 2) * (ω k.succ - ω k.castSucc) ≤ γ + ϑ) :
    ∀ t ∈ Set.Icc (ω 0) (ω (Fin.last n)), φ t ≤ γ + ϑ := fun t ht ↦
  let ⟨k, hk⟩ := exists_grid_interval hn hmono ht
  katz_interval_cert (hmono k) (hbound k) (hcert k) t hk

/-- Global $H_\infty$ norm upper bound `hInftyNorm G ≤ γ + ϑ` from per-interval Katz certificates
and a tail bound outside `[ω 0, ω (Fin.last n)]`. -/
theorem certified_grid_hInftyNorm_le {E : Type*} [SeminormedAddCommGroup E] {n : ℕ} (hn : 0 < n)
    {G : ℝ → E} {ω : Fin (n + 1) → ℝ} {M : Fin n → ℝ} {γ ϑ : ℝ}
    (hbd : BddAbove (Set.range fun t ↦ ‖G t‖)) (hγϑ : 0 ≤ γ + ϑ)
    (hmono : ∀ k : Fin n, ω k.castSucc ≤ ω k.succ)
    (hbound : ∀ k : Fin n, IsFirstOrderBound (fun t ↦ ‖G t‖) (ω k.castSucc) (ω k.succ) (M k))
    (hcert : ∀ k : Fin n,
      (‖G (ω k.castSucc)‖ + ‖G (ω k.succ)‖) / 2 + (M k / 2) * (ω k.succ - ω k.castSucc) ≤ γ + ϑ)
    (htail : ∀ t : ℝ, t < ω 0 ∨ ω (Fin.last n) < t → ‖G t‖ ≤ γ + ϑ) :
    hInftyNorm G ≤ γ + ϑ :=
  (hInftyNorm_le_iff hbd hγϑ).mpr fun t ↦ by
    by_cases ht : t ∈ Set.Icc (ω 0) (ω (Fin.last n))
    · exact certified_grid_upper_bound hn hmono hbound hcert t ht
    · exact htail t (by simpa only [Set.mem_Icc, not_and_or, not_le] using ht)

/-- Endpoint-rule certification `hInftyNorm G ≤ hInftyGridNorm G Ω + ϑ`. -/
theorem certified_grid_hInftyNorm_le_gridNorm_add {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
    (hn : 0 < n) {G : ℝ → E} {ω : Fin (n + 1) → ℝ} {M : Fin n → ℝ} {ϑ : ℝ}
    (hbd : BddAbove (Set.range fun t ↦ ‖G t‖)) (hϑ : 0 ≤ ϑ)
    (hmono : ∀ k : Fin n, ω k.castSucc ≤ ω k.succ)
    (hbound : ∀ k : Fin n, IsFirstOrderBound (fun t ↦ ‖G t‖) (ω k.castSucc) (ω k.succ) (M k))
    (hrule : ∀ k : Fin n, M k * (ω k.succ - ω k.castSucc) ≤
      2 * max ‖G (ω k.castSucc)‖ ‖G (ω k.succ)‖ + 2 * ϑ - ‖G (ω k.castSucc)‖ - ‖G (ω k.succ)‖)
    (htail : ∀ t : ℝ, t < ω 0 ∨ ω (Fin.last n) < t →
      ‖G t‖ ≤ hInftyGridNorm G (Finset.univ.image ω) + ϑ) :
    hInftyNorm G ≤ hInftyGridNorm G (Finset.univ.image ω) + ϑ :=
  certified_grid_hInftyNorm_le hn hbd (by linarith [hInftyGridNorm_nonneg G (Finset.univ.image ω)])
    hmono hbound (fun k ↦ by
      have hmax : max ‖G (ω k.castSucc)‖ ‖G (ω k.succ)‖ ≤ hInftyGridNorm G (Finset.univ.image ω) :=
        max_le (norm_le_hInftyGridNorm G (Finset.mem_image_of_mem ω (Finset.mem_univ _)))
          (norm_le_hInftyGridNorm G (Finset.mem_image_of_mem ω (Finset.mem_univ _)))
      linarith [hrule k]) htail

/-- Splitting `[a, b]` at any `m ∈ [a, b]` never increases the Katz upper-bound certificate. -/
theorem max_katzCertBound_split_le {φ : ℝ → ℝ} {a b m M : ℝ} (hbound : IsFirstOrderBound φ a b M)
    (hm : m ∈ Set.Icc a b) :
    max (katzCertBound φ a m M) (katzCertBound φ m b M) ≤ katzCertBound φ a b M := by
  have h1 := hbound.abs_sub_le hm ⟨hm.1.trans hm.2, le_rfl⟩
  have h2 := hbound.abs_sub_le hm ⟨le_rfl, hm.1.trans hm.2⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hm.2), neg_sub] at h1
  rw [abs_of_nonneg (sub_nonneg.mpr hm.1)] at h2
  refine max_le ?_ ?_ <;> simp only [katzCertBound_def] <;>
    linarith [le_abs_self (φ m - φ b), le_abs_self (φ m - φ a)]

/-- Criterion for strict tightening of `katzCertBound` when splitting at `m`. -/
theorem max_katzCertBound_split_lt_iff {φ : ℝ → ℝ} {a b m M : ℝ} :
    max (katzCertBound φ a m M) (katzCertBound φ m b M) < katzCertBound φ a b M ↔
      φ m < φ a + M * (m - a) ∧ φ m < φ b + M * (b - m) := by
  simp only [max_lt_iff, katzCertBound_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Midpoint bisection never increases the Katz upper-bound certificate. -/
theorem max_katzCertBound_midpoint_le {φ : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hbound : IsFirstOrderBound φ a b M) :
    max (katzCertBound φ a ((a + b) / 2) M) (katzCertBound φ ((a + b) / 2) b M) ≤
      katzCertBound φ a b M := max_katzCertBound_split_le hbound ⟨by linarith, by linarith⟩

/-- Strict midpoint tightening of `katzCertBound` when `φ a = φ b` and `φ ((a + b) / 2)` is strictly
below the unsplit bound. -/
theorem max_katzCertBound_midpoint_lt_of_eq {φ : ℝ → ℝ} {a b M : ℝ} (heq : φ a = φ b)
    (hlt : φ ((a + b) / 2) < katzCertBound φ a b M) :
    max (katzCertBound φ a ((a + b) / 2) M) (katzCertBound φ ((a + b) / 2) b M) <
      katzCertBound φ a b M := by
  rw [max_katzCertBound_split_lt_iff]; simp only [katzCertBound_def] at hlt
  exact ⟨by linarith, by linarith⟩

section ApproxLocalMin
variable {P : Type*}
/-- Certified two-sided error bounds `|fGrid xStar - f xInf| ≤ ϑ` and `|f xStar - f xInf| ≤ ϑ`
between finite-grid and continuous optima. -/
theorem certified_grid_localMin_chain {f fGrid : P → ℝ} {ϑ : ℝ} {xStar xInf : P}
    (hle : ∀ x : P, fGrid x ≤ f x) (hcert : f xStar ≤ fGrid xStar + ϑ)
    (hgrid : fGrid xStar ≤ fGrid xInf) (hinf : f xInf ≤ f xStar) :
    (fGrid xStar ≤ fGrid xInf ∧ f xStar - ϑ ≤ fGrid xStar ∧
      f xInf - ϑ ≤ f xStar - ϑ ∧ fGrid xInf - ϑ ≤ f xInf - ϑ) ∧
    |fGrid xStar - f xInf| ≤ ϑ ∧ |f xStar - f xInf| ≤ ϑ :=
  have h1 := hle xInf
  ⟨⟨hgrid, by linarith, by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

variable [TopologicalSpace P]
/-- Approximate local minimality: `f xStar ≤ f x + ϑ` throughout a neighborhood of `xStar`. -/
def IsApproxLocalMin (f : P → ℝ) (ϑ : ℝ) (xStar : P) : Prop :=
  ∀ᶠ x in 𝓝 xStar, f xStar ≤ f x + ϑ

@[simp, grind =] theorem isApproxLocalMin_iff (f : P → ℝ) (ϑ : ℝ) (xStar : P) :
    IsApproxLocalMin f ϑ xStar ↔ ∀ᶠ x in 𝓝 xStar, f xStar ≤ f x + ϑ := Iff.rfl

theorem IsLocalMin.isApproxLocalMin {f : P → ℝ} {ϑ : ℝ} {xStar : P} (hmin : IsLocalMin f xStar)
    (hϑ : 0 ≤ ϑ) : IsApproxLocalMin f ϑ xStar := Filter.Eventually.mono hmin fun _ h ↦ by linarith

theorem IsApproxLocalMin.mono {f : P → ℝ} {ϑ₁ ϑ₂ : ℝ} {xStar : P} (h : ϑ₁ ≤ ϑ₂)
    (hmin : IsApproxLocalMin f ϑ₁ xStar) : IsApproxLocalMin f ϑ₂ xStar :=
  Filter.Eventually.mono hmin fun _ hx ↦ by linarith

/-- Exact local minimality of a lower bound `fGrid ≤ f` certified within `ϑ` at `xStar` yields
`ϑ`-approximate local minimality of `f`. -/
theorem approx_local_min_of_certified_grid {f fGrid : P → ℝ} {ϑ : ℝ} {xStar : P}
    (hle : ∀ x : P, fGrid x ≤ f x) (hmin : IsLocalMin fGrid xStar)
    (hcert : f xStar ≤ fGrid xStar + ϑ) : IsApproxLocalMin f ϑ xStar :=
  Filter.Eventually.mono hmin fun x hx ↦ by linarith [hle x]

/-- `ϑ₁`-approximate local minimality of `fGrid ≤ f` certified within `ϑ₂` at `xStar` yields
`(ϑ₁ + ϑ₂)`-approximate local minimality of `f`. -/
theorem approx_local_min_of_approx_certified_grid {f fGrid : P → ℝ} {ϑ₁ ϑ₂ : ℝ} {xStar : P}
    (hle : ∀ x : P, fGrid x ≤ f x) (hmin : IsApproxLocalMin fGrid ϑ₁ xStar)
    (hcert : f xStar ≤ fGrid xStar + ϑ₂) : IsApproxLocalMin f (ϑ₁ + ϑ₂) xStar :=
  Filter.Eventually.mono hmin fun x hx ↦ by linarith [hle x]
end ApproxLocalMin
end CertifiedGrid

/-! ## Section 5: Concrete `[Nontrivial]` Witnesses -/

section Witnesses
/-- Positive witness: `ω ↦ c * ω + d` satisfies `IsFirstOrderBound` with slope bound `|c|`. -/
theorem isFirstOrderBound_linear (c d a b : ℝ) :
    IsFirstOrderBound (fun ω ↦ c * ω + d) a b |c| :=
  IsFirstOrderBound.of_hasDerivAt fun ω _ ↦
    ⟨c, by simpa only [mul_one, add_zero] using
      ((hasDerivAt_id' ω).const_mul c).fun_add (hasDerivAt_const ω d), le_rfl⟩

/-- Negative witness: `ω ↦ c * ω + d` fails `IsFirstOrderBound` for `a < b` and `M < |c|`. -/
theorem not_isFirstOrderBound_linear {c d a b M : ℝ} (hab : a < b) (hM : M < |c|) :
    ¬ IsFirstOrderBound (fun ω ↦ c * ω + d) a b M := fun h ↦ by
  obtain ⟨d', hd', hle⟩ := h ((a + b) / 2) ⟨by linarith, by linarith⟩
  have hd_true : HasDerivAt (fun ω ↦ c * ω + d) c ((a + b) / 2) := by
    simpa only [mul_one, add_zero] using
      ((hasDerivAt_id' ((a + b) / 2)).const_mul c).fun_add (hasDerivAt_const ((a + b) / 2) d)
  linarith [(hd'.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))).unique hd_true ▸ hle]

/-- Positive witness: `x ↦ x²` is `ϑ`-approximately locally minimal at `0` for every `ϑ ≥ 0`. -/
theorem isApproxLocalMin_sq_zero {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    IsApproxLocalMin (fun x : ℝ ↦ x ^ 2) ϑ 0 :=
  Filter.Eventually.of_forall fun x ↦ by nlinarith [sq_nonneg x]

/-- Negative witness on any nontrivial normed space: a discontinuous jump of `ϑ + 1` at `0` fails
`IsApproxLocalMin` with tolerance `ϑ`. -/
theorem not_isApproxLocalMin_stepDrop {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Nontrivial P] (ϑ : ℝ) :
    ¬ IsApproxLocalMin (fun x : P ↦ @ite _ (x = 0) (Classical.propDecidable _) (ϑ + 1) 0) ϑ 0 := by
  intro h; obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨v, hv⟩ := exists_ne (0 : P); set x : P := (r / (2 * ‖v‖)) • v
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv; have hx_ne : x ≠ 0 := smul_ne_zero (by positivity) hv
  have hle := hball (y := x) (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      show r / (2 * ‖v‖) * ‖v‖ = r / 2 by field_simp [hvpos.ne']]; linarith)
  simp only [ite_true, hx_ne, ite_false] at hle; linarith
end Witnesses
end RobustControl
end
