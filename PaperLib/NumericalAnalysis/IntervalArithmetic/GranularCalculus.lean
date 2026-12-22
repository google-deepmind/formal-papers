module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.FuzzyNumber
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Compact

/-!
# Granular Continuity, Differentiability, and Integration of Fuzzy Functions

Granular calculus for fuzzy-number-valued functions `g : ℝ → NumericalAnalysis.FuzzyNumber` with
respect to the granular metric `grDist` and horizontal membership functions (HMFs): granular
continuity `GrContinuousOn` and algebraic closure laws, the granular modulus of continuity
`grModulus`, granular differentiability `HasGrDerivAt` and `HasGrDerivWithinAt` together with the
level-cut nestedness counterexample, and granular interval integration `grIntegral` with HMF
commutation and metric bounds, proved under standard Lean axioms.

## Main declarations

- `NumericalAnalysis.GrContinuousOn`, `NumericalAnalysis.grContinuousOn_def`,
  `NumericalAnalysis.grContinuousOn_iff`, `NumericalAnalysis.continuousOn_hmf_of_grContinuousOn`,
  `NumericalAnalysis.grContinuousOn_const`, `NumericalAnalysis.grContinuousOn_ofReal`,
  `NumericalAnalysis.GrContinuousOn.add`, `NumericalAnalysis.GrContinuousOn.smul_nonneg`,
  `NumericalAnalysis.GrContinuousOn.finset_sum`.
- `NumericalAnalysis.grModulus`, `NumericalAnalysis.grModulus_def`,
  `NumericalAnalysis.grModulus_nonneg`, `NumericalAnalysis.grDist_le_grModulus`,
  `NumericalAnalysis.tendsto_grModulus_zero_of_grContinuousOn`.
- `NumericalAnalysis.HasGrDerivAt`, `NumericalAnalysis.HasGrDerivWithinAt`,
  `NumericalAnalysis.hasGrDerivAt_iff`, `NumericalAnalysis.hasDerivAt_hmf_of_hasGrDerivAt`,
  `NumericalAnalysis.hasGrDerivAt_of_uniform_hmf_deriv`,
  `NumericalAnalysis.hasDerivWithinAt_counterexample_hmf`,
  `NumericalAnalysis.not_exists_fuzzyNumber_deriv_counterexample`,
  `NumericalAnalysis.not_exists_fuzzyNumber_derivAt_counterexample`.
- `NumericalAnalysis.GrIntegrableOn`, `NumericalAnalysis.GrContinuousOn.grIntegrableOn`,
  `NumericalAnalysis.grIntegral`, `NumericalAnalysis.grIntegral_hmf`,
  `NumericalAnalysis.grIntegral_ofReal`, `NumericalAnalysis.grIntegral_add`,
  `NumericalAnalysis.grIntegral_smul_nonneg`, `NumericalAnalysis.grDist_grIntegral_le`,
  `NumericalAnalysis.grDist_grIntegral_le_integral`,
  `NumericalAnalysis.grDist_grIntegral_weighted_le`.

## References

* Abha Tripathi, S. P. Tiwari, J. Kavikumar, *Granular F-transform and its application*,
  arXiv:2211.09700 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

noncomputable section

private lemma clamp_mem_Icc (α : ℝ) : max 0 (min α 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_right α 1)⟩

private lemma clamp_eq_self {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : max 0 (min α 1) = α := by
  rw [min_eq_left hα.2, max_eq_right hα.1]

private lemma continuous_clamp : Continuous (fun α : ℝ ↦ max 0 (min α 1)) :=
  continuous_const.max (continuous_id.min continuous_const)

/-! ### Granular continuity and modulus of continuity -/

/-- Granular continuity of `g : ℝ → FuzzyNumber` on a set `s ⊆ ℝ` with respect to `grDist`. -/
def GrContinuousOn (g : ℝ → FuzzyNumber) (s : Set ℝ) : Prop := ContinuousOn g s

/-- Definitional characterization of `GrContinuousOn`. -/
theorem grContinuousOn_def (g : ℝ → FuzzyNumber) (s : Set ℝ) :
    GrContinuousOn g s ↔ ContinuousOn g s := by rfl

/-- `ε`-`δ` characterization of `GrContinuousOn`. -/
theorem grContinuousOn_iff (g : ℝ → FuzzyNumber) (s : Set ℝ) :
    GrContinuousOn g s ↔
      ∀ u ∈ s, ∀ ε > 0, ∃ δ > 0, ∀ v ∈ s, |v - u| < δ → (g v).grDist (g u) < ε := by
  rw [grContinuousOn_def, Metric.continuousOn_iff]
  simp only [Real.dist_eq, FuzzyNumber.dist_eq_grDist]

/-- Pointwise HMF projection `u ↦ (g u).hmf α μ` is continuous on `s` whenever `g` is
`GrContinuousOn g s` and `(α, μ) ∈ [0, 1]²`. -/
theorem continuousOn_hmf_of_grContinuousOn {g : ℝ → FuzzyNumber} {s : Set ℝ}
    (hg : GrContinuousOn g s) {α μ : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun u ↦ (g u).hmf α μ) s := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  obtain ⟨δ, hδ, h⟩ := (grContinuousOn_iff g s).mp hg u hu ε hε
  refine ⟨δ, hδ, fun v hv hvu ↦ ?_⟩
  rw [Real.dist_eq] at hvu ⊢
  exact lt_of_le_of_lt ((g v).abs_hmf_sub_le_grDist (g u) hα hμ) (h v hv hvu)

/-- Lower endpoint projection `u ↦ (g u).lower α` is continuous on `s` for `α ∈ [0, 1]`. -/
theorem continuousOn_lower_of_grContinuousOn {g : ℝ → FuzzyNumber} {s : Set ℝ}
    (hg : GrContinuousOn g s) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun u ↦ (g u).lower α) s := by
  simpa using continuousOn_hmf_of_grContinuousOn hg hα ⟨le_rfl, zero_le_one⟩

/-- Upper endpoint projection `u ↦ (g u).upper α` is continuous on `s` for `α ∈ [0, 1]`. -/
theorem continuousOn_upper_of_grContinuousOn {g : ℝ → FuzzyNumber} {s : Set ℝ}
    (hg : GrContinuousOn g s) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun u ↦ (g u).upper α) s := by
  simpa using continuousOn_hmf_of_grContinuousOn hg hα ⟨zero_le_one, le_rfl⟩

/-- Every constant fuzzy-number map is granular continuous on any set `s`. -/
theorem grContinuousOn_const {s : Set ℝ} (c : FuzzyNumber) :
    GrContinuousOn (fun _ ↦ c) s := by
  exact continuousOn_const

/-- Crisp embedding of a real function continuous on `s` is granular continuous on `s`. -/
theorem grContinuousOn_ofReal {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    GrContinuousOn (fun u ↦ FuzzyNumber.ofReal (f u)) s := by
  rw [grContinuousOn_iff]
  rw [Metric.continuousOn_iff] at hf
  intro u hu ε hε
  obtain ⟨δ, hδ, h⟩ := hf u hu ε hε
  refine ⟨δ, hδ, fun v hv hvu ↦ ?_⟩
  rw [FuzzyNumber.grDist_ofReal]
  simpa [Real.dist_eq] using h v hv (by simpa [Real.dist_eq] using hvu)

/-- Pointwise sum of two granular continuous functions on `s` is granular continuous on `s`. -/
theorem GrContinuousOn.add {g₁ g₂ : ℝ → FuzzyNumber} {s : Set ℝ}
    (hg₁ : GrContinuousOn g₁ s) (hg₂ : GrContinuousOn g₂ s) :
    GrContinuousOn (fun u ↦ g₁ u + g₂ u) s := by
  rw [grContinuousOn_iff]
  intro u hu ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := (grContinuousOn_iff g₁ s).mp hg₁ u hu (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := (grContinuousOn_iff g₂ s).mp hg₂ u hu (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hvu ↦ ?_⟩
  rw [lt_min_iff] at hvu
  calc (g₁ v + g₂ v).grDist (g₁ u + g₂ u)
      ≤ (g₁ v + g₂ v).grDist (g₁ u + g₂ v) + (g₁ u + g₂ v).grDist (g₁ u + g₂ u) :=
        FuzzyNumber.grDist_triangle _ _ _
    _ = (g₁ v).grDist (g₁ u) + (g₂ v).grDist (g₂ u) := by
        rw [FuzzyNumber.grDist_add_add_right, FuzzyNumber.grDist_add_add_left]
    _ < ε / 2 + ε / 2 := add_lt_add (h₁ v hv hvu.1) (h₂ v hv hvu.2)
    _ = ε := add_halves ε

private lemma grDist_smul_left_le_of_nonneg {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (a : FuzzyNumber) :
    (c • a).grDist (d • a) ≤ |c - d| * (|a.lower 0| + |a.upper 0|) := by
  refine FuzzyNumber.grDist_le_of_forall_hmf
    (mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))) ?_
  intro α _ μ hμ
  rw [FuzzyNumber.hmf_smul_of_nonneg hc, FuzzyNumber.hmf_smul_of_nonneg hd, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (a.abs_hmf_le α hμ) (abs_nonneg _)

/-- Pointwise scaling `u ↦ w u • g u` by a continuous nonnegative weight `w` on `s` preserves
granular continuity on `s`. -/
theorem GrContinuousOn.smul_nonneg {w : ℝ → ℝ} {g : ℝ → FuzzyNumber} {s : Set ℝ}
    (hw : ContinuousOn w s) (hw_nonneg : ∀ u ∈ s, 0 ≤ w u) (hg : GrContinuousOn g s) :
    GrContinuousOn (fun u ↦ w u • g u) s := by
  rw [grContinuousOn_iff]
  rw [Metric.continuousOn_iff] at hw
  intro u hu ε hε
  set B₁ : ℝ := |w u| + 1
  set B₂ : ℝ := |(g u).lower 0| + |(g u).upper 0| + 1
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    hw u hu (min 1 (ε / (2 * B₂))) (lt_min one_pos (div_pos hε (by positivity)))
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    (grContinuousOn_iff g s).mp hg u hu (ε / (2 * B₁)) (div_pos hε (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hvu ↦ ?_⟩
  rw [lt_min_iff] at hvu
  have hwv : |w v - w u| < 1 ∧ |w v - w u| < ε / (2 * B₂) := by
    simpa [Real.dist_eq, lt_min_iff] using h₁ v hv (by simpa [Real.dist_eq] using hvu.1)
  have hwv_le : w v ≤ B₁ := by
    have hsub : w v - w u ≤ |w v - w u| := le_abs_self _
    linarith [le_abs_self (w u), hwv.1]
  have hterm1 : (w v • g v).grDist (w v • g u) < ε / 2 := by
    rw [FuzzyNumber.grDist_smul_of_nonneg (hw_nonneg v hv)]
    calc w v * (g v).grDist (g u)
        ≤ B₁ * (g v).grDist (g u) :=
          mul_le_mul_of_nonneg_right hwv_le (FuzzyNumber.grDist_nonneg _ _)
      _ < B₁ * (ε / (2 * B₁)) := mul_lt_mul_of_pos_left (h₂ v hv hvu.2) hB₁
      _ = ε / 2 := by field_simp
  have hterm2 : (w v • g u).grDist (w u • g u) < ε / 2 := by
    calc (w v • g u).grDist (w u • g u)
        ≤ |w v - w u| * (|(g u).lower 0| + |(g u).upper 0|) :=
          grDist_smul_left_le_of_nonneg (hw_nonneg v hv) (hw_nonneg u hu) (g u)
      _ ≤ |w v - w u| * B₂ :=
          mul_le_mul_of_nonneg_left (by simp only [B₂]; linarith) (abs_nonneg _)
      _ < (ε / (2 * B₂)) * B₂ := mul_lt_mul_of_pos_right hwv.2 hB₂
      _ = ε / 2 := by field_simp
  calc (w v • g v).grDist (w u • g u)
      ≤ (w v • g v).grDist (w v • g u) + (w v • g u).grDist (w u • g u) :=
        FuzzyNumber.grDist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

/-- Finite pointwise sum of granular continuous functions on `s` is granular continuous on `s`. -/
theorem GrContinuousOn.finset_sum {ι : Type*} {s : Set ℝ} (t : Finset ι)
    {f : ι → ℝ → FuzzyNumber} (hf : ∀ i ∈ t, GrContinuousOn (f i) s) :
    GrContinuousOn (fun u ↦ ∑ i ∈ t, f i u) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using grContinuousOn_const 0
  | insert i t hi ih =>
    have h1 : GrContinuousOn (f i) s := hf i (Finset.mem_insert_self i t)
    have h2 : GrContinuousOn (fun u ↦ ∑ j ∈ t, f j u) s :=
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1.add h2

/-- Modulus of granular continuity of `g` on `[a, b]` at scale `δ`. -/
def grModulus (g : ℝ → FuzzyNumber) (a b δ : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ (g p.1).grDist (g p.2)) ''
    {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ |p.1 - p.2| ≤ δ})

/-- Definitional formula for `grModulus`. -/
theorem grModulus_def (g : ℝ → FuzzyNumber) (a b δ : ℝ) :
    grModulus g a b δ = sSup ((fun p : ℝ × ℝ ↦ (g p.1).grDist (g p.2)) ''
      {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ |p.1 - p.2| ≤ δ}) := by rfl

/-- Nonnegativity of `grModulus`. -/
theorem grModulus_nonneg (g : ℝ → FuzzyNumber) (a b δ : ℝ) : 0 ≤ grModulus g a b δ := by
  exact Real.sSup_nonneg <| by rintro y ⟨p, _, rfl⟩; exact FuzzyNumber.grDist_nonneg _ _

private lemma grModulus_image_bddAbove {g : ℝ → FuzzyNumber} {a b : ℝ}
    (hg : GrContinuousOn g (Set.Icc a b)) (δ : ℝ) :
    BddAbove ((fun p : ℝ × ℝ ↦ (g p.1).grDist (g p.2)) ''
      {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ |p.1 - p.2| ≤ δ}) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (g p.1).grDist (g p.2))
      (Set.Icc a b ×ˢ Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    rintro ⟨u₁, u₂⟩ hu ε hε
    obtain ⟨hu₁, hu₂⟩ := Set.mem_prod.mp hu
    obtain ⟨δ₁, hδ₁, h1⟩ := (grContinuousOn_iff g _).mp hg u₁ hu₁ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := (grContinuousOn_iff g _).mp hg u₂ hu₂ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨v₁, v₂⟩ hv hdist ↦ ?_⟩
    obtain ⟨hv₁, hv₂⟩ := Set.mem_prod.mp hv
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, lt_min_iff, lt_min_iff] at hdist
    have htri : |(g v₁).grDist (g v₂) - (g u₁).grDist (g u₂)| ≤
        (g v₁).grDist (g u₁) + (g v₂).grDist (g u₂) := by
      have t1 := (g v₁).grDist_triangle (g u₁) (g v₂)
      have t2 := (g u₁).grDist_triangle (g u₂) (g v₂)
      have t3 := (g u₁).grDist_triangle (g v₁) (g u₂)
      have t4 := (g v₁).grDist_triangle (g v₂) (g u₂)
      have c1 := (g v₁).grDist_comm (g u₁); have c2 := (g v₂).grDist_comm (g u₂)
      rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
    rw [Real.dist_eq, ← add_halves ε]
    exact lt_of_le_of_lt htri (add_lt_add (h1 v₁ hv₁ hdist.1.1) (h2 v₂ hv₂ hdist.2.2))
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hcont).bddAbove
  refine ⟨M, ?_⟩
  rintro y ⟨p, hp, rfl⟩; exact hM ⟨p, ⟨hp.1, hp.2.1⟩, rfl⟩

/-- Distance between `g u` and `g v` on `[a, b]` is bounded by `grModulus g a b δ` whenever
`|u - v| ≤ δ` and `g` is granular continuous on `[a, b]`. -/
theorem grDist_le_grModulus {g : ℝ → FuzzyNumber} {a b δ : ℝ}
    (hg : GrContinuousOn g (Set.Icc a b)) {u v : ℝ}
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : |u - v| ≤ δ) :
    (g u).grDist (g v) ≤ grModulus g a b δ := by
  exact le_csSup (grModulus_image_bddAbove hg δ) ⟨(u, v), ⟨hu, hv, huv⟩, rfl⟩

/-- The granular modulus of continuity of a `gr`-continuous map on `[a, b]` tends to `0`
as `δ → 0⁺`. -/
theorem tendsto_grModulus_zero_of_grContinuousOn {g : ℝ → FuzzyNumber} {a b : ℝ}
    (hg : GrContinuousOn g (Set.Icc a b)) :
    Filter.Tendsto (grModulus g a b) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hunif : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous ((grContinuousOn_def g _).mp hg)
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, h⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨δ₀, hδ₀, fun δ _ hδlt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hδlt ⊢
  rw [abs_of_nonneg (grModulus_nonneg g a b δ)]
  have hle : grModulus g a b δ ≤ ε / 2 := by
    refine Real.sSup_le ?_ (half_pos hε).le
    rintro y ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
    have hvu : dist u v < δ₀ := by
      rw [Real.dist_eq]; exact lt_of_le_of_lt huv (lt_of_le_of_lt (le_abs_self δ) hδlt)
    dsimp only; rw [← FuzzyNumber.dist_eq_grDist]; exact (h u hu v hv hvu).le
  linarith

/-! ### Granular differentiability -/

/-- Granular differentiability of `g : ℝ → FuzzyNumber` at `u` with derivative `g'`. -/
def HasGrDerivAt (g : ℝ → FuzzyNumber) (g' : FuzzyNumber) (u : ℝ) : Prop :=
  Filter.Tendsto (fun h : ℝ ↦ sSup ((fun p : ℝ × ℝ ↦
      |((g (u + h)).hmf p.1 p.2 - (g u).hmf p.1 p.2) / h - g'.hmf p.1 p.2|) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0)

/-- Definitional characterization of `HasGrDerivAt`. -/
theorem hasGrDerivAt_def (g : ℝ → FuzzyNumber) (g' : FuzzyNumber) (u : ℝ) :
    HasGrDerivAt g g' u ↔
      Filter.Tendsto (fun h : ℝ ↦ sSup ((fun p : ℝ × ℝ ↦
          |((g (u + h)).hmf p.1 p.2 - (g u).hmf p.1 p.2) / h - g'.hmf p.1 p.2|) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) :=
  by rfl

/-- Granular differentiability of `g : ℝ → FuzzyNumber` within a set `s` at `u`. -/
def HasGrDerivWithinAt (g : ℝ → FuzzyNumber) (g' : FuzzyNumber) (s : Set ℝ) (u : ℝ) : Prop :=
  Filter.Tendsto (fun h : ℝ ↦ sSup ((fun p : ℝ × ℝ ↦
      |((g (u + h)).hmf p.1 p.2 - (g u).hmf p.1 p.2) / h - g'.hmf p.1 p.2|) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)))
    (nhdsWithin 0 {h : ℝ | h ≠ 0 ∧ u + h ∈ s}) (nhds 0)

/-- Definitional characterization of `HasGrDerivWithinAt`. -/
theorem hasGrDerivWithinAt_def (g : ℝ → FuzzyNumber) (g' : FuzzyNumber) (s : Set ℝ) (u : ℝ) :
    HasGrDerivWithinAt g g' s u ↔
      Filter.Tendsto (fun h : ℝ ↦ sSup ((fun p : ℝ × ℝ ↦
          |((g (u + h)).hmf p.1 p.2 - (g u).hmf p.1 p.2) / h - g'.hmf p.1 p.2|) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)))
        (nhdsWithin 0 {h : ℝ | h ≠ 0 ∧ u + h ∈ s}) (nhds 0) :=
  by rfl

/-- `HasGrDerivAt` implies `HasGrDerivWithinAt` on any set `s`. -/
theorem HasGrDerivAt.hasGrDerivWithinAt {g : ℝ → FuzzyNumber} {g' : FuzzyNumber}
    {u : ℝ} (hg : HasGrDerivAt g g' u) (s : Set ℝ) : HasGrDerivWithinAt g g' s u := by
  exact hg.mono_left (nhdsWithin_mono 0 (fun _ hp ↦ hp.1))

private lemma grDerivQuot_bddAbove (g : ℝ → FuzzyNumber) (g' : FuzzyNumber) (u h : ℝ) :
    BddAbove ((fun p : ℝ × ℝ ↦
      |((g (u + h)).hmf p.1 p.2 - (g u).hmf p.1 p.2) / h - g'.hmf p.1 p.2|) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
  set M1 := |(g (u + h)).lower 0| + |(g (u + h)).upper 0|
  set M2 := |(g u).lower 0| + |(g u).upper 0|
  set M3 := |g'.lower 0| + |g'.upper 0|
  refine ⟨(M1 + M2) / |h| + M3, ?_⟩
  rintro y ⟨⟨α, μ⟩, ⟨_, hμ⟩, rfl⟩
  have hnum : |(g (u + h)).hmf α μ - (g u).hmf α μ| ≤ M1 + M2 :=
    le_trans (abs_sub _ _) (add_le_add ((g (u + h)).abs_hmf_le α hμ) ((g u).abs_hmf_le α hμ))
  calc |((g (u + h)).hmf α μ - (g u).hmf α μ) / h - g'.hmf α μ|
      ≤ |((g (u + h)).hmf α μ - (g u).hmf α μ) / h| + |g'.hmf α μ| := abs_sub _ _
    _ = |(g (u + h)).hmf α μ - (g u).hmf α μ| / |h| + |g'.hmf α μ| := by rw [abs_div]
    _ ≤ (M1 + M2) / |h| + M3 :=
        add_le_add (div_le_div_of_nonneg_right hnum (abs_nonneg h)) (g'.abs_hmf_le α hμ)

/-- Uniform convergence characterization of `HasGrDerivAt`. -/
theorem hasGrDerivAt_of_uniform_hmf_deriv {g : ℝ → FuzzyNumber} {g' : FuzzyNumber} {u : ℝ}
    (h : ∀ ε > 0, ∃ δ > 0, ∀ h' : ℝ, h' ≠ 0 → |h'| < δ →
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        |((g (u + h')).hmf α μ - (g u).hmf α μ) / h' - g'.hmf α μ| ≤ ε) :
    HasGrDerivAt g g' u := by
  rw [hasGrDerivAt_def, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := h (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun h' hh'mem hh'lt ↦ ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh'mem
  rw [Real.dist_eq, sub_zero] at hh'lt ⊢
  rw [abs_of_nonneg (Real.sSup_nonneg <| by rintro y ⟨p, _, rfl⟩; exact abs_nonneg _)]
  have hs_le : sSup ((fun p : ℝ × ℝ ↦
      |((g (u + h')).hmf p.1 p.2 - (g u).hmf p.1 p.2) / h' - g'.hmf p.1 p.2|) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ≤ ε / 2 := by
    refine Real.sSup_le ?_ (half_pos hε).le
    rintro y ⟨⟨α, μ⟩, ⟨hα, hμ⟩, rfl⟩; exact hbound h' hh'mem hh'lt α hα μ hμ
  linarith

/-- Equivalence between `HasGrDerivAt` and uniform convergence of HMF difference quotients
on `[0, 1]²`. -/
theorem hasGrDerivAt_iff (g : ℝ → FuzzyNumber) (g' : FuzzyNumber) (u : ℝ) :
    HasGrDerivAt g g' u ↔
      ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ →
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
          |((g (u + h)).hmf α μ - (g u).hmf α μ) / h - g'.hmf α μ| ≤ ε := by
  refine ⟨fun hg ε hε ↦ ?_, hasGrDerivAt_of_uniform_hmf_deriv⟩
  rw [hasGrDerivAt_def, Metric.tendsto_nhdsWithin_nhds] at hg
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ, hδ, fun h' hh'ne hh'lt α hα μ hμ ↦ ?_⟩
  have h1 := h (Set.mem_compl_singleton_iff.mpr hh'ne) (by simpa [Real.dist_eq] using hh'lt)
  rw [Real.dist_eq, sub_zero] at h1
  exact le_trans (le_csSup (grDerivQuot_bddAbove g g' u h') ⟨(α, μ), ⟨hα, hμ⟩, rfl⟩)
    (le_trans (le_abs_self _) h1.le)

/-- Pointwise HMF differentiability follows from granular differentiability. -/
theorem hasDerivAt_hmf_of_hasGrDerivAt {g : ℝ → FuzzyNumber} {g' : FuzzyNumber} {u : ℝ}
    (hg : HasGrDerivAt g g' u) {α μ : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ (g t).hmf α μ) (g'.hmf α μ) u := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (hasGrDerivAt_iff g g' u).mp hg (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun h' hh'mem hh'lt ↦ ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh'mem
  rw [Real.dist_eq, sub_zero] at hh'lt
  simpa [slope, smul_eq_mul, div_eq_inv_mul, Real.dist_eq] using
    lt_of_le_of_lt (h h' hh'mem hh'lt α hα μ hμ) (half_lt_self hε)

/-- Pointwise `HasDerivWithinAt` of `t ↦ (g t).hmf α μ` follows from `HasGrDerivWithinAt`. -/
theorem hasDerivWithinAt_hmf_of_hasGrDerivWithinAt {g : ℝ → FuzzyNumber} {g' : FuzzyNumber}
    {s : Set ℝ} {u : ℝ} (hg : HasGrDerivWithinAt g g' s u) {α μ : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ (g t).hmf α μ) (g'.hmf α μ) s u := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  rw [hasGrDerivWithinAt_def, Metric.tendsto_nhdsWithin_nhds] at hg
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hg ε hε
  refine ⟨δ, hδ, fun t ht htu ↦ ?_⟩
  rw [Set.mem_sdiff, Set.mem_singleton_iff] at ht
  set h' : ℝ := t - u
  have hh'mem : h' ∈ {h : ℝ | h ≠ 0 ∧ u + h ∈ s} :=
    ⟨sub_ne_zero.mpr ht.2, by simpa [h'] using ht.1⟩
  have h1 := h hh'mem (by simpa [h', Real.dist_eq] using htu)
  rw [Real.dist_eq, sub_zero] at h1
  have hle := le_csSup (grDerivQuot_bddAbove g g' u h') ⟨(α, μ), ⟨hα, hμ⟩, rfl⟩
  simpa [slope, h', smul_eq_mul, div_eq_inv_mul, Real.dist_eq] using
    lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) h1)

private lemma hasDerivAt_quadratic (c d u₀ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * u ^ 2 + d * u) (2 * c * u₀ + d) u₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε / (|c| + 1), div_pos hε (by positivity), fun h hhmem hhlt ↦ ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hhmem
  rw [Real.dist_eq, sub_zero] at hhlt; rw [Real.dist_eq]
  have hid : h⁻¹ • ((c * (u₀ + h) ^ 2 + d * (u₀ + h)) - (c * u₀ ^ 2 + d * u₀)) -
      (2 * c * u₀ + d) = c * h := by rw [smul_eq_mul]; field_simp; ring
  rw [hid, abs_mul]
  rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hcpos
  · rw [hc0.symm, zero_mul]; exact hε
  · have hlt1 : |c| * |h| < |c| * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left hhlt hcpos
    have hle2 : |c| * (ε / (|c| + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg c]
    exact lt_of_lt_of_le hlt1 hle2

/-- On `[0, 1/2]`, the clamped triangular family `u ↦ triangular 0 (2 * u^2) u` has
pointwise HMF derivative `2 * α + (1 - α) * μ` at `u = 1/2`. -/
theorem hasDerivWithinAt_counterexample_hmf {α μ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun u : ℝ ↦
        (FuzzyNumber.triangular 0 (2 * (max 0 (min u (1 / 2))) ^ 2) (max 0 (min u (1 / 2)))
          (by positivity)
          (by nlinarith [le_max_left (0 : ℝ) (min u (1 / 2)),
            max_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (min_le_right u (1 / 2))])).hmf α μ)
      (2 * α + (1 - α) * μ) (Set.Icc 0 (1 / 2)) (1 / 2) := by
  have hquad : HasDerivAt (fun u : ℝ ↦ (2 * α) * u ^ 2 + ((1 - α) * μ) * u)
      (2 * α + (1 - α) * μ) (1 / 2) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      hasDerivAt_quadratic (2 * α) ((1 - α) * μ) (1 / 2)
  refine hquad.hasDerivWithinAt.congr ?_ ?_
  · intro u hu
    have hclamp : max 0 (min u (1 / 2)) = u := by rw [min_eq_left hu.2, max_eq_right hu.1]
    rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ hα, hclamp]; ring
  · have hclamp : max 0 (min (1 / 2 : ℝ) (1 / 2)) = 1 / 2 := by norm_num
    rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ hα, hclamp]; ring

/-- Nestedness counterexample for granular differentiation: for `g(u) = (0, 2u^2, u)` clamped
to `u ∈ [0, 1/2]`, the pointwise HMF derivative at `u = 1/2` is `2 * α + (1 - α) * μ`, whose
`0`-cut `[0, 1]` and `1`-cut `[2, 2]` violate `upper_anti`, so no `g' : FuzzyNumber` exists. -/
theorem not_exists_fuzzyNumber_deriv_counterexample :
    ¬ ∃ g' : FuzzyNumber, HasGrDerivWithinAt
      (fun u : ℝ ↦
        FuzzyNumber.triangular 0 (2 * (max 0 (min u (1 / 2))) ^ 2) (max 0 (min u (1 / 2)))
          (by positivity)
          (by nlinarith [le_max_left (0 : ℝ) (min u (1 / 2)),
            max_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (min_le_right u (1 / 2))]))
      g' (Set.Icc 0 (1 / 2)) (1 / 2) := by
  rintro ⟨g', hg'⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hud : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) (1 / 2)) (1 / 2) :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) ⟨by norm_num, le_rfl⟩
  have heq0 : g'.hmf 0 1 = 2 * (0 : ℝ) + (1 - 0) * 1 :=
    hud.eq_deriv _ (hasDerivWithinAt_hmf_of_hasGrDerivWithinAt hg' h0 h1)
      (hasDerivWithinAt_counterexample_hmf h0)
  have heq1 : g'.hmf 1 1 = 2 * (1 : ℝ) + (1 - 1) * 1 :=
    hud.eq_deriv _ (hasDerivWithinAt_hmf_of_hasGrDerivWithinAt hg' h1 h1)
      (hasDerivWithinAt_counterexample_hmf h1)
  rw [FuzzyNumber.hmf_one_right] at heq0 heq1
  have hanti : g'.upper 1 ≤ g'.upper 0 := g'.upper_anti h0 h1 zero_le_one
  linarith

/-- Two-sided granular non-differentiability witness for the clamped triangular family at
`1 / 2`. -/
theorem not_exists_fuzzyNumber_derivAt_counterexample :
    ¬ ∃ g' : FuzzyNumber, HasGrDerivAt
      (fun u : ℝ ↦
        FuzzyNumber.triangular 0 (2 * (max 0 (min u (1 / 2))) ^ 2) (max 0 (min u (1 / 2)))
          (by positivity)
          (by nlinarith [le_max_left (0 : ℝ) (min u (1 / 2)),
            max_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (min_le_right u (1 / 2))]))
      g' (1 / 2) :=
  fun ⟨g', hg'⟩ ↦ not_exists_fuzzyNumber_deriv_counterexample ⟨g', hg'.hasGrDerivWithinAt _⟩

/-! ### Granular integration on intervals -/

/-- Granular integrability of `g : ℝ → FuzzyNumber` on `[a, b]`: for every `α ∈ [0, 1]`, both
endpoint functions `u ↦ (g u).lower α` and `u ↦ (g u).upper α` are interval integrable. -/
def GrIntegrableOn (g : ℝ → FuzzyNumber) (a b : ℝ) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1,
    IntervalIntegrable (fun u ↦ (g u).lower α) MeasureTheory.volume a b ∧
    IntervalIntegrable (fun u ↦ (g u).upper α) MeasureTheory.volume a b

/-- Definitional characterization of `GrIntegrableOn`. -/
theorem grIntegrableOn_def (g : ℝ → FuzzyNumber) (a b : ℝ) :
    GrIntegrableOn g a b ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        IntervalIntegrable (fun u ↦ (g u).lower α) MeasureTheory.volume a b ∧
        IntervalIntegrable (fun u ↦ (g u).upper α) MeasureTheory.volume a b := by rfl

/-- Every `gr`-continuous function on `[a, b]` (`a ≤ b`) is granular integrable on `[a, b]`. -/
theorem GrContinuousOn.grIntegrableOn {g : ℝ → FuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hg : GrContinuousOn g (Set.Icc a b)) : GrIntegrableOn g a b := by
  intro α hα
  exact ⟨(continuousOn_lower_of_grContinuousOn hg hα).intervalIntegrable_of_Icc hab,
    (continuousOn_upper_of_grContinuousOn hg hα).intervalIntegrable_of_Icc hab⟩

private lemma grIntegral_endpoint_cont {g : ℝ → FuzzyNumber} {a b : ℝ} (hab : a ≤ b)
    (hg : GrIntegrableOn g a b) (f : FuzzyNumber → ℝ → ℝ)
    (hf_int : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun u ↦ f (g u) α) MeasureTheory.volume a b)
    (hf_bound : ∀ (c : FuzzyNumber) (α : ℝ), |f c α| ≤ |c.lower 0| + |c.upper 0|)
    {α₀ : ℝ} {s : Set ℝ}
    (htend : ∀ u : ℝ, Filter.Tendsto (fun α ↦ f (g u) (max 0 (min α 1)))
      (nhdsWithin α₀ s) (nhds (f (g u) (max 0 (min α₀ 1))))) :
    ContinuousWithinAt (fun α ↦ ∫ u in a..b, f (g u) (max 0 (min α 1))) s α₀ := by
  have hbound : IntervalIntegrable (fun u ↦ |(g u).lower 0| + |(g u).upper 0|)
      MeasureTheory.volume a b :=
    (hg 0 ⟨le_rfl, zero_le_one⟩).1.norm.add (hg 0 ⟨le_rfl, zero_le_one⟩).2.norm
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ |(g u).lower 0| + |(g u).upper 0|) ?_ ?_ hbound ?_
  · refine Filter.Eventually.of_forall (fun α ↦ ?_)
    rw [Set.uIoc_of_le hab]; exact (hf_int _ (clamp_mem_Icc α)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun α ↦ Filter.Eventually.of_forall
      (fun u _ ↦ hf_bound (g u) (max 0 (min α 1))))
  · exact Filter.Eventually.of_forall (fun u _ ↦ htend u)

private lemma tendsto_clamp_left {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioc (0 : ℝ) 1) :
    Filter.Tendsto (fun α : ℝ ↦ max 0 (min α 1)) (nhdsWithin α₀ (Set.Iic α₀))
      (nhdsWithin α₀ (Set.Iic α₀)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa [clamp_eq_self ⟨hα₀.1.le, hα₀.2⟩] using
      (continuous_clamp.tendsto α₀).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with α hα
    exact max_le hα₀.1.le (le_trans (min_le_left α 1) hα)

private lemma tendsto_clamp_right_zero :
    Filter.Tendsto (fun α : ℝ ↦ max 0 (min α 1)) (nhdsWithin (0 : ℝ) (Set.Ici 0))
      (nhdsWithin (0 : ℝ) (Set.Ici 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using (continuous_clamp.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact Filter.Eventually.of_forall (fun α ↦ le_max_left 0 _)

/-- Granular integral of `g : ℝ → FuzzyNumber` on `[a, b]` (returning `0` when `b < a` or `g` is
not granular integrable on `[a, b]`). -/
def grIntegral (g : ℝ → FuzzyNumber) (a b : ℝ) : FuzzyNumber :=
  @dite FuzzyNumber (a ≤ b ∧ GrIntegrableOn g a b) (Classical.propDecidable _)
    (fun h ↦
      { lower := fun α ↦ ∫ u in a..b, (g u).lower (max 0 (min α 1))
        upper := fun α ↦ ∫ u in a..b, (g u).upper (max 0 (min α 1))
        lower_mono := fun α hα β hβ hαβ ↦ by
          dsimp only; rw [clamp_eq_self hα, clamp_eq_self hβ]
          exact intervalIntegral.integral_mono_on h.1 (h.2 α hα).1 (h.2 β hβ).1
            (fun u _ ↦ (g u).lower_mono hα hβ hαβ)
        upper_anti := fun α hα β hβ hαβ ↦ by
          dsimp only; rw [clamp_eq_self hα, clamp_eq_self hβ]
          exact intervalIntegral.integral_mono_on h.1 (h.2 β hβ).2 (h.2 α hα).2
            (fun u _ ↦ (g u).upper_anti hα hβ hαβ)
        lower_le_upper := fun α hα ↦ by
          rw [clamp_eq_self hα]
          exact intervalIntegral.integral_mono_on h.1 (h.2 α hα).1 (h.2 α hα).2
            (fun u _ ↦ (g u).lower_le_upper α hα)
        lower_leftCont := fun α hα ↦ by
          refine grIntegral_endpoint_cont h.1 h.2 FuzzyNumber.lower (fun β hβ ↦ (h.2 β hβ).1)
            FuzzyNumber.abs_lower_le (fun u ↦ ?_)
          rw [clamp_eq_self ⟨hα.1.le, hα.2⟩]
          exact Filter.Tendsto.comp ((g u).lower_leftCont α hα) (tendsto_clamp_left hα)
        upper_leftCont := fun α hα ↦ by
          refine grIntegral_endpoint_cont h.1 h.2 FuzzyNumber.upper (fun β hβ ↦ (h.2 β hβ).2)
            FuzzyNumber.abs_upper_le (fun u ↦ ?_)
          rw [clamp_eq_self ⟨hα.1.le, hα.2⟩]
          exact Filter.Tendsto.comp ((g u).upper_leftCont α hα) (tendsto_clamp_left hα)
        lower_rightCont_zero := by
          refine grIntegral_endpoint_cont h.1 h.2 FuzzyNumber.lower (fun β hβ ↦ (h.2 β hβ).1)
            FuzzyNumber.abs_lower_le (fun u ↦ ?_)
          have h0 : max (0 : ℝ) (min 0 1) = 0 := by norm_num
          rw [h0]; exact Filter.Tendsto.comp (g u).lower_rightCont_zero tendsto_clamp_right_zero
        upper_rightCont_zero := by
          refine grIntegral_endpoint_cont h.1 h.2 FuzzyNumber.upper (fun β hβ ↦ (h.2 β hβ).2)
            FuzzyNumber.abs_upper_le (fun u ↦ ?_)
          have h0 : max (0 : ℝ) (min 0 1) = 0 := by norm_num
          rw [h0]; exact Filter.Tendsto.comp (g u).upper_rightCont_zero tendsto_clamp_right_zero
        lower_clamp := fun α ↦ by rw [clamp_eq_self (clamp_mem_Icc α)]
        upper_clamp := fun α ↦ by rw [clamp_eq_self (clamp_mem_Icc α)] })
    (fun _ ↦ 0)

@[simp] theorem grIntegral_lower_of_mem_Icc {g : ℝ → FuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hg : GrIntegrableOn g a b) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (grIntegral g a b).lower α = ∫ u in a..b, (g u).lower α := by
  have h : (grIntegral g a b).lower α = ∫ u in a..b, (g u).lower (max 0 (min α 1)) := by
    rw [grIntegral]
    split_ifs with h'
    · rfl
    · exact absurd ⟨hab, hg⟩ h'
  simpa [clamp_eq_self hα] using h

@[simp] theorem grIntegral_upper_of_mem_Icc {g : ℝ → FuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hg : GrIntegrableOn g a b) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (grIntegral g a b).upper α = ∫ u in a..b, (g u).upper α := by
  have h : (grIntegral g a b).upper α = ∫ u in a..b, (g u).upper (max 0 (min α 1)) := by
    rw [grIntegral]
    split_ifs with h'
    · rfl
    · exact absurd ⟨hab, hg⟩ h'
  simpa [clamp_eq_self hα] using h

/-- HMF commutation with granular integration: for `α ∈ [0, 1]` and `μ ∈ ℝ` (in particular for
`(α, μ) ∈ [0, 1]²`), `(grIntegral g a b).hmf α μ = ∫ u in a..b, (g u).hmf α μ`. -/
theorem grIntegral_hmf {g : ℝ → FuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hg : GrIntegrableOn g a b) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    (grIntegral g a b).hmf α μ = ∫ u in a..b, (g u).hmf α μ := by
  rw [FuzzyNumber.hmf_def, grIntegral_lower_of_mem_Icc hab hg hα,
    grIntegral_upper_of_mem_Icc hab hg hα]
  have hlo := (hg α hα).1; have hhi := (hg α hα).2
  rw [← intervalIntegral.integral_sub hhi hlo, ← intervalIntegral.integral_mul_const μ,
    ← intervalIntegral.integral_add hlo ((hhi.sub hlo).mul_const μ)]
  simp only [FuzzyNumber.hmf_def]

/-- Granular integral of a crisp real function agrees with `ofReal` of its Lebesgue integral. -/
theorem grIntegral_ofReal (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    grIntegral (fun u ↦ FuzzyNumber.ofReal (f u)) a b =
      FuzzyNumber.ofReal (∫ u in a..b, f u) := by
  have hg : GrIntegrableOn (fun u ↦ FuzzyNumber.ofReal (f u)) a b := fun _ _ ↦ by
    simp only [FuzzyNumber.ofReal_lower, FuzzyNumber.ofReal_upper]; exact ⟨hf, hf⟩
  refine FuzzyNumber.ext_Icc (fun α hα ↦ ?_) (fun α hα ↦ ?_)
  · rw [grIntegral_lower_of_mem_Icc hab hg hα]; simp
  · rw [grIntegral_upper_of_mem_Icc hab hg hα]; simp

/-- Additivity of the granular integral. -/
theorem grIntegral_add {g₁ g₂ : ℝ → FuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hg₁ : GrIntegrableOn g₁ a b) (hg₂ : GrIntegrableOn g₂ a b) :
    grIntegral (fun u ↦ g₁ u + g₂ u) a b = grIntegral g₁ a b + grIntegral g₂ a b := by
  have hg : GrIntegrableOn (fun u ↦ g₁ u + g₂ u) a b := fun α hα ↦ by
    simpa [FuzzyNumber.add_lower, FuzzyNumber.add_upper] using
      ⟨(hg₁ α hα).1.add (hg₂ α hα).1, (hg₁ α hα).2.add (hg₂ α hα).2⟩
  refine FuzzyNumber.ext_Icc (fun α hα ↦ ?_) (fun α hα ↦ ?_)
  · rw [grIntegral_lower_of_mem_Icc hab hg hα, FuzzyNumber.add_lower,
      grIntegral_lower_of_mem_Icc hab hg₁ hα, grIntegral_lower_of_mem_Icc hab hg₂ hα]
    exact intervalIntegral.integral_add (hg₁ α hα).1 (hg₂ α hα).1
  · rw [grIntegral_upper_of_mem_Icc hab hg hα, FuzzyNumber.add_upper,
      grIntegral_upper_of_mem_Icc hab hg₁ hα, grIntegral_upper_of_mem_Icc hab hg₂ hα]
    exact intervalIntegral.integral_add (hg₁ α hα).2 (hg₂ α hα).2

/-- Homogeneity of the granular integral under nonnegative real scalars. -/
theorem grIntegral_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {g : ℝ → FuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hg : GrIntegrableOn g a b) :
    grIntegral (fun u ↦ c • g u) a b = c • grIntegral g a b := by
  have hgc : GrIntegrableOn (fun u ↦ c • g u) a b := fun α hα ↦ by
    simpa [FuzzyNumber.smul_lower_of_nonneg hc, FuzzyNumber.smul_upper_of_nonneg hc] using
      ⟨(hg α hα).1.const_mul c, (hg α hα).2.const_mul c⟩
  refine FuzzyNumber.ext_Icc (fun α hα ↦ ?_) (fun α hα ↦ ?_)
  · rw [grIntegral_lower_of_mem_Icc hab hgc hα, FuzzyNumber.smul_lower_of_nonneg hc,
      grIntegral_lower_of_mem_Icc hab hg hα]
    simp [FuzzyNumber.smul_lower_of_nonneg hc, intervalIntegral.integral_const_mul]
  · rw [grIntegral_upper_of_mem_Icc hab hgc hα, FuzzyNumber.smul_upper_of_nonneg hc,
      grIntegral_upper_of_mem_Icc hab hg hα]
    simp [FuzzyNumber.smul_upper_of_nonneg hc, intervalIntegral.integral_const_mul]

private lemma intervalIntegrable_hmf {g : ℝ → FuzzyNumber} {a b : ℝ}
    (hg : GrIntegrableOn g a b) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μ : ℝ) :
    IntervalIntegrable (fun u ↦ (g u).hmf α μ) MeasureTheory.volume a b := by
  simpa only [FuzzyNumber.hmf_def] using
    (hg α hα).1.add (((hg α hα).2.sub (hg α hα).1).mul_const μ)

private lemma grDist_grIntegral_le_of_bound {g₁ g₂ : ℝ → FuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hg₁ : GrIntegrableOn g₁ a b) (hg₂ : GrIntegrableOn g₂ a b)
    {φ : ℝ → ℝ} (hφ_int : IntervalIntegrable φ MeasureTheory.volume a b)
    (hφ_nonneg : 0 ≤ ∫ u in a..b, φ u)
    (hφ : ∀ u ∈ Set.Icc a b, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      |(g₁ u).hmf α μ - (g₂ u).hmf α μ| ≤ φ u) :
    (grIntegral g₁ a b).grDist (grIntegral g₂ a b) ≤ ∫ u in a..b, φ u := by
  refine FuzzyNumber.grDist_le_of_forall_hmf hφ_nonneg ?_
  intro α hα μ hμ
  rw [grIntegral_hmf hab hg₁ hα μ, grIntegral_hmf hab hg₂ hα μ]
  have hint1 := intervalIntegrable_hmf hg₁ hα μ; have hint2 := intervalIntegrable_hmf hg₂ hα μ
  rw [← intervalIntegral.integral_sub hint1 hint2]
  exact le_trans (intervalIntegral.abs_integral_le_integral_abs hab)
    (intervalIntegral.integral_mono_on hab (hint1.sub hint2).abs hφ_int
      (fun u hu ↦ hφ u hu α hα μ hμ))

/-- Granular distance estimate between granular integrals on `[a, b]`: if
`(g₁ u).grDist (g₂ u) ≤ M` on `[a, b]`, then
`(grIntegral g₁ a b).grDist (grIntegral g₂ a b) ≤ M * (b - a)`. -/
theorem grDist_grIntegral_le {g₁ g₂ : ℝ → FuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hg₁ : GrIntegrableOn g₁ a b) (hg₂ : GrIntegrableOn g₂ a b)
    {M : ℝ} (hM : ∀ u ∈ Set.Icc a b, (g₁ u).grDist (g₂ u) ≤ M) :
    (grIntegral g₁ a b).grDist (grIntegral g₂ a b) ≤ M * (b - a) := by
  have hint_eq : (∫ _ in a..b, M) = M * (b - a) := by simp [smul_eq_mul, mul_comm]
  have hM0 : 0 ≤ ∫ _ in a..b, M := by
    rw [hint_eq]
    rcases eq_or_lt_of_le hab with rfl | _
    · simp
    · exact mul_nonneg
        (le_trans (FuzzyNumber.grDist_nonneg _ _) (hM a ⟨le_rfl, hab⟩)) (sub_nonneg.mpr hab)
  rw [← hint_eq]
  exact grDist_grIntegral_le_of_bound hab hg₁ hg₂ intervalIntegrable_const hM0
    (fun u hu _ hα _ hμ ↦ le_trans ((g₁ u).abs_hmf_sub_le_grDist (g₂ u) hα hμ) (hM u hu))

/-- Integral bound on the granular distance between two granular integrals. -/
theorem grDist_grIntegral_le_integral {g₁ g₂ : ℝ → FuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hg₁ : GrIntegrableOn g₁ a b) (hg₂ : GrIntegrableOn g₂ a b)
    (hint : IntervalIntegrable (fun u ↦ (g₁ u).grDist (g₂ u)) MeasureTheory.volume a b) :
    (grIntegral g₁ a b).grDist (grIntegral g₂ a b) ≤ ∫ u in a..b, (g₁ u).grDist (g₂ u) :=
  grDist_grIntegral_le_of_bound hab hg₁ hg₂ hint
    (intervalIntegral.integral_nonneg hab (fun _ _ ↦ FuzzyNumber.grDist_nonneg _ _))
    (fun u _ _ hα _ hμ ↦ (g₁ u).abs_hmf_sub_le_grDist (g₂ u) hα hμ)

/-- Weighted granular distance estimate on `[a, b]` for nonnegative weight `w : ℝ → ℝ`. -/
theorem grDist_grIntegral_weighted_le {w : ℝ → ℝ} {g₁ g₂ : ℝ → FuzzyNumber} {a b : ℝ}
    (hab : a ≤ b) (hw : ∀ u ∈ Set.Icc a b, 0 ≤ w u)
    (hw_int : IntervalIntegrable w MeasureTheory.volume a b)
    (hg₁ : GrIntegrableOn (fun u ↦ w u • g₁ u) a b)
    (hg₂ : GrIntegrableOn (fun u ↦ w u • g₂ u) a b)
    {M : ℝ} (hM : ∀ u ∈ Set.Icc a b, (g₁ u).grDist (g₂ u) ≤ M) :
    (grIntegral (fun u ↦ w u • g₁ u) a b).grDist (grIntegral (fun u ↦ w u • g₂ u) a b) ≤
      M * ∫ u in a..b, w u := by
  have hint_eq : (∫ u in a..b, w u * M) = M * ∫ u in a..b, w u := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
  have hnonneg : 0 ≤ ∫ u in a..b, w u * M :=
    intervalIntegral.integral_nonneg hab
      (fun u hu ↦ mul_nonneg (hw u hu) (le_trans (FuzzyNumber.grDist_nonneg _ _) (hM u hu)))
  rw [← hint_eq]
  refine grDist_grIntegral_le_of_bound hab hg₁ hg₂ (hw_int.mul_const M) hnonneg
    (fun u hu α hα μ hμ ↦ ?_)
  rw [FuzzyNumber.hmf_smul_of_nonneg (hw u hu), FuzzyNumber.hmf_smul_of_nonneg (hw u hu),
    ← mul_sub, abs_mul, abs_of_nonneg (hw u hu)]
  exact mul_le_mul_of_nonneg_left
    (le_trans ((g₁ u).abs_hmf_sub_le_grDist (g₂ u) hα hμ) (hM u hu)) (hw u hu)

end

end NumericalAnalysis
