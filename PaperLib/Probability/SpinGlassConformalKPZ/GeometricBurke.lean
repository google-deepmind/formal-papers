module

public import PaperLib.Probability.SpinGlassConformalKPZ.TASEPCornerGrowth
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Shifted-Geometric Last-Passage Shape and Discrete Burke Stationarity

Foundations under standard Lean axioms for directed last-passage percolation on
$\mathbb{N}_{\ge 1}^2$ with independent identically distributed shifted-geometric vertex weights
$W_{m, n} \sim \mathrm{Geom}(1 - \varepsilon) + 1$, covering the Johansson–Seppäläinen shape
function, finite-grid distribution transfer, one-row exact expectation, discrete Burke corner-flip
stationarity, and non-asymptotic exponential upper-tail bounds above the macroscopic shape
(Seppäläinen, *Markov Process. Related Fields* 4 (1998), 1–26; Johansson, *Comm. Math. Phys.* 209
(2000), no. 2, 437–476).

## Main declarations

- `geometricLPPShape`, `geometricLPPShape_ge_add_one`, `geometricLPPShape_pos`,
  `geometricLPPShape_ge_one_div`, `geometricLPPShape_continuousOn`,
  `tendsto_geometricLPPShape_zero_right`.
- `IsIIDGeometricLPPWeights`, `canonicalGeometricLPPWeights`, `isIIDGeometricLPPWeights_infinitePi`,
  `exists_isIIDGeometricLPPWeights`, `finGridGeometricWeights`, `directedLastPassageTime_congr_box`,
  `IsIIDGeometricLPPWeights.measure_directedLastPassageTime_mem`,
  `IsIIDGeometricLPPWeights.measureReal_directedLastPassageTime_mem`,
  `IsIIDGeometricLPPWeights.integral_directedLastPassageTime_one_left`.
- `geometricBurkeFlip`, `geometricBurkeFlip_involutive`, `measurePreserving_geometricBurkeFlip`,
  `exists_exp_upper_bound_prob_finGridGeometricWeights_ge_shape_add`,
  `IsIIDGeometricLPPWeights.exists_exp_upper_bound_prob_ge_shape_add`.

## References

* Kai-Chun Chen, I-Hsiang Wang, *On the Information Velocity over a Tandem of Erasure Channels*,
  arXiv:2604.13588 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Johansson–Seppäläinen Macroscopic Shape Function -/

/-- Macroscopic Johansson–Seppäläinen shape function
$\mu(\varepsilon, \gamma) = \frac{1 + 2\sqrt{\varepsilon \gamma} + \gamma}{1 - \varepsilon}$
for shifted-geometric directed last-passage percolation on $\varepsilon \in [0, 1)$,
$\gamma \ge 0$. -/
noncomputable def geometricLPPShape (ε γ : ℝ) : ℝ := (1 + 2 * Real.sqrt (ε * γ) + γ) / (1 - ε)

lemma geometricLPPShape_def (ε γ : ℝ) :
    geometricLPPShape ε γ = (1 + 2 * Real.sqrt (ε * γ) + γ) / (1 - ε) := by rfl

@[simp] lemma geometricLPPShape_zero_right (ε : ℝ) : geometricLPPShape ε 0 = 1 / (1 - ε) := by
  simp [geometricLPPShape_def]

@[simp] lemma geometricLPPShape_zero_left (γ : ℝ) : geometricLPPShape 0 γ = 1 + γ := by
  simp [geometricLPPShape_def]

/-- Deterministic path-length lower bound $\mu(\varepsilon, \gamma) \ge 1 + \gamma$ on
$\varepsilon \in [0, 1)$, $\gamma \ge 0$. -/
theorem geometricLPPShape_ge_add_one {ε γ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hγ : 0 ≤ γ) :
    1 + γ ≤ geometricLPPShape ε γ := by
  rw [geometricLPPShape_def, le_div_iff₀ (by linarith)]; nlinarith [Real.sqrt_nonneg (ε * γ)]

/-- Strict positivity of `geometricLPPShape ε γ` on $\varepsilon \in [0, 1)$, $\gamma \ge 0$. -/
theorem geometricLPPShape_pos {ε γ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hγ : 0 ≤ γ) :
    0 < geometricLPPShape ε γ :=
  (by linarith : 0 < 1 + γ).trans_le (geometricLPPShape_ge_add_one hε0 hε1 hγ)

/-- Monotone lower bound $\mu(\varepsilon, \gamma) \ge (1 - \varepsilon)^{-1}$ for
$\varepsilon < 1$ and $\gamma \ge 0$. -/
theorem geometricLPPShape_ge_one_div {ε γ : ℝ} (hε1 : ε < 1) (hγ : 0 ≤ γ) :
    1 / (1 - ε) ≤ geometricLPPShape ε γ :=
  (geometricLPPShape_def ε γ).symm ▸
    div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (ε * γ)]) (by linarith)

/-- Joint continuity of `geometricLPPShape` on $\{(\varepsilon, \gamma) : \varepsilon < 1\}$. -/
theorem geometricLPPShape_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ ↦ geometricLPPShape p.1 p.2) {p | p.1 < 1} :=
  (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 1 + 2 * Real.sqrt (p.1 * p.2) + p.2).continuousOn.div
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 1 - p.1).continuousOn
    fun _ hp ↦ sub_ne_zero.mpr hp.ne'

/-- Right-continuity $\mu(\varepsilon, \gamma) \to (1 - \varepsilon)^{-1}$ as $\gamma \to 0^+$
for every $\varepsilon < 1$. -/
theorem tendsto_geometricLPPShape_zero_right {ε : ℝ} (hε1 : ε < 1) :
    Tendsto (geometricLPPShape ε) (𝓝[>] 0) (𝓝 (1 / (1 - ε))) := by
  have hopen : IsOpen {p : ℝ × ℝ | p.1 < 1} := isOpen_lt continuous_fst continuous_const
  have hcont := geometricLPPShape_continuousOn.continuousAt (x := (ε, 0)) (hopen.mem_nhds hε1)
  have h1 : ContinuousAt (geometricLPPShape ε) 0 :=
    hcont.comp (by fun_prop : Continuous fun γ : ℝ ↦ (ε, γ)).continuousAt
  simpa only [geometricLPPShape_zero_right] using tendsto_nhdsWithin_of_tendsto_nhds h1.tendsto

/-! ### 2. Shifted-Geometric Weight Arrays and Finite-Grid Distribution Bridge -/

/-- Predicate asserting that $W : \Omega \to \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ is an array
of independent identically distributed shifted-geometric vertex weights on $\mathbb{N}_{\ge 1}^2$,
where each $W_{m, n}$ ($m, n \ge 1$) has the law of $G + 1$ for $G \sim \mathrm{Geom}(p)$. -/
def IsIIDGeometricLPPWeights {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : unitInterval) (W : Ω → ℕ → ℕ → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    HasLaw (fun ω ↦ W ω m n) ((geometricMeasure p).map (fun r : ℕ ↦ (r : ℝ) + 1)) μ) ∧
  iIndepFun (fun q : ℕ × ℕ ↦ fun ω ↦ W ω (q.1 + 1) (q.2 + 1)) μ

lemma isIIDGeometricLPPWeights_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : unitInterval) (W : Ω → ℕ → ℕ → ℝ) :
    IsIIDGeometricLPPWeights μ p W ↔ IsProbabilityMeasure μ ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        HasLaw (fun ω ↦ W ω m n) ((geometricMeasure p).map (fun r : ℕ ↦ (r : ℝ) + 1)) μ) ∧
      iIndepFun (fun q : ℕ × ℕ ↦ fun ω ↦ W ω (q.1 + 1) (q.2 + 1)) μ := by rfl

/-- Deterministic zero weights never satisfy `IsIIDGeometricLPPWeights`. -/
lemma not_isIIDGeometricLPPWeights_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : unitInterval) : ¬ IsIIDGeometricLPPWeights μ p (fun _ _ _ ↦ 0) := by
  rintro ⟨hprob, hlaw, -⟩; have _ : IsProbabilityMeasure μ := hprob
  have hm : Measurable (fun r : ℕ ↦ (r : ℝ) + 1) := Measurable.of_discrete
  have hmeas := (hlaw 1 1 le_rfl le_rfl).measure_eq (p := (1 ≤ ·)) measurableSet_Ici
  rw [show ({ω : Ω | (1 : ℝ) ≤ 0} : Set Ω) = ∅ by ext; simp, measure_empty,
    show ({x : ℝ | 1 ≤ x} : Set ℝ) = Set.Ici 1 from rfl, Measure.map_apply hm measurableSet_Ici,
    show (fun r : ℕ ↦ (r : ℝ) + 1) ⁻¹' Set.Ici (1 : ℝ) = Set.univ by ext; simp,
    measure_univ] at hmeas
  exact zero_ne_one hmeas

/-- Almost-sure lower bound $W_{m, n} \ge 1$ on $\mathbb{N}_{\ge 1}^2$. -/
lemma IsIIDGeometricLPPWeights.ae_one_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : unitInterval} {W : Ω → ℕ → ℕ → ℝ} (hW : IsIIDGeometricLPPWeights μ p W) :
    ∀ᵐ ω ∂μ, ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 1 ≤ W ω m n := by
  have _ : IsProbabilityMeasure μ := hW.1
  have hm_shift : Measurable (fun r : ℕ ↦ (r : ℝ) + 1) := Measurable.of_discrete
  rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro n
  by_cases hmn : 1 ≤ m ∧ 1 ≤ n
  · have hnull : μ {ω | ¬ (1 ≤ W ω m n)} = 0 := by
      rw [show {ω | ¬ (1 ≤ W ω m n)} = {ω | W ω m n < 1} by ext; simp,
        (hW.2.1 m n hmn.1 hmn.2).measure_eq (p := (· < 1)) measurableSet_Iio,
        show ({x : ℝ | x < 1} : Set ℝ) = Set.Iio 1 from rfl,
        Measure.map_apply hm_shift measurableSet_Iio,
        show (fun r : ℕ ↦ (r : ℝ) + 1) ⁻¹' Set.Iio (1 : ℝ) = ∅ by ext; simp, measure_empty]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω _ _ using not_not.mp hω
  · exact Filter.Eventually.of_forall fun _ hm hn ↦ (hmn ⟨hm, hn⟩).elim

/-- Canonical shifted-geometric weight array on $(\mathbb{N} \times \mathbb{N}) \to \mathbb{N}$. -/
def canonicalGeometricLPPWeights (ω : ℕ × ℕ → ℕ) (m n : ℕ) : ℝ :=
  if 1 ≤ m ∧ 1 ≤ n then (ω (m - 1, n - 1) : ℝ) + 1 else 0

lemma canonicalGeometricLPPWeights_def (ω : ℕ × ℕ → ℕ) (m n : ℕ) :
    canonicalGeometricLPPWeights ω m n =
      if 1 ≤ m ∧ 1 ≤ n then (ω (m - 1, n - 1) : ℝ) + 1 else 0 := by rfl

@[simp] lemma canonicalGeometricLPPWeights_of_ge_one (ω : ℕ × ℕ → ℕ) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) : canonicalGeometricLPPWeights ω m n = (ω (m - 1, n - 1) : ℝ) + 1 :=
  by simp [canonicalGeometricLPPWeights_def, hm, hn]

@[simp] lemma canonicalGeometricLPPWeights_zero_left (ω : ℕ × ℕ → ℕ) (n : ℕ) :
    canonicalGeometricLPPWeights ω 0 n = 0 := by simp [canonicalGeometricLPPWeights_def]

@[simp] lemma canonicalGeometricLPPWeights_zero_right (ω : ℕ × ℕ → ℕ) (m : ℕ) :
    canonicalGeometricLPPWeights ω m 0 = 0 := by simp [canonicalGeometricLPPWeights_def]

lemma canonicalGeometricLPPWeights_nonneg (ω : ℕ × ℕ → ℕ) (m n : ℕ) :
    0 ≤ canonicalGeometricLPPWeights ω m n := by
  rw [canonicalGeometricLPPWeights_def]; split_ifs <;> positivity

lemma measurable_canonicalGeometricLPPWeights (m n : ℕ) :
    Measurable (fun ω : ℕ × ℕ → ℕ ↦ canonicalGeometricLPPWeights ω m n) := by
  by_cases h : 1 ≤ m ∧ 1 ≤ n
  · rw [show (fun ω : ℕ × ℕ → ℕ ↦ canonicalGeometricLPPWeights ω m n) =
        (fun r : ℕ ↦ (r : ℝ) + 1) ∘ (fun ω : ℕ × ℕ → ℕ ↦ ω (m - 1, n - 1)) by ext; simp [h.1, h.2]]
    exact (Measurable.of_discrete : Measurable fun r : ℕ ↦ (r : ℝ) + 1).comp
      (measurable_pi_apply (m - 1, n - 1))
  · rw [show (fun ω : ℕ × ℕ → ℕ ↦ canonicalGeometricLPPWeights ω m n) = fun _ ↦ 0 by
        ext; rw [canonicalGeometricLPPWeights_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]]
    exact measurable_const

/-- The Kolmogorov infinite product `Measure.infinitePi (fun _ : ℕ × ℕ ↦ geometricMeasure p)`
equipped with `canonicalGeometricLPPWeights` satisfies `IsIIDGeometricLPPWeights`. -/
theorem isIIDGeometricLPPWeights_infinitePi (p : unitInterval) :
    IsIIDGeometricLPPWeights (Measure.infinitePi fun _ : ℕ × ℕ ↦ geometricMeasure p) p
      canonicalGeometricLPPWeights := by
  have hm_shift : Measurable (fun r : ℕ ↦ (r : ℝ) + 1) := Measurable.of_discrete
  refine ⟨inferInstance, fun m n hm hn ↦ ?_, ?_⟩
  · rw [show (fun ω : ℕ × ℕ → ℕ ↦ canonicalGeometricLPPWeights ω m n) =
        (fun r : ℕ ↦ (r : ℝ) + 1) ∘ (fun ω : ℕ × ℕ → ℕ ↦ ω (m - 1, n - 1)) by ext; simp [hm, hn]]
    exact (hasLaw_map hm_shift.aemeasurable).comp ((measurePreserving_eval_infinitePi
      (fun _ : ℕ × ℕ ↦ geometricMeasure p) (m - 1, n - 1)).hasLaw)
  · rw [show (fun q : ℕ × ℕ ↦ fun ω : ℕ × ℕ → ℕ ↦
        canonicalGeometricLPPWeights ω (q.1 + 1) (q.2 + 1)) =
        fun q ω ↦ ((ω q : ℝ) + 1) by ext; simp]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ × ℕ ↦ geometricMeasure p)).comp (fun _ r ↦ (r : ℝ) + 1) (fun _ ↦ hm_shift)

/-- Existence of a probability space realizing `IsIIDGeometricLPPWeights` for all $p \in [0, 1]$. -/
theorem exists_isIIDGeometricLPPWeights (p : unitInterval) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (W : Ω → ℕ → ℕ → ℝ),
      @IsIIDGeometricLPPWeights Ω mΩ μ p W :=
  ⟨ℕ × ℕ → ℕ, inferInstance, Measure.infinitePi fun _ : ℕ × ℕ ↦ geometricMeasure p,
    canonicalGeometricLPPWeights, isIIDGeometricLPPWeights_infinitePi p⟩

/-- Shifted-geometric vertex weight array on $\mathbb{N}^2$ induced by a finite discrete grid
$g : \mathrm{Fin}\, M \times \mathrm{Fin}\, N \to \mathbb{N}$ via truncated-subtraction indexing
$(m - 1, n - 1)$; on $\{1, \dots, M\} \times \{1, \dots, N\}$ this assigns $g(m - 1, n - 1) + 1$
(values on the axes $m = 0$ or $n = 0$ are unused by `directedLastPassageTime`). -/
def finGridGeometricWeights {M N : ℕ} (g : Fin M × Fin N → ℕ) (m n : ℕ) : ℝ :=
  if hm : m - 1 < M then if hn : n - 1 < N then (g (⟨m - 1, hm⟩, ⟨n - 1, hn⟩) : ℝ) + 1 else 0 else 0

lemma finGridGeometricWeights_def {M N : ℕ} (g : Fin M × Fin N → ℕ) (m n : ℕ) :
    finGridGeometricWeights g m n = if hm : m - 1 < M then
      if hn : n - 1 < N then (g (⟨m - 1, hm⟩, ⟨n - 1, hn⟩) : ℝ) + 1 else 0 else 0 := by rfl

@[simp] lemma finGridGeometricWeights_of_lt {M N : ℕ} (g : Fin M × Fin N → ℕ) {m n : ℕ}
    (hm : m - 1 < M) (hn : n - 1 < N) :
    finGridGeometricWeights g m n = (g (⟨m - 1, hm⟩, ⟨n - 1, hn⟩) : ℝ) + 1 := by
  simp [finGridGeometricWeights_def, hm, hn]

@[simp] lemma finGridGeometricWeights_of_ge_left {M N : ℕ} (g : Fin M × Fin N → ℕ) {m n : ℕ}
    (hm : M ≤ m - 1) : finGridGeometricWeights g m n = 0 := by
  simp [finGridGeometricWeights_def, not_lt.mpr hm]

@[simp] lemma finGridGeometricWeights_of_ge_right {M N : ℕ} (g : Fin M × Fin N → ℕ) {m n : ℕ}
    (hn : N ≤ n - 1) : finGridGeometricWeights g m n = 0 := by
  simp [finGridGeometricWeights_def, not_lt.mpr hn]

lemma finGridGeometricWeights_nonneg {M N : ℕ} (g : Fin M × Fin N → ℕ) (m n : ℕ) :
    0 ≤ finGridGeometricWeights g m n := by
  rw [finGridGeometricWeights_def]; split_ifs <;> positivity

/-- Box-localized congruence for `directedLastPassageTime`: `directedLastPassageTime W M N`
depends only on vertex weights inside $\{1, \dots, M\} \times \{1, \dots, N\}$. -/
theorem directedLastPassageTime_congr_box {W₁ W₂ : ℕ → ℕ → ℝ} :
    ∀ M N : ℕ, (∀ m n : ℕ, 1 ≤ m → m ≤ M → 1 ≤ n → n ≤ N → W₁ m n = W₂ m n) →
      directedLastPassageTime W₁ M N = directedLastPassageTime W₂ M N
  | 0, _, _ | _ + 1, 0, _ => by simp
  | 1, 1, h => by simp [h 1 1 le_rfl le_rfl le_rfl le_rfl]
  | 1, n + 2, h => by
      simp only [directedLastPassageTime_one_succ, h 1 (n + 2) le_rfl le_rfl (by omega) le_rfl,
        directedLastPassageTime_congr_box 1 (n + 1) fun i j hi1 him hj1 _ ↦
          h i j hi1 him hj1 (by omega)]
  | m + 2, 1, h => by
      simp only [directedLastPassageTime_succ_one, h (m + 2) 1 (by omega) le_rfl le_rfl le_rfl,
        directedLastPassageTime_congr_box (m + 1) 1 fun i j hi1 _ hj1 hjn ↦
          h i j hi1 (by omega) hj1 hjn]
  | m + 2, n + 2, h => by
      simp only [directedLastPassageTime_succ_succ,
        h (m + 2) (n + 2) (by omega) le_rfl (by omega) le_rfl,
        directedLastPassageTime_congr_box (m + 1) (n + 2) fun i j hi1 _ hj1 hjn ↦
          h i j hi1 (by omega) hj1 hjn,
        directedLastPassageTime_congr_box (m + 2) (n + 1) fun i j hi1 him hj1 _ ↦
          h i j hi1 him hj1 (by omega)]

private def realGridLPP (M N : ℕ) (x : Fin M × Fin N → ℝ) : ℝ :=
  directedLastPassageTime (fun m n ↦
    if hm : m - 1 < M then if hn : n - 1 < N then x (⟨m - 1, hm⟩, ⟨n - 1, hn⟩) else 0 else 0) M N

private lemma measurable_realGridLPP (M N : ℕ) : Measurable (realGridLPP M N) := by
  refine measurable_directedLastPassageTime (fun m n _ _ ↦ ?_) M N
  by_cases hm : m - 1 < M <;> by_cases hn : n - 1 < N
  · simp only [hm, hn, ↓reduceDIte]
    exact measurable_pi_apply ((⟨m - 1, hm⟩ : Fin M), (⟨n - 1, hn⟩ : Fin N))
  all_goals simp only [hm, hn, ↓reduceDIte]; exact measurable_const

/-- Finite-grid distribution transfer (`ℝ≥0∞`-valued measure) for `IsIIDGeometricLPPWeights`. -/
theorem IsIIDGeometricLPPWeights.measure_directedLastPassageTime_mem
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : unitInterval}
    {W : Ω → ℕ → ℕ → ℝ} (hW : IsIIDGeometricLPPWeights μ p W)
    (M N : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    μ {ω | directedLastPassageTime (W ω) M N ∈ S} =
      (Measure.pi fun _ : Fin M × Fin N ↦ geometricMeasure p)
        {g | directedLastPassageTime (finGridGeometricWeights g) M N ∈ S} := by
  have _ : IsProbabilityMeasure μ := hW.1
  have hm_shift : Measurable (fun r : ℕ ↦ (r : ℝ) + 1) := Measurable.of_discrete
  let ν : Measure ℝ := (geometricMeasure p).map (fun r : ℕ ↦ (r : ℝ) + 1)
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm_shift.aemeasurable).mpr inferInstance
  let φ : Ω → Fin M × Fin N → ℝ := fun ω q ↦ W ω (q.1.val + 1) (q.2.val + 1)
  have hinj : Function.Injective (fun q : Fin M × Fin N ↦ (q.1.val, q.2.val)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
  have hφ_law : HasLaw φ (Measure.pi fun _ : Fin M × Fin N ↦ ν) μ :=
    (hW.2.2.precomp hinj).hasLaw_pi fun q ↦
      hW.2.1 (q.1.val + 1) (q.2.val + 1) (Nat.succ_pos _) (Nat.succ_pos _)
  let ψ : (Fin M × Fin N → ℕ) → (Fin M × Fin N → ℝ) := fun g q ↦ (g q : ℝ) + 1
  have hm_ψ : Measurable ψ := Measurable.of_eval fun q ↦ hm_shift.comp (measurable_pi_apply q)
  have hmap_ψ : (Measure.pi fun _ : Fin M × Fin N ↦ geometricMeasure p).map ψ =
      Measure.pi fun _ : Fin M × Fin N ↦ ν := by
    symm; refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hm_ψ (MeasurableSet.univ_pi hs),
      show ψ ⁻¹' Set.univ.pi s = Set.univ.pi fun q ↦ (fun r : ℕ ↦ (r : ℝ) + 1) ⁻¹' s q by
        ext; simp [ψ], Measure.pi_pi]
    exact Finset.prod_congr rfl fun q _ ↦ (Measure.map_apply hm_shift (hs q)).symm
  let T : Set (Fin M × Fin N → ℝ) := realGridLPP M N ⁻¹' S
  have hT : MeasurableSet T := measurable_realGridLPP M N hS
  have hpre_W : {ω | directedLastPassageTime (W ω) M N ∈ S} = {ω | φ ω ∈ T} := by
    ext ω; suffices directedLastPassageTime (W ω) M N = realGridLPP M N (φ ω) by simp [T, this]
    refine directedLastPassageTime_congr_box M N fun m n _ hmM _ hnN ↦ ?_
    have hm' : m - 1 < M := (by omega); have hn' : n - 1 < N := (by omega)
    simp only [φ, hm', hn', ↓reduceDIte]; congr 1 <;> omega
  have hpre_g : {g | directedLastPassageTime (finGridGeometricWeights g) M N ∈ S} = ψ ⁻¹' T := by
    ext g; suffices directedLastPassageTime (finGridGeometricWeights g) M N = realGridLPP M N (ψ g)
      by simp [T, this]
    refine directedLastPassageTime_congr_box M N fun m n _ hmM _ hnN ↦ ?_
    have hm' : m - 1 < M := (by omega); have hn' : n - 1 < N := (by omega)
    simp [ψ, hm', hn']
  rw [hpre_W, hφ_law.measure_eq (p := (· ∈ T)) hT, show {x | x ∈ T} = T from rfl, ← hmap_ψ,
    Measure.map_apply hm_ψ hT, hpre_g]

/-- Finite-grid distribution transfer (`ℝ`-valued probability) for `IsIIDGeometricLPPWeights`. -/
theorem IsIIDGeometricLPPWeights.measureReal_directedLastPassageTime_mem
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : unitInterval}
    {W : Ω → ℕ → ℕ → ℝ} (hW : IsIIDGeometricLPPWeights μ p W)
    (M N : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    μ.real {ω | directedLastPassageTime (W ω) M N ∈ S} =
      (Measure.pi fun _ : Fin M × Fin N ↦ geometricMeasure p).real
        {g | directedLastPassageTime (finGridGeometricWeights g) M N ∈ S} := by
  simp only [Measure.real, hW.measure_directedLastPassageTime_mem M N hS]

/-- One-row exact expectation identity: $\mathbb{E}[L(1, k)] = \frac{k}{1 - \varepsilon} =
k\,\mu(\varepsilon, 0)$ for failure parameter $\varepsilon \in [0, 1)$. -/
theorem IsIIDGeometricLPPWeights.integral_directedLastPassageTime_one_left
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hW : IsIIDGeometricLPPWeights μ ⟨1 - ε, by linarith, by linarith⟩ W) (k : ℕ) :
    (∫ ω, directedLastPassageTime (W ω) 1 k ∂μ) = (k : ℝ) * geometricLPPShape ε 0 := by
  have _ : IsProbabilityMeasure μ := hW.1
  let p : unitInterval := ⟨1 - ε, by linarith, by linarith⟩
  have hp_pos : 0 < (p : ℝ) := by dsimp [p]; linarith
  have hm_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hm_shift : Measurable (fun r : ℕ ↦ (r : ℝ) + 1) := Measurable.of_discrete
  have hmean_cast : (∫ r : ℕ, (r : ℝ) ∂geometricMeasure p) = (1 - (p : ℝ)) / (p : ℝ) := by
    have h := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p)
    rwa [integral_map (f := fun x : ℝ ↦ x) hm_cast.aemeasurable aestronglyMeasurable_id] at h
  have hint_shift : Integrable id ((geometricMeasure p).map (fun r : ℕ ↦ (r : ℝ) + 1)) :=
    (integrable_map_measure aestronglyMeasurable_id hm_shift.aemeasurable).mpr
      (TauCeti.Probability.integrable_cast_geometricMeasure.add (integrable_const 1))
  have hw : ∀ j : ℕ, 1 ≤ j → Integrable (fun ω ↦ W ω 1 j) μ ∧
      (∫ ω, W ω 1 j ∂μ) = 1 / (1 - ε) := fun j hj ↦ by
    have hX := hW.2.1 1 j le_rfl hj; refine ⟨hX.integrable hint_shift, ?_⟩
    rw [hX.integral_eq,
      integral_map (f := fun x : ℝ ↦ x) hm_shift.aemeasurable aestronglyMeasurable_id,
      integral_add TauCeti.Probability.integrable_cast_geometricMeasure (integrable_const 1),
      hmean_cast, integral_const, probReal_univ, one_smul]
    dsimp [p]; field_simp [hp_pos.ne']; ring
  suffices h : Integrable (fun ω ↦ directedLastPassageTime (W ω) 1 k) μ ∧
      (∫ ω, directedLastPassageTime (W ω) 1 k ∂μ) = (k : ℝ) * (1 / (1 - ε)) by
    rw [geometricLPPShape_zero_right, h.2]
  induction k with
  | zero => simp
  | succ n ih =>
      rcases n with _ | n
      · simpa [directedLastPassageTime_one_one] using hw 1 le_rfl
      · have hw2 := hw (n + 2) (by omega); simp_rw [directedLastPassageTime_one_succ]
        exact ⟨ih.1.add hw2.1, by rw [integral_add ih.1 hw2.1, ih.2, hw2.2]; push_cast; ring⟩

/-! ### 3. Discrete Burke Corner-Flip Stationarity and Exponential Upper-Tail Bound -/

/-- Discrete Burke corner-flip involution
$(u, v, w) \mapsto ((u - v) + w,\ (v - u) + w,\ \min(u, v))$ on $\mathbb{N}^3$. -/
def geometricBurkeFlip (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((x.1 - x.2.1) + x.2.2, (x.2.1 - x.1) + x.2.2, min x.1 x.2.1)

lemma geometricBurkeFlip_def (x : ℕ × ℕ × ℕ) :
    geometricBurkeFlip x = ((x.1 - x.2.1) + x.2.2, (x.2.1 - x.1) + x.2.2, min x.1 x.2.1) := by rfl

@[simp] lemma geometricBurkeFlip_fst (x : ℕ × ℕ × ℕ) :
    (geometricBurkeFlip x).1 = (x.1 - x.2.1) + x.2.2 := by rfl

@[simp] lemma geometricBurkeFlip_snd_fst (x : ℕ × ℕ × ℕ) :
    (geometricBurkeFlip x).2.1 = (x.2.1 - x.1) + x.2.2 := by rfl

@[simp] lemma geometricBurkeFlip_snd_snd (x : ℕ × ℕ × ℕ) :
    (geometricBurkeFlip x).2.2 = min x.1 x.2.1 := by rfl

/-- `geometricBurkeFlip` is an exact involution on $\mathbb{N}^3$. -/
@[simp] theorem geometricBurkeFlip_involutive (x : ℕ × ℕ × ℕ) :
    geometricBurkeFlip (geometricBurkeFlip x) = x := by
  rcases x with ⟨u, v, w⟩; ext <;> simp <;> omega

/-- Single-cell discrete Burke stationarity: when $p_a, p_b, p \in (0, 1]$ satisfy
$(1 - p_a)(1 - p_b) = 1 - p$, `geometricBurkeFlip` preserves
$\mathrm{Geom}(p_a) \otimes \mathrm{Geom}(p_b) \otimes \mathrm{Geom}(p)$ on $\mathbb{N}^3$. -/
theorem measurePreserving_geometricBurkeFlip {pa pb p : unitInterval}
    (hpa : pa ≠ 0) (hpb : pb ≠ 0) (hp : p ≠ 0)
    (hab : (1 - (pa : ℝ)) * (1 - (pb : ℝ)) = 1 - (p : ℝ)) :
    MeasurePreserving geometricBurkeFlip
      ((geometricMeasure pa).prod ((geometricMeasure pb).prod (geometricMeasure p)))
      ((geometricMeasure pa).prod ((geometricMeasure pb).prod (geometricMeasure p))) := by
  let ν := (geometricMeasure pa).prod ((geometricMeasure pb).prod (geometricMeasure p))
  have hm : Measurable geometricBurkeFlip := Measurable.of_discrete
  refine ⟨hm, Measure.ext_of_singleton fun y ↦ ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.singleton y)]
  have hpre : geometricBurkeFlip ⁻¹' {y} = {geometricBurkeFlip y} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, geometricBurkeFlip_involutive],
      fun h ↦ by rw [h, geometricBurkeFlip_involutive]⟩
  have hsing : ∀ z : ℕ × ℕ × ℕ, ν {z} = ENNReal.ofReal (((1 - (pa : ℝ)) ^ z.1 * (pa : ℝ)) *
      (((1 - (pb : ℝ)) ^ z.2.1 * (pb : ℝ)) * ((1 - (p : ℝ)) ^ z.2.2 * (p : ℝ)))) := by
    rintro ⟨u, v, w⟩
    rw [show ({(u, v, w)} : Set (ℕ × ℕ × ℕ)) =
        ({u} : Set ℕ) ×ˢ (({v} : Set ℕ) ×ˢ ({w} : Set ℕ)) by ext ⟨_, _, _⟩; simp [Prod.ext_iff],
      Measure.prod_prod, Measure.prod_prod, geometricMeasure_singleton hpa u,
      geometricMeasure_singleton hpb v, geometricMeasure_singleton hp w,
      ← ENNReal.ofReal_mul (geometricMeasure_nonneg pb v),
      ← ENNReal.ofReal_mul (geometricMeasure_nonneg pa u)]
  rw [hpre, hsing (geometricBurkeFlip y), hsing y]
  rcases y with ⟨u, v, w⟩; simp only [geometricBurkeFlip_def]; congr 1
  rcases le_total v u with hvu | huv
  · rw [Nat.sub_eq_zero_of_le hvu, zero_add, min_eq_right hvu, ← hab]
    conv_rhs => rw [← Nat.sub_add_cancel hvu]
    simp only [pow_add, mul_pow]; ring
  · rw [Nat.sub_eq_zero_of_le huv, zero_add, min_eq_left huv, ← hab]
    conv_rhs => rw [← Nat.sub_add_cancel huv]
    simp only [pow_add, mul_pow]; ring

private def geomBurkeRowOut : ∀ N : ℕ, ℕ × (Fin N → ℕ) × (Fin N → ℕ) → Fin N → ℕ
  | 0, (_, v, _) => v
  | N + 1, (u, v, w) =>
      Fin.cons ((v 0 - u) + w 0) (geomBurkeRowOut N ((u - v 0) + w 0, Fin.tail v, Fin.tail w))

private def geomBurkeTop :
    ∀ M N : ℕ, (Fin M → ℕ) × (Fin N → ℕ) × (Fin M → Fin N → ℕ) → Fin N → ℕ
  | 0, _, (_, v0, _) => v0
  | M + 1, N, (u0, v0, g) =>
      geomBurkeTop M N (Fin.tail u0, geomBurkeRowOut N (u0 0, v0, g 0), Fin.tail g)

private lemma measurePreserving_rowRearr {α β γ δ ε : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace ε]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ) (μe : Measure ε)
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μb] [IsProbabilityMeasure μc]
    [IsProbabilityMeasure μd] [IsProbabilityMeasure μe] :
    MeasurePreserving (fun x : α × (β × γ) × (δ × ε) ↦
        ((x.1, x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2)))
      (μa.prod ((μb.prod μc).prod (μd.prod μe)))
      ((μa.prod (μb.prod μd)).prod (μc.prod μe)) := by
  have sinner := (measurePreserving_prodAssoc μb μd (μc.prod μe)).symm.comp
    (((MeasurePreserving.id μb).prod (measurePreserving_prodAssoc μd μc μe)).comp
      (((MeasurePreserving.id μb).prod ((Measure.measurePreserving_swap (μ := μc) (ν := μd)).prod
        (MeasurePreserving.id μe))).comp (((MeasurePreserving.id μb).prod
          (measurePreserving_prodAssoc μc μd μe).symm).comp
          (measurePreserving_prodAssoc μb μc (μd.prod μe)))))
  exact ((measurePreserving_prodAssoc μa (μb.prod μd) (μc.prod μe)).symm.comp
    ((MeasurePreserving.id μa).prod sinner)).congr (by fun_prop)
    (Filter.Eventually.of_forall fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl)

private lemma measurePreserving_geomBurkeRowOut {pa pb p : unitInterval}
    (hpa : pa ≠ 0) (hpb : pb ≠ 0) (hp : p ≠ 0)
    (hab : (1 - (pa : ℝ)) * (1 - (pb : ℝ)) = 1 - (p : ℝ)) (N : ℕ) :
    MeasurePreserving (geomBurkeRowOut N)
      ((geometricMeasure pa).prod
        ((Measure.pi fun _ : Fin N ↦ geometricMeasure pb).prod
          (Measure.pi fun _ : Fin N ↦ geometricMeasure p)))
      (Measure.pi fun _ : Fin N ↦ geometricMeasure pb) := by
  induction N with
  | zero => exact measurePreserving_fst.comp measurePreserving_snd
  | succ N ih =>
      let μa := geometricMeasure pa; let μb := geometricMeasure pb; let μp := geometricMeasure p
      let μVb := Measure.pi fun _ : Fin N ↦ μb; let μVp := Measure.pi fun _ : Fin N ↦ μp
      let eb := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℕ) 0
      let ep := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℕ) 0
      have heb : MeasurePreserving eb (Measure.pi fun _ : Fin (N + 1) ↦ μb) (μb.prod μVb) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μb) 0
      have hep : MeasurePreserving ep (Measure.pi fun _ : Fin (N + 1) ↦ μp) (μp.prod μVp) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μp) 0
      have hcell : MeasurePreserving
          (fun z : ℕ × ℕ × ℕ ↦ ((z.2.1 - z.1) + z.2.2, (z.1 - z.2.1) + z.2.2))
          (μa.prod (μb.prod μp)) (μb.prod μa) :=
        (((Measure.measurePreserving_swap (μ := μa) (ν := μb)).comp
          ((MeasurePreserving.id μa).prod measurePreserving_fst)).comp
          (measurePreserving_geometricBurkeFlip hpa hpb hp hab)).congr Measurable.of_discrete
          (Filter.Eventually.of_forall fun ⟨_, _, _⟩ ↦ rfl)
      have hcomp := (heb.symm eb).comp (((MeasurePreserving.id μb).prod ih).comp
        ((measurePreserving_prodAssoc μb μa (μVb.prod μVp)).comp
          ((hcell.prod (MeasurePreserving.id (μVb.prod μVp))).comp
            ((measurePreserving_rowRearr μa μb μVb μp μVp).comp
              ((MeasurePreserving.id μa).prod (heb.prod hep))))))
      refine hcomp.congr Measurable.of_discrete (Filter.Eventually.of_forall fun ⟨u, v, w⟩ ↦ ?_)
      have hebs : ∀ (a : ℕ) (f : Fin N → ℕ), eb.symm (a, f) = Fin.cons a f := fun _ _ ↦ by
        ext c; cases c using Fin.cases <;> rfl
      have heb0 : eb v = (v 0, Fin.tail v) := rfl
      have hep0 : ep w = (w 0, Fin.tail w) := rfl
      dsimp only [geomBurkeRowOut, Function.comp_apply, Prod.map_apply, id_eq]
      rw [heb0, hep0, hebs]; rfl

private lemma measurePreserving_gridStepRearr {α β γ δ ε : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace ε]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ) (μe : Measure ε)
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μb] [IsProbabilityMeasure μc]
    [IsProbabilityMeasure μd] [IsProbabilityMeasure μe] :
    MeasurePreserving (fun x : (α × β) × γ × (δ × ε) ↦
        (x.1.2, (x.1.1, x.2.1, x.2.2.1), x.2.2.2))
      ((μa.prod μb).prod (μc.prod (μd.prod μe)))
      (μb.prod ((μa.prod (μc.prod μd)).prod μe)) :=
  (((MeasurePreserving.id μb).prod (measurePreserving_prodAssoc μa (μc.prod μd) μe).symm).comp
    (((MeasurePreserving.id μb).prod
        ((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μd μe).symm)).comp
      ((measurePreserving_prodAssoc μb μa (μc.prod (μd.prod μe))).comp
        ((Measure.measurePreserving_swap (μ := μa) (ν := μb)).prod
          (MeasurePreserving.id (μc.prod (μd.prod μe))))))).congr (by fun_prop)
    (Filter.Eventually.of_forall fun ⟨⟨_, _⟩, _, ⟨_, _⟩⟩ ↦ rfl)

private lemma measurePreserving_geomBurkeTop {pa pb p : unitInterval}
    (hpa : pa ≠ 0) (hpb : pb ≠ 0) (hp : p ≠ 0)
    (hab : (1 - (pa : ℝ)) * (1 - (pb : ℝ)) = 1 - (p : ℝ)) (M N : ℕ) :
    MeasurePreserving (geomBurkeTop M N)
      ((Measure.pi fun _ : Fin M ↦ geometricMeasure pa).prod
        ((Measure.pi fun _ : Fin N ↦ geometricMeasure pb).prod
          (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin N ↦ geometricMeasure p)))
      (Measure.pi fun _ : Fin N ↦ geometricMeasure pb) := by
  induction M with
  | zero => exact measurePreserving_fst.comp measurePreserving_snd
  | succ M ih =>
      let μa := geometricMeasure pa; let μU := Measure.pi fun _ : Fin M ↦ μa
      let μV := Measure.pi fun _ : Fin N ↦ geometricMeasure pb
      let μR := Measure.pi fun _ : Fin N ↦ geometricMeasure p
      let μG := Measure.pi fun _ : Fin M ↦ μR
      have heu : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℕ) 0)
          (Measure.pi fun _ : Fin (M + 1) ↦ μa) (μa.prod μU) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ μa) 0
      have heg : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Fin N → ℕ) 0)
          (Measure.pi fun _ : Fin (M + 1) ↦ μR) (μR.prod μG) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ μR) 0
      exact (ih.comp (((MeasurePreserving.id μU).prod
        ((measurePreserving_geomBurkeRowOut hpa hpb hp hab N).prod
          (MeasurePreserving.id μG))).comp
        ((measurePreserving_gridStepRearr μa μU μV μR μG).comp
          (heu.prod ((MeasurePreserving.id μV).prod heg))))).congr Measurable.of_discrete
        (Filter.Eventually.of_forall fun ⟨_, _, _⟩ ↦ rfl)

private def geomStatLPP (I J : ℕ → ℝ) (W : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => ∑ c ∈ range n, J c
  | m + 1, 0 => ∑ r ∈ range (m + 1), I r
  | m + 1, n + 1 => max (geomStatLPP I J W m (n + 1)) (geomStatLPP I J W (m + 1) n) + W m n

private lemma geomStatLPP_zero_left (I J : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (n : ℕ) :
    geomStatLPP I J W 0 n = ∑ c ∈ range n, J c := by simp [geomStatLPP]

private lemma geomStatLPP_zero_right (I J : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (m : ℕ) :
    geomStatLPP I J W m 0 = ∑ r ∈ range m, I r := by cases m <;> simp [geomStatLPP]

private lemma geomStatLPP_succ_succ (I J : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (m n : ℕ) :
    geomStatLPP I J W (m + 1) (n + 1) =
      max (geomStatLPP I J W m (n + 1)) (geomStatLPP I J W (m + 1) n) + W m n := by
  simp [geomStatLPP]

private lemma directedLastPassageTime_le_geomStatLPP {I J : ℕ → ℝ} (W : ℕ → ℕ → ℝ)
    (hI : ∀ r, 0 ≤ I r) (hJ : ∀ c, 0 ≤ J c) :
    ∀ M N : ℕ, directedLastPassageTime (fun m n ↦ W (m - 1) (n - 1)) M N ≤ geomStatLPP I J W M N
  | 0, _ => by
      rw [directedLastPassageTime_zero_left, geomStatLPP_zero_left]; exact sum_nonneg fun c _ ↦ hJ c
  | _ + 1, 0 => by
      rw [directedLastPassageTime_zero_right, geomStatLPP_zero_right]
      exact sum_nonneg fun r _ ↦ hI r
  | 1, 1 => by
      simp only [directedLastPassageTime_one_one, Nat.sub_self, geomStatLPP_succ_succ,
        geomStatLPP_zero_left, geomStatLPP_zero_right, zero_add, range_one, sum_singleton]
      linarith [hJ 0, le_max_left (J 0) (I 0)]
  | 1, n + 2 => by
      rw [directedLastPassageTime_one_succ, geomStatLPP_succ_succ, Nat.sub_self,
        show n + 2 - 1 = n + 1 by omega, zero_add]
      linarith [directedLastPassageTime_le_geomStatLPP W hI hJ 1 (n + 1),
        le_max_right (geomStatLPP I J W 0 (n + 2)) (geomStatLPP I J W 1 (n + 1))]
  | m + 2, 1 => by
      rw [directedLastPassageTime_succ_one, geomStatLPP_succ_succ,
        show m + 2 - 1 = m + 1 by omega, Nat.sub_self, zero_add]
      linarith [directedLastPassageTime_le_geomStatLPP W hI hJ (m + 1) 1,
        le_max_left (geomStatLPP I J W (m + 1) 1) (geomStatLPP I J W (m + 2) 0)]
  | m + 2, n + 2 => by
      rw [directedLastPassageTime_succ_succ, geomStatLPP_succ_succ,
        show m + 2 - 1 = m + 1 by omega, show n + 2 - 1 = n + 1 by omega]
      linarith [max_le_max (directedLastPassageTime_le_geomStatLPP W hI hJ (m + 1) (n + 2))
        (directedLastPassageTime_le_geomStatLPP W hI hJ (m + 2) (n + 1))]

private def natVecWeight {K : ℕ} (x : Fin K → ℕ) (i : ℕ) : ℝ :=
  if h : i < K then (x ⟨i, h⟩ : ℝ) + 1 else 0

private def natMatWeight {M N : ℕ} (g : Fin M → Fin N → ℕ) (r c : ℕ) : ℝ :=
  if hr : r < M then if hc : c < N then (g ⟨r, hr⟩ ⟨c, hc⟩ : ℝ) + 1 else 0 else 0

private lemma natVecWeight_nonneg {K : ℕ} (x : Fin K → ℕ) (i : ℕ) : 0 ≤ natVecWeight x i := by
  dsimp only [natVecWeight]; split_ifs <;> positivity

private lemma natVecWeight_tail {K : ℕ} (x : Fin (K + 1) → ℕ) (i : ℕ) :
    natVecWeight (Fin.tail x) i = natVecWeight x (i + 1) := by
  dsimp only [natVecWeight]
  by_cases h : i < K
  · have h' : i + 1 < K + 1 := by omega
    simp [h, h', Fin.tail]
  · have h' : ¬ (i + 1 < K + 1) := by omega
    simp [h, h']

private lemma geomStatLPP_congr_local {I₁ I₂ J₁ J₂ : ℕ → ℝ} {W₁ W₂ : ℕ → ℕ → ℝ} {m n : ℕ}
    (hI : ∀ r < m, I₁ r = I₂ r) (hJ : ∀ c < n, J₁ c = J₂ c)
    (hW : ∀ r < m, ∀ c < n, W₁ r c = W₂ r c) :
    geomStatLPP I₁ J₁ W₁ m n = geomStatLPP I₂ J₂ W₂ m n := by
  induction m generalizing n with
  | zero =>
      rw [geomStatLPP_zero_left, geomStatLPP_zero_left]
      exact Finset.sum_congr rfl fun c hc ↦ hJ c (mem_range.mp hc)
  | succ m ihm =>
      induction n with
      | zero =>
          rw [geomStatLPP_zero_right, geomStatLPP_zero_right]
          exact Finset.sum_congr rfl fun r hr ↦ hI r (mem_range.mp hr)
      | succ n ihn =>
          rw [geomStatLPP_succ_succ, geomStatLPP_succ_succ,
            ihm (fun r hr ↦ hI r (by omega)) hJ (fun r hr c hc ↦ hW r (by omega) c hc),
            ihn (fun c hc ↦ hJ c (by omega)) (fun r hr c hc ↦ hW r hr c (by omega)),
            hW m (by omega) n (by omega)]

private lemma rowOne_shift {N : ℕ} (u : ℕ) (v w : Fin (N + 1) → ℕ) {c : ℕ} (hc : c ≤ N) :
    geomStatLPP (fun _ ↦ (u : ℝ) + 1) (natVecWeight v) (fun _ col ↦ natVecWeight w col) 1 (c + 1) =
      ((v 0 : ℝ) + 1) + geomStatLPP (fun _ ↦ (((u - v 0) + w 0 : ℕ) : ℝ) + 1)
        (natVecWeight (Fin.tail v)) (fun _ col ↦ natVecWeight (Fin.tail w) col) 1 c := by
  induction c with
  | zero =>
      simp only [geomStatLPP_succ_succ, geomStatLPP_zero_right, geomStatLPP_zero_left, zero_add,
        range_one, sum_singleton, natVecWeight, Nat.zero_lt_succ, ↓reduceDIte, Fin.mk_zero]
      rcases le_total (v 0) u with hvu | huv
      · rw [max_eq_right (by exact_mod_cast Nat.add_le_add_right hvu 1),
          Nat.cast_add, Nat.cast_sub hvu]; ring
      · rw [max_eq_left (by exact_mod_cast Nat.add_le_add_right huv 1),
          Nat.sub_eq_zero_of_le huv, zero_add]
  | succ c ih =>
      have htop : geomStatLPP (fun _ ↦ (u : ℝ) + 1) (natVecWeight v)
          (fun _ col ↦ natVecWeight w col) 0 (c + 2) =
          ((v 0 : ℝ) + 1) + geomStatLPP (fun _ ↦ (((u - v 0) + w 0 : ℕ) : ℝ) + 1)
            (natVecWeight (Fin.tail v)) (fun _ col ↦ natVecWeight (Fin.tail w) col) 0 (c + 1) := by
        rw [geomStatLPP_zero_left, geomStatLPP_zero_left, sum_range_succ',
          show natVecWeight v 0 = (v 0 : ℝ) + 1 by simp [natVecWeight], add_comm]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ (natVecWeight_tail v k).symm
      conv_lhs => rw [geomStatLPP_succ_succ, zero_add]
      conv_rhs => rw [geomStatLPP_succ_succ]
      rw [zero_add, ih (by omega), htop, ← add_max, natVecWeight_tail w c]; ring

private lemma rowOne_eq_add_sum_rowOut (N : ℕ) (u : ℕ) (v w : Fin N → ℕ) {c : ℕ} (hc : c ≤ N) :
    geomStatLPP (fun _ ↦ (u : ℝ) + 1) (natVecWeight v) (fun _ col ↦ natVecWeight w col) 1 c =
      ((u : ℝ) + 1) + ∑ k ∈ range c, natVecWeight (geomBurkeRowOut N (u, v, w)) k := by
  induction N generalizing u c with
  | zero => cases Nat.eq_zero_of_le_zero hc; simp [geomStatLPP_zero_right]
  | succ N ih =>
      rcases c with _ | c
      · simp [geomStatLPP_zero_right]
      · rw [rowOne_shift u v w (by omega : c ≤ N),
          ih ((u - v 0) + w 0) (Fin.tail v) (Fin.tail w) (by omega), sum_range_succ']
        have hhead : natVecWeight (geomBurkeRowOut (N + 1) (u, v, w)) 0 =
            (((v 0 - u) + w 0 : ℕ) : ℝ) + 1 := by simp [geomBurkeRowOut, natVecWeight]
        have htail : ∀ k, natVecWeight (geomBurkeRowOut (N + 1) (u, v, w)) (k + 1) =
            natVecWeight (geomBurkeRowOut N ((u - v 0) + w 0, Fin.tail v, Fin.tail w)) k :=
          fun k ↦ by simpa only [geomBurkeRowOut, Fin.tail_cons] using
            (natVecWeight_tail (geomBurkeRowOut (N + 1) (u, v, w)) k).symm
        have hcast : ((v 0 + ((u - v 0) + w 0) : ℕ) : ℝ) =
            ((u + ((v 0 - u) + w 0) : ℕ) : ℝ) := congrArg Nat.cast (by omega)
        push_cast at hcast
        rw [hhead, sum_congr rfl fun k _ ↦ htail k]; push_cast; linarith

private lemma geomStatLPP_shift_first {M N : ℕ} (u0 : Fin (M + 1) → ℕ) (v0 : Fin N → ℕ)
    (g : Fin (M + 1) → Fin N → ℕ) :
    ∀ r ≤ M, ∀ c ≤ N,
      geomStatLPP (natVecWeight u0) (natVecWeight v0) (natMatWeight g) (r + 1) c =
        ((u0 0 : ℝ) + 1) + geomStatLPP (natVecWeight (Fin.tail u0))
          (natVecWeight (geomBurkeRowOut N (u0 0, v0, g 0))) (natMatWeight (Fin.tail g)) r c := by
  intro r hr; induction r with
  | zero =>
      intro c hc
      rw [geomStatLPP_zero_left, ← rowOne_eq_add_sum_rowOut N (u0 0) v0 (g 0) hc]
      refine geomStatLPP_congr_local (fun i hi ↦ ?_) (fun _ _ ↦ rfl) (fun i hi j hj ↦ ?_)
      · cases Nat.lt_one_iff.mp hi; simp [natVecWeight]
      · cases Nat.lt_one_iff.mp hi; have hjN : j < N := by omega
        simp [natMatWeight, natVecWeight, hjN]
  | succ r ihr =>
      intro c hc; induction c with
      | zero =>
          rw [geomStatLPP_zero_right, geomStatLPP_zero_right, sum_range_succ',
            sum_congr rfl fun k _ ↦ (natVecWeight_tail u0 k).symm,
            show natVecWeight u0 0 = (u0 0 : ℝ) + 1 by simp [natVecWeight]]; ring
      | succ c ihc =>
          conv_lhs => rw [geomStatLPP_succ_succ]
          conv_rhs => rw [geomStatLPP_succ_succ]
          rw [ihr (by omega) (c + 1) hc, ihc (by omega), ← add_max]
          have hrM : r < M := by omega
          have hrM1 : r + 1 < M + 1 := by omega
          have hcN : c < N := by omega
          rw [show natMatWeight g (r + 1) c = natMatWeight (Fin.tail g) r c by
              simp [natMatWeight, hrM, hrM1, hcN, Fin.tail]]; ring

private lemma geomStatLPP_eq_sum_u0_add_geomBurkeTop (M N : ℕ) (u0 : Fin M → ℕ) (v0 : Fin N → ℕ)
    (g : Fin M → Fin N → ℕ) :
    geomStatLPP (natVecWeight u0) (natVecWeight v0) (natMatWeight g) M N =
      (∑ r : Fin M, ((u0 r : ℝ) + 1)) +
        ∑ c : Fin N, ((geomBurkeTop M N (u0, v0, g) c : ℝ) + 1) := by
  induction M generalizing v0 with
  | zero =>
      rw [Finset.univ_eq_empty, sum_empty, zero_add, geomStatLPP_zero_left,
        ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [geomBurkeTop, natVecWeight, c.isLt]
  | succ M ih =>
      rw [geomStatLPP_shift_first u0 v0 g M le_rfl N le_rfl,
        ih (Fin.tail u0) (geomBurkeRowOut N (u0 0, v0, g 0)) (Fin.tail g), Fin.sum_univ_succ]
      simp only [geomBurkeTop, Fin.tail]; ring

private lemma lintegral_exp_sum_geom_pi {q : unitInterval} (hq : q ≠ 0) {α : ℝ}
    (hα : (1 - (q : ℝ)) * Real.exp α < 1) (K : ℕ) :
    (∫⁻ x : Fin K → ℕ, ENNReal.ofReal (Real.exp (α * ∑ i : Fin K, ((x i : ℝ) + 1)))
      ∂(Measure.pi fun _ : Fin K ↦ geometricMeasure q)) =
      ENNReal.ofReal (((q : ℝ) * Real.exp α / (1 - (1 - (q : ℝ)) * Real.exp α)) ^ K) := by
  have h1_int : Integrable (fun x : ℝ ↦ Real.exp (α * x))
      ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) :=
    (TauCeti.Probability.integrable_exp_mul_id_map_cast_geometricMeasure_iff hq α).mpr hα
  have h1_nat : Integrable (fun r : ℕ ↦ Real.exp (α * (r : ℝ))) (geometricMeasure q) :=
    (integrable_map_measure h1_int.aestronglyMeasurable
      (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).mp h1_int
  have heq_shift : (fun r : ℕ ↦ Real.exp (α * ((r : ℝ) + 1))) =
      fun r : ℕ ↦ Real.exp α * Real.exp (α * (r : ℝ)) := by
    ext r; rw [mul_add, mul_one, Real.exp_add, mul_comm]
  have h1_val : (∫⁻ r : ℕ, ENNReal.ofReal (Real.exp (α * ((r : ℝ) + 1))) ∂geometricMeasure q) =
      ENNReal.ofReal ((q : ℝ) * Real.exp α / (1 - (1 - (q : ℝ)) * Real.exp α)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (heq_shift ▸ h1_nat.const_mul (Real.exp α))
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), heq_shift, integral_const_mul]
    congr 1
    have hmgf : (∫ x : ℝ, Real.exp (α * x) ∂(geometricMeasure q).map (Nat.cast : ℕ → ℝ)) =
        (q : ℝ) / (1 - (1 - (q : ℝ)) * Real.exp α) :=
      TauCeti.Probability.mgf_id_map_cast_geometricMeasure hq hα
    rw [integral_map (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable
      h1_int.aestronglyMeasurable] at hmgf
    rw [hmgf]; ring
  have hpos_base : 0 ≤ (q : ℝ) * Real.exp α / (1 - (1 - (q : ℝ)) * Real.exp α) := by
    have hq_pos : 0 < (q : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hq)
    have hden : 0 < 1 - (1 - (q : ℝ)) * Real.exp α := by linarith
    positivity
  induction K with
  | zero => simp
  | succ K ih =>
      let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℕ) 0
      have hmp : MeasurePreserving eqv (Measure.pi fun _ : Fin (K + 1) ↦ geometricMeasure q)
          ((geometricMeasure q).prod (Measure.pi fun _ : Fin K ↦ geometricMeasure q)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ geometricMeasure q) 0
      let f1 : ℕ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Real.exp (α * ((r : ℝ) + 1)))
      let f2 : (Fin K → ℕ) → ℝ≥0∞ := fun y ↦
        ENNReal.ofReal (Real.exp (α * ∑ i : Fin K, ((y i : ℝ) + 1)))
      have hfun : ∀ x : Fin (K + 1) → ℕ,
          ENNReal.ofReal (Real.exp (α * ∑ i : Fin (K + 1), ((x i : ℝ) + 1))) =
            f1 (eqv x).1 * f2 (eqv x).2 := fun x ↦ by
        have hx : eqv x = (x 0, Fin.tail x) := rfl; dsimp only [f1, f2]
        rw [hx, Fin.sum_univ_succ, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        rfl
      simp_rw [hfun]
      rw [hmp.lintegral_comp (f := fun p : ℕ × (Fin K → ℕ) ↦ f1 p.1 * f2 p.2)
          Measurable.of_discrete, lintegral_prod_mul (f := f1) (g := f2)
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      dsimp only [f1, f2]; rw [h1_val, ih, ← ENNReal.ofReal_mul hpos_base, pow_succ']

private lemma measurePreserving_curry_natGrid (M N : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (g : Fin M × Fin N → ℕ) (r : Fin M) (c : Fin N) ↦ g (r, c))
      (Measure.pi fun _ : Fin M × Fin N ↦ ν)
      (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin N ↦ ν) := by
  let f : (Fin M × Fin N → ℕ) → (Fin M → Fin N → ℕ) := fun g r c ↦ g (r, c)
  let h : (Fin M → Fin N → ℕ) → (Fin M × Fin N → ℕ) := fun y q ↦ y q.1 q.2
  have hf : Measurable f := Measurable.of_discrete; have hh : Measurable h := Measurable.of_discrete
  refine ⟨hf, ?_⟩
  suffices hback : (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin N ↦ ν).map h =
      Measure.pi fun _ : Fin M × Fin N ↦ ν by
    rw [← hback, Measure.map_map hf hh, show f ∘ h = id from funext fun _ ↦ rfl, Measure.map_id]
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hh (MeasurableSet.univ_pi hs),
    show h ⁻¹' Set.univ.pi s =
      Set.univ.pi fun r : Fin M ↦ Set.univ.pi fun c : Fin N ↦ s (r, c) by
      ext y; simp only [h, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
      exact ⟨fun hy r c ↦ hy (r, c), fun hy ⟨r, c⟩ ↦ hy r c⟩, Measure.pi_pi]
  simp_rw [Measure.pi_pi]; rw [Fintype.prod_prod_type]

private lemma finGrid_chernoff_bound {ε a b θ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (hab : a * b = ε)
    (hθ0 : 0 ≤ θ) (hθb : b * Real.exp θ < 1) (M N : ℕ) (t : ℝ) :
    (Measure.pi fun _ : Fin M × Fin N ↦
        geometricMeasure ⟨1 - ε, by linarith, by linarith⟩).real
      {g | t ≤ directedLastPassageTime (finGridGeometricWeights g) M N} ≤
      Real.exp (-θ * t) * ((Real.exp θ - a) / (1 - a)) ^ M *
        ((1 - b) * Real.exp θ / (1 - b * Real.exp θ)) ^ N := by
  let p : unitInterval := ⟨1 - ε, by linarith, by linarith⟩
  let pa : unitInterval := ⟨1 - a, by linarith, by linarith⟩
  let pb : unitInterval := ⟨1 - b, by linarith, by linarith⟩
  have hp : p ≠ 0 := by intro h; have := congrArg Subtype.val h; dsimp [p] at this; linarith
  have hpa : pa ≠ 0 := by intro h; have := congrArg Subtype.val h; dsimp [pa] at this; linarith
  have hpb : pb ≠ 0 := by intro h; have := congrArg Subtype.val h; dsimp [pb] at this; linarith
  have hab_ui : (1 - (pa : ℝ)) * (1 - (pb : ℝ)) = 1 - (p : ℝ) := by dsimp [pa, pb, p]; linarith
  let μ_flat := Measure.pi fun _ : Fin M × Fin N ↦ geometricMeasure p
  let μ_u := Measure.pi fun _ : Fin M ↦ geometricMeasure pa
  let μ_v := Measure.pi fun _ : Fin N ↦ geometricMeasure pb
  let μ_g := Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin N ↦ geometricMeasure p
  let L_mat : (Fin M → Fin N → ℕ) → ℝ := fun g ↦
    directedLastPassageTime (fun m n ↦ natMatWeight g (m - 1) (n - 1)) M N
  have hL_eq : ∀ g : Fin M × Fin N → ℕ,
      directedLastPassageTime (finGridGeometricWeights g) M N = L_mat (fun r c ↦ g (r, c)) :=
    fun g ↦ directedLastPassageTime_congr_box M N fun m n _ _ _ _ ↦ by
      simp [finGridGeometricWeights_def, natMatWeight]
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp only [neg_zero, zero_mul, Real.exp_zero, mul_one,
      div_self (by linarith : 1 - a ≠ 0), div_self (by linarith : 1 - b ≠ 0), one_pow]
    exact measureReal_le_one
  have hmarkov_pos : ENNReal.ofReal (Real.exp (θ * t)) *
      μ_flat {g | t ≤ directedLastPassageTime (finGridGeometricWeights g) M N} ≤
      ∫⁻ g, ENNReal.ofReal (Real.exp (θ * directedLastPassageTime (finGridGeometricWeights g) M N))
        ∂μ_flat :=
    (mul_le_mul_of_nonneg_left (measure_mono fun _ hg ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg hθ0))) zero_le).trans
      (mul_meas_ge_le_lintegral₀ Measurable.of_discrete.aemeasurable _)
  have hL_lint : (∫⁻ g, ENNReal.ofReal
      (Real.exp (θ * directedLastPassageTime (finGridGeometricWeights g) M N)) ∂μ_flat) =
      ∫⁻ vg : (Fin N → ℕ) × (Fin M → Fin N → ℕ),
        ENNReal.ofReal (Real.exp (θ * L_mat vg.2)) ∂(μ_v.prod μ_g) := by
    simp_rw [hL_eq]
    exact ((measurePreserving_curry_natGrid M N (geometricMeasure p)).lintegral_comp
      (f := fun m : Fin M → Fin N → ℕ ↦ ENNReal.ofReal (Real.exp (θ * L_mat m)))
      Measurable.of_discrete).trans
      ((measurePreserving_snd (μ := μ_v) (ν := μ_g)).lintegral_comp
        (f := fun m : Fin M → Fin N → ℕ ↦ ENNReal.ofReal (Real.exp (θ * L_mat m)))
        Measurable.of_discrete).symm
  have ha_lt : (1 - (pa : ℝ)) * Real.exp (-θ) < 1 := by
    dsimp [pa]; nlinarith [Real.exp_le_one_iff.mpr (by linarith : -θ ≤ 0)]
  have hb_lt : (1 - (pb : ℝ)) * Real.exp θ < 1 := by dsimp [pb]; linarith
  have hprod_ineq :
      (∫⁻ u0 : Fin M → ℕ, ENNReal.ofReal (Real.exp (-θ * ∑ r : Fin M, ((u0 r : ℝ) + 1))) ∂μ_u) *
      (∫⁻ g, ENNReal.ofReal
        (Real.exp (θ * directedLastPassageTime (finGridGeometricWeights g) M N)) ∂μ_flat) ≤
      ∫⁻ v : Fin N → ℕ, ENNReal.ofReal (Real.exp (θ * ∑ c : Fin N, ((v c : ℝ) + 1))) ∂μ_v := by
    rw [hL_lint, ← lintegral_prod_mul Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable,
      ← (measurePreserving_geomBurkeTop hpa hpb hp hab_ui M N).lintegral_comp
        Measurable.of_discrete]
    refine lintegral_mono fun ⟨u0, v0, g⟩ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hle_stat := directedLastPassageTime_le_geomStatLPP (natMatWeight g)
      (natVecWeight_nonneg u0) (natVecWeight_nonneg v0) M N
    have htele := geomStatLPP_eq_sum_u0_add_geomBurkeTop M N u0 v0 g
    have hdiff : L_mat g - ∑ r : Fin M, ((u0 r : ℝ) + 1) ≤
        ∑ c : Fin N, ((geomBurkeTop M N (u0, v0, g) c : ℝ) + 1) := by dsimp [L_mat]; linarith
    linarith [mul_le_mul_of_nonneg_left hdiff hθ0]
  have hu_eval := lintegral_exp_sum_geom_pi hpa ha_lt M
  have hv_eval := lintegral_exp_sum_geom_pi hpb hb_lt N
  dsimp [pa] at hu_eval; dsimp [pb] at hv_eval
  have hu_simp : (1 - a) * Real.exp (-θ) / (1 - (1 - (1 - a)) * Real.exp (-θ)) =
      (1 - a) / (Real.exp θ - a) := by
    have hprod1 : Real.exp θ * Real.exp (-θ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show 1 - (1 - (1 - a)) * Real.exp (-θ) = (Real.exp θ - a) * Real.exp (-θ) by
      rw [← hprod1]; ring, mul_div_mul_right _ _ (Real.exp_pos (-θ)).ne']
  rw [hu_simp] at hu_eval
  rw [show (1 - b) * Real.exp θ / (1 - (1 - (1 - b)) * Real.exp θ) =
      (1 - b) * Real.exp θ / (1 - b * Real.exp θ) by ring] at hv_eval
  have hcomb : ENNReal.ofReal (((1 - a) / (Real.exp θ - a)) ^ M) *
      (ENNReal.ofReal (Real.exp (θ * t)) *
        μ_flat {g | t ≤ directedLastPassageTime (finGridGeometricWeights g) M N}) ≤
      ENNReal.ofReal (((1 - b) * Real.exp θ / (1 - b * Real.exp θ)) ^ N) := by
    rw [← hu_eval, ← hv_eval]
    exact (mul_le_mul_of_nonneg_left hmarkov_pos zero_le).trans hprod_ineq
  have ha_pos : 0 < (1 - a) / (Real.exp θ - a) :=
    div_pos (by linarith) (by linarith [Real.one_lt_exp_iff.mpr hθ_pos])
  have hb_pos : 0 < (1 - b) * Real.exp θ / (1 - b * Real.exp θ) :=
    div_pos (mul_pos (by linarith) (Real.exp_pos θ)) (by linarith)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha_pos.le M),
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (pow_nonneg hb_pos.le N), ← Measure.real, ← mul_assoc] at hreal
  have hpos_lhs : 0 < ((1 - a) / (Real.exp θ - a)) ^ M * Real.exp (θ * t) :=
    mul_pos (pow_pos ha_pos M) (Real.exp_pos _)
  calc μ_flat.real {g | t ≤ directedLastPassageTime (finGridGeometricWeights g) M N}
    _ ≤ ((1 - b) * Real.exp θ / (1 - b * Real.exp θ)) ^ N /
          (((1 - a) / (Real.exp θ - a)) ^ M * Real.exp (θ * t)) := (le_div_iff₀' hpos_lhs).mpr hreal
    _ = (Real.exp (θ * t))⁻¹ * (((1 - a) / (Real.exp θ - a)) ^ M)⁻¹ *
          ((1 - b) * Real.exp θ / (1 - b * Real.exp θ)) ^ N := by ring
    _ = Real.exp (-θ * t) * ((Real.exp θ - a) / (1 - a)) ^ M *
          ((1 - b) * Real.exp θ / (1 - b * Real.exp θ)) ^ N := by
          rw [← Real.exp_neg, neg_mul, ← inv_pow, inv_div]

/-- Finite-grid non-asymptotic exponential upper-tail bound above `geometricLPPShape ε γ`. -/
theorem exists_exp_upper_bound_prob_finGridGeometricWeights_ge_shape_add {ε γ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k : ℕ,
      (Measure.pi fun _ : Fin (Nat.floor (γ * (k : ℝ))) × Fin k ↦
          geometricMeasure ⟨1 - ε, by linarith, by linarith⟩).real
        {g | (k : ℝ) * (geometricLPPShape ε γ + δ) ≤
          directedLastPassageTime (finGridGeometricWeights g)
            (Nat.floor (γ * (k : ℝ))) k} ≤ Real.exp (-c₀ * (k : ℝ)) := by
  let s : ℝ := Real.sqrt (ε * γ); have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hε0 hγ)
  have hs_sq : s ^ 2 = ε * γ := Real.sq_sqrt (mul_nonneg hε0.le hγ.le)
  let b : ℝ := (ε + s) / (1 + s)
  have hb_gt : ε < b := by dsimp [b]; rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hb0 : 0 < b := hε0.trans hb_gt
  have hb1 : b < 1 := by dsimp [b]; rw [div_lt_one (by positivity)]; linarith
  let a : ℝ := ε / b; have ha0 : 0 < a := div_pos hε0 hb0
  have ha1 : a < 1 := (div_lt_one hb0).mpr hb_gt
  have hab : a * b = ε := div_mul_cancel₀ ε hb0.ne'
  have h1mb : 1 / (1 - b) = (1 + s) / (1 - ε) := by
    rw [show 1 - b = (1 - ε) / (1 + s) by dsimp [b]; field_simp; ring, one_div_div]
  have h1ma : γ / (1 - a) = (s + γ) / (1 - ε) := by
    have h1s : 1 + s ≠ 0 := (by positivity); have hes : ε + s ≠ 0 := (by positivity)
    have hsub : 1 - a = s * (1 - ε) / (ε + s) := by dsimp [a, b]; field_simp; ring
    rw [hsub, div_div_eq_mul_div, show γ * (ε + s) = s * (s + γ) by nlinarith [hs_sq],
      mul_div_mul_left _ _ hs_pos.ne']
  have hshape_sum : γ * (1 / (1 - a)) + 1 / (1 - b) = geometricLPPShape ε γ := by
    rw [mul_one_div, h1ma, h1mb, geometricLPPShape_def]; dsimp [s]; ring
  let φ : ℝ → ℝ := fun θ ↦ Real.log ((Real.exp θ - a) / (1 - a))
  let ψ : ℝ → ℝ := fun θ ↦ Real.log ((1 - b) * Real.exp θ / (1 - b * Real.exp θ))
  let F : ℝ → ℝ := fun θ ↦ γ * φ θ + ψ θ - (geometricLPPShape ε γ + δ) * θ
  have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [Real.exp_zero, div_self (by linarith), Real.log_one]
  have hψ0 : ψ 0 = 0 := by
    dsimp [ψ]; rw [Real.exp_zero, mul_one, mul_one, div_self (by linarith), Real.log_one]
  have hF0 : F 0 = 0 := by dsimp [F]; rw [hφ0, hψ0, mul_zero]; ring
  have hφ_deriv : HasDerivAt φ (1 / (1 - a)) 0 := by
    have h1 : HasDerivAt (fun θ ↦ (Real.exp θ - a) / (1 - a)) (1 / (1 - a)) 0 := by
      simpa only [Real.exp_zero, sub_zero] using
        ((Real.hasDerivAt_exp 0).sub_const a).div_const (1 - a)
    simpa [φ, Real.exp_zero, div_self (by linarith : 1 - a ≠ 0)] using
      h1.log (by rw [Real.exp_zero, div_self (by linarith)]; exact one_ne_zero)
  have hψ_deriv : HasDerivAt ψ (1 / (1 - b)) 0 := by
    have hnum : HasDerivAt (fun θ ↦ (1 - b) * Real.exp θ) ((1 - b) * 1) 0 := by
      simpa only [Real.exp_zero] using (Real.hasDerivAt_exp 0).const_mul (1 - b)
    have hden : HasDerivAt (fun θ ↦ 1 - b * Real.exp θ) (-(b * 1)) 0 := by
      simpa only [Real.exp_zero] using ((Real.hasDerivAt_exp 0).const_mul b).const_sub 1
    have hquot : HasDerivAt (fun θ ↦ (1 - b) * Real.exp θ / (1 - b * Real.exp θ))
        (((1 - b) * 1 * (1 - b * Real.exp 0) - (1 - b) * Real.exp 0 * -(b * 1)) /
          (1 - b * Real.exp 0) ^ 2) 0 := hnum.div hden (by rw [Real.exp_zero]; linarith)
    have hval0 : (1 - b) * Real.exp 0 / (1 - b * Real.exp 0) = 1 := by
      rw [Real.exp_zero, mul_one, mul_one, div_self (by linarith)]
    have hlog : HasDerivAt ψ
        ((((1 - b) * 1 * (1 - b * Real.exp 0) - (1 - b) * Real.exp 0 * -(b * 1)) /
          (1 - b * Real.exp 0) ^ 2) / ((1 - b) * Real.exp 0 / (1 - b * Real.exp 0))) 0 :=
      hquot.log (by rw [hval0]; exact one_ne_zero)
    convert hlog using 1
    rw [hval0, div_one, Real.exp_zero]; field_simp [show 1 - b ≠ 0 by linarith]; ring
  have hF_deriv : HasDerivAt F (-δ) 0 := by
    have h : HasDerivAt F
        (γ * (1 / (1 - a)) + 1 / (1 - b) - (geometricLPPShape ε γ + δ) * 1) 0 :=
      ((hφ_deriv.const_mul γ).add hψ_deriv).sub
        ((hasDerivAt_id (0 : ℝ)).const_mul (geometricLPPShape ε γ + δ))
    convert h using 1; rw [hshape_sum]; ring
  have hev1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ⁻¹ • (F (0 + θ) - F 0) < -δ / 2 :=
    hF_deriv.tendsto_slope_zero_right.eventually (Iio_mem_nhds (show -δ < -δ / 2 by linarith))
  obtain ⟨θ₀, hθ₀_slope, hθ₀_pos, hθ₀_lt⟩ :=
    (hev1.and (Ioo_mem_nhdsGT (neg_pos.mpr (Real.log_neg hb0 hb1)))).exists
  rw [zero_add, hF0, sub_zero, smul_eq_mul, inv_mul_lt_iff₀ hθ₀_pos] at hθ₀_slope
  refine ⟨-F θ₀, by nlinarith, fun k ↦ ?_⟩
  have hb_exp : b * Real.exp θ₀ < 1 := by
    have hexp : Real.exp θ₀ < b⁻¹ := by
      rwa [← Real.exp_log (inv_pos.mpr hb0), Real.exp_lt_exp, Real.log_inv]
    exact (mul_lt_mul_of_pos_left hexp hb0).trans_eq (mul_inv_cancel₀ hb0.ne')
  refine (finGrid_chernoff_bound hε0 hε1 ha0 ha1 hb0 hb1 hab hθ₀_pos.le hb_exp
    (Nat.floor (γ * (k : ℝ))) k ((k : ℝ) * (geometricLPPShape ε γ + δ))).trans ?_
  have ha_pos : 0 < (Real.exp θ₀ - a) / (1 - a) :=
    div_pos (by linarith [Real.one_lt_exp_iff.mpr hθ₀_pos]) (by linarith)
  have hb_pos : 0 < (1 - b) * Real.exp θ₀ / (1 - b * Real.exp θ₀) :=
    div_pos (mul_pos (by linarith) (Real.exp_pos θ₀)) (by linarith)
  have hφ_nonneg : 0 ≤ φ θ₀ :=
    Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith [Real.one_le_exp hθ₀_pos.le]))
  have hpow_a : ((Real.exp θ₀ - a) / (1 - a)) ^ Nat.floor (γ * (k : ℝ)) =
      Real.exp ((Nat.floor (γ * (k : ℝ)) : ℝ) * φ θ₀) := by
    dsimp [φ]; conv_lhs => rw [← Real.exp_log ha_pos, ← Real.exp_natCast_mul]
  have hpow_b : ((1 - b) * Real.exp θ₀ / (1 - b * Real.exp θ₀)) ^ k =
      Real.exp ((k : ℝ) * ψ θ₀) := by
    dsimp [ψ]; conv_lhs => rw [← Real.exp_log hb_pos, ← Real.exp_natCast_mul]
  rw [hpow_a, hpow_b, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hmul_floor : (Nat.floor (γ * (k : ℝ)) : ℝ) * φ θ₀ ≤ (γ * (k : ℝ)) * φ θ₀ :=
    mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hφ_nonneg
  dsimp [F]; nlinarith

/-- Non-asymptotic exponential upper-tail bound above `geometricLPPShape ε γ` for any
`IsIIDGeometricLPPWeights` array. -/
theorem IsIIDGeometricLPPWeights.exists_exp_upper_bound_prob_ge_shape_add
    {ε γ δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℕ → ℕ → ℝ},
      IsIIDGeometricLPPWeights μ ⟨1 - ε, by linarith, by linarith⟩ W → ∀ k : ℕ,
        μ.real {ω | (k : ℝ) * (geometricLPPShape ε γ + δ) ≤
          directedLastPassageTime (W ω) (Nat.floor (γ * (k : ℝ))) k} ≤
          Real.exp (-c₀ * (k : ℝ)) := by
  obtain ⟨c₀, hc₀, hbound⟩ :=
    exists_exp_upper_bound_prob_finGridGeometricWeights_ge_shape_add hε0 hε1 hγ hδ
  exact ⟨c₀, hc₀, fun hW k ↦ (hW.measureReal_directedLastPassageTime_mem
    (Nat.floor (γ * (k : ℝ))) k (S := Set.Ici ((k : ℝ) * (geometricLPPShape ε γ + δ)))
    measurableSet_Ici).trans_le (hbound k)⟩

end ProbabilityTheory
