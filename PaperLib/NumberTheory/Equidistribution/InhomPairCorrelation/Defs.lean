module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Equidistribution.PairCorrelation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-!
# Inhomogeneous Pair Correlations, Lower Limits, and Asymptotic Densities

This module establishes the foundational definitions and elementary properties for inhomogeneous
pair correlations of real sequences modulo $1$, their $\gamma = 0$ equivalence with the canonical
homogeneous predicate `Real.HasPoissonianPairCorrelation`, lower pair-correlation limits,
asymptotic distributions and densities on $[0, 1]$, and $1$-periodic fractional-part extensions:

- **Inhomogeneous pair-correlation counting function (`Real.inhomPairCorrelationCount`)**:
  normalized count of distinct index pairs $(m, n) \in \{1, \dots, N\}^2$ with
  $\|x_m - x_n - \gamma\| \le s / N$, together with boundary evaluations
  (`Real.inhomPairCorrelationCount_zero`, `Real.inhomPairCorrelationCount_one`,
  `Real.inhomPairCorrelationCount_eq_zero_of_neg`), bounds (`Real.inhomPairCorrelationCount_nonneg`,
  `Real.inhomPairCorrelationCount_le_sub_one`), scale monotonicity
  (`Real.inhomPairCorrelationCount_mono_scale`), $\mathbb{Z}$-translation and reflection
  symmetries (`Real.inhomPairCorrelationCount_add_intCast`,
  `Real.inhomPairCorrelationCount_sub_intCast`, `Real.inhomPairCorrelationCount_add_one`,
  `Real.inhomPairCorrelationCount_sub_one`, `Real.inhomPairCorrelationCount_neg`,
  `Real.inhomPairCorrelationCount_one_sub`, `Real.inhomPairCorrelationCount_seq_add_intCast`), and
  the $\gamma = 0$ identification with `Real.pairCorrelationCount`
  (`Real.inhomPairCorrelationCount_zero_eq_pairCorrelationCount`).
- **Inhomogeneous Poissonian pair correlations (`Real.HasInhomPoissonianPairCorrelations`)**:
  convergence of `Real.inhomPairCorrelationCount x γ s N` to $2s$ for all $s > 0$, invariance under
  integer shifts, reflections $\gamma \mapsto -\gamma$ and $\gamma \mapsto 1 - \gamma$, sequence
  congruence modulo $1$ (`Real.hasInhomPoissonianPairCorrelations_congr_seq`), and the $\gamma = 0$
  equivalence with `Real.HasPoissonianPairCorrelation`
  (`Real.hasInhomPoissonianPairCorrelations_zero_iff`).
- **Lower pair correlation (`Real.lowerPairCorrelation`)**: extended nonnegative lower limit
  $\liminf_{N \to \infty} \mathrm{ENNReal.ofReal}(R_2(x, \gamma, s, N))$, monotonicity,
  symmetries, and vanishing criteria (`Real.lowerPairCorrelation_eq_zero_of_tendsto_zero`,
  `Real.lowerPairCorrelation_eq_zero_of_eventually_zero`).
- **Asymptotic distribution and density (`Real.HasAsymptoticDistribution`,
  `Real.HasAsymptoticDensity`)**: empirical cumulative distribution convergence on $[0, 1]$ and
  representation as an indefinite Lebesgue integral of an integrable nonnegative density.
- **$1$-periodic extensions (`Real.periodicModOne`)**: $1$-periodic extension
  $x \mapsto g(\{x\})$, invariance under integer shifts, agreement with $g$ on $[0, 1)$ and
  almost everywhere on $[0, 1]$ (`Real.periodicModOne_ae_eq_on_Icc`), and global
  a.e.-strong measurability (`Real.aestronglyMeasurable_periodicModOne_of_integrableOn`).
- **Benchmark sanity checks**: explicit evaluation and non-$\gamma$-PPC / vanishing
  lower-correlation witnesses for constant sequences (`Real.inhomPairCorrelationCount_const`,
  `Real.not_hasInhomPoissonianPairCorrelations_const`, `Real.lowerPairCorrelation_const_zero`).

## Main declarations

- `Real.inhomPairCorrelationCount`, `Real.inhomPairCorrelationCount_def`,
  `Real.inhomPairCorrelationCount_zero`, `Real.inhomPairCorrelationCount_one`,
  `Real.inhomPairCorrelationCount_eq_zero_of_neg`, `Real.inhomPairCorrelationCount_nonneg`,
  `Real.inhomPairCorrelationCount_le_sub_one`, `Real.inhomPairCorrelationCount_mono_scale`,
  `Real.inhomPairCorrelationCount_add_intCast`, `Real.inhomPairCorrelationCount_sub_intCast`,
  `Real.inhomPairCorrelationCount_add_one`, `Real.inhomPairCorrelationCount_sub_one`,
  `Real.inhomPairCorrelationCount_neg`, `Real.inhomPairCorrelationCount_one_sub`,
  `Real.inhomPairCorrelationCount_seq_add_intCast`,
  `Real.inhomPairCorrelationCount_zero_eq_pairCorrelationCount`: inhomogeneous pair-correlation
  counting function and its basic bounds, symmetries, and $\gamma = 0$ bridge.
- `Real.HasInhomPoissonianPairCorrelations`, `Real.hasInhomPoissonianPairCorrelations_def`,
  `Real.hasInhomPoissonianPairCorrelations_iff`,
  `Real.hasInhomPoissonianPairCorrelations_add_intCast_iff`,
  `Real.hasInhomPoissonianPairCorrelations_neg_iff`,
  `Real.hasInhomPoissonianPairCorrelations_one_sub_iff`,
  `Real.hasInhomPoissonianPairCorrelations_congr_seq`,
  `Real.hasInhomPoissonianPairCorrelations_zero_iff`: inhomogeneous Poissonian pair correlations
  and $\gamma = 0$ equivalence with `Real.HasPoissonianPairCorrelation`.
- `Real.lowerPairCorrelation`, `Real.lowerPairCorrelation_def`,
  `Real.lowerPairCorrelation_mono_scale`, `Real.lowerPairCorrelation_add_intCast`,
  `Real.lowerPairCorrelation_neg`, `Real.lowerPairCorrelation_one_sub`,
  `Real.lowerPairCorrelation_eq_zero_of_tendsto_zero`,
  `Real.lowerPairCorrelation_eq_zero_of_eventually_zero`: lower pair-correlation limits.
- `Real.HasAsymptoticDistribution`, `Real.hasAsymptoticDistribution_def`,
  `Real.hasAsymptoticDistribution_iff`, `Real.HasAsymptoticDistribution.congr_on_Icc`,
  `Real.HasAsymptoticDensity`, `Real.hasAsymptoticDensity_def`, `Real.hasAsymptoticDensity_iff`,
  `Real.HasAsymptoticDensity.hasAsymptoticDistribution`, `Real.HasAsymptoticDensity.integrableOn`,
  `Real.HasAsymptoticDensity.ae_nonneg`: asymptotic distribution and density on $[0, 1]$.
- `Real.periodicModOne`, `Real.periodicModOne_def`, `Real.periodicModOne_add_intCast`,
  `Real.periodicModOne_sub_intCast`, `Real.periodicModOne_add_one`,
  `Real.periodicModOne_sub_one`, `Real.periodicModOne_fract`, `Real.periodicModOne_eq_of_mem_Ico`,
  `Real.periodicModOne_ae_eq_on_Icc`, `Real.aestronglyMeasurable_periodicModOne_of_integrableOn`:
  $1$-periodic fractional-part extensions.
- `Real.inhomPairCorrelationCount_const`, `Real.not_hasInhomPoissonianPairCorrelations_const`,
  `Real.lowerPairCorrelation_const_zero`: constant-sequence benchmark checks.

## References

* Manuel Hauke, Agamemnon Zafeiropoulos, *On inhomogeneous Poissonian pair correlations*,
  arXiv:2404.16542 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Real

open scoped ENNReal

/-! ### Pair-correlation counting function -/

/-- Normalized inhomogeneous pair-correlation count of a sequence $x : \mathbb{N} \to \mathbb{R}$
with offset $\gamma \in \mathbb{R}$ at scale $s \in \mathbb{R}$ up to $N \in \mathbb{N}$:
$$R_2(x, \gamma, s, N) = \frac{1}{N} \#\{(m, n) \in \{1, \dots, N\}^2 :
  m \ne n \text{ and } \|x_m - x_n - \gamma\| \le s / N\}.$$ -/
noncomputable def inhomPairCorrelationCount (x : ℕ → ℝ) (γ s : ℝ) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
    p.1 ≠ p.2 ∧ distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ)).card : ℝ) / (N : ℝ)

/-- Definitional equality for `Real.inhomPairCorrelationCount`. -/
theorem inhomPairCorrelationCount_def (x : ℕ → ℝ) (γ s : ℝ) (N : ℕ) :
    inhomPairCorrelationCount x γ s N =
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ)).card : ℝ) / (N : ℝ) := by
  rfl

/-- At $N = 0$, `Real.inhomPairCorrelationCount` vanishes. -/
@[simp, grind =]
theorem inhomPairCorrelationCount_zero (x : ℕ → ℝ) (γ s : ℝ) :
    inhomPairCorrelationCount x γ s 0 = 0 := by
  simp [inhomPairCorrelationCount]

/-- At $N = 1$, `Real.inhomPairCorrelationCount` vanishes since $\{1\}^2$ has no distinct
pairs. -/
@[simp, grind =]
theorem inhomPairCorrelationCount_one (x : ℕ → ℝ) (γ s : ℝ) :
    inhomPairCorrelationCount x γ s 1 = 0 := by
  simp [inhomPairCorrelationCount]

/-- For $s < 0$ and $N \ge 1$, `Real.inhomPairCorrelationCount` vanishes because
$\|x_m - x_n - \gamma\| \ge 0 > s / N$. -/
theorem inhomPairCorrelationCount_eq_zero_of_neg {x : ℕ → ℝ} {γ s : ℝ} {N : ℕ}
    (hs : s < 0) (hN : 1 ≤ N) : inhomPairCorrelationCount x γ s N = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv : s / (N : ℝ) < 0 := div_neg_of_neg_of_pos hs hN_pos
  have hempty :
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hp
    linarith [distInt_nonneg (x p.1 - x p.2 - γ)]
  rw [inhomPairCorrelationCount_def, hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Nonnegativity of `Real.inhomPairCorrelationCount`. -/
theorem inhomPairCorrelationCount_nonneg (x : ℕ → ℝ) (γ s : ℝ) (N : ℕ) :
    0 ≤ inhomPairCorrelationCount x γ s N :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma card_offDiag_Icc_one (N : ℕ) :
    ((Finset.Icc 1 N).offDiag.card : ℝ) = (N : ℝ) * (N : ℝ) - (N : ℝ) := by
  rw [Finset.offDiag_card, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_sub (Nat.le_mul_self N),
    Nat.cast_mul]

/-- For $N \ge 1$, `Real.inhomPairCorrelationCount` is at most $N - 1$. -/
theorem inhomPairCorrelationCount_le_sub_one {x : ℕ → ℝ} {γ s : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    inhomPairCorrelationCount x γ s N ≤ (N : ℝ) - 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsub :
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ)) ⊆
        (Finset.Icc 1 N).offDiag := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_offDiag.mpr ⟨hp.1.1, hp.1.2, hp.2.1⟩
  rw [inhomPairCorrelationCount_def, div_le_iff₀ hN_pos]
  calc
    ((((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ)).card : ℝ))
      ≤ ((Finset.Icc 1 N).offDiag.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = (N : ℝ) * (N : ℝ) - (N : ℝ) := card_offDiag_Icc_one N
    _ = ((N : ℝ) - 1) * (N : ℝ) := by ring

/-- Monotonicity of `Real.inhomPairCorrelationCount` with respect to the scale parameter $s$. -/
theorem inhomPairCorrelationCount_mono_scale {x : ℕ → ℝ} {γ s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (N : ℕ) :
    inhomPairCorrelationCount x γ s₁ N ≤ inhomPairCorrelationCount x γ s₂ N := by
  rw [inhomPairCorrelationCount_def, inhomPairCorrelationCount_def]
  gcongr

/-- Integer-shift invariance of `Real.inhomPairCorrelationCount` in the offset $\gamma$. -/
theorem inhomPairCorrelationCount_add_intCast (x : ℕ → ℝ) (γ : ℝ) (k : ℤ) (s : ℝ) (N : ℕ) :
    inhomPairCorrelationCount x (γ + k) s N = inhomPairCorrelationCount x γ s N := by
  have hfilter :
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ distInt (x p.1 - x p.2 - (γ + k)) ≤ s / (N : ℝ)) =
        ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
          p.1 ≠ p.2 ∧ distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ)) := by
    refine Finset.filter_congr fun p _ ↦ ?_
    rw [show x p.1 - x p.2 - (γ + (k : ℝ)) = (x p.1 - x p.2 - γ) - (k : ℝ) by ring,
      distInt_sub_intCast]
  rw [inhomPairCorrelationCount_def, inhomPairCorrelationCount_def, hfilter]

/-- Integer-subtraction invariance of `Real.inhomPairCorrelationCount` in the offset $\gamma$. -/
theorem inhomPairCorrelationCount_sub_intCast (x : ℕ → ℝ) (γ : ℝ) (k : ℤ) (s : ℝ) (N : ℕ) :
    inhomPairCorrelationCount x (γ - k) s N = inhomPairCorrelationCount x γ s N := by
  simpa only [Int.cast_neg, sub_eq_add_neg] using
    inhomPairCorrelationCount_add_intCast x γ (-k) s N

/-- Periodicity of `Real.inhomPairCorrelationCount` with period $1$ in the offset $\gamma$. -/
theorem inhomPairCorrelationCount_add_one (x : ℕ → ℝ) (γ s : ℝ) (N : ℕ) :
    inhomPairCorrelationCount x (γ + 1) s N = inhomPairCorrelationCount x γ s N := by
  simpa only [Int.cast_one] using inhomPairCorrelationCount_add_intCast x γ 1 s N

/-- Unit-shift invariance of `Real.inhomPairCorrelationCount` in the offset $\gamma$. -/
theorem inhomPairCorrelationCount_sub_one (x : ℕ → ℝ) (γ s : ℝ) (N : ℕ) :
    inhomPairCorrelationCount x (γ - 1) s N = inhomPairCorrelationCount x γ s N := by
  simpa only [Int.cast_one] using inhomPairCorrelationCount_sub_intCast x γ 1 s N

/-- Reflection symmetry $R_2(x, -\gamma, s, N) = R_2(x, \gamma, s, N)$ via swapping
$(m, n) \mapsto (n, m)$. -/
theorem inhomPairCorrelationCount_neg (x : ℕ → ℝ) (γ s : ℝ) (N : ℕ) :
    inhomPairCorrelationCount x (-γ) s N = inhomPairCorrelationCount x γ s N := by
  rw [inhomPairCorrelationCount_def, inhomPairCorrelationCount_def]
  congr 1
  norm_cast
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, Ne.symm hp.2.1, ?_⟩
    rw [show x p.2 - x p.1 - γ = -(x p.1 - x p.2 - (-γ)) by ring, distInt_neg]
    exact hp.2.2
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hq.1.2, hq.1.1⟩, Ne.symm hq.2.1, ?_⟩
    rw [show x q.2 - x q.1 - (-γ) = -(x q.1 - x q.2 - γ) by ring, distInt_neg]
    exact hq.2.2

/-- Complement symmetry $R_2(x, 1 - \gamma, s, N) = R_2(x, \gamma, s, N)$ in the offset
$\gamma$. -/
theorem inhomPairCorrelationCount_one_sub (x : ℕ → ℝ) (γ s : ℝ) (N : ℕ) :
    inhomPairCorrelationCount x (1 - γ) s N = inhomPairCorrelationCount x γ s N := by
  rw [sub_eq_neg_add, inhomPairCorrelationCount_add_one, inhomPairCorrelationCount_neg]

/-- Perturbing the sequence $x$ by an integer-valued sequence $k : \mathbb{N} \to \mathbb{Z}$
leaves `Real.inhomPairCorrelationCount` unchanged. -/
theorem inhomPairCorrelationCount_seq_add_intCast (x : ℕ → ℝ) (k : ℕ → ℤ) (γ s : ℝ) (N : ℕ) :
    inhomPairCorrelationCount (fun n ↦ x n + k n) γ s N = inhomPairCorrelationCount x γ s N := by
  have hfilter :
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ distInt ((x p.1 + k p.1) - (x p.2 + k p.2) - γ) ≤ s / (N : ℝ)) =
        ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
          p.1 ≠ p.2 ∧ distInt (x p.1 - x p.2 - γ) ≤ s / (N : ℝ)) := by
    refine Finset.filter_congr fun p _ ↦ ?_
    rw [show (x p.1 + (k p.1 : ℝ)) - (x p.2 + (k p.2 : ℝ)) - γ =
        (x p.1 - x p.2 - γ) + ((k p.1 - k p.2 : ℤ) : ℝ) by push_cast; ring,
      distInt_add_intCast]
  rw [inhomPairCorrelationCount_def, inhomPairCorrelationCount_def, hfilter]

private lemma inhomPairCorrelationCount_congr_seq {x y : ℕ → ℝ} (γ s : ℝ) (N : ℕ)
    (h : ∀ n, Int.fract (x n) = Int.fract (y n)) :
    inhomPairCorrelationCount x γ s N = inhomPairCorrelationCount y γ s N := by
  have hy : y = fun n ↦ x n + ((⌊y n⌋ - ⌊x n⌋ : ℤ) : ℝ) := by
    ext n
    have hn := h n
    rw [Int.fract, Int.fract] at hn
    push_cast
    linarith
  rw [hy, inhomPairCorrelationCount_seq_add_intCast]

/-! ### Inhomogeneous and homogeneous Poissonian pair correlations -/

/-- A sequence $x : \mathbb{N} \to \mathbb{R}$ has inhomogeneous Poissonian pair correlations
with offset $\gamma \in \mathbb{R}$ if $R_2(x, \gamma, s, N) \to 2s$ as $N \to \infty$ for
every $s > 0$. -/
def HasInhomPoissonianPairCorrelations (x : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s →
    Filter.Tendsto (inhomPairCorrelationCount x γ s) Filter.atTop (nhds (2 * s))

/-- Definitional equality for `Real.HasInhomPoissonianPairCorrelations`. -/
theorem hasInhomPoissonianPairCorrelations_def (x : ℕ → ℝ) (γ : ℝ) :
    HasInhomPoissonianPairCorrelations x γ =
      (∀ s : ℝ, 0 < s →
        Filter.Tendsto (inhomPairCorrelationCount x γ s) Filter.atTop (nhds (2 * s))) := by
  rfl

/-- Characterization of `Real.HasInhomPoissonianPairCorrelations`. -/
@[simp, grind =]
theorem hasInhomPoissonianPairCorrelations_iff (x : ℕ → ℝ) (γ : ℝ) :
    HasInhomPoissonianPairCorrelations x γ ↔
      ∀ s : ℝ, 0 < s →
        Filter.Tendsto (inhomPairCorrelationCount x γ s) Filter.atTop (nhds (2 * s)) :=
  Iff.rfl

private lemma hasInhomPoissonianPairCorrelations_iff_of_eq {x y : ℕ → ℝ} {γ₁ γ₂ : ℝ}
    (h : ∀ s N, inhomPairCorrelationCount x γ₁ s N = inhomPairCorrelationCount y γ₂ s N) :
    HasInhomPoissonianPairCorrelations x γ₁ ↔ HasInhomPoissonianPairCorrelations y γ₂ := by
  have hfn : ∀ s, inhomPairCorrelationCount x γ₁ s = inhomPairCorrelationCount y γ₂ s :=
    fun s ↦ funext (h s)
  simp only [hasInhomPoissonianPairCorrelations_iff, hfn]

/-- Integer-shift invariance of `Real.HasInhomPoissonianPairCorrelations` in $\gamma$. -/
theorem hasInhomPoissonianPairCorrelations_add_intCast_iff (x : ℕ → ℝ) (γ : ℝ) (k : ℤ) :
    HasInhomPoissonianPairCorrelations x (γ + k) ↔ HasInhomPoissonianPairCorrelations x γ :=
  hasInhomPoissonianPairCorrelations_iff_of_eq (inhomPairCorrelationCount_add_intCast x γ k)

/-- Reflection invariance $\gamma \mapsto -\gamma$ of
`Real.HasInhomPoissonianPairCorrelations`. -/
theorem hasInhomPoissonianPairCorrelations_neg_iff (x : ℕ → ℝ) (γ : ℝ) :
    HasInhomPoissonianPairCorrelations x (-γ) ↔ HasInhomPoissonianPairCorrelations x γ :=
  hasInhomPoissonianPairCorrelations_iff_of_eq (inhomPairCorrelationCount_neg x γ)

/-- Complement invariance $\gamma \mapsto 1 - \gamma$ of
`Real.HasInhomPoissonianPairCorrelations`. -/
theorem hasInhomPoissonianPairCorrelations_one_sub_iff (x : ℕ → ℝ) (γ : ℝ) :
    HasInhomPoissonianPairCorrelations x (1 - γ) ↔ HasInhomPoissonianPairCorrelations x γ :=
  hasInhomPoissonianPairCorrelations_iff_of_eq (inhomPairCorrelationCount_one_sub x γ)

/-- Congruence of sequences modulo $1$ preserves `Real.HasInhomPoissonianPairCorrelations`. -/
theorem hasInhomPoissonianPairCorrelations_congr_seq {x y : ℕ → ℝ} {γ : ℝ}
    (h : ∀ n, Int.fract (x n) = Int.fract (y n)) :
    HasInhomPoissonianPairCorrelations x γ ↔ HasInhomPoissonianPairCorrelations y γ :=
  hasInhomPoissonianPairCorrelations_iff_of_eq
    fun s N ↦ inhomPairCorrelationCount_congr_seq γ s N h

/-- At offset $\gamma = 0$, `Real.inhomPairCorrelationCount x 0 s N` coincides with
`Real.pairCorrelationCount x N s`. -/
theorem inhomPairCorrelationCount_zero_eq_pairCorrelationCount (x : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    inhomPairCorrelationCount x 0 s N = pairCorrelationCount x N s := by
  rw [inhomPairCorrelationCount_def, pairCorrelationCount_def]
  have hfilter :
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
        p.1 ≠ p.2 ∧ distInt (x p.1 - x p.2 - 0) ≤ s / (N : ℝ)) =
        pairCorrelationPairs x N s := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, sub_zero,
      mem_pairCorrelationPairs_iff_sub_rev, and_assoc]
  rw [hfilter]

/-- Inhomogeneous Poissonian pair correlations at offset $\gamma = 0$ are equivalent to
homogeneous Poissonian pair correlations (`Real.HasPoissonianPairCorrelation`). -/
theorem hasInhomPoissonianPairCorrelations_zero_iff (x : ℕ → ℝ) :
    HasInhomPoissonianPairCorrelations x 0 ↔ HasPoissonianPairCorrelation x := by
  refine ⟨fun h ↦ ?_, fun h s hs ↦ ?_⟩
  · rw [hasPoissonianPairCorrelation_iff_rat_pos]
    intro q hq
    exact (h (q : ℝ) (Rat.cast_pos.mpr hq)).congr fun N ↦
      inhomPairCorrelationCount_zero_eq_pairCorrelationCount x (q : ℝ) N
  · exact (h s hs.le).congr fun N ↦
      (inhomPairCorrelationCount_zero_eq_pairCorrelationCount x s N).symm

/-! ### Lower pair-correlation limit -/

/-- Lower pair-correlation limit $\liminf_{N \to \infty} R_2(x, \gamma, s, N)$ valued in
$[0, \infty]$. -/
noncomputable def lowerPairCorrelation (x : ℕ → ℝ) (γ s : ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun N : ℕ ↦ ENNReal.ofReal (inhomPairCorrelationCount x γ s N)) Filter.atTop

/-- Definitional equality for `Real.lowerPairCorrelation`. -/
theorem lowerPairCorrelation_def (x : ℕ → ℝ) (γ s : ℝ) :
    lowerPairCorrelation x γ s =
      Filter.liminf
        (fun N : ℕ ↦ ENNReal.ofReal (inhomPairCorrelationCount x γ s N)) Filter.atTop := by
  rfl

/-- Monotonicity of `Real.lowerPairCorrelation` in the scale parameter $s$. -/
theorem lowerPairCorrelation_mono_scale {x : ℕ → ℝ} {γ s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    lowerPairCorrelation x γ s₁ ≤ lowerPairCorrelation x γ s₂ :=
  Filter.liminf_le_liminf
    (Filter.Eventually.of_forall fun N ↦
      ENNReal.ofReal_le_ofReal (inhomPairCorrelationCount_mono_scale h N))

/-- Integer-shift invariance of `Real.lowerPairCorrelation` in the offset $\gamma$. -/
theorem lowerPairCorrelation_add_intCast (x : ℕ → ℝ) (γ : ℝ) (k : ℤ) (s : ℝ) :
    lowerPairCorrelation x (γ + k) s = lowerPairCorrelation x γ s := by
  simp only [lowerPairCorrelation_def, inhomPairCorrelationCount_add_intCast]

/-- Reflection invariance $\gamma \mapsto -\gamma$ of `Real.lowerPairCorrelation`. -/
theorem lowerPairCorrelation_neg (x : ℕ → ℝ) (γ s : ℝ) :
    lowerPairCorrelation x (-γ) s = lowerPairCorrelation x γ s := by
  simp only [lowerPairCorrelation_def, inhomPairCorrelationCount_neg]

/-- Complement invariance $\gamma \mapsto 1 - \gamma$ of `Real.lowerPairCorrelation`. -/
theorem lowerPairCorrelation_one_sub (x : ℕ → ℝ) (γ s : ℝ) :
    lowerPairCorrelation x (1 - γ) s = lowerPairCorrelation x γ s := by
  simp only [lowerPairCorrelation_def, inhomPairCorrelationCount_one_sub]

/-- If $R_2(x, \gamma, s, N) \to 0$ as $N \to \infty$, then
`Real.lowerPairCorrelation x γ s = 0`. -/
theorem lowerPairCorrelation_eq_zero_of_tendsto_zero {x : ℕ → ℝ} {γ s : ℝ}
    (h : Filter.Tendsto (inhomPairCorrelationCount x γ s) Filter.atTop (nhds 0)) :
    lowerPairCorrelation x γ s = 0 := by
  rw [lowerPairCorrelation_def]
  have ht :
      Filter.Tendsto (fun N : ℕ ↦ ENNReal.ofReal (inhomPairCorrelationCount x γ s N))
        Filter.atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  exact ht.liminf_eq

/-- If $R_2(x, \gamma, s, N)$ vanishes eventually as $N \to \infty$, then
`Real.lowerPairCorrelation x γ s = 0`. -/
theorem lowerPairCorrelation_eq_zero_of_eventually_zero {x : ℕ → ℝ} {γ s : ℝ}
    (h : ∀ᶠ N : ℕ in Filter.atTop, inhomPairCorrelationCount x γ s N = 0) :
    lowerPairCorrelation x γ s = 0 :=
  lowerPairCorrelation_eq_zero_of_tendsto_zero (tendsto_nhds_of_eventually_eq h)

/-! ### Asymptotic distribution and density on $[0, 1]$ -/

/-- A sequence $x : \mathbb{N} \to \mathbb{R}$ has asymptotic distribution function
$G : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ if for every $t \in [0, 1]$, the proportion of
indices $n \in \{1, \dots, N\}$ with $0 \le x_n \le t$ converges to $G(t)$ as $N \to \infty$. -/
def HasAsymptoticDistribution (x : ℕ → ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n : ℕ ↦ 0 ≤ x n ∧ x n ≤ t).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (G t))

/-- Definitional equality for `Real.HasAsymptoticDistribution`. -/
theorem hasAsymptoticDistribution_def (x : ℕ → ℝ) (G : ℝ → ℝ) :
    HasAsymptoticDistribution x G =
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter fun n : ℕ ↦ 0 ≤ x n ∧ x n ≤ t).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (G t))) := by
  rfl

/-- Characterization of `Real.HasAsymptoticDistribution`. -/
@[simp, grind =]
theorem hasAsymptoticDistribution_iff (x : ℕ → ℝ) (G : ℝ → ℝ) :
    HasAsymptoticDistribution x G ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter fun n : ℕ ↦ 0 ≤ x n ∧ x n ≤ t).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (G t)) :=
  Iff.rfl

/-- Agreement of distribution functions on $[0, 1]$ preserves
`Real.HasAsymptoticDistribution`. -/
theorem HasAsymptoticDistribution.congr_on_Icc {x : ℕ → ℝ} {G₁ G₂ : ℝ → ℝ}
    (hx : HasAsymptoticDistribution x G₁) (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, G₁ t = G₂ t) :
    HasAsymptoticDistribution x G₂ := by
  intro t ht
  simpa only [← h t ht] using hx t ht

/-- A sequence $x : \mathbb{N} \to \mathbb{R}$ has asymptotic density
$g : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ if $g$ is Lebesgue integrable and almost everywhere
nonnegative on $[0, 1]$ and $x$ has asymptotic distribution function
$t \mapsto \int_0^t g(u)\,du$ on $[0, 1]$. -/
def HasAsymptoticDensity (x : ℕ → ℝ) (g : ℝ → ℝ) : Prop :=
  MeasureTheory.IntegrableOn g (Set.Icc (0 : ℝ) 1) ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ g t) ∧
    HasAsymptoticDistribution x (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u)

/-- Definitional equality for `Real.HasAsymptoticDensity`. -/
theorem hasAsymptoticDensity_def (x : ℕ → ℝ) (g : ℝ → ℝ) :
    HasAsymptoticDensity x g =
      (MeasureTheory.IntegrableOn g (Set.Icc (0 : ℝ) 1) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ g t) ∧
        HasAsymptoticDistribution x (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u)) := by
  rfl

/-- Characterization of `Real.HasAsymptoticDensity`. -/
theorem hasAsymptoticDensity_iff (x : ℕ → ℝ) (g : ℝ → ℝ) :
    HasAsymptoticDensity x g ↔
      MeasureTheory.IntegrableOn g (Set.Icc (0 : ℝ) 1) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ g t) ∧
        HasAsymptoticDistribution x (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) :=
  Iff.rfl

/-- If $x$ has asymptotic density $g$, then $x$ has asymptotic distribution
$t \mapsto \int_0^t g(u)\,du$. -/
theorem HasAsymptoticDensity.hasAsymptoticDistribution {x : ℕ → ℝ} {g : ℝ → ℝ}
    (hx : HasAsymptoticDensity x g) :
    HasAsymptoticDistribution x (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) :=
  hx.2.2

/-- If $x$ has asymptotic density $g$, then $g$ is integrable on $[0, 1]$. -/
theorem HasAsymptoticDensity.integrableOn {x : ℕ → ℝ} {g : ℝ → ℝ}
    (hx : HasAsymptoticDensity x g) :
    MeasureTheory.IntegrableOn g (Set.Icc (0 : ℝ) 1) :=
  hx.1

/-- If $x$ has asymptotic density $g$, then $g$ is almost everywhere nonnegative on $[0, 1]$. -/
theorem HasAsymptoticDensity.ae_nonneg {x : ℕ → ℝ} {g : ℝ → ℝ}
    (hx : HasAsymptoticDensity x g) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ g t :=
  hx.2.1

/-! ### Periodic extension modulo one -/

/-- The $1$-periodic extension $x \mapsto g(\{x\})$ of a function $g : \mathbb{R} \to \mathbb{R}$
via the fractional part $\{x\} \in [0, 1)$. -/
noncomputable def periodicModOne (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (Int.fract x)

/-- Definitional equality for `Real.periodicModOne`. -/
theorem periodicModOne_def (g : ℝ → ℝ) (x : ℝ) :
    periodicModOne g x = g (Int.fract x) := by
  rfl

/-- Integer-translation invariance of `Real.periodicModOne`. -/
@[simp, grind =]
theorem periodicModOne_add_intCast (g : ℝ → ℝ) (x : ℝ) (k : ℤ) :
    periodicModOne g (x + k) = periodicModOne g x := by
  simp only [periodicModOne_def, Int.fract_add_intCast]

/-- Integer-subtraction invariance of `Real.periodicModOne`. -/
@[simp, grind =]
theorem periodicModOne_sub_intCast (g : ℝ → ℝ) (x : ℝ) (k : ℤ) :
    periodicModOne g (x - k) = periodicModOne g x := by
  simp only [periodicModOne_def, Int.fract_sub_intCast]

/-- Periodicity of `Real.periodicModOne` with period $1$. -/
@[simp, grind =]
theorem periodicModOne_add_one (g : ℝ → ℝ) (x : ℝ) :
    periodicModOne g (x + 1) = periodicModOne g x := by
  simp only [periodicModOne_def, Int.fract_add_one]

/-- Unit-shift invariance of `Real.periodicModOne`. -/
@[simp, grind =]
theorem periodicModOne_sub_one (g : ℝ → ℝ) (x : ℝ) :
    periodicModOne g (x - 1) = periodicModOne g x := by
  simp only [periodicModOne_def, Int.fract_sub_one]

/-- Idempotence of fractional-part composition in `Real.periodicModOne`. -/
@[simp, grind =]
theorem periodicModOne_fract (g : ℝ → ℝ) (x : ℝ) :
    periodicModOne g (Int.fract x) = periodicModOne g x := by
  simp only [periodicModOne_def, Int.fract_fract]

/-- On $[0, 1)$, `Real.periodicModOne g` agrees pointwise with $g$. -/
theorem periodicModOne_eq_of_mem_Ico (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    periodicModOne g x = g x := by
  rw [periodicModOne_def, Int.fract_eq_self.mpr hx]

/-- On $[0, 1]$, `Real.periodicModOne g` agrees Lebesgue-almost everywhere with $g$. -/
theorem periodicModOne_ae_eq_on_Icc (g : ℝ → ℝ) :
    periodicModOne g =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] g := by
  have hmem :
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Icc (0 : ℝ) 1 :=
    MeasureTheory.ae_restrict_mem measurableSet_Icc
  have hne : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), x ≠ (1 : ℝ) := by
    rw [MeasureTheory.ae_iff]
    have heq : {a : ℝ | ¬ (a ≠ (1 : ℝ))} = {(1 : ℝ)} := by
      ext a
      simp
    rw [heq, ← nonpos_iff_eq_zero]
    exact (MeasureTheory.Measure.restrict_le_self {(1 : ℝ)}).trans_eq Real.volume_singleton
  filter_upwards [hmem, hne] with x hx1 hx2
  exact periodicModOne_eq_of_mem_Ico g ⟨hx1.1, lt_of_le_of_ne hx1.2 hx2⟩

/-- If $g$ is integrable on $[0, 1]$, then its $1$-periodic extension `Real.periodicModOne g` is
almost everywhere strongly measurable on $\mathbb{R}$ with respect to Lebesgue measure. -/
theorem aestronglyMeasurable_periodicModOne_of_integrableOn {g : ℝ → ℝ}
    (hg : MeasureTheory.IntegrableOn g (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.AEStronglyMeasurable (periodicModOne g) MeasureTheory.volume := by
  let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)
  have hg₀ : MeasureTheory.AEStronglyMeasurable g μ₀ :=
    hg.aestronglyMeasurable.mono_measure
      (MeasureTheory.Measure.restrict_mono Set.Ico_subset_Icc_self le_rfl)
  let g' : ℝ → ℝ := hg₀.mk g
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun x : ℝ ↦ g' (Int.fract x))
      MeasureTheory.volume :=
    (hg₀.stronglyMeasurable_mk.comp_measurable measurable_fract).aestronglyMeasurable
  have hae : periodicModOne g =ᵐ[MeasureTheory.volume] fun x : ℝ ↦ g' (Int.fract x) := by
    change ∀ᵐ x ∂MeasureTheory.volume, periodicModOne g x = g' (Int.fract x)
    rw [MeasureTheory.ae_iff]
    let S : Set ℝ := {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧ g y ≠ g' y}
    have hS : MeasureTheory.volume S = 0 := by
      have hae₀ : ∀ᵐ y ∂μ₀, g y = g' y := hg₀.ae_eq_mk
      rw [MeasureTheory.ae_iff,
        MeasureTheory.Measure.restrict_apply₀' measurableSet_Ico.nullMeasurableSet] at hae₀
      have hS_eq : S = Set.Ico 0 1 ∩ {a : ℝ | ¬ g a = g' a} := by
        ext y
        rfl
      rw [hS_eq, Set.inter_comm]
      exact hae₀
    have hsub : {x : ℝ | ¬ (periodicModOne g x = g' (Int.fract x))} ⊆
        ⋃ k : ℤ, (fun y : ℝ ↦ y + (k : ℝ)) '' S := by
      intro x hx
      rw [Set.mem_ofPred_eq, periodicModOne_def] at hx
      refine Set.mem_iUnion.mpr ⟨⌊x⌋, Int.fract x, ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, hx⟩,
        Int.fract_add_floor x⟩
    refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun k ↦ ?_)
    have himg : (fun y : ℝ ↦ y + (k : ℝ)) '' S = (fun x : ℝ ↦ x + (-(k : ℝ))) ⁻¹' S := by
      ext x
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [Set.mem_preimage] using hy
      · intro hx
        refine ⟨x + (-(k : ℝ)), hx, ?_⟩
        ring
    rw [himg]
    have hmp := MeasureTheory.measurePreserving_add_right MeasureTheory.volume (-(k : ℝ))
    rw [hmp.measure_preimage (MeasureTheory.NullMeasurableSet.of_null hS)]
    exact hS
  exact hmeas.congr hae.symm

/-! ### Benchmark sanity lemmas -/

/-- Exact evaluation of `Real.inhomPairCorrelationCount` on a constant sequence for $N \ge 1$. -/
theorem inhomPairCorrelationCount_const (c γ s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    inhomPairCorrelationCount (fun _ ↦ c) γ s N =
      if distInt γ ≤ s / (N : ℝ) then (N : ℝ) - 1 else 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inhomPairCorrelationCount_def]
  split_ifs with h
  · have hfilter :
        ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
          p.1 ≠ p.2 ∧ distInt ((fun _ : ℕ ↦ c) p.1 - (fun _ : ℕ ↦ c) p.2 - γ) ≤
            s / (N : ℝ)) =
          (Finset.Icc 1 N).offDiag := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, sub_self, zero_sub,
        distInt_neg, h, and_true, and_assoc]
    rw [hfilter, card_offDiag_Icc_one, sub_div, mul_div_cancel_right₀ _ hN_ne, div_self hN_ne]
  · have hempty :
        ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
          p.1 ≠ p.2 ∧ distInt ((fun _ : ℕ ↦ c) p.1 - (fun _ : ℕ ↦ c) p.2 - γ) ≤
            s / (N : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      simp only [sub_self, zero_sub, distInt_neg] at hp
      exact h hp.2
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- No constant sequence has inhomogeneous Poissonian pair correlations for any offset
$\gamma \in \mathbb{R}$. -/
theorem not_hasInhomPoissonianPairCorrelations_const (c γ : ℝ) :
    ¬ HasInhomPoissonianPairCorrelations (fun _ ↦ c) γ := by
  intro hc
  rw [hasInhomPoissonianPairCorrelations_iff] at hc
  rcases eq_or_lt_of_le (distInt_nonneg γ) with hdist | hdist
  · obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hc 1 zero_lt_one) 1 zero_lt_one
    set N : ℕ := max N₀ 4
    have hN1 : 1 ≤ N := by omega
    have hN4 : 4 ≤ N := le_max_right N₀ 4
    have hle : distInt γ ≤ 1 / (N : ℝ) := by
      rw [← hdist]
      positivity
    have hval : inhomPairCorrelationCount (fun _ ↦ c) γ 1 N = (N : ℝ) - 1 := by
      rw [inhomPairCorrelationCount_const c γ 1 hN1]
      split_ifs
      rfl
    have hlt := hN₀ N (le_max_left N₀ 4)
    rw [hval, Real.dist_eq, abs_lt] at hlt
    have hN_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    linarith
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / distInt γ)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hc 1 zero_lt_one) 1 zero_lt_one
    set N : ℕ := max (max N₀ N₁) 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN0_le : (N₀ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_left N₀ N₁).trans (le_max_left _ 1)
    have hdiv : 1 / (N : ℝ) < distInt γ :=
      (div_lt_comm₀ hdist hN_pos).mp (lt_of_lt_of_le hN₀ hN0_le)
    have hval : inhomPairCorrelationCount (fun _ ↦ c) γ 1 N = 0 := by
      rw [inhomPairCorrelationCount_const c γ 1 hN1]
      split_ifs with h
      · exact absurd h (not_le.mpr hdiv)
      · rfl
    have hlt := hN₁ N ((le_max_right N₀ N₁).trans (le_max_left _ 1))
    rw [hval, Real.dist_eq, abs_lt] at hlt
    linarith

/-- For any non-integer offset $\gamma$ ($\|\gamma\| > 0$), the lower pair correlation of any
constant sequence vanishes. -/
theorem lowerPairCorrelation_const_zero (c : ℝ) {γ : ℝ} (hγ : 0 < distInt γ) (s : ℝ) :
    lowerPairCorrelation (fun _ ↦ c) γ s = 0 := by
  refine lowerPairCorrelation_eq_zero_of_eventually_zero ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (s / distInt γ)
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN0 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left N₀ 1) hN
  have hdiv : s / (N : ℝ) < distInt γ := (div_lt_comm₀ hγ hN_pos).mp (lt_of_lt_of_le hN₀ hN0)
  rw [inhomPairCorrelationCount_const c γ s hN1]
  split_ifs with h
  · exact absurd h (not_le.mpr hdiv)
  · rfl

end Real
