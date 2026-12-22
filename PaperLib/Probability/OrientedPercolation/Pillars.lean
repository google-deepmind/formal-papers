module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.OrientedPercolation.Basic

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Published Pillars: Critical Oriented Box Crossings and Geometric-Defect Oriented Bond Percolation

This module states two peer-reviewed probability-theory pillars on the rotated even space-time
lattice $\widetilde{\mathbb{Z}}^2_+$ (`ProbabilityTheory.EvenLatticeSite`) as universally sound
`PaperLib` megatheorems on canonical Bernoulli and geometric-defect carriers, together with
their `@[megatheorem_corollary]` consequences:

1. **Critical oriented site percolation box-crossing property**:
   `ProbabilityTheory.duminilCopin_tassion_teixeira_critical_box_crossing` (Duminil-Copin, Tassion
   & Teixeira 2018), establishing uniform Russo–Seymour–Welsh crossing probability lower bounds at
   criticality $p = \widetilde{p}_c^{\mathrm{site}}$ across vertical $w_n \times 3n$ and rightward/
   leftward $3 w_n \times n$ parallelogram boxes at scales $\varepsilon n^{2/5} \le w_n \le
   n^{1 - \varepsilon}$.
2. **Quenched survival of oriented bond percolation with i.i.d. geometric time-layer defects**:
   `ProbabilityTheory.hilario_sa_sanchis_teixeira_geometric_defects` (Hilário, Sá, Sanchis &
   Teixeira 2026), establishing almost-sure quenched survival from the origin under i.i.d.
   $\mathrm{Geom}(1 - \theta)$ layer defects when $\theta \in (0, c]$ and $p \in [1 - c, 1]$.
3. **Ergonomic `@[megatheorem_corollary]` consequences**:
   - `ProbabilityTheory.duminilCopin_tassion_teixeira_origin`: critical box-crossing bounds
     anchored at the space-time origin $(0, 0)$;
   - `ProbabilityTheory.duminilCopin_tassion_teixeira_inhomogeneous_ge`: box-crossing lower bounds
     under any inhomogeneous site density profile $q \ge \widetilde{p}_c^{\mathrm{site}}$ via
     monotone Bernoulli coupling;
   - `ProbabilityTheory.duminilCopin_tassion_teixeira_ge_crit`: homogeneous supercritical and
     critical box-crossing lower bounds for all $p \ge \widetilde{p}_c^{\mathrm{site}}$;
   - `ProbabilityTheory.hilario_sa_sanchis_teixeira_integral_pos`: strict positivity of the
     annealed survival probability $\int \mathbb{P}_p^\zeta(0 \to \infty)\,
     \mathrm{d}\nu_\theta(\zeta) > 0$.

## Main declarations

- Megatheorems: `ProbabilityTheory.duminilCopin_tassion_teixeira_critical_box_crossing`,
  `ProbabilityTheory.hilario_sa_sanchis_teixeira_geometric_defects`.
- Corollaries: `ProbabilityTheory.duminilCopin_tassion_teixeira_origin`,
  `ProbabilityTheory.duminilCopin_tassion_teixeira_inhomogeneous_ge`,
  `ProbabilityTheory.duminilCopin_tassion_teixeira_ge_crit`,
  `ProbabilityTheory.hilario_sa_sanchis_teixeira_integral_pos`.

## References

* Lucas Leproult, Maria Eulália Vares, *Critical oriented percolation enhanced along random
  supercritical horizontal lines*, arXiv:2610.18312 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

/-! ### Section 1: Published Oriented Percolation Megatheorems -/

section Megatheorems

/-- **Critical Box-Crossing Property for Two-Dimensional Oriented Site Percolation**:
at the critical oriented site parameter `orientedSiteCritUnit` on $\widetilde{\mathbb{Z}}^2_+$,
there exist $\varepsilon \in (0, 1 / 2]$ and $N_0 \in \mathbb{N}$ such that for every integer scale
$n \ge N_0$, there is a characteristic horizontal scale $w \in \mathbb{Z}$ satisfying
$\varepsilon n^{2/5} \le w \le n^{1 - \varepsilon}$ for which every base point $z \in \mathbb{R}^2$
with $z_2 \ge 0$ enjoys rightward $3w \times n$, vertical $w \times 3n$, and leftward $3w \times n$
box-crossing probabilities at least $\varepsilon$.

Reference: H. Duminil-Copin, V. Tassion, and A. Teixeira, "The box-crossing property for critical
two-dimensional oriented percolation," *Probab. Theory Related Fields* 171 (2018), 685–708. -/
megatheorem duminilCopin_tassion_teixeira_critical_box_crossing :
    ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ 1 ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ w : ℤ, ε * (n : ℝ) ^ ((2 : ℝ) * (5 : ℝ)⁻¹) ≤ (w : ℝ) ∧
          (w : ℝ) ≤ (n : ℝ) ^ (1 - ε) ∧
          ∀ z : ℝ × ℝ, 0 ≤ z.2 →
            ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
              (rightCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) ∧
            ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
              (vertCrossEvent (parallelogramBox z ((w : ℝ), 0) (0, 3 * (n : ℝ)))) ∧
            ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
              (leftCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ))))

/-- **Quenched Survival of Oriented Bond Percolation with Geometric Time-Layer Defects**:
there exists $c \in (0, 1)$ such that for every bond parameter $p \in [0, 1]$ with $1 - c \le p$
and every geometric tail parameter $\theta \in (0, c]$, for `geometricDefectMeasure θ`-almost every
layer defect sequence $\zeta : \mathbb{N} \to \mathbb{N}$, the quenched bond percolation measure
`quenchedDefectBondMeasure p ζ` assigns strictly positive probability to an infinite open oriented
bond ray starting at `originEvenSite`.

Reference: M. R. Hilário, M. Sá, R. Sanchis, and A. Teixeira, "Percolation on stretched lattices:
a static renormalization approach," *Probab. Theory Related Fields* 195 (2026), 451–496,
Theorem 8.2. -/
megatheorem hilario_sa_sanchis_teixeira_geometric_defects :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (p : unitInterval) (θ : ℝ),
        0 < θ → θ ≤ c → 1 - c ≤ (p : ℝ) →
          ∀ᵐ ζ ∂geometricDefectMeasure θ,
            0 < (quenchedDefectBondMeasure p ζ).real
              {ω | HasInfiniteOrientedBondRay ω originEvenSite}

end Megatheorems

/-! ### Section 2: Ergonomic Interfaces and `@[megatheorem_corollary]` Consequences -/

section Corollaries

/-- Critical box-crossing lower bounds specialized to boxes anchored at the origin $(0, 0)$. -/
@[megatheorem_corollary]
theorem duminilCopin_tassion_teixeira_origin :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ w : ℤ, ε * (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (w : ℝ) ∧
          (w : ℝ) ≤ (n : ℝ) ^ (1 - ε) ∧
          ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
            (rightCrossEvent (parallelogramBox (0, 0) (3 * (w : ℝ), 0) (0, (n : ℝ)))) ∧
          ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
            (vertCrossEvent (parallelogramBox (0, 0) ((w : ℝ), 0) (0, 3 * (n : ℝ)))) ∧
          ε ≤ (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
            (leftCrossEvent (parallelogramBox (0, 0) (3 * (w : ℝ), 0) (0, (n : ℝ)))) := by
  obtain ⟨ε, hε0, hε1, N₀, hN₀⟩ := duminilCopin_tassion_teixeira_critical_box_crossing
  refine ⟨ε, hε0, by linarith, N₀, fun n hn ↦ ?_⟩
  obtain ⟨w, hw_lo, hw_hi, hz⟩ := hN₀ n hn
  rw [← div_eq_mul_inv] at hw_lo
  exact ⟨w, hw_lo, hw_hi, hz (0, 0) le_rfl⟩

/-- **Inhomogeneous supercritical/critical box-crossing lower bounds**: for every inhomogeneous site
density profile $q : \widetilde{\mathbb{Z}}^2_+ \to [0, 1]$ dominating `orientedSiteCritUnit`
pointwise, the three Duminil-Copin–Tassion–Teixeira crossing probability lower bounds hold under
`bernoulliProdMeasure q`. -/
@[megatheorem_corollary]
theorem duminilCopin_tassion_teixeira_inhomogeneous_ge :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ w : ℤ, ε * (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (w : ℝ) ∧
          (w : ℝ) ≤ (n : ℝ) ^ (1 - ε) ∧
          ∀ (q : EvenLatticeSite → unitInterval),
            (∀ u : EvenLatticeSite, orientedSiteCritUnit ≤ q u) →
            ∀ z : ℝ × ℝ, 0 ≤ z.2 →
              ε ≤ (bernoulliProdMeasure q).real
                (rightCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) ∧
              ε ≤ (bernoulliProdMeasure q).real
                (vertCrossEvent (parallelogramBox z ((w : ℝ), 0) (0, 3 * (n : ℝ)))) ∧
              ε ≤ (bernoulliProdMeasure q).real
                (leftCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) := by
  obtain ⟨ε, hε0, hε1, N₀, hN₀⟩ := duminilCopin_tassion_teixeira_critical_box_crossing
  refine ⟨ε, hε0, by linarith, N₀, fun n hn ↦ ?_⟩
  obtain ⟨w, hw_lo, hw_hi, hz⟩ := hN₀ n hn
  rw [← div_eq_mul_inv] at hw_lo
  refine ⟨w, hw_lo, hw_hi, fun q hq z hz0 ↦ ?_⟩
  obtain ⟨hR, hV, hL⟩ := hz z hz0
  have hmono_right :
      (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (rightCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) ≤
      (bernoulliProdMeasure q).real
        (rightCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) := by
    rw [bernoulliHomMeasure_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (bernoulliProdMeasure_mono_of_isUpperSet hq (isUpperSet_rightCrossEvent _)
        (measurableSet_rightCrossEvent_parallelogramBox _ _ _))
  have hmono_vert :
      (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (vertCrossEvent (parallelogramBox z ((w : ℝ), 0) (0, 3 * (n : ℝ)))) ≤
      (bernoulliProdMeasure q).real
        (vertCrossEvent (parallelogramBox z ((w : ℝ), 0) (0, 3 * (n : ℝ)))) := by
    rw [bernoulliHomMeasure_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (bernoulliProdMeasure_mono_of_isUpperSet hq (isUpperSet_vertCrossEvent _)
        (measurableSet_vertCrossEvent_parallelogramBox _ _ _))
  have hmono_left :
      (bernoulliHomMeasure EvenLatticeSite orientedSiteCritUnit).real
        (leftCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) ≤
      (bernoulliProdMeasure q).real
        (leftCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) := by
    rw [bernoulliHomMeasure_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (bernoulliProdMeasure_mono_of_isUpperSet hq (isUpperSet_leftCrossEvent _)
        (measurableSet_leftCrossEvent_parallelogramBox _ _ _))
  exact ⟨hR.trans hmono_right, hV.trans hmono_vert, hL.trans hmono_left⟩

/-- Homogeneous box-crossing lower bounds for every parameter
$p \ge \widetilde{p}_c^{\mathrm{site}}$. -/
@[megatheorem_corollary]
theorem duminilCopin_tassion_teixeira_ge_crit :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ w : ℤ, ε * (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (w : ℝ) ∧
          (w : ℝ) ≤ (n : ℝ) ^ (1 - ε) ∧
          ∀ (p : unitInterval), orientedSiteCritUnit ≤ p →
            ∀ z : ℝ × ℝ, 0 ≤ z.2 →
              ε ≤ (bernoulliHomMeasure EvenLatticeSite p).real
                (rightCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) ∧
              ε ≤ (bernoulliHomMeasure EvenLatticeSite p).real
                (vertCrossEvent (parallelogramBox z ((w : ℝ), 0) (0, 3 * (n : ℝ)))) ∧
              ε ≤ (bernoulliHomMeasure EvenLatticeSite p).real
                (leftCrossEvent (parallelogramBox z (3 * (w : ℝ), 0) (0, (n : ℝ)))) := by
  obtain ⟨ε, hε0, hε1, N₀, hN₀⟩ := duminilCopin_tassion_teixeira_inhomogeneous_ge
  exact ⟨ε, hε0, hε1, N₀, fun n hn ↦
    let ⟨w, hw_lo, hw_hi, hq⟩ := hN₀ n hn
    ⟨w, hw_lo, hw_hi, fun p hp z hz0 ↦ hq (fun _ ↦ p) (fun _ ↦ hp) z hz0⟩⟩

/-- **Annealed Survival Positivity under Geometric Time-Layer Defects**:
for the constant $c \in (0, 1)$ of `hilario_sa_sanchis_teixeira_geometric_defects`, whenever
$0 < \theta \le c$ and $1 - c \le p$, the annealed infinite-ray survival expectation
$\int \mathbb{P}_p^\zeta(0 \to \infty)\,\mathrm{d}\nu_\theta(\zeta)$ is strictly positive. -/
@[megatheorem_corollary]
theorem hilario_sa_sanchis_teixeira_integral_pos :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (p : unitInterval) (θ : ℝ),
        0 < θ → θ ≤ c → 1 - c ≤ (p : ℝ) →
          0 < ∫ ζ, (quenchedDefectBondMeasure p ζ).real
            {ω | HasInfiniteOrientedBondRay ω originEvenSite}
            ∂geometricDefectMeasure θ := by
  obtain ⟨c, hc0, hc1, hmain⟩ := hilario_sa_sanchis_teixeira_geometric_defects
  refine ⟨c, hc0, hc1, fun p θ hθ0 hθc hp ↦ ?_⟩
  let f : (ℕ → ℕ) → ℝ := fun ζ ↦
    (quenchedDefectBondMeasure p ζ).real {ω | HasInfiniteOrientedBondRay ω originEvenSite}
  have hf_meas : Measurable f := measurable_quenchedDefectBondMeasure_real_ray p originEvenSite
  have hf_int : Integrable f (geometricDefectMeasure θ) :=
    Integrable.of_bound hf_meas.stronglyMeasurable.aestronglyMeasurable 1
      (ae_of_all _ fun ζ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (prob_le_one.trans_eq ENNReal.ofReal_one.symm))
  have hae : ∀ᵐ ζ ∂geometricDefectMeasure θ, 0 < f ζ := hmain p θ hθ0 hθc hp
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ measureReal_nonneg) hf_int]
  by_contra hle
  push Not at hle
  have hsup0 : geometricDefectMeasure θ (Function.support f) = 0 := nonpos_iff_eq_zero.mp hle
  have hcompl0 : geometricDefectMeasure θ {ζ | ¬ 0 < f ζ} = 0 := ae_iff.mp hae
  have huniv : (Set.univ : Set (ℕ → ℕ)) ⊆ {ζ | ¬ 0 < f ζ} ∪ Function.support f := fun ζ _ ↦ by
    by_cases hpos : 0 < f ζ
    · exact .inr hpos.ne'
    · exact .inl hpos
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc
      (1 : ℝ≥0∞) = geometricDefectMeasure θ Set.univ := measure_univ.symm
      _ ≤ geometricDefectMeasure θ ({ζ | ¬ 0 < f ζ} ∪ Function.support f) := measure_mono huniv
      _ ≤ geometricDefectMeasure θ {ζ | ¬ 0 < f ζ} +
            geometricDefectMeasure θ (Function.support f) := measure_union_le _ _
      _ = 0 := by rw [hcompl0, hsup0, add_zero]
  exact zero_ne_one (nonpos_iff_eq_zero.mp h1).symm

end Corollaries

end ProbabilityTheory
