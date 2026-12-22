module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Probability.Distributions.TruncatedLaplace
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Truncated Laplace Differential Privacy and Parallel Composition

This module develops single-coordinate $\ell_1$-bounded adjacency, parallel (unique-coordinate
and disjoint-block) product composition for $(\varepsilon, \delta)$-indistinguishability, scalar
and vector truncated Laplace differential privacy, and positive/negative scale-sharpness
witnesses.

## Main declarations

- `InformationTheory.CoordinateAdj` and `InformationTheory.coordinateAdj_iff_sum_abs_le`:
  single-coordinate $\ell_1$-bounded adjacency API and finite-sum equivalence.
- `InformationTheory.IsApproxIndistinguishable.pi_of_unique_diff`,
  `InformationTheory.not_pi_of_unique_diff_without_prob`,
  `InformationTheory.isApproxIndistinguishable_pi_of_disjoint`,
  `InformationTheory.isDifferentiallyPrivate_pi_of_partition`, and
  `InformationTheory.isDifferentiallyPrivate_pi_of_coordinateAdj`: parallel product composition
  and non-probability sharpness.
- `InformationTheory.isApproxIndistinguishable_truncatedLaplaceMeasure`,
  `InformationTheory.isApproxIndistinguishable_truncatedLaplaceMeasure_of_params`,
  `InformationTheory.isApproxIndistinguishable_truncatedLaplacePiMeasure`, and
  `InformationTheory.isDifferentiallyPrivate_truncatedLaplacePi`: scalar and vector truncated
  Laplace privacy guarantees at calibrated truncation radius.
- `InformationTheory.isApproxIndistinguishable_truncatedLaplaceMeasure_one_one_tenth` and
  `InformationTheory.not_isApproxIndistinguishable_truncatedLaplaceMeasure_large_scale`:
  positive ($\sigma = 1$) and negative ($\sigma = 100$) scale-sharpness witnesses.

## References

* Alexander Benvenuti, Brendan Bialy, Miriam Dennis, Matthew Hale, *Guaranteed Feasibility in
  Differentially Private Linearly Constrained Convex Optimization*, arXiv:2409.08364 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Single-coordinate $\ell_1$-bounded adjacency -/

section CoordinateAdjacency

/-- Two vectors $v, w : \iota \to \mathbb{R}$ are single-coordinate $k$-adjacent if they agree
outside at most one coordinate $j \in \iota$ and satisfy $|v_j - w_j| \le k$. -/
def CoordinateAdj {ι : Type*} (k : ℝ) (v w : ι → ℝ) : Prop :=
  ∃ j : ι, (∀ i : ι, i ≠ j → v i = w i) ∧ |v j - w j| ≤ k

/-- Unfolding formula for `InformationTheory.CoordinateAdj`. -/
lemma coordinateAdj_def {ι : Type*} (k : ℝ) (v w : ι → ℝ) :
    CoordinateAdj k v w = (∃ j : ι, (∀ i : ι, i ≠ j → v i = w i) ∧ |v j - w j| ≤ k) := by
  rfl

/-- Characterization of `InformationTheory.CoordinateAdj`. -/
@[grind =]
lemma coordinateAdj_iff {ι : Type*} (k : ℝ) (v w : ι → ℝ) :
    CoordinateAdj k v w ↔ ∃ j : ι, (∀ i : ι, i ≠ j → v i = w i) ∧ |v j - w j| ≤ k :=
  Iff.rfl

/-- On a finite index type $\iota$, single-coordinate $k$-adjacency is equivalent to agreeing
outside some coordinate $j$ while having total $\ell_1$-distance at most $k$. -/
lemma coordinateAdj_iff_sum_abs_le {ι : Type*} [Fintype ι] (k : ℝ) (v w : ι → ℝ) :
    CoordinateAdj k v w ↔
      ∃ j : ι, (∀ i : ι, i ≠ j → v i = w i) ∧ ∑ i : ι, |v i - w i| ≤ k := by
  refine exists_congr fun j ↦ and_congr_right fun hEq ↦ ?_
  have hsum : ∑ i : ι, |v i - w i| = |v j - w j| := by
    refine Finset.sum_eq_single j (fun i _ hi ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)
    rw [hEq i hi, sub_self, abs_zero]
  rw [hsum]

/-- Single-coordinate $k$-adjacency forces $0 \le k$. -/
lemma CoordinateAdj.nonneg {ι : Type*} {k : ℝ} {v w : ι → ℝ} (h : CoordinateAdj k v w) :
    0 ≤ k := by
  rcases h with ⟨_, _, hle⟩
  exact (abs_nonneg _).trans hle

/-- Symmetry of `InformationTheory.CoordinateAdj`. -/
lemma CoordinateAdj.symm {ι : Type*} {k : ℝ} {v w : ι → ℝ} (h : CoordinateAdj k v w) :
    CoordinateAdj k w v := by
  rcases h with ⟨j, hEq, hle⟩
  exact ⟨j, fun i hi ↦ (hEq i hi).symm, by simpa [abs_sub_comm] using hle⟩

/-- Symmetry equivalence for `InformationTheory.CoordinateAdj`. -/
lemma coordinateAdj_comm {ι : Type*} (k : ℝ) (v w : ι → ℝ) :
    CoordinateAdj k v w ↔ CoordinateAdj k w v :=
  ⟨CoordinateAdj.symm, CoordinateAdj.symm⟩

/-- Reflexivity of `InformationTheory.CoordinateAdj` on a nonempty index type for $0 \le k$. -/
lemma coordinateAdj_refl {ι : Type*} [Nonempty ι] {k : ℝ} (hk : 0 ≤ k) (v : ι → ℝ) :
    CoordinateAdj k v v := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact ⟨j, fun _ _ ↦ rfl, by simpa using hk⟩

/-- Radius monotonicity of `InformationTheory.CoordinateAdj`. -/
lemma CoordinateAdj.mono {ι : Type*} {k₁ k₂ : ℝ} {v w : ι → ℝ}
    (h : CoordinateAdj k₁ v w) (hk : k₁ ≤ k₂) : CoordinateAdj k₂ v w := by
  rcases h with ⟨j, hEq, hle⟩
  exact ⟨j, hEq, hle.trans hk⟩

/-- On a finite index type $\iota$, single-coordinate $k$-adjacency bounds the $\ell_1$-distance
$\sum_{i \in \iota} |v_i - w_i| \le k$. -/
lemma CoordinateAdj.sum_abs_sub_le {ι : Type*} [Fintype ι] {k : ℝ} {v w : ι → ℝ}
    (h : CoordinateAdj k v w) : ∑ i : ι, |v i - w i| ≤ k := by
  obtain ⟨_, _, hsum⟩ := (coordinateAdj_iff_sum_abs_le k v w).mp h
  exact hsum

/-- Updating a single coordinate $j$ by at most $k$ produces a $k$-adjacent vector. -/
lemma coordinateAdj_update {ι : Type*} [DecidableEq ι] (v : ι → ℝ) (j : ι) {x k : ℝ}
    (hx : |v j - x| ≤ k) : CoordinateAdj k v (Function.update v j x) :=
  ⟨j, fun i hi ↦ (Function.update_of_ne hi x v).symm, by simpa using hx⟩

end CoordinateAdjacency

/-! ### Parallel composition for approximate indistinguishability -/

section ParallelComposition

private lemma prod_left_le_ennreal {Θ₁ Θ₂ : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    {ε δ : ℝ} {P₁ Q₁ : Measure Θ₁} {ν : Measure Θ₂} [IsProbabilityMeasure ν]
    (h : IsApproxIndistinguishable ε δ P₁ Q₁) {E : Set (Θ₁ × Θ₂)} (hE : MeasurableSet E) :
    (P₁.prod ν) E ≤ ENNReal.ofReal (Real.exp ε) * (Q₁.prod ν) E + ENNReal.ofReal δ := by
  have : IsFiniteMeasure P₁ := h.isFiniteMeasure_left
  have : IsFiniteMeasure Q₁ := h.isFiniteMeasure_right
  have hδ : 0 ≤ δ := by
    have h0 := (h.approxIndistinguishableReal MeasurableSet.empty).1
    simpa using h0
  rw [Measure.prod_apply_symm hE, Measure.prod_apply_symm hE]
  have hslice : ∀ y : Θ₂,
      P₁ ((fun x ↦ (x, y)) ⁻¹' E) ≤
        ENNReal.ofReal (Real.exp ε) * Q₁ ((fun x ↦ (x, y)) ⁻¹' E) + ENNReal.ofReal δ := by
    intro y
    have hEy : MeasurableSet ((fun x : Θ₁ ↦ (x, y)) ⁻¹' E) :=
      hE.preimage (measurable_id.prodMk measurable_const)
    have hreal := (h.approxIndistinguishableReal hEy).1
    have hof := ENNReal.ofReal_le_ofReal hreal
    rwa [ofReal_measureReal,
      ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg ε) measureReal_nonneg) hδ,
      ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal] at hof
  calc
    ∫⁻ y, P₁ ((fun x ↦ (x, y)) ⁻¹' E) ∂ν
        ≤ ∫⁻ y, ENNReal.ofReal (Real.exp ε) * Q₁ ((fun x ↦ (x, y)) ⁻¹' E) +
            ENNReal.ofReal δ ∂ν := lintegral_mono hslice
    _ = ∫⁻ y, ENNReal.ofReal (Real.exp ε) * Q₁ ((fun x ↦ (x, y)) ⁻¹' E) ∂ν +
          ∫⁻ _, ENNReal.ofReal δ ∂ν := lintegral_add_right _ measurable_const
    _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ y, Q₁ ((fun x ↦ (x, y)) ⁻¹' E) ∂ν +
          ENNReal.ofReal δ := by
      rw [lintegral_const_mul _ (measurable_measure_prodMk_right hE), lintegral_const,
        measure_univ, mul_one]

/-- Left binary product composition: if $P_1 \approx_{\varepsilon, \delta} Q_1$ and $\nu$ is a
probability measure, then $P_1 \otimes \nu \approx_{\varepsilon, \delta} Q_1 \otimes \nu$. -/
theorem IsApproxIndistinguishable.prod_left {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {ε δ : ℝ}
    {P₁ Q₁ : Measure Θ₁} {ν : Measure Θ₂} [IsProbabilityMeasure ν]
    (h : IsApproxIndistinguishable ε δ P₁ Q₁) :
    IsApproxIndistinguishable ε δ (P₁.prod ν) (Q₁.prod ν) := by
  have : IsFiniteMeasure P₁ := h.isFiniteMeasure_left
  have : IsFiniteMeasure Q₁ := h.isFiniteMeasure_right
  have hδ : 0 ≤ δ := by
    have h0 := (h.approxIndistinguishableReal MeasurableSet.empty).1
    simpa using h0
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top (Q₁.prod ν) E), ENNReal.ofReal_ne_top⟩) (prod_left_le_ennreal h hE)
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top (P₁.prod ν) E), ENNReal.ofReal_ne_top⟩) (prod_left_le_ennreal h.symm hE)
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Q₁.prod ν) E))
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε), ENNReal.toReal_ofReal hδ,
    ← measureReal_def, ← measureReal_def] at h1
  rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P₁.prod ν) E))
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε), ENNReal.toReal_ofReal hδ,
    ← measureReal_def, ← measureReal_def] at h2
  exact (approxIndistinguishableReal_iff _ _ _ _).mpr ⟨h1, h2⟩

/-- Right binary product composition: if $P_2 \approx_{\varepsilon, \delta} Q_2$ and $\mu$ is a
probability measure, then $\mu \otimes P_2 \approx_{\varepsilon, \delta} \mu \otimes Q_2$. -/
theorem IsApproxIndistinguishable.prod_right {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {ε δ : ℝ}
    {μ : Measure Θ₁} [IsProbabilityMeasure μ] {P₂ Q₂ : Measure Θ₂}
    (h : IsApproxIndistinguishable ε δ P₂ Q₂) :
    IsApproxIndistinguishable ε δ (μ.prod P₂) (μ.prod Q₂) := by
  have : IsFiniteMeasure P₂ := h.isFiniteMeasure_left
  have : IsFiniteMeasure Q₂ := h.isFiniteMeasure_right
  have hswapP : (P₂.prod μ).map Prod.swap = μ.prod P₂ := Measure.prod_swap
  have hswapQ : (Q₂.prod μ).map Prod.swap = μ.prod Q₂ := Measure.prod_swap
  rw [← hswapP, ← hswapQ]
  exact h.prod_left.map measurable_swap

private lemma tprod_univ_eq {ι : Type*} {X : ι → Type*} :
    ∀ l : List ι, Set.tprod l (fun i ↦ (Set.univ : Set (X i))) = Set.univ
  | [] => rfl
  | _ :: l => by simp [Set.tprod, tprod_univ_eq l]

private lemma isProbabilityMeasure_tprod {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (l : List ι) : IsProbabilityMeasure (Measure.tprod l P) := by
  refine ⟨?_⟩
  rw [← tprod_univ_eq l, Measure.tprod_tprod]
  induction l with
  | nil => simp
  | cons _ _ _ => simp

private lemma tprod_congr_of_forall_mem {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {P Q : ∀ i, Measure (X i)} :
    ∀ {l : List ι}, (∀ i ∈ l, P i = Q i) → Measure.tprod l P = Measure.tprod l Q
  | [], _ => rfl
  | i :: l, h => by
    rw [Measure.tprod_cons, Measure.tprod_cons, h i List.mem_cons_self,
      tprod_congr_of_forall_mem (fun j hj ↦ h j (List.mem_cons_of_mem i hj))]

private lemma isApproxIndistinguishable_tprod_of_unique_diff {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {P Q : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {i₀ : ι}
    (hEq : ∀ i, i ≠ i₀ → P i = Q i) (h₀ : IsApproxIndistinguishable ε δ (P i₀) (Q i₀)) :
    ∀ l : List ι, l.Nodup →
      IsApproxIndistinguishable ε δ (Measure.tprod l P) (Measure.tprod l Q)
  | [], _ => by
    have : IsProbabilityMeasure (Measure.tprod [] P) := isProbabilityMeasure_tprod P []
    exact isApproxIndistinguishable_refl _ hε hδ
  | i :: l, hl => by
    rw [List.nodup_cons] at hl
    obtain ⟨hi, hl'⟩ := hl
    rw [Measure.tprod_cons, Measure.tprod_cons]
    by_cases hii₀ : i = i₀
    · subst hii₀
      have htprod : Measure.tprod l P = Measure.tprod l Q :=
        tprod_congr_of_forall_mem fun j hj ↦ hEq j fun heq ↦ hi (heq ▸ hj)
      have : IsProbabilityMeasure (Measure.tprod l Q) := isProbabilityMeasure_tprod Q l
      rw [htprod]
      exact h₀.prod_left
    · have ih := isApproxIndistinguishable_tprod_of_unique_diff hε hδ hEq h₀ l hl'
      rw [hEq i hii₀]
      exact ih.prod_right

/-- Unique-coordinate finite product composition: if $(P_i)_{i \in \iota}$ and
$(Q_i)_{i \in \iota}$ are families of probability measures that agree outside a single coordinate
$i_0$ where $P_{i_0} \approx_{\varepsilon, \delta} Q_{i_0}$ ($\varepsilon, \delta \ge 0$), then
$\bigotimes_{i \in \iota} P_i \approx_{\varepsilon, \delta} \bigotimes_{i \in \iota} Q_i$. -/
theorem IsApproxIndistinguishable.pi_of_unique_diff {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {P Q : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (huniq : ∃ i₀ : ι, (∀ i, i ≠ i₀ → P i = Q i) ∧ IsApproxIndistinguishable ε δ (P i₀) (Q i₀)) :
    IsApproxIndistinguishable ε δ (Measure.pi P) (Measure.pi Q) := by
  classical
  let _ : Encodable ι := Fintype.toEncodable ι
  obtain ⟨i₀, hEq, h₀⟩ := huniq
  rw [← Measure.pi'_eq_pi P, ← Measure.pi'_eq_pi Q, Measure.pi', Measure.pi']
  exact (isApproxIndistinguishable_tprod_of_unique_diff hε hδ hEq h₀ (Encodable.sortedUniv ι)
    (Encodable.sortedUniv_nodup ι)).map
    (MeasurableEquiv.piMeasurableEquivTProd (Encodable.sortedUniv_nodup ι)
      Encodable.mem_sortedUniv).symm.measurable

/-- Sharpness witness: without the probability-measure normalization on untouched coordinates,
scaling a single untouched factor by $2$ doubles the additive slack $\delta > 0$ and breaks
$(0, \delta)$-indistinguishability of the product measure. -/
theorem not_pi_of_unique_diff_without_prob {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (P Q : Fin 2 → Measure Bool),
      IsProbabilityMeasure (P 0) ∧ IsProbabilityMeasure (Q 0) ∧
      IsFiniteMeasure (P 1) ∧ IsFiniteMeasure (Q 1) ∧
      (∀ i : Fin 2, i ≠ 0 → P i = Q i) ∧
      IsApproxIndistinguishable 0 δ (P 0) (Q 0) ∧
      ¬ IsApproxIndistinguishable 0 δ (Measure.pi P) (Measure.pi Q) := by
  classical
  let P₀ : Measure Bool :=
    ENNReal.ofReal δ • Measure.dirac true + ENNReal.ofReal (1 - δ) • Measure.dirac false
  let Q₀ : Measure Bool := Measure.dirac false
  let R : Measure Bool := (2 : ℝ≥0∞) • Measure.dirac true
  let P : Fin 2 → Measure Bool := fun i ↦ if i = 0 then P₀ else R
  let Q : Fin 2 → Measure Bool := fun i ↦ if i = 0 then Q₀ else R
  have hP0_univ : P₀ Set.univ = 1 := by
    simp only [P₀, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hδ0.le (sub_nonneg.mpr hδ1), add_sub_cancel, ENNReal.ofReal_one]
  have hP0_prob : IsProbabilityMeasure P₀ := ⟨hP0_univ⟩
  have hR_fin : IsFiniteMeasure R := ⟨by simp [R]⟩
  have hP0_real : ∀ A : Set Bool, MeasurableSet A →
      P₀.real A = (if true ∈ A then δ else 0) + (if false ∈ A then 1 - δ else 0) := by
    intro A hA
    rw [measureReal_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply' true hA,
      Measure.dirac_apply' false hA, smul_eq_mul, smul_eq_mul]
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A <;>
      simp [ht, hf, ENNReal.toReal_add, hδ0.le, sub_nonneg.mpr hδ1]
  have h0 : IsApproxIndistinguishable 0 δ P₀ Q₀ := by
    rw [isApproxIndistinguishable_iff_forall]
    intro A hA
    rw [approxIndistinguishableReal_iff, Real.exp_zero, one_mul, hP0_real A hA]
    have hQ0 : Q₀.real A = if false ∈ A then 1 else 0 := by
      rw [measureReal_def, Measure.dirac_apply' false hA]
      by_cases hf : false ∈ A <;> simp [hf]
    rw [hQ0]
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A <;> simp only [ht, hf, ↓reduceIte] <;>
      constructor <;> linarith
  have hQ0_prob : IsProbabilityMeasure Q₀ := inferInstance
  have hP_fin : ∀ i : Fin 2, IsFiniteMeasure (P i) := fun i ↦ by
    fin_cases i <;> [exact show IsFiniteMeasure P₀ from inferInstance; exact hR_fin]
  have hQ_fin : ∀ i : Fin 2, IsFiniteMeasure (Q i) := fun i ↦ by
    fin_cases i <;> [exact show IsFiniteMeasure Q₀ from inferInstance; exact hR_fin]
  refine ⟨P, Q, by simpa [P] using hP0_prob, by simpa [Q] using hQ0_prob,
      by simpa [P] using hR_fin, by simpa [Q] using hR_fin,
      fun i hi ↦ by simp [P, Q, hi], by simpa [P, Q] using h0, fun hpi ↦ ?_⟩
  let E : Set (Fin 2 → Bool) := Set.univ.pi fun j ↦ if j = 0 then {true} else Set.univ
  have hEm : MeasurableSet E := MeasurableSet.univ_pi fun j ↦ by
    split_ifs <;> [exact MeasurableSet.singleton true; exact MeasurableSet.univ]
  have hEv := (hpi.approxIndistinguishableReal hEm).1
  have hPE : (Measure.pi P).real E = 2 * δ := by
    rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two]
    simp only [Fin.isValue, ↓reduceIte, P, one_ne_zero]
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hP0_real {true} (MeasurableSet.singleton true),
      show R.real Set.univ = 2 by simp [R, measureReal_def]]
    simp only [Set.mem_singleton_iff, ↓reduceIte, Bool.false_eq_true, add_zero]
    ring
  have hQE : (Measure.pi Q).real E = 0 := by
    rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two]; simp [Q, Q₀]
  rw [hPE, hQE] at hEv
  norm_num at hEv
  linarith

/-- Row-wise parallel composition: if a family of probability mechanisms $(M_i)_{i \in \iota}$ on
independent row domains $(D_i)_{i \in \iota}$ each satisfy
$(\varepsilon, \delta)$-indistinguishability under row adjacencies $\mathrm{Adj}_i$, then on row
vectors $v, w : \prod_i D_i$ differing at most at a single adjacent row $i_0$, the product
mechanisms remain $(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_pi_of_disjoint {ι : Type*} [Fintype ι]
    {D X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (Adj : ∀ i : ι, D i → D i → Prop) (M : ∀ i : ι, D i → Measure (X i))
    [∀ i d, IsProbabilityMeasure (M i d)] {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hDP : ∀ i d d', Adj i d d' → IsApproxIndistinguishable ε δ (M i d) (M i d'))
    {v w : ∀ i, D i}
    (huniq : ∃ i₀ : ι, (∀ i, i ≠ i₀ → v i = w i) ∧ Adj i₀ (v i₀) (w i₀)) :
    IsApproxIndistinguishable ε δ (Measure.pi fun i ↦ M i (v i))
      (Measure.pi fun i ↦ M i (w i)) := by
  obtain ⟨i₀, hEq, hadj⟩ := huniq
  exact IsApproxIndistinguishable.pi_of_unique_diff hε hδ
    ⟨i₀, fun i hi ↦ congrArg (M i) (hEq i hi), hDP i₀ (v i₀) (w i₀) hadj⟩

/-- Disjoint-partition parallel composition for dataset mechanisms: if a dataset $\mathrm{Fin}\,n
\to Z$ is partitioned into disjoint blocks via `part : Fin n → ι` and each block mechanism
$M_i$ is $(\varepsilon, \delta)$-differentially private and depends only on coordinates $k$ with
$\mathrm{part}(k) = i$, then $S \mapsto \bigotimes_{i \in \iota} M_i(S)$ is
$(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_pi_of_partition {Z ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ℕ}
    (part : Fin n → ι) (M : ∀ i : ι, (Fin n → Z) → Measure (X i))
    [∀ i S, IsProbabilityMeasure (M i S)] {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hlocal : ∀ i S S', (∀ k : Fin n, part k = i → S k = S' k) → M i S = M i S')
    (hDP : ∀ i, IsDifferentiallyPrivate (M i) ε δ) :
    IsDifferentiallyPrivate (fun S ↦ Measure.pi fun i ↦ M i S) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  obtain ⟨k₀, hSk⟩ := (adjacentDatasets_iff S S').mp hAdj
  refine IsApproxIndistinguishable.pi_of_unique_diff hε hδ ⟨part k₀, fun i hi ↦ ?_, ?_⟩
  · refine hlocal i S S' fun k hk ↦ hSk k ?_
    intro hk0
    exact hi (hk0 ▸ hk.symm)
  · exact (isDifferentiallyPrivate_iff _ _ _).mp (hDP (part k₀)) S S' hAdj

/-- Single-coordinate $\ell_1$-adjacency parallel composition: if each probability mechanism
$M_i : \mathbb{R} \to \mathcal{M}(X_i)$ maps $k$-close inputs ($|x - y| \le k$) to
$(\varepsilon, \delta)$-indistinguishable outputs, then for any $v, w : \iota \to \mathbb{R}$
with `CoordinateAdj k v w`, the product measures are $(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_pi_of_coordinateAdj {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (M : ∀ i : ι, ℝ → Measure (X i)) [∀ i x, IsProbabilityMeasure (M i x)]
    {k ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hDP : ∀ i x y, |x - y| ≤ k → IsApproxIndistinguishable ε δ (M i x) (M i y))
    {v w : ι → ℝ} (hadj : CoordinateAdj k v w) :
    IsApproxIndistinguishable ε δ (Measure.pi fun i ↦ M i (v i))
      (Measure.pi fun i ↦ M i (w i)) :=
  isApproxIndistinguishable_pi_of_disjoint (fun _ x y ↦ |x - y| ≤ k) M hε hδ hDP hadj

/-- `CoordinateAdj`-based parallel differential privacy: if $q : (\mathrm{Fin}\,n \to Z) \to
(\iota \to \mathbb{R})$ maps adjacent datasets to `CoordinateAdj k` vectors and each probability
mechanism $M_i : \mathbb{R} \to \mathcal{M}(X_i)$ is $(\varepsilon, \delta)$-indistinguishable
on $k$-close inputs, then $S \mapsto \bigotimes_{i \in \iota} M_i(q(S)_i)$ is
$(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_pi_of_coordinateAdj {Z ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {n : ℕ}
    {q : (Fin n → Z) → (ι → ℝ)} {k ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → CoordinateAdj k (q S) (q S'))
    (M : ∀ i : ι, ℝ → Measure (X i)) [∀ i x, IsProbabilityMeasure (M i x)]
    (hDP : ∀ i x y, |x - y| ≤ k → IsApproxIndistinguishable ε δ (M i x) (M i y)) :
    IsDifferentiallyPrivate (fun S ↦ Measure.pi fun i ↦ M i (q S i)) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  exact isApproxIndistinguishable_pi_of_coordinateAdj M hε hδ hDP (hq S S' hAdj)

end ParallelComposition

/-! ### Scalar and vector truncated Laplace differential privacy -/

section TruncatedLaplacePrivacy

private lemma truncatedLaplaceMeasure_inter_support_le {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    (μ₁ μ₂ : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    (truncatedLaplaceMeasure μ₁ σ s).real
        (E ∩ (Icc (μ₁ - s) (μ₁ + s) ∩ Icc (μ₂ - s) (μ₂ + s))) ≤
      Real.exp (|μ₁ - μ₂| / σ) * (truncatedLaplaceMeasure μ₂ σ s).real E := by
  let S : Set ℝ := E ∩ (Icc (μ₁ - s) (μ₁ + s) ∩ Icc (μ₂ - s) (μ₂ + s))
  have hS : MeasurableSet S := hE.inter (measurableSet_Icc.inter measurableSet_Icc)
  have hP : IsProbabilityMeasure (truncatedLaplaceMeasure μ₁ σ s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure hσ hs μ₁
  have hQ : IsProbabilityMeasure (truncatedLaplaceMeasure μ₂ σ s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure hσ hs μ₂
  have hpt : ∀ y ∈ S,
      truncatedLaplacePDF μ₁ σ s y ≤
        ENNReal.ofReal (Real.exp (|μ₁ - μ₂| / σ)) * truncatedLaplacePDF μ₂ σ s y := by
    intro y hy
    have hy1 : y ∈ Icc (μ₁ - s) (μ₁ + s) := hy.2.1
    have hy2 : y ∈ Icc (μ₂ - s) (μ₂ + s) := hy.2.2
    rw [truncatedLaplacePDF_eq_ofReal, truncatedLaplacePDF_eq_ofReal,
      truncatedLaplacePDFReal_of_mem hσ hs hy1, truncatedLaplacePDFReal_of_mem hσ hs hy2,
      TauCeti.Probability.laplacePDFReal_of_pos hσ,
      TauCeti.Probability.laplacePDFReal_of_pos hσ,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hZ : 0 < 1 - Real.exp (-s / σ) := by
      linarith [Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hσ)]
    have hexp : -|y - μ₁| / σ ≤ |μ₁ - μ₂| / σ + (-|y - μ₂| / σ) := by
      have htri : |y - μ₂| ≤ |y - μ₁| + |μ₁ - μ₂| := abs_sub_le y μ₁ μ₂
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hσ.le
    calc
      (2 * σ)⁻¹ * Real.exp (-|y - μ₁| / σ) / (1 - Real.exp (-s / σ))
          ≤ (2 * σ)⁻¹ * Real.exp (|μ₁ - μ₂| / σ + (-|y - μ₂| / σ)) /
              (1 - Real.exp (-s / σ)) := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)) hZ.le
      _ = Real.exp (|μ₁ - μ₂| / σ) *
            ((2 * σ)⁻¹ * Real.exp (-|y - μ₂| / σ) / (1 - Real.exp (-s / σ))) := by
        rw [Real.exp_add]; ring
  have hmeas : truncatedLaplaceMeasure μ₁ σ s S ≤
      ENNReal.ofReal (Real.exp (|μ₁ - μ₂| / σ)) * truncatedLaplaceMeasure μ₂ σ s S := by
    rw [truncatedLaplaceMeasure_eq_withDensity, truncatedLaplaceMeasure_eq_withDensity,
      withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (ae_restrict_of_forall_mem hS hpt)
  have hfin : ENNReal.ofReal (Real.exp (|μ₁ - μ₂| / σ)) * truncatedLaplaceMeasure μ₂ σ s S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ S)
  have hreal := ENNReal.toReal_mono hfin hmeas
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def,
    ← measureReal_def] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono Set.inter_subset_left) (Real.exp_nonneg _))

private lemma truncatedLaplaceMeasure_sdiff_support_le {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {μ₁ μ₂ : ℝ} (hdist : |μ₁ - μ₂| ≤ s) (E : Set ℝ) :
    (truncatedLaplaceMeasure μ₁ σ s).real (E ∩ (Icc (μ₁ - s) (μ₁ + s) \ Icc (μ₂ - s) (μ₂ + s))) ≤
      (Real.exp (|μ₁ - μ₂| / σ) - 1) / (2 * (Real.exp (s / σ) - 1)) := by
  have : IsProbabilityMeasure (truncatedLaplaceMeasure μ₁ σ s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure hσ hs μ₁
  rcases le_total μ₁ μ₂ with hle | hge
  · have hsub : E ∩ (Icc (μ₁ - s) (μ₁ + s) \ Icc (μ₂ - s) (μ₂ + s)) ⊆
        Ico (μ₁ - s) (μ₁ - s + |μ₁ - μ₂|) := by
      rintro y ⟨_, ⟨hy1, hy2⟩, hnot⟩
      have hlt : y < μ₂ - s := by by_contra! hge'; exact hnot ⟨hge', hy2.trans (by linarith)⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact ⟨hy1, by linarith⟩
    exact (measureReal_mono hsub).trans_eq
      (measureReal_Ico_left_truncatedLaplaceMeasure hσ hs (abs_nonneg _) hdist μ₁)
  · have hsub : E ∩ (Icc (μ₁ - s) (μ₁ + s) \ Icc (μ₂ - s) (μ₂ + s)) ⊆
        Ioc (μ₁ + s - |μ₁ - μ₂|) (μ₁ + s) := by
      rintro y ⟨_, ⟨hy1, hy2⟩, hnot⟩
      have hgt : μ₂ + s < y := by
        by_contra! hle'; exact hnot ⟨(by linarith : μ₂ - s ≤ μ₁ - s).trans hy1, hle'⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      exact ⟨by linarith, hy2⟩
    exact (measureReal_mono hsub).trans_eq
      (measureReal_Ioc_right_truncatedLaplaceMeasure hσ hs (abs_nonneg _) hdist μ₁)

private lemma truncatedLaplaceMeasure_real_le {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {μ₁ μ₂ : ℝ} (hdist : |μ₁ - μ₂| ≤ s) {E : Set ℝ} (hE : MeasurableSet E) :
    (truncatedLaplaceMeasure μ₁ σ s).real E ≤
      Real.exp (|μ₁ - μ₂| / σ) * (truncatedLaplaceMeasure μ₂ σ s).real E +
        (Real.exp (|μ₁ - μ₂| / σ) - 1) / (2 * (Real.exp (s / σ) - 1)) := by
  have : IsProbabilityMeasure (truncatedLaplaceMeasure μ₁ σ s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure hσ hs μ₁
  let I₁ : Set ℝ := Icc (μ₁ - s) (μ₁ + s)
  let I₂ : Set ℝ := Icc (μ₂ - s) (μ₂ + s)
  let E₁ : Set ℝ := E ∩ (I₁ ∩ I₂)
  let E₂ : Set ℝ := E ∩ (I₁ \ I₂)
  have hE_eq : (truncatedLaplaceMeasure μ₁ σ s).real E =
      (truncatedLaplaceMeasure μ₁ σ s).real (E ∩ I₁) := by
    refine le_antisymm ?_ (measureReal_mono Set.inter_subset_left)
    have hsub : E ⊆ (E ∩ I₁) ∪ I₁ᶜ := fun y hy ↦ by
      by_cases hy1 : y ∈ I₁ <;> [exact Or.inl ⟨hy, hy1⟩; exact Or.inr hy1]
    have hnull : (truncatedLaplaceMeasure μ₁ σ s).real I₁ᶜ = 0 := by
      rw [measureReal_def, truncatedLaplaceMeasure_Icc_compl, ENNReal.toReal_zero]
    linarith [measureReal_mono (μ := truncatedLaplaceMeasure μ₁ σ s) hsub,
      measureReal_union_le (μ := truncatedLaplaceMeasure μ₁ σ s) (E ∩ I₁) I₁ᶜ]
  have hsplit : E ∩ I₁ = E₁ ∪ E₂ := by
    ext y; simp only [E₁, E₂, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]; tauto
  have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ ⟨_, _, hy2⟩ ⟨_, _, hnot⟩ ↦ hnot hy2
  rw [hE_eq, hsplit, measureReal_union hdisj (hE.inter (measurableSet_Icc.diff measurableSet_Icc))]
  exact add_le_add (truncatedLaplaceMeasure_inter_support_le hσ hs μ₁ μ₂ hE)
    (truncatedLaplaceMeasure_sdiff_support_le hσ hs hdist E)

/-- Exact $(\alpha, \beta)$-approximate indistinguishability of two scalar truncated Laplace
distributions with common scale $\sigma > 0$, radius $s > 0$, and $|\mu_1 - \mu_2| \le s$. -/
theorem isApproxIndistinguishable_truncatedLaplaceMeasure {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {μ₁ μ₂ : ℝ} (hdist : |μ₁ - μ₂| ≤ s) :
    IsApproxIndistinguishable (|μ₁ - μ₂| / σ)
      ((Real.exp (|μ₁ - μ₂| / σ) - 1) / (2 * (Real.exp (s / σ) - 1)))
      (truncatedLaplaceMeasure μ₁ σ s) (truncatedLaplaceMeasure μ₂ σ s) := by
  have : IsProbabilityMeasure (truncatedLaplaceMeasure μ₁ σ s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure hσ hs μ₁
  have : IsProbabilityMeasure (truncatedLaplaceMeasure μ₂ σ s) :=
    isProbabilityMeasure_truncatedLaplaceMeasure hσ hs μ₂
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  rw [approxIndistinguishableReal_iff]
  refine ⟨truncatedLaplaceMeasure_real_le hσ hs hdist hE, ?_⟩
  simpa [abs_sub_comm] using truncatedLaplaceMeasure_real_le hσ hs (μ₁ := μ₂) (μ₂ := μ₁)
    (by simpa [abs_sub_comm] using hdist) hE

/-- For $\varepsilon > 0$, $0 < \delta \le 1$, $k > 0$, and $m \ge 1$, the calibrated truncation
radius $(k / \varepsilon) \ln\bigl(m (e^\varepsilon - 1) / \delta + 1\bigr)$ is at least $k$. -/
lemma sensitivity_le_truncatedLaplaceRadius {ε δ k m : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hk : 0 < k) (hm : 1 ≤ m) :
    k ≤ (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1) := by
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hterm : Real.exp ε - 1 ≤ m * (Real.exp ε - 1) / δ := by
    rw [show m * (Real.exp ε - 1) / δ = (m / δ) * (Real.exp ε - 1) by ring]
    exact le_mul_of_one_le_left hexp_pos.le ((one_le_div hδ0).mpr (hδ1.trans hm))
  have hlog : ε ≤ Real.log (m * (Real.exp ε - 1) / δ + 1) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos ε) (by linarith)
  calc
    k = (k / ε) * ε := by field_simp [hε.ne']
    _ ≤ (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1) :=
      mul_le_mul_of_nonneg_left hlog (div_pos hk hε).le

/-- Scalar truncated Laplace privacy for any radius $s \ge (k / \varepsilon)\ln(m(e^\varepsilon -
1)/\delta + 1)$: pairs with $|\mu_1 - \mu_2| \le k$ are $(\varepsilon, \delta / (2m))$-
indistinguishable at scale $\sigma = k / \varepsilon$. -/
theorem isApproxIndistinguishable_truncatedLaplaceMeasure_of_le_radius
    {ε δ k m s : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : 0 < k) (hm : 1 ≤ m)
    (hs : (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1) ≤ s)
    {μ₁ μ₂ : ℝ} (hdist : |μ₁ - μ₂| ≤ k) :
    IsApproxIndistinguishable ε (δ / (2 * m))
      (truncatedLaplaceMeasure μ₁ (k / ε) s) (truncatedLaplaceMeasure μ₂ (k / ε) s) := by
  have hσ : 0 < k / ε := div_pos hk hε
  have hk_s : k ≤ s := (sensitivity_le_truncatedLaplaceRadius hε hδ0 hδ1 hk hm).trans hs
  have hα : |μ₁ - μ₂| / (k / ε) ≤ ε :=
    (div_le_iff₀ hσ).mpr (hdist.trans_eq (by field_simp [hε.ne']))
  have hm_pos : 0 < m := by linarith
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden_ge : m * (Real.exp ε - 1) / δ ≤ Real.exp (s / (k / ε)) - 1 := by
    have hlog_le : Real.log (m * (Real.exp ε - 1) / δ + 1) ≤ s / (k / ε) :=
      (le_div_iff₀ hσ).mpr (by rw [mul_comm]; exact hs)
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by positivity)] at hexp
    linarith
  have hβ : (Real.exp (|μ₁ - μ₂| / (k / ε)) - 1) / (2 * (Real.exp (s / (k / ε)) - 1)) ≤
      δ / (2 * m) := by
    calc
      (Real.exp (|μ₁ - μ₂| / (k / ε)) - 1) / (2 * (Real.exp (s / (k / ε)) - 1))
          ≤ (Real.exp ε - 1) / (2 * (m * (Real.exp ε - 1) / δ)) := by
        refine div_le_div₀ hexp_pos.le (by linarith [Real.exp_le_exp.mpr hα])
          (by positivity) (by linarith)
      _ = δ / (2 * m) := by
        field_simp [hexp_pos.ne', hδ0.ne', hm_pos.ne']
  exact (isApproxIndistinguishable_truncatedLaplaceMeasure hσ (hk.trans_le hk_s)
    (hdist.trans hk_s)).mono hα hβ

/-- Scalar truncated Laplace $(\varepsilon, \delta / (2m))$-indistinguishability at the calibrated
truncation radius $s = (k / \varepsilon) \ln\bigl(m (e^\varepsilon - 1) / \delta + 1\bigr)$. -/
theorem isApproxIndistinguishable_truncatedLaplaceMeasure_of_params
    {ε δ k m : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : 0 < k) (hm : 1 ≤ m)
    {μ₁ μ₂ : ℝ} (hdist : |μ₁ - μ₂| ≤ k) :
    IsApproxIndistinguishable ε (δ / (2 * m))
      (truncatedLaplaceMeasure μ₁ (k / ε) ((k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1)))
      (truncatedLaplaceMeasure μ₂ (k / ε)
        ((k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1))) :=
  isApproxIndistinguishable_truncatedLaplaceMeasure_of_le_radius hε hδ0 hδ1 hk hm le_rfl hdist

/-- Scalar truncated Laplace $(\varepsilon, \delta / m)$-indistinguishability at the calibrated
truncation radius $s = (k / \varepsilon) \ln\bigl(m (e^\varepsilon - 1) / \delta + 1\bigr)$. -/
theorem isApproxIndistinguishable_truncatedLaplaceMeasure_of_params_div
    {ε δ k m : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : 0 < k) (hm : 1 ≤ m)
    {μ₁ μ₂ : ℝ} (hdist : |μ₁ - μ₂| ≤ k) :
    IsApproxIndistinguishable ε (δ / m)
      (truncatedLaplaceMeasure μ₁ (k / ε) ((k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1)))
      (truncatedLaplaceMeasure μ₂ (k / ε)
        ((k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1))) := by
  have hm_pos : 0 < m := by linarith
  have hle : δ / (2 * m) ≤ δ / m := div_le_div_of_nonneg_left hδ0.le hm_pos (by linarith)
  exact (isApproxIndistinguishable_truncatedLaplaceMeasure_of_params hε hδ0 hδ1 hk hm hdist).mono
    le_rfl hle

/-- Scalar truncated Laplace $(\varepsilon, \delta)$-indistinguishability at the calibrated
truncation radius $s = (k / \varepsilon) \ln\bigl(m (e^\varepsilon - 1) / \delta + 1\bigr)$. -/
theorem isApproxIndistinguishable_truncatedLaplaceMeasure_of_params_delta
    {ε δ k m : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hk : 0 < k) (hm : 1 ≤ m)
    {μ₁ μ₂ : ℝ} (hdist : |μ₁ - μ₂| ≤ k) :
    IsApproxIndistinguishable ε δ
      (truncatedLaplaceMeasure μ₁ (k / ε) ((k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1)))
      (truncatedLaplaceMeasure μ₂ (k / ε)
        ((k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1))) :=
  (isApproxIndistinguishable_truncatedLaplaceMeasure_of_params_div hε hδ0 hδ1 hk hm hdist).mono
    le_rfl (div_le_self hδ0.le hm)

/-- Entrywise product truncated Laplace indistinguishability under single-coordinate
$k$-adjacency: if each coordinate uses positive scale $b_i$ and radius $s_i \ge k$ satisfying
$k / b_i \le \varepsilon$ and $(e^{k / b_i} - 1) / (2(e^{s_i / b_i} - 1)) \le \delta$, then
`truncatedLaplacePiMeasure μ₁ b s` and `truncatedLaplacePiMeasure μ₂ b s` are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_truncatedLaplacePiMeasure_entrywise
    {ι : Type*} [Fintype ι] {b s : ι → ℝ} (hb : ∀ i, 0 < b i) (hs : ∀ i, 0 < s i)
    {k ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hks : ∀ i, k ≤ s i)
    (hσ : ∀ i, k / b i ≤ ε)
    (hβ : ∀ i, (Real.exp (k / b i) - 1) / (2 * (Real.exp (s i / b i) - 1)) ≤ δ)
    {μ₁ μ₂ : ι → ℝ} (hadj : CoordinateAdj k μ₁ μ₂) :
    IsApproxIndistinguishable ε δ
      (truncatedLaplacePiMeasure μ₁ b s) (truncatedLaplacePiMeasure μ₂ b s) := by
  have hp₁ : ∀ i, IsProbabilityMeasure (truncatedLaplaceMeasure (μ₁ i) (b i) (s i)) :=
    fun i ↦ isProbabilityMeasure_truncatedLaplaceMeasure (hb i) (hs i) (μ₁ i)
  have hp₂ : ∀ i, IsProbabilityMeasure (truncatedLaplaceMeasure (μ₂ i) (b i) (s i)) :=
    fun i ↦ isProbabilityMeasure_truncatedLaplaceMeasure (hb i) (hs i) (μ₂ i)
  rw [truncatedLaplacePiMeasure_def, truncatedLaplacePiMeasure_def]
  obtain ⟨j, hEq, hle⟩ := hadj
  refine IsApproxIndistinguishable.pi_of_unique_diff hε hδ ⟨j, fun i hi ↦ ?_, ?_⟩
  · rw [hEq i hi]
  · have hαj : |μ₁ j - μ₂ j| / b j ≤ ε :=
      (div_le_div_of_nonneg_right hle (hb j).le).trans (hσ j)
    have hden_pos : 0 < Real.exp (s j / b j) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (hs j) (hb j)))
    have hnum_le : Real.exp (|μ₁ j - μ₂ j| / b j) - 1 ≤ Real.exp (k / b j) - 1 := by
      linarith [Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hle (hb j).le)]
    have hβj :
        (Real.exp (|μ₁ j - μ₂ j| / b j) - 1) / (2 * (Real.exp (s j / b j) - 1)) ≤ δ :=
      (div_le_div_of_nonneg_right hnum_le (by positivity)).trans (hβ j)
    exact (isApproxIndistinguishable_truncatedLaplaceMeasure (hb j) (hs j)
      (hle.trans (hks j))).mono hαj hβj

/-- Vector truncated Laplace $(\varepsilon, \delta / (2m))$-indistinguishability under
`CoordinateAdj k μ₁ μ₂` for arbitrary entrywise radii $s_i \ge (k / \varepsilon)\ln(m(e^\varepsilon
- 1)/\delta + 1)$ and $1 \le m$. -/
theorem isApproxIndistinguishable_truncatedLaplacePiMeasure_of_le_radius
    {ι : Type*} [Fintype ι] {ε δ k m : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 0 < k) (hm : 1 ≤ m) {s : ι → ℝ}
    (hs : ∀ i, (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1) ≤ s i)
    {μ₁ μ₂ : ι → ℝ} (hadj : CoordinateAdj k μ₁ μ₂) :
    IsApproxIndistinguishable ε (δ / (2 * m))
      (truncatedLaplacePiMeasure μ₁ (fun _ ↦ k / ε) s)
      (truncatedLaplacePiMeasure μ₂ (fun _ ↦ k / ε) s) := by
  have hσ : 0 < k / ε := div_pos hk hε
  have hk_r : k ≤ (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1) :=
    sensitivity_le_truncatedLaplaceRadius hε hδ0 hδ1 hk hm
  have hs_pos : ∀ i, 0 < s i := fun i ↦ hk.trans_le (hk_r.trans (hs i))
  have hp₁ : ∀ i, IsProbabilityMeasure (truncatedLaplaceMeasure (μ₁ i) (k / ε) (s i)) :=
    fun i ↦ isProbabilityMeasure_truncatedLaplaceMeasure hσ (hs_pos i) (μ₁ i)
  have hp₂ : ∀ i, IsProbabilityMeasure (truncatedLaplaceMeasure (μ₂ i) (k / ε) (s i)) :=
    fun i ↦ isProbabilityMeasure_truncatedLaplaceMeasure hσ (hs_pos i) (μ₂ i)
  rw [truncatedLaplacePiMeasure_def, truncatedLaplacePiMeasure_def]
  obtain ⟨j, hEq, hle⟩ := hadj
  refine IsApproxIndistinguishable.pi_of_unique_diff hε.le (by positivity)
    ⟨j, fun i hi ↦ by rw [hEq i hi], ?_⟩
  exact isApproxIndistinguishable_truncatedLaplaceMeasure_of_le_radius
    hε hδ0 hδ1 hk hm (hs j) hle

/-- Uniform-radius vector truncated Laplace $(\varepsilon, \delta / (2m))$-indistinguishability
under `CoordinateAdj k μ₁ μ₂` for any $1 \le m$. -/
theorem isApproxIndistinguishable_truncatedLaplacePiMeasure_of_params
    {ι : Type*} [Fintype ι] {ε δ k m : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 0 < k) (hm : 1 ≤ m) {μ₁ μ₂ : ι → ℝ} (hadj : CoordinateAdj k μ₁ μ₂) :
    IsApproxIndistinguishable ε (δ / (2 * m))
      (truncatedLaplacePiMeasure μ₁ (fun _ ↦ k / ε)
        (fun _ ↦ (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1)))
      (truncatedLaplacePiMeasure μ₂ (fun _ ↦ k / ε)
        (fun _ ↦ (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1))) :=
  isApproxIndistinguishable_truncatedLaplacePiMeasure_of_le_radius
    hε hδ0 hδ1 hk hm (fun _ ↦ le_rfl) hadj

/-- Vector truncated Laplace $(\varepsilon, \delta / (2 |\iota|))$-indistinguishability under
`CoordinateAdj k μ₁ μ₂` with calibrated uniform radius $s = (k / \varepsilon) \ln\bigl(|\iota|
(e^\varepsilon - 1) / \delta + 1\bigr)$ (automatically satisfying $1 \le |\iota|$ from
`CoordinateAdj`). -/
theorem isApproxIndistinguishable_truncatedLaplacePiMeasure
    {ι : Type*} [Fintype ι] {ε δ k : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 0 < k) {μ₁ μ₂ : ι → ℝ} (hadj : CoordinateAdj k μ₁ μ₂) :
    IsApproxIndistinguishable ε (δ / (2 * (Fintype.card ι : ℝ)))
      (truncatedLaplacePiMeasure μ₁ (fun _ ↦ k / ε)
        (fun _ ↦ (k / ε) * Real.log ((Fintype.card ι : ℝ) * (Real.exp ε - 1) / δ + 1)))
      (truncatedLaplacePiMeasure μ₂ (fun _ ↦ k / ε)
        (fun _ ↦ (k / ε) * Real.log ((Fintype.card ι : ℝ) * (Real.exp ε - 1) / δ + 1))) := by
  have hnonempty : Nonempty ι := let ⟨j, _⟩ := hadj; ⟨j⟩
  have hm : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  exact isApproxIndistinguishable_truncatedLaplacePiMeasure_of_params hε hδ0 hδ1 hk hm hadj

/-- Vector truncated Laplace $(\varepsilon, \delta / |\iota|)$-indistinguishability under
`CoordinateAdj k μ₁ μ₂`. -/
theorem isApproxIndistinguishable_truncatedLaplacePiMeasure_div
    {ι : Type*} [Fintype ι] {ε δ k : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 0 < k) {μ₁ μ₂ : ι → ℝ} (hadj : CoordinateAdj k μ₁ μ₂) :
    IsApproxIndistinguishable ε (δ / (Fintype.card ι : ℝ))
      (truncatedLaplacePiMeasure μ₁ (fun _ ↦ k / ε)
        (fun _ ↦ (k / ε) * Real.log ((Fintype.card ι : ℝ) * (Real.exp ε - 1) / δ + 1)))
      (truncatedLaplacePiMeasure μ₂ (fun _ ↦ k / ε)
        (fun _ ↦ (k / ε) * Real.log ((Fintype.card ι : ℝ) * (Real.exp ε - 1) / δ + 1))) := by
  have hnonempty : Nonempty ι := let ⟨j, _⟩ := hadj; ⟨j⟩
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (isApproxIndistinguishable_truncatedLaplacePiMeasure hε hδ0 hδ1 hk hadj).mono le_rfl
    (div_le_div_of_nonneg_left hδ0.le hm_pos (by linarith))

/-- Vector truncated Laplace $(\varepsilon, \delta)$-indistinguishability under
`CoordinateAdj k μ₁ μ₂`. -/
theorem isApproxIndistinguishable_truncatedLaplacePiMeasure_delta
    {ι : Type*} [Fintype ι] {ε δ k : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 0 < k) {μ₁ μ₂ : ι → ℝ} (hadj : CoordinateAdj k μ₁ μ₂) :
    IsApproxIndistinguishable ε δ
      (truncatedLaplacePiMeasure μ₁ (fun _ ↦ k / ε)
        (fun _ ↦ (k / ε) * Real.log ((Fintype.card ι : ℝ) * (Real.exp ε - 1) / δ + 1)))
      (truncatedLaplacePiMeasure μ₂ (fun _ ↦ k / ε)
        (fun _ ↦ (k / ε) * Real.log ((Fintype.card ι : ℝ) * (Real.exp ε - 1) / δ + 1))) := by
  have hnonempty : Nonempty ι := let ⟨j, _⟩ := hadj; ⟨j⟩
  have hm : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  exact (isApproxIndistinguishable_truncatedLaplacePiMeasure_div hε hδ0 hδ1 hk hadj).mono
    le_rfl (div_le_self hδ0.le hm)

/-- Vector truncated Laplace $(\varepsilon, \delta / (2m))$-indistinguishability for any bound
$|\iota| \le m$ under `CoordinateAdj k μ₁ μ₂`. -/
theorem isApproxIndistinguishable_truncatedLaplacePiMeasure_of_card_le
    {ι : Type*} [Fintype ι] {ε δ k m : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 0 < k) (hm : (Fintype.card ι : ℝ) ≤ m) {μ₁ μ₂ : ι → ℝ} (hadj : CoordinateAdj k μ₁ μ₂) :
    IsApproxIndistinguishable ε (δ / (2 * m))
      (truncatedLaplacePiMeasure μ₁ (fun _ ↦ k / ε)
        (fun _ ↦ (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1)))
      (truncatedLaplacePiMeasure μ₂ (fun _ ↦ k / ε)
        (fun _ ↦ (k / ε) * Real.log (m * (Real.exp ε - 1) / δ + 1))) := by
  have hnonempty : Nonempty ι := let ⟨j, _⟩ := hadj; ⟨j⟩
  have hm1 : 1 ≤ m := (Nat.one_le_cast.mpr Fintype.card_pos).trans hm
  exact isApproxIndistinguishable_truncatedLaplacePiMeasure_of_params hε hδ0 hδ1 hk hm1 hadj

/-- Scalar truncated Laplace mechanism: if $q : (\mathrm{Fin}\,n \to Z) \to \mathbb{R}$ has global
sensitivity at most $k > 0$, then perturbing $q(S)$ with truncated Laplace noise of scale
$k / \varepsilon$ and radius $(k / \varepsilon) \ln\bigl((e^\varepsilon - 1) / \delta + 1\bigr)$
is $(\varepsilon, \delta / 2)$-differentially private (and hence $(\varepsilon, \delta)$-DP). -/
theorem isDifferentiallyPrivate_truncatedLaplaceScalar {Z : Type*} {n : ℕ}
    {q : (Fin n → Z) → ℝ} {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → |q S - q S'| ≤ k) :
    IsDifferentiallyPrivate
      (fun S ↦ truncatedLaplaceMeasure (q S) (k / ε)
        ((k / ε) * Real.log ((Real.exp ε - 1) / δ + 1))) ε (δ / 2) := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  have h := isApproxIndistinguishable_truncatedLaplaceMeasure_of_params
    hε hδ0 hδ1 hk le_rfl (hq S S' hAdj)
  simpa using h

/-- Vector truncated Laplace mechanism: if $q : (\mathrm{Fin}\,n \to Z) \to (\iota \to \mathbb{R})$
maps adjacent datasets to `CoordinateAdj k` vectors, then adding coordinatewise truncated Laplace
noise of scale $k / \varepsilon$ and calibrated radius $(k / \varepsilon) \ln\bigl(|\iota|
(e^\varepsilon - 1) / \delta + 1\bigr)$ is $(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_truncatedLaplacePi {Z ι : Type*} [Fintype ι] {n : ℕ}
    {q : (Fin n → Z) → (ι → ℝ)} {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → CoordinateAdj k (q S) (q S')) :
    IsDifferentiallyPrivate
      (fun S ↦ truncatedLaplacePiMeasure (q S) (fun _ ↦ k / ε)
        (fun _ ↦ (k / ε) * Real.log ((Fintype.card ι : ℝ) * (Real.exp ε - 1) / δ + 1))) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  exact isApproxIndistinguishable_truncatedLaplacePiMeasure_delta hε hδ0 hδ1 hk (hq S S' hAdj)

end TruncatedLaplacePrivacy

/-! ### Positive and negative scale-sharpness witnesses -/

section Witnesses

/-- Positive witness: at $(\varepsilon, \delta) = (1, 1/10)$ with sensitivity $k = 1$, scale
$\sigma = 1$, and calibrated radius $s = \ln(10 (e - 1) + 1)$, the truncated Laplace laws at $0$
and $1$ are $(1, 1/10)$-indistinguishable. -/
theorem isApproxIndistinguishable_truncatedLaplaceMeasure_one_one_tenth :
    IsApproxIndistinguishable 1 (1 / 10)
      (truncatedLaplaceMeasure 0 1 (Real.log (10 * (Real.exp 1 - 1) + 1)))
      (truncatedLaplaceMeasure 1 1 (Real.log (10 * (Real.exp 1 - 1) + 1))) := by
  have h := isApproxIndistinguishable_truncatedLaplaceMeasure_of_params_delta
    (ε := 1) (δ := 1 / 10) (k := 1) (m := 1)
    one_pos (by norm_num) (by norm_num) one_pos le_rfl (μ₁ := 0) (μ₂ := 1) (by norm_num)
  have h1 : (1 : ℝ) / 1 = 1 := by norm_num
  have h2 : (1 : ℝ) * (Real.exp 1 - 1) / (1 / 10) + 1 = 10 * (Real.exp 1 - 1) + 1 := by ring
  rw [h1, one_mul, h2] at h
  exact h

/-- Negative sharpness witness: keeping the same parameters $\varepsilon = 1$, $k = 1$,
$\delta = 1/10$, and $s = \ln(10(e - 1) + 1)$ while increasing the scale to $\sigma = 100 > 1$
breaks $(1, 1/10)$-indistinguishability, because the left tail strip $[-s, 1 - s)$ carries null mass
under `truncatedLaplaceMeasure 1 100 s` but mass strictly exceeding $97/600 > 1/10$ under
`truncatedLaplaceMeasure 0 100 s`. -/
theorem not_isApproxIndistinguishable_truncatedLaplaceMeasure_large_scale :
    ¬ IsApproxIndistinguishable 1 (1 / 10)
      (truncatedLaplaceMeasure 0 100 (Real.log (10 * (Real.exp 1 - 1) + 1)))
      (truncatedLaplaceMeasure 1 100 (Real.log (10 * (Real.exp 1 - 1) + 1))) := by
  let s : ℝ := Real.log (10 * (Real.exp 1 - 1) + 1)
  have hexp_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hs_gt_one : 1 < s := by
    simpa [s, Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (by linarith : Real.exp 1 < _)
  have hs_lt_three : s < 3 := by
    have hsq : (7.38 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have hpow : (20 : ℝ) < (Real.exp 1) ^ (3 : ℕ) := by nlinarith
    have harg2 : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
    simpa [s, Real.log_exp] using Real.log_lt_log (by linarith) (by linarith : _ < Real.exp 3)
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt_one
  intro hInd
  let E : Set ℝ := Set.Ico (-s) (1 - s)
  have hEv := (hInd.approxIndistinguishableReal (E := E) measurableSet_Ico).1
  have hQ0 : (truncatedLaplaceMeasure 1 100 s).real E = 0 := by
    have hsub : E ⊆ (Set.Icc (1 - s) (1 + s))ᶜ := fun y hy hmem ↦ by linarith [hy.2, hmem.1]
    rw [measureReal_def, measure_mono_null hsub (truncatedLaplaceMeasure_Icc_compl 1 100 s),
      ENNReal.toReal_zero]
  have hPE : (truncatedLaplaceMeasure 0 100 s).real E =
      (Real.exp (1 / 100) - 1) / (2 * (Real.exp (s / 100) - 1)) := by
    have hIco : E = Set.Ico (0 - s) (0 - s + 1) := by
      ext y; simp only [E, Set.mem_Ico]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hIco]
    exact measureReal_Ico_left_truncatedLaplaceMeasure
      (by norm_num) hs_pos zero_le_one hs_gt_one.le 0
  have hnum : (1 / 100 : ℝ) ≤ Real.exp (1 / 100) - 1 := by
    linarith [Real.add_one_le_exp (1 / 100 : ℝ)]
  have hexp_s : Real.exp (s / 100) < 100 / 97 := by
    have hneg : 1 - s / 100 ≤ Real.exp (-(s / 100)) := by
      linarith [Real.add_one_le_exp (-(s / 100))]
    rw [show Real.exp (s / 100) = (Real.exp (-(s / 100)))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact (inv_lt_inv₀ (by linarith) (by positivity)).mpr ((by linarith : (97 / 100 : ℝ) <
      1 - s / 100).trans_le hneg) |>.trans_eq (by norm_num)
  have hden_pos : 0 < Real.exp (s / 100) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hs_pos (by norm_num)))
  have hden_lt : 2 * (Real.exp (s / 100) - 1) < 6 / 97 := by linarith
  have hratio : (97 / 600 : ℝ) < (Real.exp (1 / 100) - 1) / (2 * (Real.exp (s / 100) - 1)) :=
    lt_of_lt_of_le ((show (97 / 600 : ℝ) = (1 / 100 : ℝ) / (6 / 97) by norm_num).symm ▸
      div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt)
      (div_le_div_of_nonneg_right hnum (by positivity))
  rw [hPE, hQ0, mul_zero, zero_add] at hEv
  linarith

end Witnesses

end InformationTheory
