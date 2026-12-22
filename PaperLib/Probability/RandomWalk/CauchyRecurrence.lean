module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi

/-!
# Recurrence of the One-Dimensional Cauchy Random Walk

This module proves that the one-dimensional symmetric Cauchy random walk is recurrent: for any
sequence of independent symmetric Cauchy increments `X : ℕ → Ω → ℝ` (in particular, any i.i.d.
sequence with characteristic function `φ(t) = exp (-|t|)`), the partial sums
`S n ω = ∑ i ∈ Finset.range n, X i ω` return to every neighborhood `(-ε, ε)` of the origin
infinitely often almost surely (Chung–Fuchs, 1951; Durrett, *Probability: Theory and Examples*,
Chapter 5).

The proof is organized into two modular parts:

1. **Chung–Fuchs renewal recurrence criterion**
   (`frequently_abs_sum_lt_of_not_summable_visit_prob`):
   for any i.i.d. real-valued random walk `S n = ∑ i ∈ range n, X i`, if the visit probabilities
   `P.real {ω | |S m ω| < δ}` are non-summable for every `δ > 0`, then almost surely
   `∃ᶠ n in atTop, |S n ω| < ε` for every `ε > 0`. The argument combines a finite-horizon
   last-visit renewal inequality (`renewal_visit_prob_mul_le_one`) with a countable-union reduction
   over the last visit time to `(-ε, ε)` and a rational safety margin.
2. **Cauchy specialization** (`cauchy_random_walk_recurrent`,
   `cauchy_random_walk_recurrent_of_charFun`, `cauchy_random_walk_recurrent_ae_forall`):
   by 1-stability of `ProbabilityTheory.cauchyMeasure`
   (`TauCeti.Probability.charFun_cauchyMeasure`), the partial sum `S m` has law
   `cauchyMeasure 0 (m * γ)`. For `γ > 0`, the exact Cauchy CDF
   (`TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero`) expresses the symmetric interval
   probability via `(2 / π) * Real.arctan (r / (m * γ))`, whose lower bound `c / m` diverges by
   harmonic non-summability (`Real.not_summable_natCast_inv`).

## Main declarations

* `ProbabilityTheory.renewal_visit_prob_mul_le_one`: finite-horizon Chung–Fuchs renewal bound
  `(∑ k ∈ range (N + 1), P.real {|S k| < r / 2}) * P.real {∀ m ≥ 1, r ≤ |S m|} ≤ 1`.
* `ProbabilityTheory.measure_forall_pos_ge_eq_zero_of_not_summable_visit_prob`: vanishing of the
  never-return probability when visit probabilities are non-summable.
* `ProbabilityTheory.frequently_abs_sum_lt_of_not_summable_visit_prob`: general 1D Chung–Fuchs
  renewal recurrence criterion for i.i.d. real random walks.
* `ProbabilityTheory.hasLaw_cauchyMeasure_of_charFun`: recovering `HasLaw X (cauchyMeasure 0 γ) P`
  from the characteristic function `t ↦ Complex.exp (-((γ : ℝ) : ℂ) * |t|)`.
* `ProbabilityTheory.hasLaw_sum_range_cauchyMeasure`: exact law `cauchyMeasure 0 (m * γ)` of
  partial sums of independent symmetric Cauchy random variables.
* `ProbabilityTheory.cauchyMeasure_singleton_eq_zero`,
  `ProbabilityTheory.cauchyMeasure_real_Ioc_symm`, `ProbabilityTheory.cauchyMeasure_real_Ioo_symm`,
  `ProbabilityTheory.cauchyMeasure_real_abs_lt`: atomlessness and exact symmetric interval /
  open-ball mass `(2 / Real.pi) * Real.arctan (r / γ)` of `cauchyMeasure 0 γ`.
* `ProbabilityTheory.measureReal_abs_sum_range_lt_cauchy`,
  `ProbabilityTheory.measureReal_abs_sum_range_lt_eq_Ioc`: exact open-ball and half-open interval
  probability `(2 / Real.pi) * Real.arctan (r / (m * γ))` for partial sums `S m`.
* `ProbabilityTheory.not_summable_visit_prob_cauchyMeasure`: divergence of neighborhood visit
  probabilities for any symmetric Cauchy random walk.
* `ProbabilityTheory.cauchy_random_walk_recurrent`,
  `ProbabilityTheory.cauchy_random_walk_recurrent_of_charFun`,
  `ProbabilityTheory.cauchy_random_walk_recurrent_ae_forall`: almost-sure recurrence of the 1D
  symmetric Cauchy random walk (both by `HasLaw` and directly from `charFun = exp (-|t|)`).
* `ProbabilityTheory.exists_standard_cauchy_walk_recurrent`,
  `ProbabilityTheory.not_recurrent_unit_drift_walk`: existence of a canonical recurrent standard
  Cauchy walk on the infinite product space and transience of a deterministic unit-drift walk.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Chung–Fuchs renewal recurrence criterion for 1D i.i.d. random walks -/

section ChungFuchsRenewal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measurable_sum_range {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable fun ω ↦ ∑ i ∈ Finset.range n, X i ω :=
  Finset.measurable_sum _ fun i _ ↦ hmeas i

private lemma sum_Ico_eq_sum_range_add (f : ℕ → ℝ) (k m : ℕ) :
    ∑ i ∈ Finset.Ico k (k + m), f i = ∑ j ∈ Finset.range m, f (k + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_range_succ, ih]

private lemma sum_range_add_sub (f : ℕ → ℝ) (k m : ℕ) :
    (∑ i ∈ Finset.range (k + m), f i) - (∑ i ∈ Finset.range k, f i) =
      ∑ j ∈ Finset.range m, f (k + j) := by
  have h := Finset.sum_range_add_sum_Ico f (show k ≤ k + m by omega)
  rw [sum_Ico_eq_sum_range_add] at h
  linarith

private lemma sum_range_eq_sum_fin_filter (f : ℕ → ℝ) {L m : ℕ} (hm : m ≤ L) :
    ∑ j ∈ Finset.range m, f j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.val < m), f i.val := by
  symm
  refine Finset.sum_bij (fun (i : Fin L) _ ↦ i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr hi
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro j hj
    have hj' : j < m := Finset.mem_range.mp hj
    refine ⟨⟨j, by omega⟩, ?_, rfl⟩
    simp [hj']
  · intro _ _
    rfl

private lemma map_shift_fin_eq [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (k L : ℕ) :
    P.map (fun ω (i : Fin L) ↦ X (k + i.val) ω) = P.map (fun ω (i : Fin L) ↦ X i.val ω) := by
  have hinj1 : Function.Injective (fun i : Fin L ↦ k + i.val) := fun a b h ↦
    Fin.ext (by dsimp at h; omega)
  have hinj2 : Function.Injective (fun i : Fin L ↦ i.val) := fun a b h ↦ Fin.ext h
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin L ↦ (hmeas (k + i.val)).aemeasurable).mp
    (hindep.precomp hinj1)
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin L ↦ (hmeas i.val).aemeasurable).mp
    (hindep.precomp hinj2)
  rw [h1, h2]
  congr 1
  ext i : 1
  exact (hident (k + i.val)).map_eq.trans (hident i.val).map_eq.symm

private lemma identDistrib_shift_sum_range [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (M m : ℕ) :
    IdentDistrib (fun ω ↦ ∑ i ∈ Finset.range m, X (M + i) ω)
      (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) P P := by
  let g : (Fin m → ℝ) → ℝ := fun v ↦ ∑ i : Fin m, v i
  have hg : Measurable g := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hPhi1 : Measurable (fun ω (i : Fin m) ↦ X (M + i.val) ω) :=
    measurable_pi_iff.mpr fun i ↦ hmeas (M + i.val)
  have hPhi2 : Measurable (fun ω (i : Fin m) ↦ X i.val ω) :=
    measurable_pi_iff.mpr fun i ↦ hmeas i.val
  have hcomp1 : (fun ω ↦ ∑ i ∈ Finset.range m, X (M + i) ω) =
      g ∘ (fun ω (i : Fin m) ↦ X (M + i.val) ω) := by
    ext ω; exact (Fin.sum_univ_eq_sum_range (fun i ↦ X (M + i) ω) m).symm
  have hcomp2 : (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) =
      g ∘ (fun ω (i : Fin m) ↦ X i.val ω) := by
    ext ω; exact (Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) m).symm
  refine ⟨(measurable_sum_range (fun i ↦ hmeas (M + i)) m).aemeasurable,
    (measurable_sum_range hmeas m).aemeasurable, ?_⟩
  rw [hcomp1, hcomp2, ← Measure.map_map hg hPhi1, ← Measure.map_map hg hPhi2,
    map_shift_fin_eq hmeas hindep hident M m]

private lemma measurableSet_escapeFin (L : ℕ) (r : ℝ) :
    MeasurableSet {v : Fin L → ℝ |
      ∀ m : Fin L, r ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.val ≤ m.val), v i|} := by
  have heq : {v : Fin L → ℝ |
      ∀ m : Fin L, r ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.val ≤ m.val), v i|} =
      ⋂ m : Fin L, (fun v : Fin L → ℝ ↦
        |∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.val ≤ m.val), v i|) ⁻¹' Set.Ici r := by
    ext v; simp
  rw [heq]
  exact MeasurableSet.iInter fun m ↦
    (continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)) measurableSet_Ici

/-- **Finite-horizon Chung–Fuchs renewal inequality**: for any i.i.d. real-valued sequence `X`,
any real threshold `r`, and any horizon `N : ℕ`, the sum of visit probabilities to `(-r / 2, r / 2)`
up to time `N` times the probability of never returning to `(-r, r)` at any positive time is at
most `1`. -/
theorem renewal_visit_prob_mul_le_one [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) {r : ℝ} (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1),
      P.real {ω | |∑ i ∈ Finset.range k, X i ω| < r / 2}) *
      P.real {ω | ∀ m : ℕ, 1 ≤ m → r ≤ |∑ i ∈ Finset.range m, X i ω|} ≤ 1 := by
  let S (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, X i ω
  let F : Set Ω := {ω | ∀ m : ℕ, 1 ≤ m → r ≤ |S m ω|}
  let A (k : ℕ) : Set Ω := {ω | |S k ω| < r / 2}
  let E (L : ℕ) : Set (Fin L → ℝ) :=
    {v : Fin L → ℝ | ∀ m : Fin L,
      r ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.val ≤ m.val), v i|}
  let Φ (k L : ℕ) (ω : Ω) : Fin L → ℝ := fun i ↦ X (k + i.val) ω
  let B (k : ℕ) : Set Ω := A k ∩ Φ k (N - k) ⁻¹' E (N - k)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (continuous_abs.measurable.comp (measurable_sum_range hmeas k)) measurableSet_Iio
  have hΦ_meas : ∀ k L, Measurable (Φ k L) := fun k L ↦
    measurable_pi_iff.mpr fun i ↦ hmeas (k + i.val)
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    (hA_meas k).inter ((hΦ_meas k (N - k)) (measurableSet_escapeFin (N - k) r))
  have hmem_Φ : ∀ k L ω, ω ∈ Φ k L ⁻¹' E L ↔
      ∀ m : ℕ, 1 ≤ m → m ≤ L → r ≤ |S (k + m) ω - S k ω| := fun k L ω ↦ by
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Φ]
    constructor
    · intro h m hm1 hmL
      have hm_lt : m - 1 < L := by omega
      have hspec := h ⟨m - 1, hm_lt⟩
      have hfilt : (Finset.univ.filter fun i : Fin L ↦ i.val ≤ m - 1) =
          Finset.univ.filter fun i : Fin L ↦ i.val < m := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, ← sum_range_eq_sum_fin_filter (fun j ↦ X (k + j) ω) hmL,
        ← sum_range_add_sub (fun i ↦ X i ω) k m] at hspec
      exact hspec
    · intro h m
      have hm1 : 1 ≤ m.val + 1 := by omega
      have hmL : m.val + 1 ≤ L := by omega
      have hspec := h (m.val + 1) hm1 hmL
      have hfilt : (Finset.univ.filter fun i : Fin L ↦ i.val ≤ m.val) =
          Finset.univ.filter fun i : Fin L ↦ i.val < m.val + 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, ← sum_range_eq_sum_fin_filter (fun j ↦ X (k + j) ω) hmL,
        ← sum_range_add_sub (fun i ↦ X i ω) k (m.val + 1)]
      exact hspec
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) B := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this hk₂ hk₁ hne.symm h2 h1 (by omega)
    have hdiff := (hmem_Φ k₁ (N - k₁) ω).mp h1.2 (k₂ - k₁) (by omega) (by omega)
    rw [show k₁ + (k₂ - k₁) = k₂ by omega] at hdiff
    have h1A : |S k₁ ω| < r / 2 := h1.1
    have h2A : |S k₂ ω| < r / 2 := h2.1
    have htri : |S k₂ ω - S k₁ ω| ≤ |S k₂ ω| + |S k₁ ω| := abs_sub (S k₂ ω) (S k₁ ω)
    linarith
  have hB_ge : ∀ k ∈ Finset.range (N + 1),
      P.real (A k) * P.real F ≤ P.real (B k) := fun k hk ↦ by
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hST : Disjoint (Finset.range k) (Finset.Ico k N) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_range] at hj1
      rw [Finset.mem_Ico] at hj2
      omega
    have hind_ST := hindep.indepFun_finset (Finset.range k) (Finset.Ico k N) hST hmeas
    let ψ₁ : (Finset.range k → ℝ) → ℝ := fun u ↦ ∑ i : Finset.range k, u i
    let ψ₂ : (Finset.Ico k N → ℝ) → (Fin (N - k) → ℝ) :=
      fun u i ↦ u ⟨k + i.val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    have hψ₁ : Measurable ψ₁ := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hψ₂ : Measurable ψ₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hS_eq : S k = ψ₁ ∘ fun ω (i : Finset.range k) ↦ X i.val ω := by
      ext ω; exact (Finset.sum_attach (Finset.range k) fun i ↦ X i ω).symm
    have hΦ_eq : Φ k (N - k) = ψ₂ ∘ fun ω (i : Finset.Ico k N) ↦ X i.val ω := rfl
    have hind_SΦ : IndepFun (S k) (Φ k (N - k)) P := by
      rw [hS_eq, hΦ_eq]; exact hind_ST.comp hψ₁ hψ₂
    have hA_pre : A k = S k ⁻¹' {y : ℝ | |y| < r / 2} := rfl
    have hA_set : MeasurableSet ({y : ℝ | |y| < r / 2} : Set ℝ) :=
      continuous_abs.measurable measurableSet_Iio
    have hE_meas : MeasurableSet (E (N - k)) := measurableSet_escapeFin (N - k) r
    have hmul : P.real (B k) = P.real (A k) * P.real (Φ k (N - k) ⁻¹' E (N - k)) := by
      change (P (A k ∩ Φ k (N - k) ⁻¹' E (N - k))).toReal = _
      rw [hA_pre, hind_SΦ.measure_inter_preimage_eq_mul _ _ hA_set hE_meas, ENNReal.toReal_mul]
      rfl
    have hshift : P.real (Φ k (N - k) ⁻¹' E (N - k)) = P.real (Φ 0 (N - k) ⁻¹' E (N - k)) := by
      simp only [measureReal_def]
      congr 1
      rw [← Measure.map_apply (hΦ_meas k (N - k)) hE_meas,
        ← Measure.map_apply (hΦ_meas 0 (N - k)) hE_meas]
      simpa [Φ] using congrArg (fun μ ↦ μ (E (N - k)))
        (map_shift_fin_eq hmeas hindep hident k (N - k))
    have hF_sub : F ⊆ Φ 0 (N - k) ⁻¹' E (N - k) := fun ω hω ↦ by
      rw [hmem_Φ 0 (N - k) ω]
      intro m hm1 _
      simpa [S] using hω m hm1
    have hF_le : P.real F ≤ P.real (Φ 0 (N - k) ⁻¹' E (N - k)) := measureReal_mono hF_sub
    rw [hmul, hshift]
    exact mul_le_mul_of_nonneg_left hF_le measureReal_nonneg
  calc (∑ k ∈ Finset.range (N + 1), P.real (A k)) * P.real F
      = ∑ k ∈ Finset.range (N + 1), P.real (A k) * P.real F := Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1), P.real (B k) := Finset.sum_le_sum hB_ge
    _ = P.real (⋃ k ∈ Finset.range (N + 1), B k) :=
        (measureReal_biUnion_finset hdisj fun k _ ↦ hB_meas k).symm
    _ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := probReal_univ

/-- If the neighborhood visit probabilities `P.real {|S m| < r / 2}` are non-summable, then an
i.i.d. real random walk returns to `(-r, r)` at some positive time almost surely. -/
theorem measure_forall_pos_ge_eq_zero_of_not_summable_visit_prob [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) {r : ℝ}
    (hdiv : ¬ Summable fun m : ℕ ↦ P.real {ω | |∑ i ∈ Finset.range m, X i ω| < r / 2}) :
    P {ω | ∀ m : ℕ, 1 ≤ m → r ≤ |∑ i ∈ Finset.range m, X i ω|} = 0 := by
  let F : Set Ω := {ω | ∀ m : ℕ, 1 ≤ m → r ≤ |∑ i ∈ Finset.range m, X i ω|}
  let a : ℕ → ℝ := fun m ↦ P.real {ω | |∑ i ∈ Finset.range m, X i ω| < r / 2}
  have hreal_zero : P.real F = 0 := by
    by_contra hne
    have hpos : 0 < P.real F := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have htend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp htend (1 / P.real F + 1)).exists
    have hle : (∑ k ∈ Finset.range (N + 1), a k) * P.real F ≤ 1 :=
      renewal_visit_prob_mul_le_one hmeas hindep hident N
    have hmono : ∑ k ∈ Finset.range N, a k ≤ ∑ k ∈ Finset.range (N + 1), a k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        fun _ _ _ ↦ measureReal_nonneg
    have hgt : 1 < (∑ k ∈ Finset.range (N + 1), a k) * P.real F := by
      have h1 : (1 / P.real F + 1) * P.real F = 1 + P.real F := by field_simp [hpos.ne']
      nlinarith
    linarith
  exact (measureReal_eq_zero_iff (measure_ne_top P F)).mp hreal_zero

/-- **Chung–Fuchs renewal recurrence criterion**: if `X : ℕ → Ω → ℝ` is an i.i.d. sequence whose
partial-sum visit probabilities `P.real {|∑ i ∈ range m, X i| < δ}` are non-summable for every
`δ > 0`, then for every `ε > 0`, the partial sums return to `(-ε, ε)` infinitely often almost
surely. -/
theorem frequently_abs_sum_lt_of_not_summable_visit_prob [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hdiv : ∀ δ : ℝ, 0 < δ →
      ¬ Summable fun m : ℕ ↦ P.real {ω | |∑ i ∈ Finset.range m, X i ω| < δ})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, |∑ i ∈ Finset.range n, X i ω| < ε := by
  let S (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, X i ω
  rw [ae_iff]
  let G (M k : ℕ) : Set Ω :=
    {ω | ∀ m : ℕ, 1 ≤ m → (1 / ((k : ℝ) + 1)) ≤ |∑ i ∈ Finset.range m, X (M + i) ω|}
  have hsub : {ω | ¬ ∃ᶠ n in atTop, |S n ω| < ε} ⊆ ⋃ M : ℕ, ⋃ k : ℕ, G M k := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Filter.not_frequently, Filter.eventually_atTop, not_lt] at hω
    obtain ⟨N, hN⟩ := hω
    let T : Finset ℕ := (Finset.range (max N 1)).filter fun n ↦ |S n ω| < ε
    have h0T : 0 ∈ T := by
      simp [T, S, hε]
    let M : ℕ := T.max' ⟨0, h0T⟩
    have hMT : M ∈ T := Finset.max'_mem T ⟨0, h0T⟩
    have hSM : |S M ω| < ε := (Finset.mem_filter.mp hMT).2
    have hafter : ∀ n : ℕ, M < n → ε ≤ |S n ω| := fun n hn ↦ by
      by_cases hn' : n < max N 1
      · by_contra hlt
        push Not at hlt
        have hnT : n ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn', hlt⟩
        exact not_le_of_gt hn (Finset.le_max' T n hnT)
      · exact hN n (by omega)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hSM)
    refine Set.mem_iUnion.mpr ⟨M, Set.mem_iUnion.mpr ⟨k, fun m hm ↦ ?_⟩⟩
    have hge : ε ≤ |S (M + m) ω| := hafter (M + m) (by omega)
    have hdiff : ∑ i ∈ Finset.range m, X (M + i) ω = S (M + m) ω - S M ω :=
      (sum_range_add_sub (fun i ↦ X i ω) M m).symm
    have htri : |S (M + m) ω| - |S M ω| ≤ |S (M + m) ω - S M ω| :=
      abs_sub_abs_le_abs_sub (S (M + m) ω) (S M ω)
    rw [hdiff]
    linarith
  refine measure_mono_null hsub (measure_iUnion_null fun M ↦ measure_iUnion_null fun k ↦ ?_)
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X (M + i) ω
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ hmeas (M + i)
  have hY_indep : iIndepFun Y P := hindep.precomp (add_right_injective M)
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (hident (M + i)).trans (hident (M + 0)).symm
  have hY_div : ¬ Summable fun m : ℕ ↦
      P.real {ω | |∑ i ∈ Finset.range m, Y i ω| < (1 / ((k : ℝ) + 1)) / 2} := by
    have heq : (fun m : ℕ ↦ P.real {ω | |∑ i ∈ Finset.range m, Y i ω| < (1 / ((k : ℝ) + 1)) / 2}) =
        fun m : ℕ ↦ P.real {ω | |∑ i ∈ Finset.range m, X i ω| < (1 / ((k : ℝ) + 1)) / 2} := by
      ext m
      have hid := identDistrib_shift_sum_range hmeas hindep hident M m
      have hset : MeasurableSet ({y : ℝ | |y| < (1 / ((k : ℝ) + 1)) / 2} : Set ℝ) :=
        continuous_abs.measurable measurableSet_Iio
      simp only [Y, measureReal_def]
      exact congrArg ENNReal.toReal (hid.measure_mem_eq hset)
    rw [heq]
    exact hdiv _ (by positivity)
  exact measure_forall_pos_ge_eq_zero_of_not_summable_visit_prob hY_meas hY_indep hY_ident hY_div

end ChungFuchsRenewal

/-! ### 2. Partial sums and visit-probability divergence for symmetric Cauchy walks -/

section CauchyWalkLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A real random variable with characteristic function `t ↦ Complex.exp (-((γ : ℝ) : ℂ) * |t|)`
has symmetric Cauchy law `cauchyMeasure 0 γ`. -/
theorem hasLaw_cauchyMeasure_of_charFun [IsProbabilityMeasure P] {X : Ω → ℝ} {γ : ℝ≥0}
    (hX : AEMeasurable X P)
    (hcf : ∀ t : ℝ, charFun (P.map X) t = Complex.exp (-((γ : ℝ) : ℂ) * |t|)) :
    HasLaw X (cauchyMeasure 0 γ) P := by
  have : IsProbabilityMeasure (P.map X) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hX, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [hcf t, charFun_cauchyMeasure]
  simp

/-- The partial sum `∑ i ∈ Finset.range m, X i` of independent symmetric Cauchy random variables
with scale `γ` has law `cauchyMeasure 0 (m * γ)`. -/
theorem hasLaw_sum_range_cauchyMeasure [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {γ : ℝ≥0}
    (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (X n) (cauchyMeasure 0 γ) P) (m : ℕ) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) (cauchyMeasure 0 (m * γ)) P := by
  have hmeas : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hlaw i).aemeasurable
  refine hasLaw_cauchyMeasure_of_charFun hmeas fun t ↦ ?_
  let Y : Fin m → Ω → ℝ := fun i ↦ X i.val
  have hfin : (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) = fun ω ↦ ∑ i : Fin m, Y i ω := by
    ext ω; exact (Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) m).symm
  have hind_fin : iIndepFun Y P := hindep.precomp fun _ _ h ↦ Fin.ext h
  have hprod := congrFun
    (hind_fin.charFun_map_fun_sum_eq_prod (X := Y) fun i ↦ (hlaw i.val).aemeasurable) t
  rw [hfin, hprod]
  simp only [Y, (hlaw _).map_eq, charFun_cauchyMeasure, Finset.prod_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- Every singleton has measure `0` under a nondegenerate Cauchy distribution
`cauchyMeasure x₀ γ` (`γ ≠ 0`), since it is absolutely continuous with respect to Lebesgue
measure. -/
theorem cauchyMeasure_singleton_eq_zero (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (x : ℝ) :
    cauchyMeasure x₀ γ {x} = 0 := by
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ]
  exact withDensity_absolutelyContinuous volume (cauchyPDF x₀ γ) (measure_singleton x)

/-- Exact probability assigned by a nondegenerate symmetric Cauchy law `cauchyMeasure 0 γ` to a
symmetric half-open interval `(-r, r]` (`r ≥ 0`). -/
theorem cauchyMeasure_real_Ioc_symm {γ : ℝ≥0} (hγ : γ ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (cauchyMeasure 0 γ).real (Set.Ioc (-r) r) = (2 / Real.pi) * Real.arctan (r / (γ : ℝ)) := by
  have hsub : Set.Iic (-r) ⊆ Set.Iic r := Set.Iic_subset_Iic.mpr (by linarith)
  have hdiff : Set.Ioc (-r) r = Set.Iic r \ Set.Iic (-r) := by
    ext x; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le]; tauto
  rw [hdiff, measureReal_sdiff hsub measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real,
    cdf_cauchyMeasure_of_scale_ne_zero 0 hγ r, cdf_cauchyMeasure_of_scale_ne_zero 0 hγ (-r)]
  simp only [sub_zero, neg_div, Real.arctan_neg]
  ring

/-- Exact probability assigned by a nondegenerate symmetric Cauchy law `cauchyMeasure 0 γ` to a
symmetric open interval `(-r, r)` (`r ≥ 0`). -/
theorem cauchyMeasure_real_Ioo_symm {γ : ℝ≥0} (hγ : γ ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (cauchyMeasure 0 γ).real (Set.Ioo (-r) r) = (2 / Real.pi) * Real.arctan (r / (γ : ℝ)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hsub : ({r} : Set ℝ) ⊆ Set.Ioc (-r) r :=
      Set.singleton_subset_iff.mpr ⟨by linarith, le_rfl⟩
    have hdiff : Set.Ioo (-r) r = Set.Ioc (-r) r \ {r} := by
      ext x; simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Ioc, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩,
        fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩⟩
    rw [hdiff, measureReal_sdiff hsub (measurableSet_singleton r),
      cauchyMeasure_real_Ioc_symm hγ hr, measureReal_def,
      cauchyMeasure_singleton_eq_zero 0 hγ r, ENNReal.toReal_zero, sub_zero]

/-- Exact probability assigned by a nondegenerate symmetric Cauchy law `cauchyMeasure 0 γ` to the
open symmetric ball `{y : ℝ | |y| < r}` (`r ≥ 0`). -/
theorem cauchyMeasure_real_abs_lt {γ : ℝ≥0} (hγ : γ ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (cauchyMeasure 0 γ).real {y : ℝ | |y| < r} = (2 / Real.pi) * Real.arctan (r / (γ : ℝ)) := by
  have heq : ({y : ℝ | |y| < r} : Set ℝ) = Set.Ioo (-r) r := by
    ext y; simp only [Set.mem_ofPred_eq, abs_lt, Set.mem_Ioo]
  rw [heq, cauchyMeasure_real_Ioo_symm hγ hr]

/-- Exact open-ball probability for the `m`-th partial sum (`m ≠ 0`) of independent symmetric
Cauchy random variables with nonzero scale `γ`:
`P.real {|∑ i ∈ range m, X i| < r} = (2 / Real.pi) * Real.arctan (r / (m * γ))`. -/
theorem measureReal_abs_sum_range_lt_cauchy [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {γ : ℝ≥0}
    (hγ : γ ≠ 0) (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (X n) (cauchyMeasure 0 γ) P)
    {m : ℕ} (hm : m ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | |∑ i ∈ Finset.range m, X i ω| < r} =
      (2 / Real.pi) * Real.arctan (r / ((m : ℝ) * (γ : ℝ))) := by
  have hSm := hasLaw_sum_range_cauchyMeasure hindep hlaw m
  have hmg : (m : ℝ≥0) * γ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm) hγ
  have hset : MeasurableSet ({y : ℝ | |y| < r} : Set ℝ) :=
    continuous_abs.measurable measurableSet_Iio
  have hmap : P.real {ω | |∑ i ∈ Finset.range m, X i ω| < r} =
      (cauchyMeasure 0 ((m : ℝ≥0) * γ)).real {y : ℝ | |y| < r} := by
    simpa [measureReal_def] using congrArg ENNReal.toReal
      ((Measure.map_apply_of_aemeasurable hSm.aemeasurable hset).symm.trans
        (congrArg (fun μ ↦ μ {y : ℝ | |y| < r}) hSm.map_eq))
  rw [hmap, cauchyMeasure_real_abs_lt hmg hr, NNReal.coe_mul, NNReal.coe_natCast]

/-- For `m ≠ 0` and `γ ≠ 0`, the open symmetric ball `{|S_m| < r}` and half-open interval
`{S_m ∈ (-r, r]}` have the exact same probability under independent symmetric Cauchy increments
with scale `γ`. -/
theorem measureReal_abs_sum_range_lt_eq_Ioc [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {γ : ℝ≥0}
    (hγ : γ ≠ 0) (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (X n) (cauchyMeasure 0 γ) P)
    {m : ℕ} (hm : m ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | |∑ i ∈ Finset.range m, X i ω| < r} =
      P.real {ω | ∑ i ∈ Finset.range m, X i ω ∈ Set.Ioc (-r) r} := by
  have hSm := hasLaw_sum_range_cauchyMeasure hindep hlaw m
  have hmg : (m : ℝ≥0) * γ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm) hγ
  have hmap : P.real {ω | ∑ i ∈ Finset.range m, X i ω ∈ Set.Ioc (-r) r} =
      (cauchyMeasure 0 ((m : ℝ≥0) * γ)).real (Set.Ioc (-r) r) := by
    change (P ((fun ω ↦ ∑ i ∈ Finset.range m, X i ω) ⁻¹' Set.Ioc (-r) r)).toReal =
      ((cauchyMeasure 0 ((m : ℝ≥0) * γ)) (Set.Ioc (-r) r)).toReal
    exact congrArg ENNReal.toReal
      ((Measure.map_apply_of_aemeasurable hSm.aemeasurable measurableSet_Ioc).symm.trans
        (congrArg (fun μ ↦ μ (Set.Ioc (-r) r)) hSm.map_eq))
  rw [measureReal_abs_sum_range_lt_cauchy hγ hindep hlaw hm hr, hmap,
    cauchyMeasure_real_Ioc_symm hmg hr, NNReal.coe_mul, NNReal.coe_natCast]

private lemma half_mul_le_arctan {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.arctan x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun t ↦ 1 / (1 + t ^ 2))
      hx_pos Real.continuous_arctan.continuousOn (fun t _ ↦ Real.hasDerivAt_arctan t)
    rw [Real.arctan_zero, sub_zero, sub_zero] at hslope
    have hc_sq : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    have hdenom_pos : 0 < 1 + c ^ 2 := by positivity
    have hhalf : (1 : ℝ) / 2 ≤ 1 / (1 + c ^ 2) :=
      one_div_le_one_div_of_le hdenom_pos (by linarith)
    rw [hslope, le_div_iff₀ hx_pos] at hhalf
    linarith

/-- For any symmetric Cauchy random walk (of arbitrary scale `γ : ℝ≥0`), the neighborhood visit
probabilities `P.real {|∑ i ∈ range m, X i| < δ}` are non-summable for every `δ > 0`. -/
theorem not_summable_visit_prob_cauchyMeasure [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {γ : ℝ≥0}
    (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (X n) (cauchyMeasure 0 γ) P)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ Summable fun m : ℕ ↦ P.real {ω | |∑ i ∈ Finset.range m, X i ω| < δ} := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · intro hsum
    have h1 : ∀ m : ℕ, P.real {ω | |∑ i ∈ Finset.range m, X i ω| < δ} = 1 := fun m ↦ by
      have hSm := hasLaw_sum_range_cauchyMeasure hindep hlaw m
      rw [mul_zero] at hSm
      have hmeas_set : MeasurableSet ({y : ℝ | |y| < δ} : Set ℝ) :=
        continuous_abs.measurable measurableSet_Iio
      have heq : P.real {ω | |∑ i ∈ Finset.range m, X i ω| < δ} =
          (cauchyMeasure 0 0).real {y : ℝ | |y| < δ} := by
        simpa [measureReal_def] using congrArg ENNReal.toReal
          ((Measure.map_apply_of_aemeasurable hSm.aemeasurable hmeas_set).symm.trans
            (congrArg (fun μ ↦ μ {y : ℝ | |y| < δ}) hSm.map_eq))
      have h0 : (0 : ℝ) ∈ {y : ℝ | |y| < δ} := by simpa
      rw [heq, cauchyMeasure_zero_scale 0, measureReal_def, Measure.dirac_apply' 0 hmeas_set]
      simp [h0]
    have h0 := hsum.tendsto_atTop_zero
    simp_rw [h1] at h0
    have hne : (1 : ℝ) ≠ 0 := one_ne_zero
    exact hne (tendsto_nhds_unique tendsto_const_nhds h0)
  · intro hsum
    have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
    let c : ℝ := δ / (Real.pi * (γ : ℝ))
    have hc_pos : 0 < c := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (δ / (γ : ℝ))
    have hle : ∀ m : ℕ, c * ((m + max M 1 : ℕ) : ℝ)⁻¹ ≤
        P.real {ω | |∑ i ∈ Finset.range (m + max M 1), X i ω| < δ} := fun m ↦ by
      set n : ℕ := m + max M 1
      have hn_pos : 0 < n := by omega
      rw [measureReal_abs_sum_range_lt_cauchy hγ hindep hlaw hn_pos.ne' hδ.le]
      have hn_ge_M : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : M ≤ n)
      have hx_le_one : δ / ((n : ℝ) * (γ : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact (div_le_iff₀ hγ_pos).mp (le_trans hM.le hn_ge_M)
      have harctan : (δ / ((n : ℝ) * (γ : ℝ))) / 2 ≤ Real.arctan (δ / ((n : ℝ) * (γ : ℝ))) :=
        half_mul_le_arctan (by positivity) hx_le_one
      have hpi_pos : 0 < 2 / Real.pi := by positivity
      calc c * (n : ℝ)⁻¹
          = (2 / Real.pi) * ((δ / ((n : ℝ) * (γ : ℝ))) / 2) := by
            dsimp only [c]
            field_simp [Real.pi_ne_zero, hγ_pos.ne', (Nat.cast_pos.mpr hn_pos).ne']
        _ ≤ (2 / Real.pi) * Real.arctan (δ / ((n : ℝ) * (γ : ℝ))) :=
            mul_le_mul_of_nonneg_left harctan hpi_pos.le
    have hshift_sum : Summable fun m : ℕ ↦ c * ((m + max M 1 : ℕ) : ℝ)⁻¹ :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle
        ((summable_nat_add_iff (max M 1)).mpr hsum)
    have hinv_sum : Summable fun n : ℕ ↦ (n : ℝ)⁻¹ :=
      (summable_nat_add_iff (max M 1)).mp ((summable_mul_left_iff hc_pos.ne').mp hshift_sum)
    exact Real.not_summable_natCast_inv hinv_sum

end CauchyWalkLaws

/-! ### 3. Recurrence of the 1D symmetric Cauchy random walk -/

section CauchyRecurrence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Recurrence of the 1D symmetric Cauchy random walk**: if `X : ℕ → Ω → ℝ` are independent
measurable random variables with symmetric Cauchy law `cauchyMeasure 0 γ`, then for every
`ε > 0`, the partial sums `∑ i ∈ Finset.range n, X i` visit `(-ε, ε)` infinitely often almost
surely. -/
theorem cauchy_random_walk_recurrent [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {γ : ℝ≥0}
    (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) (cauchyMeasure 0 γ) P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, |∑ i ∈ Finset.range n, X i ω| < ε := by
  have hident : ∀ n, IdentDistrib (X n) (X 0) P P := fun n ↦
    ⟨(hmeas n).aemeasurable, (hmeas 0).aemeasurable, (hlaw n).map_eq.trans (hlaw 0).map_eq.symm⟩
  exact frequently_abs_sum_lt_of_not_summable_visit_prob hmeas hindep hident
    (fun _ hδ ↦ not_summable_visit_prob_cauchyMeasure hindep hlaw hδ) hε

/-- **Recurrence of the standard 1D Cauchy random walk (characteristic-function form)**: if
`X : ℕ → Ω → ℝ` are independent measurable random variables with characteristic function
`φ(t) = exp (-|t|)`, then for every `ε > 0`, almost surely `|∑ i ∈ range n, X i| < ε` for
infinitely many `n`. -/
theorem cauchy_random_walk_recurrent_of_charFun [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hcf : ∀ n (t : ℝ), charFun (P.map (X n)) t = Complex.exp (-((|t| : ℝ) : ℂ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, |∑ i ∈ Finset.range n, X i ω| < ε := by
  have hlaw : ∀ n, HasLaw (X n) (cauchyMeasure 0 1) P := fun n ↦
    hasLaw_cauchyMeasure_of_charFun (hmeas n).aemeasurable fun t ↦ by simpa using hcf n t
  exact cauchy_random_walk_recurrent hmeas hindep hlaw hε

/-- **Simultaneous neighborhood recurrence**: for a 1D symmetric Cauchy random walk, almost surely
`0` is a cluster point of `n ↦ ∑ i ∈ Finset.range n, X i ω` (every `ε > 0` neighborhood is
visited infinitely often on a single full-measure event). -/
theorem cauchy_random_walk_recurrent_ae_forall [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {γ : ℝ≥0}
    (hmeas : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) (cauchyMeasure 0 γ) P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, |∑ i ∈ Finset.range n, X i ω| < ε := by
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ,
      ∃ᶠ n in atTop, |∑ i ∈ Finset.range n, X i ω| < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr fun k ↦ cauchy_random_walk_recurrent hmeas hindep hlaw (by positivity)
  filter_upwards [hall] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (hω k).mono fun n hn ↦ lt_trans hn hk

end CauchyRecurrence

/-! ### 4. Examples and counterexamples -/

section Examples

/-- On the canonical product probability space
`Measure.infinitePi (fun _ : ℕ ↦ cauchyMeasure 0 1)`, the coordinate projections form an i.i.d.
standard Cauchy sequence with characteristic function `t ↦ exp (-|t|)` whose partial sums are
almost surely recurrent. -/
theorem exists_standard_cauchy_walk_recurrent :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ cauchyMeasure 0 1
    let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ n (t : ℝ), charFun (P.map (X n)) t = Complex.exp (-((|t| : ℝ) : ℂ))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∃ᶠ n in atTop, |∑ i ∈ Finset.range n, X i ω| < ε) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ cauchyMeasure 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hmeas : ∀ n, Measurable (X n) := fun n ↦ measurable_pi_apply n
  have hindep : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hmap : ∀ n, P.map (X n) = cauchyMeasure 0 1 := fun n ↦
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ cauchyMeasure 0 1) n
  have hcf : ∀ n (t : ℝ), charFun (P.map (X n)) t = Complex.exp (-((|t| : ℝ) : ℂ)) := fun n t ↦ by
    rw [hmap n, charFun_cauchyMeasure]; simp
  exact ⟨inferInstance, hindep, hcf,
    fun _ hε ↦ cauchy_random_walk_recurrent_of_charFun hmeas hindep hcf hε⟩

/-- A deterministic unit-drift walk `X n _ = 1` is i.i.d. on any probability space yet is
transient, showing that the non-summable visit-probability hypothesis cannot be dropped from
`frequently_abs_sum_lt_of_not_summable_visit_prob`. -/
theorem not_recurrent_unit_drift_walk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    let X : ℕ → Ω → ℝ := fun _ _ ↦ 1
    iIndepFun X P ∧
      (∀ n, IdentDistrib (X n) (X 0) P P) ∧
      ¬ (∀ᵐ ω ∂P, ∃ᶠ n in atTop, |∑ i ∈ Finset.range n, X i ω| < 1) := by
  let X : ℕ → Ω → ℝ := fun _ _ ↦ 1
  have hindep : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hall : ∀ i ∈ S, (1 : ℝ) ∈ sets i
    · have hl : (⋂ i ∈ S, X i ⁻¹' sets i) = Set.univ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hall
      have hr : ∀ i ∈ S, P (X i ⁻¹' sets i) = 1 := fun i hi ↦ by
        have : X i ⁻¹' sets i = Set.univ := by ext ω; simp [X, hall i hi]
        rw [this, measure_univ]
      rw [hl, measure_univ, Finset.prod_eq_one hr]
    · push Not at hall
      obtain ⟨j, hjS, hj⟩ := hall
      have hl : (⋂ i ∈ S, X i ⁻¹' sets i) = ∅ := by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro h; exact hj (h j hjS)
      have hj0 : P (X j ⁻¹' sets j) = 0 := by
        have : X j ⁻¹' sets j = ∅ := by ext ω; simp [X, hj]
        rw [this, measure_empty]
      rw [hl, measure_empty, (Finset.prod_eq_zero (f := fun i ↦ P (X i ⁻¹' sets i)) hjS hj0).symm]
  refine ⟨hindep, fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable, fun hae ↦ ?_⟩
  have hnever : ∀ᵐ ω ∂P, ¬ ∃ᶠ n in atTop, |∑ i ∈ Finset.range n, X i ω| < 1 :=
    Filter.Eventually.of_forall fun ω ↦ by
      rw [Filter.not_frequently, Filter.eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      simp only [X, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), not_lt]
      exact_mod_cast hn
  have hfalse : ∀ᵐ _ω ∂P, False := by
    filter_upwards [hae, hnever] with _ h1 h2 using h2 h1
  simp [ae_iff] at hfalse

end Examples

end ProbabilityTheory
