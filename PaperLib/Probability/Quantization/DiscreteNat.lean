module

public import PaperLib.Probability.Quantization.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Quadratic Quantization for Discrete Laws on the Positive Integers

One-dimensional quadratic quantization theory for strictly positive discrete probability laws
`P = ∑' j : ℕ, p j • δ_{j}` on `{1, 2, 3, ...}` with finite second moment (`IsPosNatPMF`,
`natPosMeasure`), conditional means and squared-error functionals (`natIntervalAv`, `natTailAv`,
`natIntervalEr`, `natTailEr`), 1D Voronoi intervals and distortion lower bounds, the contiguous
integer cut-point theorem (`natCutpointMeans`, `natCutpointError`, unique cut-points
`1 = c₀ < ... < c_{n-1}`, variational `sInf` formula), dyadic geometric-tail formulas, and
non-vacuity/sharpness witnesses.

## Main declarations

- `ProbabilityTheory.IsPosNatPMF`, `ProbabilityTheory.natPosMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_natPosMeasure`, `ProbabilityTheory.support_natPosMeasure`,
  `ProbabilityTheory.integrable_sq_natPosMeasure_iff`.
- `ProbabilityTheory.natIntervalAv`, `ProbabilityTheory.natTailAv`,
  `ProbabilityTheory.natIntervalEr`, `ProbabilityTheory.natTailEr`,
  `ProbabilityTheory.isOptimalNMeans_one_natPosMeasure_iff`,
  `ProbabilityTheory.quantizationError_one_natPosMeasure`.
- `ProbabilityTheory.mem_voronoiRegion_real_fin_iff`, `ProbabilityTheory.voronoiRegion_real_fin_*`,
  `ProbabilityTheory.sum_natIntervalEr_lt_distortionError`,
  `ProbabilityTheory.sum_natIntervalEr_add_natTailEr_le_distortionError`.
- `ProbabilityTheory.natCutpointMeans`, `ProbabilityTheory.natCutpointError`,
  `ProbabilityTheory.distortionError_natCutpointMeans_le`,
  `ProbabilityTheory.distortionError_natCutpointMeans_eq`,
  `ProbabilityTheory.exists_cutpoints_of_isOptimalNMeans_natPosMeasure`,
  `ProbabilityTheory.quantizationError_natPosMeasure_eq_sInf_cutpoints`.
- `ProbabilityTheory.natTailAv_dyadic`, `ProbabilityTheory.natTailEr_dyadic`,
  `ProbabilityTheory.natIntervalEr_pair_dyadic`, `ProbabilityTheory.natIntervalEr_triple_dyadic`,
  `ProbabilityTheory.natIntervalEr_quad_dyadic`.
- `ProbabilityTheory.exists_dyadicPosNatPMF_witness`,
  `ProbabilityTheory.exists_nonpos_tail_zero_er_witness`,
  `ProbabilityTheory.exists_posNatPMF_infinite_second_moment_witness`.

## References

* Juan Gomez, Haily Martinez, Mrinal K. Roychowdhury, Alexis Salazar, Daniel J. Vallez,
  *Quantization for a set of discrete distributions on the set of natural numbers*,
  arXiv:2305.02372 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Positive-integer probability mass sequences and discrete measures -/
section PosNatPMF

/-- Predicate asserting `p 0 = 0`, `0 < p j` for every `1 ≤ j`, and `HasSum p 1`. -/
def IsPosNatPMF (p : ℕ → ℝ) : Prop := p 0 = 0 ∧ (∀ j : ℕ, 1 ≤ j → 0 < p j) ∧ HasSum p 1
theorem isPosNatPMF_def (p : ℕ → ℝ) :
    IsPosNatPMF p = (p 0 = 0 ∧ (∀ j : ℕ, 1 ≤ j → 0 < p j) ∧ HasSum p 1) := rfl
@[simp, grind =]
theorem isPosNatPMF_iff {p : ℕ → ℝ} :
    IsPosNatPMF p ↔ p 0 = 0 ∧ (∀ j : ℕ, 1 ≤ j → 0 < p j) ∧ HasSum p 1 := Iff.rfl
theorem IsPosNatPMF.zero_eq {p : ℕ → ℝ} (hp : IsPosNatPMF p) : p 0 = 0 := hp.1
theorem IsPosNatPMF.pos {p : ℕ → ℝ} (hp : IsPosNatPMF p) {j : ℕ} (hj : 1 ≤ j) : 0 < p j :=
  hp.2.1 j hj
theorem IsPosNatPMF.nonneg {p : ℕ → ℝ} (hp : IsPosNatPMF p) (j : ℕ) : 0 ≤ p j :=
  Nat.eq_zero_or_pos j |>.elim (fun h ↦ h ▸ hp.zero_eq.symm.le) fun h ↦ (hp.pos h).le
theorem IsPosNatPMF.hasSum {p : ℕ → ℝ} (hp : IsPosNatPMF p) : HasSum p 1 := hp.2.2
theorem IsPosNatPMF.summable {p : ℕ → ℝ} (hp : IsPosNatPMF p) : Summable p := hp.hasSum.summable
theorem IsPosNatPMF.tsum_eq_one {p : ℕ → ℝ} (hp : IsPosNatPMF p) : ∑' j : ℕ, p j = 1 :=
  hp.hasSum.tsum_eq
theorem IsPosNatPMF.sum_Icc_pos {p : ℕ → ℝ} (hp : IsPosNatPMF p) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) : 0 < ∑ j ∈ Finset.Icc a b, p j :=
  Finset.sum_pos' (fun j _ ↦ hp.nonneg j) ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩, hp.pos ha⟩
theorem IsPosNatPMF.tsum_Ici_pos {p : ℕ → ℝ} (hp : IsPosNatPMF p) (a : ℕ) :
    0 < ∑' j : {j : ℕ // a ≤ j}, p j.val := (hp.pos (le_max_right a 1)).trans_le <|
    (hp.summable.subtype _).le_tsum ⟨max a 1, le_max_left a 1⟩ fun j _ ↦ hp.nonneg j.val
theorem IsPosNatPMF.summable_mul_natCast_of_sq {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) : Summable fun j : ℕ ↦ p j * (j : ℝ) := by
  refine hsq.of_nonneg_of_le (fun j ↦ mul_nonneg (hp.nonneg j) (Nat.cast_nonneg j)) fun j ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · exact mul_le_mul_of_nonneg_left (by nlinarith [(by exact_mod_cast hj : (1 : ℝ) ≤ j)])
      (hp.nonneg j)

/-- Discrete Borel measure `∑' j : ℕ, ENNReal.ofReal (p j) • Measure.dirac (j : ℝ)` on `ℝ`. -/
noncomputable def natPosMeasure (p : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun j : ℕ ↦ ENNReal.ofReal (p j) • Measure.dirac (j : ℝ)
theorem natPosMeasure_def (p : ℕ → ℝ) :
    natPosMeasure p = Measure.sum fun j : ℕ ↦ ENNReal.ofReal (p j) • Measure.dirac (j : ℝ) := rfl
theorem natPosMeasure_apply (p : ℕ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    natPosMeasure p s = ∑' j : ℕ, s.indicator (fun _ ↦ ENNReal.ofReal (p j)) (j : ℝ) := by
  classical
  rw [natPosMeasure_def, Measure.sum_apply _ hs]; congr 1 with j
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]; by_cases hj : (j : ℝ) ∈ s <;> simp [hj]
@[simp, grind =]
theorem natPosMeasure_singleton (p : ℕ → ℝ) (m : ℕ) :
    natPosMeasure p {(m : ℝ)} = ENNReal.ofReal (p m) := by
  rw [natPosMeasure_apply p (measurableSet_singleton _)]
  have heq : (fun j : ℕ ↦ ({(m : ℝ)} : Set ℝ).indicator (fun _ ↦ ENNReal.ofReal (p j)) (j : ℝ)) =
      fun j : ℕ ↦ if j = m then ENNReal.ofReal (p j) else 0 := by
    ext j; by_cases hj : j = m <;> simp [hj, mt Nat.cast_injective.eq_iff.1]
  rw [heq, tsum_ite_eq]
private lemma natPosMeasure_eq_zero_of_forall_posNat {p : ℕ → ℝ} (hp0 : p 0 = 0) {U : Set ℝ}
    (hU : MeasurableSet U) (hnone : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ∉ U) : natPosMeasure p U = 0 := by
  rw [natPosMeasure_apply p hU, tsum_eq_zero_iff]; intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · by_cases h0 : (0 : ℝ) ∈ U <;> simp [hp0, h0]
  · simp [Set.indicator_of_notMem (hnone j hj)]

/-- When `IsPosNatPMF p`, `natPosMeasure p` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_natPosMeasure {p : ℕ → ℝ} (hp : IsPosNatPMF p) :
    IsProbabilityMeasure (natPosMeasure p) := by
  refine ⟨?_⟩; rw [natPosMeasure_apply p MeasurableSet.univ]; simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp.nonneg hp.summable, hp.tsum_eq_one, ENNReal.ofReal_one]
private lemma tsum_indicator_Icc_nat {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (a b : ℕ) (g : ℕ → α) :
    (∑' j : ℕ, if (j : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) then g j else 0) =
      ∑ j ∈ Finset.Icc a b, g j := by
  rw [tsum_eq_sum (s := Finset.Icc a b) fun j hj ↦ ite_eq_right_iff.2 fun h ↦
    absurd (by simpa [Set.mem_Icc, Nat.cast_le] using h) (by simpa using hj)]
  exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.2 fun h ↦
    absurd (by simpa [Set.mem_Icc, Nat.cast_le] using hj) h
theorem measure_natPosMeasure_Icc (p : ℕ → ℝ) (a b : ℕ) :
    natPosMeasure p (Set.Icc (a : ℝ) (b : ℝ)) = ∑ j ∈ Finset.Icc a b, ENNReal.ofReal (p j) := by
  classical
  rw [natPosMeasure_apply p measurableSet_Icc]
  simpa only [Set.indicator_apply] using tsum_indicator_Icc_nat a b fun j ↦ ENNReal.ofReal (p j)
theorem measureReal_natPosMeasure_Icc {p : ℕ → ℝ} (hp : ∀ j : ℕ, 0 ≤ p j) (a b : ℕ) :
    (natPosMeasure p).real (Set.Icc (a : ℝ) (b : ℝ)) = ∑ j ∈ Finset.Icc a b, p j := by
  rw [measureReal_def, measure_natPosMeasure_Icc,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (hp j)
theorem measure_natPosMeasure_Ici (p : ℕ → ℝ) (a : ℕ) :
    natPosMeasure p (Set.Ici (a : ℝ)) = ∑' j : {j : ℕ // a ≤ j}, ENNReal.ofReal (p j.val) := by
  rw [natPosMeasure_apply p measurableSet_Ici]
  have heq : (fun j : ℕ ↦ (Set.Ici (a : ℝ)).indicator (fun _ ↦ ENNReal.ofReal (p j)) (j : ℝ)) =
      Set.indicator {j : ℕ | a ≤ j} (fun j ↦ ENNReal.ofReal (p j)) := by
    ext j; by_cases hj : a ≤ j <;> simp [Set.mem_ofPred_eq, hj, Nat.cast_le]
  rw [heq]; exact (tsum_subtype {j : ℕ | a ≤ j} fun j ↦ ENNReal.ofReal (p j)).symm
theorem measureReal_natPosMeasure_Ici {p : ℕ → ℝ} (hp : ∀ j : ℕ, 0 ≤ p j) (hs : Summable p)
    (a : ℕ) : (natPosMeasure p).real (Set.Ici (a : ℝ)) = ∑' j : {j : ℕ // a ≤ j}, p j.val := by
  have hof :=
    (ENNReal.ofReal_tsum_of_nonneg (fun j : {j : ℕ // a ≤ j} ↦ hp j.val) (hs.subtype _)).symm
  rw [measureReal_def, measure_natPosMeasure_Ici, hof,
    ENNReal.toReal_ofReal (tsum_nonneg fun j : {j : ℕ // a ≤ j} ↦ hp j.val)]

/-- Topological support of `natPosMeasure p` equals `Nat.cast '' {j : ℕ | 1 ≤ j}`. -/
theorem support_natPosMeasure {p : ℕ → ℝ} (hp : IsPosNatPMF p) :
    (natPosMeasure p).support = (Nat.cast : ℕ → ℝ) '' {j : ℕ | 1 ≤ j} := by
  refine Subset.antisymm ?_ ?_
  · intro x hx; by_contra hxS
    obtain ⟨U, hUo, hxU, hnone⟩ :
        ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ j : ℕ, 1 ≤ j → (j : ℝ) ∉ U := by
      by_cases hx1 : x < 1
      · exact ⟨Set.Iio 1, isOpen_Iio, hx1, fun j hj hmem ↦ by
          linarith [Set.mem_Iio.1 hmem, (by exact_mod_cast hj : (1 : ℝ) ≤ j)]⟩
      · push Not at hx1; let k : ℕ := ⌊x⌋₊
        refine ⟨Set.Ioo (k : ℝ) ((k : ℝ) + 1), isOpen_Ioo,
          ⟨lt_of_le_of_ne (Nat.floor_le (by linarith)) fun h ↦
            hxS ⟨k, (Nat.one_le_floor_iff x).2 hx1, h⟩, Nat.lt_floor_add_one x⟩,
          fun j _ hmem ↦ by
            have h1 : k < j := by exact_mod_cast hmem.1
            have h2 : j < k + 1 := by exact_mod_cast hmem.2
            omega⟩
    exact ((Measure.mem_support_iff_forall x).1 hx U (hUo.mem_nhds hxU)).ne'
      (natPosMeasure_eq_zero_of_forall_posNat hp.zero_eq hUo.measurableSet hnone)
  · rintro _ ⟨j, hj, rfl⟩; rw [Measure.mem_support_iff_forall]; intro U hU
    exact (natPosMeasure_singleton p j ▸ ENNReal.ofReal_pos.2 (hp.pos hj)).trans_le
      (measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)))

theorem infinite_support_natPosMeasure {p : ℕ → ℝ} (hp : IsPosNatPMF p) :
    (natPosMeasure p).support.Infinite := by
  rw [support_natPosMeasure hp]; exact (Set.Ici_infinite (1 : ℕ)).image Nat.cast_injective.injOn
theorem integrable_natPosMeasure_iff {E : Type*} [NormedAddCommGroup E] {p : ℕ → ℝ}
    (hp : ∀ j : ℕ, 0 ≤ p j) (f : ℝ → E) :
    Integrable f (natPosMeasure p) ↔ Summable (fun j : ℕ ↦ p j * ‖f (j : ℝ)‖) := by
  rw [natPosMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _)]
theorem integral_natPosMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℕ → ℝ} (hp : ∀ j : ℕ, 0 ≤ p j) (f : ℝ → E)
    (hf : Summable fun j : ℕ ↦ p j * ‖f (j : ℝ)‖) :
    ∫ x, f x ∂natPosMeasure p = ∑' j : ℕ, p j • f (j : ℝ) := by
  rw [natPosMeasure_def, integral_sum_dirac_eq_tsum (fun _ ↦ ENNReal.ofReal_ne_top)
    (by simpa [ENNReal.toReal_ofReal (hp _)] using hf)]
  simp_rw [ENNReal.toReal_ofReal (hp _)]
theorem setIntegral_natPosMeasure_of_summable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : ℕ → ℝ} (hp : ∀ j : ℕ, 0 ≤ p j) {s : Set ℝ}
    (hs : MeasurableSet s) (f : ℝ → E) (hf : Summable fun j : ℕ ↦ p j * ‖f (j : ℝ)‖) :
    ∫ x in s, f x ∂natPosMeasure p = ∑' j : {j : ℕ // (j : ℝ) ∈ s}, p j.val • f (j.val : ℝ) := by
  classical
  have hsub : Summable fun j : ℕ ↦ p j * ‖s.indicator f (j : ℝ)‖ :=
    hf.of_nonneg_of_le (fun j ↦ mul_nonneg (hp j) (norm_nonneg _)) fun j ↦
      mul_le_mul_of_nonneg_left (by by_cases hj : (j : ℝ) ∈ s <;> simp [hj]) (hp j)
  rw [← integral_indicator hs, integral_natPosMeasure hp (s.indicator f) hsub]
  have heq : (fun j : ℕ ↦ p j • s.indicator f (j : ℝ)) =
      {j : ℕ | (j : ℝ) ∈ s}.indicator fun j ↦ p j • f (j : ℝ) := by
    ext j; by_cases hj : (j : ℝ) ∈ s <;> simp [hj]
  rw [heq]; exact (tsum_subtype {j : ℕ | (j : ℝ) ∈ s} fun j ↦ p j • f (j : ℝ)).symm
theorem setIntegral_natPosMeasure_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℕ → ℝ} (hp : ∀ j : ℕ, 0 ≤ p j) (a b : ℕ) (f : ℝ → E) :
    ∫ x in Set.Icc (a : ℝ) (b : ℝ), f x ∂natPosMeasure p =
      ∑ j ∈ Finset.Icc a b, p j • f (j : ℝ) := by
  classical
  have hind : Summable fun j : ℕ ↦ p j * ‖(Set.Icc (a : ℝ) (b : ℝ)).indicator f (j : ℝ)‖ :=
    summable_of_ne_finset_zero (s := Finset.Icc a b) fun j hj ↦ by
      simp [Set.mem_Icc, Nat.cast_le, show ¬ (a ≤ j ∧ j ≤ b) by simpa using hj]
  rw [← integral_indicator measurableSet_Icc,
    integral_natPosMeasure hp ((Set.Icc (a : ℝ) (b : ℝ)).indicator f) hind]
  simpa only [Set.indicator_apply, smul_ite, smul_zero] using
    tsum_indicator_Icc_nat a b fun j ↦ p j • f (j : ℝ)
theorem setIntegral_natPosMeasure_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℕ → ℝ} (hp : ∀ j : ℕ, 0 ≤ p j) (a : ℕ) (f : ℝ → E)
    (hf : Summable fun j : ℕ ↦ p j * ‖f (j : ℝ)‖) :
    ∫ x in Set.Ici (a : ℝ), f x ∂natPosMeasure p =
      ∑' j : {j : ℕ // a ≤ j}, p j.val • f (j.val : ℝ) := by
  rw [setIntegral_natPosMeasure_of_summable hp measurableSet_Ici f hf]
  exact Equiv.tsum_eq (Equiv.subtypeEquivRight fun j ↦ by simp only [Set.mem_Ici, Nat.cast_le])
    (fun j : {j : ℕ // a ≤ j} ↦ p j.val • f (j.val : ℝ))
theorem integrable_sq_natPosMeasure_iff {p : ℕ → ℝ} (hp : ∀ j : ℕ, 0 ≤ p j) :
    Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) (natPosMeasure p) ↔
      Summable (fun j : ℕ ↦ p j * (j : ℝ) ^ 2) := by
  rw [integrable_natPosMeasure_iff hp]; simp only [Real.norm_eq_abs, sq_abs, norm_pow]
end PosNatPMF

/-! ### 2. Conditional means, squared-error functionals, and optimal 1-mean -/
section IntervalMeansAndErrors

private lemma tsum_eq_sum_range_add_tsum_Ici {g : ℕ → ℝ} (hg : Summable g) (m : ℕ) :
    ∑' j : ℕ, g j = (∑ j ∈ Finset.range m, g j) + ∑' j : {j : ℕ // m ≤ j}, g j.val := by
  have h := hg.tsum_subtype_add_tsum_subtype_compl {j : ℕ | m ≤ j}
  have heq : ∑' j : {j : ℕ // j ∈ ({j : ℕ | m ≤ j}ᶜ : Set ℕ)}, g j.val =
      ∑ j ∈ Finset.range m, g j := (Equiv.tsum_eq (Equiv.subtypeEquivRight fun j ↦ by simp)
      (fun j : {j : ℕ // j ∈ (Finset.range m : Set ℕ)} ↦ g j.val)).trans
      (Finset.tsum_subtype' (Finset.range m) g)
  rw [heq, add_comm] at h; exact h.symm
private lemma tsum_Ici_eq_sum_Ico_add_tsum_Ici {g : ℕ → ℝ} (hg : Summable g) {a b : ℕ}
    (hab : a ≤ b) : ∑' j : {j : ℕ // a ≤ j}, g j.val =
      (∑ j ∈ Finset.Ico a b, g j) + ∑' j : {j : ℕ // b ≤ j}, g j.val := by
  have ha := tsum_eq_sum_range_add_tsum_Ici hg a; have hb := tsum_eq_sum_range_add_tsum_Ici hg b
  have := Finset.sum_range_add_sum_Ico g hab; linarith

/-- Conditional expectation `Av[a, b]` on `[a, b]`. -/
noncomputable def natIntervalAv (p : ℕ → ℝ) (a b : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc a b, p j * (j : ℝ)) / ∑ j ∈ Finset.Icc a b, p j
theorem natIntervalAv_def (p : ℕ → ℝ) (a b : ℕ) :
    natIntervalAv p a b = (∑ j ∈ Finset.Icc a b, p j * (j : ℝ)) / ∑ j ∈ Finset.Icc a b, p j := rfl
/-- Conditional expectation `Av[a, ∞)` on `[a, ∞)`. -/
noncomputable def natTailAv (p : ℕ → ℝ) (a : ℕ) : ℝ :=
  (∑' j : {j : ℕ // a ≤ j}, p j.val * (j.val : ℝ)) / ∑' j : {j : ℕ // a ≤ j}, p j.val
theorem natTailAv_def (p : ℕ → ℝ) (a : ℕ) : natTailAv p a =
    (∑' j : {j : ℕ // a ≤ j}, p j.val * (j.val : ℝ)) / ∑' j : {j : ℕ // a ≤ j}, p j.val := rfl
/-- Squared-error functional `Er[a, b]` on `[a, b]`. -/
noncomputable def natIntervalEr (p : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc a b, p j * ((j : ℝ) - natIntervalAv p a b) ^ 2
theorem natIntervalEr_def (p : ℕ → ℝ) (a b : ℕ) :
    natIntervalEr p a b = ∑ j ∈ Finset.Icc a b, p j * ((j : ℝ) - natIntervalAv p a b) ^ 2 := rfl
/-- Squared-error functional `Er[a, ∞)` on `[a, ∞)`. -/
noncomputable def natTailEr (p : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑' j : {j : ℕ // a ≤ j}, p j.val * ((j.val : ℝ) - natTailAv p a) ^ 2
theorem natTailEr_def (p : ℕ → ℝ) (a : ℕ) :
    natTailEr p a = ∑' j : {j : ℕ // a ≤ j}, p j.val * ((j.val : ℝ) - natTailAv p a) ^ 2 := rfl
theorem natIntervalAv_eq_setAverage {p : ℕ → ℝ} (hp : IsPosNatPMF p) (a b : ℕ) :
    natIntervalAv p a b = ⨍ x in Set.Icc (a : ℝ) (b : ℝ), x ∂natPosMeasure p := by
  rw [natIntervalAv_def, setAverage_eq, setIntegral_natPosMeasure_Icc hp.nonneg a b (fun x : ℝ ↦ x),
    measureReal_natPosMeasure_Icc hp.nonneg a b, smul_eq_mul, inv_mul_eq_div]; simp_rw [smul_eq_mul]
theorem natIntervalEr_eq_setIntegral {p : ℕ → ℝ} (hp : IsPosNatPMF p) (a b : ℕ) :
    natIntervalEr p a b =
      ∫ x in Set.Icc (a : ℝ) (b : ℝ), (x - natIntervalAv p a b) ^ 2 ∂natPosMeasure p := by
  rw [natIntervalEr_def,
    setIntegral_natPosMeasure_Icc hp.nonneg a b (fun x : ℝ ↦ (x - natIntervalAv p a b) ^ 2)]
  simp_rw [smul_eq_mul]
theorem natTailAv_eq_setAverage {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hs : Summable fun j : ℕ ↦ p j * (j : ℝ)) (a : ℕ) :
    natTailAv p a = ⨍ x in Set.Ici (a : ℝ), x ∂natPosMeasure p := by
  have hnorm : Summable fun j : ℕ ↦ p j * ‖(j : ℝ)‖ := by
    simpa [Real.norm_eq_abs, Nat.abs_cast] using hs
  rw [natTailAv_def, setAverage_eq, setIntegral_natPosMeasure_Ici hp.nonneg a (fun x : ℝ ↦ x) hnorm,
    measureReal_natPosMeasure_Ici hp.nonneg hp.summable a, smul_eq_mul, inv_mul_eq_div]
  simp_rw [smul_eq_mul]
private lemma summable_mul_sub_sq {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) (z : ℝ) :
    Summable fun j : ℕ ↦ p j * ((j : ℝ) - z) ^ 2 := by
  refine ((hsq.mul_left 2).add (hp.summable.mul_left (2 * z ^ 2))).of_nonneg_of_le
    (fun j ↦ mul_nonneg (hp.nonneg j) (sq_nonneg _)) fun j ↦ ?_
  have hle : ((j : ℝ) - z) ^ 2 ≤ 2 * (j : ℝ) ^ 2 + 2 * z ^ 2 := by
    nlinarith [sq_nonneg ((j : ℝ) + z)]
  nlinarith [hp.nonneg j]
theorem natTailEr_eq_setIntegral {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) (a : ℕ) :
    natTailEr p a = ∫ x in Set.Ici (a : ℝ), (x - natTailAv p a) ^ 2 ∂natPosMeasure p := by
  have hnorm : Summable fun j : ℕ ↦ p j * ‖((j : ℝ) - natTailAv p a) ^ 2‖ := by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using summable_mul_sub_sq hp hsq (natTailAv p a)
  rw [natTailEr_def, setIntegral_natPosMeasure_Ici hp.nonneg a
    (fun x : ℝ ↦ (x - natTailAv p a) ^ 2) hnorm]; simp_rw [smul_eq_mul]
theorem natTailAv_one_eq_tsum {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hs : Summable fun j : ℕ ↦ p j * (j : ℝ)) : natTailAv p 1 = ∑' j : ℕ, p j * (j : ℝ) := by
  have hnum := tsum_eq_sum_range_add_tsum_Ici hs 1
  have hden := tsum_eq_sum_range_add_tsum_Ici hp.summable 1
  simp only [Finset.range_one, Finset.sum_singleton, hp.zero_eq, zero_mul, zero_add] at hnum hden
  rw [natTailAv_def, ← hnum, ← hden, hp.tsum_eq_one, div_one]
@[grind =]
theorem natIntervalAv_self {p : ℕ → ℝ} (hp : IsPosNatPMF p) {a : ℕ} (ha : 1 ≤ a) :
    natIntervalAv p a a = (a : ℝ) := by
  rw [natIntervalAv_def, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton,
    mul_div_cancel_left₀ _ (hp.pos ha).ne']
@[simp, grind =]
theorem natIntervalEr_self (p : ℕ → ℝ) (a : ℕ) : natIntervalEr p a a = 0 := by
  by_cases hp0 : p a = 0
  · simp [natIntervalEr_def, hp0]
  · rw [natIntervalEr_def, Finset.Icc_self, Finset.sum_singleton, natIntervalAv_def,
      Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton, mul_div_cancel_left₀ _ hp0,
      sub_self, sq, mul_zero, mul_zero]
private lemma finset_Icc_succ (a : ℕ) : Finset.Icc a (a + 1) = {a, a + 1} := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
theorem natIntervalAv_pair {p : ℕ → ℝ} (hp : IsPosNatPMF p) {a : ℕ} (ha : 1 ≤ a) :
    natIntervalAv p a (a + 1) = (a : ℝ) + p (a + 1) / (p a + p (a + 1)) := by
  have hsum_pos := add_pos (hp.pos ha) (hp.pos (by omega : 1 ≤ a + 1))
  rw [natIntervalAv_def, finset_Icc_succ, Finset.sum_pair (Nat.lt_succ_self a).ne,
    Finset.sum_pair (Nat.lt_succ_self a).ne]; push_cast; field_simp [hsum_pos.ne']; ring
theorem natIntervalEr_pair {p : ℕ → ℝ} (hp : IsPosNatPMF p) {a : ℕ} (ha : 1 ≤ a) :
    natIntervalEr p a (a + 1) = p a * p (a + 1) / (p a + p (a + 1)) := by
  have hsum_pos := add_pos (hp.pos ha) (hp.pos (by omega : 1 ≤ a + 1))
  rw [natIntervalEr_def, finset_Icc_succ, Finset.sum_pair (Nat.lt_succ_self a).ne,
    natIntervalAv_pair hp ha]; push_cast; field_simp [hsum_pos.ne']; ring
theorem natIntervalAv_mem_Icc {p : ℕ → ℝ} (hp : IsPosNatPMF p) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) : (a : ℝ) ≤ natIntervalAv p a b ∧ natIntervalAv p a b ≤ (b : ℝ) := by
  have hden := hp.sum_Icc_pos ha hab; rw [natIntervalAv_def]; constructor
  · rw [le_div_iff₀ hden, Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ by
      nlinarith [hp.nonneg j, (by exact_mod_cast (Finset.mem_Icc.1 hj).1 : (a : ℝ) ≤ j)]
  · rw [div_le_iff₀ hden, Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ by
      nlinarith [hp.nonneg j, (by exact_mod_cast (Finset.mem_Icc.1 hj).2 : (j : ℝ) ≤ b)]
theorem natIntervalAv_mem_Ioo {p : ℕ → ℝ} (hp : IsPosNatPMF p) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a < b) : (a : ℝ) < natIntervalAv p a b ∧ natIntervalAv p a b < (b : ℝ) := by
  have hden := hp.sum_Icc_pos ha hab.le; have hab' : (a : ℝ) < b := by exact_mod_cast hab
  rw [natIntervalAv_def]; constructor
  · rw [lt_div_iff₀ hden, Finset.mul_sum]
    exact Finset.sum_lt_sum (fun j hj ↦ by
        nlinarith [hp.nonneg j, (by exact_mod_cast (Finset.mem_Icc.1 hj).1 : (a : ℝ) ≤ j)])
      ⟨b, Finset.mem_Icc.2 ⟨hab.le, le_rfl⟩, by nlinarith [hp.pos (ha.trans hab.le)]⟩
  · rw [div_lt_iff₀ hden, Finset.mul_sum]
    exact Finset.sum_lt_sum (fun j hj ↦ by
        nlinarith [hp.nonneg j, (by exact_mod_cast (Finset.mem_Icc.1 hj).2 : (j : ℝ) ≤ b)])
      ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab.le⟩, by nlinarith [hp.pos ha]⟩
theorem natTailAv_gt {p : ℕ → ℝ} (hp : IsPosNatPMF p) (a : ℕ)
    (hs : Summable fun j : ℕ ↦ p j * (j : ℝ)) : (a : ℝ) < natTailAv p a := by
  rw [natTailAv_def, lt_div_iff₀ (hp.tsum_Ici_pos a), ← tsum_mul_left]
  exact ((hp.summable.subtype _).mul_left (a : ℝ)).tsum_lt_tsum (i := ⟨a + 1, Nat.le_succ a⟩)
    (fun j ↦ by dsimp only; rw [mul_comm (a : ℝ)]
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast j.property) (hp.nonneg j.val))
    (by dsimp only; rw [mul_comm (a : ℝ)]
        exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self a)
          (hp.pos (Nat.succ_le_succ (Nat.zero_le a)))) (hs.subtype _)
theorem natIntervalEr_nonneg {p : ℕ → ℝ} (hp : IsPosNatPMF p) (a b : ℕ) :
    0 ≤ natIntervalEr p a b := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.nonneg j) (sq_nonneg _)
theorem natIntervalEr_pos {p : ℕ → ℝ} (hp : IsPosNatPMF p) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    0 < natIntervalEr p a b := Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp.nonneg j) (sq_nonneg _))
    ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab.le⟩,
      mul_pos (hp.pos ha) (sq_pos_iff.2 (sub_ne_zero.2 (natIntervalAv_mem_Ioo hp ha hab).1.ne))⟩

/-- Pythagorean expansion for finite integer intervals `[a, b]` around `natIntervalAv p a b`. -/
theorem sum_sq_eq_natIntervalEr_add {p : ℕ → ℝ} (hp : IsPosNatPMF p) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (y : ℝ) :
    ∑ j ∈ Finset.Icc a b, p j * ((j : ℝ) - y) ^ 2 =
      natIntervalEr p a b + (∑ j ∈ Finset.Icc a b, p j) * (natIntervalAv p a b - y) ^ 2 := by
  let μ : ℝ := natIntervalAv p a b
  have hcross : ∑ j ∈ Finset.Icc a b, p j * ((j : ℝ) - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ μ]
    dsimp only [μ, natIntervalAv]; rw [div_mul_cancel₀ _ (hp.sum_Icc_pos ha hab).ne', sub_self]
  calc ∑ j ∈ Finset.Icc a b, p j * ((j : ℝ) - y) ^ 2
      = ∑ j ∈ Finset.Icc a b, (p j * ((j : ℝ) - μ) ^ 2 +
          2 * (μ - y) * (p j * ((j : ℝ) - μ)) + p j * (μ - y) ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = natIntervalEr p a b + (∑ j ∈ Finset.Icc a b, p j) * (μ - y) ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hcross,
          natIntervalEr_def]; ring
theorem natIntervalEr_le_sum_sq {p : ℕ → ℝ} (hp : IsPosNatPMF p) {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (y : ℝ) :
    natIntervalEr p a b ≤ ∑ j ∈ Finset.Icc a b, p j * ((j : ℝ) - y) ^ 2 := by
  rw [sum_sq_eq_natIntervalEr_add hp ha hab y]
  linarith [mul_nonneg (hp.sum_Icc_pos ha hab).le (sq_nonneg (natIntervalAv p a b - y))]
theorem natIntervalEr_mono {p : ℕ → ℝ} (hp : IsPosNatPMF p) {a' a b b' : ℕ} (ha' : 1 ≤ a')
    (haa : a' ≤ a) (hab : a ≤ b) (hbb' : b ≤ b') : natIntervalEr p a b ≤ natIntervalEr p a' b' :=
  (natIntervalEr_le_sum_sq hp (ha'.trans haa) hab _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc haa hbb')
      fun j _ _ ↦ mul_nonneg (hp.nonneg j) (sq_nonneg _))
theorem natTailEr_nonneg {p : ℕ → ℝ} (hp : IsPosNatPMF p) (a : ℕ) : 0 ≤ natTailEr p a :=
  tsum_nonneg fun j ↦ mul_nonneg (hp.nonneg j.val) (sq_nonneg _)

/-- Pythagorean expansion for tail `[a, ∞)` around `natTailAv p a`. -/
theorem tsum_sq_eq_natTailEr_add {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) (a : ℕ) (y : ℝ) :
    ∑' j : {j : ℕ // a ≤ j}, p j.val * ((j.val : ℝ) - y) ^ 2 =
      natTailEr p a + (∑' j : {j : ℕ // a ≤ j}, p j.val) * (natTailAv p a - y) ^ 2 := by
  have := isProbabilityMeasure_natPosMeasure hp
  have h := setIntegral_norm_sub_sq_eq_setAverage_add (P := natPosMeasure p)
    (S := Set.Ici (a : ℝ)) measurableSet_Ici (measure_ne_top _ _)
    ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq).integrableOn y
  simp_rw [Real.norm_eq_abs, sq_abs] at h
  have hquad : Summable fun j : ℕ ↦ p j * ‖((j : ℝ) - y) ^ 2‖ := by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using summable_mul_sub_sq hp hsq y
  rw [setIntegral_natPosMeasure_Ici hp.nonneg a (fun x : ℝ ↦ (x - y) ^ 2) hquad,
    ← natTailAv_eq_setAverage hp (hp.summable_mul_natCast_of_sq hsq) a,
    ← natTailEr_eq_setIntegral hp hsq a, measureReal_natPosMeasure_Ici hp.nonneg hp.summable a] at h
  simpa only [smul_eq_mul] using h
theorem natTailEr_le_tsum_sq {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) (a : ℕ) (y : ℝ) :
    natTailEr p a ≤ ∑' j : {j : ℕ // a ≤ j}, p j.val * ((j.val : ℝ) - y) ^ 2 := by
  rw [tsum_sq_eq_natTailEr_add hp hsq a y]
  linarith [mul_nonneg (hp.tsum_Ici_pos a).le (sq_nonneg (natTailAv p a - y))]
theorem natIntervalEr_le_natTailEr {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {a' a b : ℕ} (ha' : 1 ≤ a')
    (haa : a' ≤ a) (hab : a ≤ b) : natIntervalEr p a b ≤ natTailEr p a' := by
  have hsplit := tsum_Ici_eq_sum_Ico_add_tsum_Ici (summable_mul_sub_sq hp hsq (natTailAv p a'))
    (show a' ≤ b + 1 by omega)
  have hsub : Finset.Icc a b ⊆ Finset.Ico a' (b + 1) := fun j hj ↦
    Finset.mem_Ico.2 ⟨haa.trans (Finset.mem_Icc.1 hj).1, Nat.lt_succ_of_le (Finset.mem_Icc.1 hj).2⟩
  have hle1 := natIntervalEr_le_sum_sq hp (ha'.trans haa) hab (natTailAv p a')
  have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun j _ _ ↦ mul_nonneg (hp.nonneg j) (sq_nonneg ((j : ℝ) - natTailAv p a'))
  have hle3 : 0 ≤ ∑' j : {j : ℕ // b + 1 ≤ j}, p j.val * ((j.val : ℝ) - natTailAv p a') ^ 2 :=
    tsum_nonneg fun j ↦ mul_nonneg (hp.nonneg j.val) (sq_nonneg _)
  rw [natTailEr_def p a']; linarith
theorem natTailEr_anti {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {a' a : ℕ} (haa : a' ≤ a) :
    natTailEr p a ≤ natTailEr p a' := by
  have hsplit := tsum_Ici_eq_sum_Ico_add_tsum_Ici (summable_mul_sub_sq hp hsq (natTailAv p a')) haa
  have hle1 := natTailEr_le_tsum_sq hp hsq a (natTailAv p a')
  have hle2 : 0 ≤ ∑ j ∈ Finset.Ico a' a, p j * ((j : ℝ) - natTailAv p a') ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.nonneg j) (sq_nonneg _)
  rw [natTailEr_def p a']; linarith
theorem natTailEr_pos {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {a : ℕ} (ha : 1 ≤ a) : 0 < natTailEr p a :=
  (natIntervalEr_pos hp ha (Nat.lt_succ_self a)).trans_le
    (natIntervalEr_le_natTailEr hp hsq ha le_rfl (Nat.le_succ a))
theorem integral_natPosMeasure_id {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hs : Summable fun j : ℕ ↦ p j * (j : ℝ)) : ∫ x : ℝ, x ∂natPosMeasure p = natTailAv p 1 := by
  have hnorm : Summable fun j : ℕ ↦ p j * ‖(j : ℝ)‖ := by
    simpa [Real.norm_eq_abs, Nat.abs_cast] using hs
  rw [integral_natPosMeasure hp.nonneg (fun x : ℝ ↦ x) hnorm, natTailAv_one_eq_tsum hp hs]
  simp_rw [smul_eq_mul]

/-- Unique optimal `1`-mean characterization for `natPosMeasure p`. -/
theorem isOptimalNMeans_one_natPosMeasure_iff {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {α : Finset ℝ} :
    IsOptimalNMeans 1 (natPosMeasure p) α ↔ α = {natTailAv p 1} := by
  have := isProbabilityMeasure_natPosMeasure hp
  rw [isOptimalNMeans_one_iff ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq),
    integral_natPosMeasure_id hp (hp.summable_mul_natCast_of_sq hsq)]

/-- First quantization error of `natPosMeasure p` equals `natTailEr p 1`. -/
theorem quantizationError_one_natPosMeasure {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) :
    quantizationError 1 (natPosMeasure p) = natTailEr p 1 := by
  have := isProbabilityMeasure_natPosMeasure hp
  rw [quantizationError_one_eq ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq),
    integral_natPosMeasure_id hp (hp.summable_mul_natCast_of_sq hsq)]
  have hnorm : Summable fun j : ℕ ↦ p j * ‖((j : ℝ) - natTailAv p 1) ^ 2‖ := by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using summable_mul_sub_sq hp hsq (natTailAv p 1)
  have hint : (∫ x : ℝ, ‖x - natTailAv p 1‖ ^ 2 ∂natPosMeasure p) =
      ∑' j : ℕ, p j * ((j : ℝ) - natTailAv p 1) ^ 2 := by
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [integral_natPosMeasure hp.nonneg (fun x : ℝ ↦ (x - natTailAv p 1) ^ 2) hnorm]
    simp_rw [smul_eq_mul]
  have hsplit := tsum_eq_sum_range_add_tsum_Ici (summable_mul_sub_sq hp hsq (natTailAv p 1)) 1
  simp only [Finset.range_one, Finset.sum_singleton, hp.zero_eq, zero_mul, zero_add] at hsplit
  rw [hint, hsplit, natTailEr_def]
end IntervalMeansAndErrors

/-! ### 3. One-dimensional Voronoi intervals and distortion lower bounds -/
section VoronoiIntervalsAndBounds

/-- Characterization of `voronoiRegion (Finset.univ.image a) (a i)` for `StrictMono a`. -/
theorem mem_voronoiRegion_real_fin_iff {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    (i : Fin n) {x : ℝ} :
    x ∈ voronoiRegion (Finset.univ.image a) (a i) ↔
      (∀ h : 0 < i.val, (a ⟨i.val - 1, by omega⟩ + a i) / 2 ≤ x) ∧
        (∀ h : i.val + 1 < n, x ≤ (a i + a ⟨i.val + 1, h⟩) / 2) := by
  simp only [mem_voronoiRegion_iff, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, Real.dist_eq]
  have hsq : ∀ u v : ℝ, |x - u| ≤ |x - v| ↔ (x - u) ^ 2 ≤ (x - v) ^ 2 := fun _ _ ↦ sq_le_sq.symm
  constructor
  · intro h; refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · have := (hsq _ _).1 (h ⟨i.val - 1, by omega⟩)
      have := ha (Fin.lt_def.2 (by dsimp; omega : (⟨i.val -
          1, by omega⟩ : Fin n).val < i.val)); nlinarith
    · have := (hsq _ _).1 (h ⟨i.val + 1, hi⟩)
      have := ha (Fin.lt_def.2 (by dsimp; omega : i.val < (⟨i.val + 1, hi⟩ : Fin n).val)); nlinarith
  · rintro ⟨hleft, hright⟩ j; rw [hsq]
    rcases lt_trichotomy j.val i.val with hij | hij | hij
    · have := ha.monotone (Fin.le_def.2 (by dsimp; omega : j.val ≤
        (⟨i.val - 1, by omega⟩ : Fin n).val))
      have := ha (Fin.lt_def.2 hij); have := hleft (by omega); nlinarith
    · rw [Fin.ext hij]
    · have := ha.monotone (Fin.le_def.2 (by dsimp; omega : (⟨i.val + 1, by omega⟩ : Fin n).val ≤
        j.val))
      have := ha (Fin.lt_def.2 hij); have := hright (by omega); nlinarith
theorem voronoiRegion_real_fin_zero {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a) :
    voronoiRegion (Finset.univ.image a) (a ⟨0, by omega⟩) =
      Set.Iic ((a ⟨0, by omega⟩ + a ⟨1, by omega⟩) / 2) := by
  ext x; rw [mem_voronoiRegion_real_fin_iff ha ⟨0, by omega⟩, Set.mem_Iic]
  exact ⟨fun ⟨_, h⟩ ↦ h (by simp; omega),
    fun h ↦ ⟨fun hbad ↦ (Nat.not_lt_zero _ hbad).elim, fun _ ↦ h⟩⟩
theorem voronoiRegion_real_fin_mid {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a) {i : ℕ}
    (hi0 : 0 < i) (hi1 : i + 1 < n) :
    voronoiRegion (Finset.univ.image a) (a ⟨i, by omega⟩) =
      Set.Icc ((a ⟨i - 1, by omega⟩ + a ⟨i, by omega⟩) / 2)
        ((a ⟨i, by omega⟩ + a ⟨i + 1, hi1⟩) / 2) := by
  ext x; rw [mem_voronoiRegion_real_fin_iff ha ⟨i, by omega⟩, Set.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 hi0, h2 hi1⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h1, fun _ ↦ h2⟩⟩
theorem voronoiRegion_real_fin_last {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a) :
    voronoiRegion (Finset.univ.image a) (a ⟨n - 1, by omega⟩) =
      Set.Ici ((a ⟨n - 2, by omega⟩ + a ⟨n - 1, by omega⟩) / 2) := by
  ext x; rw [mem_voronoiRegion_real_fin_iff ha ⟨n - 1, by omega⟩, Set.mem_Ici]
  have hsub : (⟨(⟨n - 1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
    Fin.ext (by simp; omega)
  exact ⟨fun ⟨h, _⟩ ↦ hsub ▸ h (by simp; omega),
    fun h ↦ ⟨fun _ ↦ hsub ▸ h, fun hbad ↦ by simp at hbad; omega⟩⟩
private lemma summable_inf'_dist_sq_natPosMeasure {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {α : Finset ℝ} (hα : α.Nonempty) :
    Summable fun j : ℕ ↦ p j * (α.inf' hα fun b ↦ dist (j : ℝ) b) ^ 2 := by
  have := isProbabilityMeasure_natPosMeasure hp
  simpa [Real.norm_of_nonneg (sq_nonneg _)] using (integrable_natPosMeasure_iff hp.nonneg _).1
    (integrable_inf'_dist_sq ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq) hα)
theorem distortionError_natPosMeasure_eq_tsum {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {α : Finset ℝ} (hα : α.Nonempty) :
    distortionError (natPosMeasure p) α =
      ∑' j : ℕ, p j * (α.inf' hα fun b ↦ dist (j : ℝ) b) ^ 2 := by
  have hnorm : Summable fun j : ℕ ↦ p j * ‖(α.inf' hα fun b ↦ dist (j : ℝ) b) ^ 2‖ := by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using summable_inf'_dist_sq_natPosMeasure hp hsq hα
  rw [distortionError_of_nonempty _ hα,
    integral_natPosMeasure hp.nonneg (fun x : ℝ ↦ (α.inf' hα fun b ↦ dist x b) ^ 2) hnorm]
  simp_rw [smul_eq_mul]
private lemma sum_natIntervalEr_le_biUnion {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    {α : Finset ℝ} (hα : α.Nonempty) {m : ℕ} {u v : Fin m → ℕ} (hu : ∀ i, 1 ≤ u i)
    (huv : ∀ i, u i ≤ v i)
    (hdisj : Pairwise fun i k : Fin m ↦ Disjoint (Finset.Icc (u i) (v i)) (Finset.Icc (u k) (v k)))
    {c : Fin m → ℝ} (hc_mem : ∀ i, c i ∈ α)
    (hsub : ∀ i, ∀ j ∈ Finset.Icc (u i) (v i), (j : ℝ) ∈ voronoiRegion α (c i)) :
    ∑ i : Fin m, natIntervalEr p (u i) (v i) ≤
      ∑ j ∈ Finset.univ.biUnion (fun i : Fin m ↦ Finset.Icc (u i) (v i)),
        p j * (α.inf' hα fun b ↦ dist (j : ℝ) b) ^ 2 := by
  rw [Finset.sum_biUnion (fun i _ k _ hik ↦ hdisj hik)]
  refine Finset.sum_le_sum fun i _ ↦ (natIntervalEr_le_sum_sq hp (hu i) (huv i) (c i)).trans_eq ?_
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← (mem_voronoiRegion_iff_dist_eq_inf' hα (hc_mem i)).1 (hsub i j hj), Real.dist_eq, sq_abs]

/-- General finite-blocks-plus-tail lower bound for `distortionError (natPosMeasure p) α`. -/
theorem sum_natIntervalEr_add_natTailEr_le_distortionError {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {α : Finset ℝ} (hα : α.Nonempty)
    {m : ℕ} {u v : Fin m → ℕ} (hu : ∀ i : Fin m, 1 ≤ u i) (huv : ∀ i : Fin m, u i ≤ v i)
    (hdisj : Pairwise fun i k : Fin m ↦ Disjoint (Finset.Icc (u i) (v i)) (Finset.Icc (u k) (v k)))
    {c : Fin m → ℝ} (hc_mem : ∀ i : Fin m, c i ∈ α)
    (hsub : ∀ i : Fin m, ∀ j ∈ Finset.Icc (u i) (v i), (j : ℝ) ∈ voronoiRegion α (c i))
    {w : ℕ} (hlt_w : ∀ i : Fin m, ∀ j ∈ Finset.Icc (u i) (v i), j < w) {d : ℝ} (hd_mem : d ∈ α)
    (hsub_tail : ∀ j : ℕ, w ≤ j → (j : ℝ) ∈ voronoiRegion α d) :
    (∑ i : Fin m, natIntervalEr p (u i) (v i)) + natTailEr p w ≤
      distortionError (natPosMeasure p) α := by
  classical
  let f : ℕ → ℝ := fun j ↦ p j * (α.inf' hα fun b ↦ dist (j : ℝ) b) ^ 2
  let S : Finset ℕ := Finset.univ.biUnion fun i : Fin m ↦ Finset.Icc (u i) (v i)
  have hS_sub : S ⊆ Finset.range w := fun j hj ↦
    let ⟨i, _, hji⟩ := Finset.mem_biUnion.1 hj; Finset.mem_range.2 (hlt_w i j hji)
  have hS_le := Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ ↦
    mul_nonneg (hp.nonneg j) (sq_nonneg (α.inf' hα fun b ↦ dist (j : ℝ) b))
  have htail_le : natTailEr p w ≤ ∑' j : {j : ℕ // w ≤ j}, f j.val := by
    refine (natTailEr_le_tsum_sq hp hsq w d).trans_eq (tsum_congr fun j ↦ ?_)
    have hd := (mem_voronoiRegion_iff_dist_eq_inf' hα hd_mem).1 (hsub_tail j.val j.property)
    dsimp only [f]; rw [← hd, Real.dist_eq, sq_abs]
  have hblocks := sum_natIntervalEr_le_biUnion hp hα hu huv hdisj hc_mem hsub
  have hsplit := tsum_eq_sum_range_add_tsum_Ici (summable_inf'_dist_sq_natPosMeasure hp hsq hα) w
  rw [distortionError_natPosMeasure_eq_tsum hp hsq hα]
  change _ ≤ ∑' j : ℕ, f j; change ∑' j : ℕ, f j = _ at hsplit; linarith

/-- Strict finite-blocks lower bound for `distortionError (natPosMeasure p) α`. -/
theorem sum_natIntervalEr_lt_distortionError {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {α : Finset ℝ} (hα : α.Nonempty)
    {m : ℕ} {u v : Fin m → ℕ} (hu : ∀ i : Fin m, 1 ≤ u i) (huv : ∀ i : Fin m, u i ≤ v i)
    (hdisj : Pairwise fun i k : Fin m ↦ Disjoint (Finset.Icc (u i) (v i)) (Finset.Icc (u k) (v k)))
    {c : Fin m → ℝ} (hc_mem : ∀ i : Fin m, c i ∈ α)
    (hsub : ∀ i : Fin m, ∀ j ∈ Finset.Icc (u i) (v i), (j : ℝ) ∈ voronoiRegion α (c i)) :
    ∑ i : Fin m, natIntervalEr p (u i) (v i) < distortionError (natPosMeasure p) α := by
  classical
  let f : ℕ → ℝ := fun j ↦ p j * (α.inf' hα fun b ↦ dist (j : ℝ) b) ^ 2
  let S : Finset ℕ := Finset.univ.biUnion fun i : Fin m ↦ Finset.Icc (u i) (v i)
  let M : ℕ := max 1 (S.sup id + 1)
  have hS_lt_M : ∀ j ∈ S, j < M := fun j hj ↦ lt_of_le_of_lt (Finset.le_sup (f := id) hj)
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 1 _))
  have hcard_lt : α.card < ((Finset.Icc M (M + α.card)).image (Nat.cast : ℕ → ℝ)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
  obtain ⟨y, hyT, hyα⟩ := Finset.not_subset.1 fun h ↦ not_lt_of_ge (Finset.card_le_card h) hcard_lt
  rcases Finset.mem_image.1 hyT with ⟨k, hkT, rfl⟩
  have hkM : M ≤ k := (Finset.mem_Icc.1 hkT).1
  have hkS : k ∉ S := fun hk ↦ not_lt_of_ge hkM (hS_lt_M k hk)
  have hk_pos : 0 < f k := mul_pos (hp.pos ((le_max_left 1 _).trans hkM))
    (sq_pos_of_pos ((Finset.lt_inf'_iff hα).2 fun b hb ↦ dist_pos.2 fun heq ↦ hyα (heq ▸ hb)))
  have hinsert_le := (summable_inf'_dist_sq_natPosMeasure hp hsq hα).sum_le_tsum (insert k S)
    fun j _ ↦ mul_nonneg (hp.nonneg j) (sq_nonneg _)
  rw [Finset.sum_insert hkS] at hinsert_le
  have hblocks := sum_natIntervalEr_le_biUnion hp hα hu huv hdisj hc_mem hsub
  rw [distortionError_natPosMeasure_eq_tsum hp hsq hα]; linarith
theorem natIntervalEr_lt_distortionError {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {α : Finset ℝ} (hα : α.Nonempty)
    {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) {a : ℝ} (ha : a ∈ α)
    (hsub : ∀ j ∈ Finset.Icc u v, (j : ℝ) ∈ voronoiRegion α a) :
    natIntervalEr p u v < distortionError (natPosMeasure p) α := by
  simpa using sum_natIntervalEr_lt_distortionError hp hsq hα (m := 1) (u := fun _ ↦ u)
    (v := fun _ ↦ v) (fun _ ↦ hu) (fun _ ↦ huv)
    (fun i k hik ↦ absurd (Fin.ext (by omega)) hik) (fun _ ↦ ha) (fun _ ↦ hsub)
theorem natIntervalEr_add_natIntervalEr_lt_distortionError {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {α : Finset ℝ} (hα : α.Nonempty)
    {u₁ v₁ u₂ v₂ : ℕ} (hu₁ : 1 ≤ u₁) (huv₁ : u₁ ≤ v₁) (hu₂ : 1 ≤ u₂) (huv₂ : u₂ ≤ v₂)
    (hdisj : Disjoint (Finset.Icc u₁ v₁) (Finset.Icc u₂ v₂)) {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ α)
    (ha₂ : a₂ ∈ α) (hsub₁ : ∀ j ∈ Finset.Icc u₁ v₁, (j : ℝ) ∈ voronoiRegion α a₁)
    (hsub₂ : ∀ j ∈ Finset.Icc u₂ v₂, (j : ℝ) ∈ voronoiRegion α a₂) :
    natIntervalEr p u₁ v₁ + natIntervalEr p u₂ v₂ < distortionError (natPosMeasure p) α := by
  simpa [Fin.sum_univ_two] using sum_natIntervalEr_lt_distortionError hp hsq hα (m := 2)
    (u := ![u₁, u₂]) (v := ![v₁, v₂]) (c := ![a₁, a₂])
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
    (fun i k hik ↦ by fin_cases i <;> fin_cases k
                      · exact absurd rfl hik
                      · exact hdisj
                      · exact hdisj.symm
                      · exact absurd rfl hik)
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
theorem natTailEr_le_distortionError {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {α : Finset ℝ} (hα : α.Nonempty)
    {w : ℕ} {d : ℝ} (hd : d ∈ α) (hsub : ∀ j : ℕ, w ≤ j → (j : ℝ) ∈ voronoiRegion α d) :
    natTailEr p w ≤ distortionError (natPosMeasure p) α := by
  simpa using sum_natIntervalEr_add_natTailEr_le_distortionError hp hsq hα (m := 0)
    (u := Fin.elim0) (v := Fin.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    (c := Fin.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) (w := w) (fun i ↦ i.elim0) hd hsub
theorem natIntervalEr_add_natTailEr_le_distortionError {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {α : Finset ℝ} (hα : α.Nonempty)
    {u v w : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hvw : v < w) {a d : ℝ} (ha : a ∈ α) (hd : d ∈ α)
    (hsub : ∀ j ∈ Finset.Icc u v, (j : ℝ) ∈ voronoiRegion α a)
    (hsub_tail : ∀ j : ℕ, w ≤ j → (j : ℝ) ∈ voronoiRegion α d) :
    natIntervalEr p u v + natTailEr p w ≤ distortionError (natPosMeasure p) α := by
  simpa using sum_natIntervalEr_add_natTailEr_le_distortionError hp hsq hα (m := 1)
    (u := fun _ ↦ u) (v := fun _ ↦ v) (fun _ ↦ hu) (fun _ ↦ huv)
    (fun i k hik ↦ absurd (Fin.ext (by omega)) hik) (fun _ ↦ ha) (fun _ ↦ hsub)
    (w := w) (fun _ j hj ↦ lt_of_le_of_lt (Finset.mem_Icc.1 hj).2 hvw) hd hsub_tail
end VoronoiIntervalsAndBounds

/-! ### 4. Contiguous integer cut-point theorem -/
section CutPoints

/-- Codebook points `natIntervalAv p (c i) (c (i + 1) - 1)` / `natTailAv p (c (n - 1))`. -/
noncomputable def natCutpointMeans (p : ℕ → ℝ) (n : ℕ) (c : Fin n → ℕ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then natIntervalAv p (c i) (c ⟨i.val + 1, h⟩ - 1) else natTailAv p (c i)
theorem natCutpointMeans_def (p : ℕ → ℝ) (n : ℕ) (c : Fin n → ℕ) (i : Fin n) :
    natCutpointMeans p n c i =
      if h : i.val + 1 < n then natIntervalAv p (c i) (c ⟨i.val +
          1, h⟩ - 1) else natTailAv p (c i) :=
  rfl
theorem natCutpointMeans_of_lt {p : ℕ → ℝ} {n : ℕ} (c : Fin n →
    ℕ) {i : Fin n} (hi : i.val + 1 < n) :
    natCutpointMeans p n c i = natIntervalAv p (c i) (c ⟨i.val + 1, hi⟩ - 1) := by
  simp [natCutpointMeans_def, hi]
theorem natCutpointMeans_last {p : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℕ) :
    natCutpointMeans p n c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      natTailAv p (c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  have hnot : ¬ ((n - 1) + 1 < n) := by omega
  simp [natCutpointMeans_def, hnot]

/-- Total block-plus-tail squared-error functional associated with `c : Fin n → ℕ`. -/
noncomputable def natCutpointError (p : ℕ → ℝ) (n : ℕ) (c : Fin n → ℕ) : ℝ :=
  (∑ i : Fin (n - 1), natIntervalEr p (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩ - 1)) +
    if hn : 1 ≤ n then natTailEr p (c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) else 0
theorem natCutpointError_def (p : ℕ → ℝ) (n : ℕ) (c : Fin n → ℕ) :
    natCutpointError p n c =
      (∑ i : Fin (n - 1), natIntervalEr p (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩ - 1)) +
        if hn : 1 ≤ n then natTailEr p (c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) else 0 := rfl
theorem natCutpointError_eq {p : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℕ) :
    natCutpointError p n c =
      (∑ i : Fin (n - 1), natIntervalEr p (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩ - 1)) +
        natTailEr p (c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by simp [natCutpointError_def, hn]
theorem strictMono_natCutpointMeans {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hs : Summable fun j : ℕ ↦ p j * (j : ℝ)) {n : ℕ} {c : Fin n → ℕ}
    (hc1 : ∀ i : Fin n, 1 ≤ c i) (hc : StrictMono c) : StrictMono (natCutpointMeans p n c) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun i ↦ i.elim0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine Fin.strictMono_iff_lt_succ.2 fun k ↦ ?_
  have hck : c k.castSucc < c k.succ := hc Fin.castSucc_lt_succ
  have hle_left : natCutpointMeans p (m + 1) c k.castSucc ≤ ((c k.succ - 1 : ℕ) : ℝ) := by
    rw [natCutpointMeans_of_lt c (by simp : k.castSucc.val + 1 < m + 1),
      show (⟨k.castSucc.val + 1, by simp⟩ : Fin (m + 1)) = k.succ from Fin.ext (by simp)]
    exact (natIntervalAv_mem_Icc hp (hc1 k.castSucc) (Nat.le_sub_one_of_lt hck)).2
  have hlt_cut : ((c k.succ - 1 : ℕ) : ℝ) < (c k.succ : ℝ) := by
    have h1 : 1 < c k.succ := lt_of_le_of_lt (hc1 k.castSucc) hck
    exact_mod_cast (show c k.succ - 1 < c k.succ by omega)
  have hle_right : (c k.succ : ℝ) ≤ natCutpointMeans p (m + 1) c k.succ := by
    by_cases hk2 : k.val + 1 + 1 < m + 1
    · rw [natCutpointMeans_of_lt c hk2]
      exact (natIntervalAv_mem_Icc hp (hc1 k.succ) (Nat.le_sub_one_of_lt
        (hc (show k.succ < ⟨k.succ.val + 1, hk2⟩ from Fin.lt_def.2 (by simp))))).1
    · have hnot : ¬ (k.succ.val + 1 < m + 1) := by simpa using hk2
      rw [natCutpointMeans_def]; simp only [hnot, ↓reduceDIte]
      exact (natTailAv_gt hp (c k.succ) hs).le
  exact lt_of_le_of_lt hle_left (lt_of_lt_of_le hlt_cut hle_right)
private lemma sum_Ico_cutpoints {n : ℕ} (c : Fin n → ℕ) (hc : StrictMono c) (g : ℕ → ℝ) :
    ∀ k : ℕ, ∀ hk : k < n,
      (∑ i : Fin k, ∑ j ∈ Finset.Ico (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩), g j) =
        ∑ j ∈ Finset.Ico (c ⟨0, by omega⟩) (c ⟨k, hk⟩), g j := by intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hk1; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      exact Finset.sum_Ico_consecutive g (hc.monotone (Fin.le_def.2 (Nat.zero_le k)))
        (hc.monotone (Fin.le_def.2 (Nat.le_succ k)))
private lemma tsum_nat_cutpoint_split {g : ℕ → ℝ} (hg : Summable g) (hg0 : g 0 = 0)
    {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ} (hc0 : c ⟨0, hn⟩ = 1) (hc : StrictMono c) :
    ∑' j : ℕ, g j = (∑ i : Fin (n - 1),
        ∑ j ∈ Finset.Icc (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩ - 1), g j) +
      ∑' j : {j : ℕ // c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ j}, g j.val := by
  have h1 := tsum_eq_sum_range_add_tsum_Ici hg 1
  simp only [Finset.range_one, Finset.sum_singleton, hg0, zero_add] at h1
  rw [h1]; conv_lhs => rw [← hc0]
  rw [tsum_Ici_eq_sum_Ico_add_tsum_Ici hg (hc.monotone (Fin.le_def.2 (Nat.zero_le _))),
    ← sum_Ico_cutpoints c hc g (n - 1) (Nat.sub_lt hn zero_lt_one)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt := hc (Fin.lt_def.2 (by dsimp; omega :
    (⟨i.val, by omega⟩ : Fin n).val < (⟨i.val + 1, by omega⟩ : Fin n).val))
  rw [show Finset.Ico (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩) =
      Finset.Icc (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩ - 1) by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]

/-- Universal cut-point upper bound: for `1 = c₀ < c₁ < ... < c_{n-1}`, the distortion error of
`natCutpointMeans p n c` is at most `natCutpointError p n c`. -/
theorem distortionError_natCutpointMeans_le {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ}
    (hc0 : c ⟨0, hn⟩ = 1) (hc : StrictMono c) :
    distortionError (natPosMeasure p) (Finset.univ.image (natCutpointMeans p n c)) ≤
      natCutpointError p n c := by
  let b : Fin n → ℝ := natCutpointMeans p n c; let α : Finset ℝ := Finset.univ.image b
  have hα : α.Nonempty := ⟨b ⟨0, hn⟩, Finset.mem_image_of_mem b (Finset.mem_univ _)⟩
  let g : ℕ → ℝ := fun j ↦ p j * (α.inf' hα fun y ↦ dist (j : ℝ) y) ^ 2
  have hg_sum := summable_inf'_dist_sq_natPosMeasure hp hsq hα
  have hle_pt : ∀ (i : Fin n) (j : ℕ), g j ≤ p j * ((j : ℝ) - b i) ^ 2 := fun i j ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg j)
    have hinf := Finset.inf'_le (fun y ↦ dist (j : ℝ) y)
      (Finset.mem_image_of_mem b (Finset.mem_univ i))
    have hnonneg : 0 ≤ α.inf' hα fun y ↦ dist (j : ℝ) y := Finset.le_inf' hα _ fun _ _ ↦ dist_nonneg
    simpa [Real.dist_eq, sq_abs] using sq_le_sq' (by linarith) hinf
  rw [distortionError_natPosMeasure_eq_tsum hp hsq hα,
    tsum_nat_cutpoint_split hg_sum (by simp [hp.zero_eq]) hn hc0 hc, natCutpointError_eq hn]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
  · rw [natIntervalEr_def, ← natCutpointMeans_of_lt c (by omega : i.val + 1 < n)]
    exact Finset.sum_le_sum fun j _ ↦ hle_pt ⟨i.val, by omega⟩ j
  · rw [natTailEr_def, ← natCutpointMeans_last hn c]
    exact (hg_sum.subtype _).tsum_le_tsum (fun j ↦ hle_pt ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j.val)
      ((summable_mul_sub_sq hp hsq _).subtype _)
theorem quantizationError_le_natCutpointError {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ}
    (hc0 : c ⟨0, hn⟩ = 1) (hc : StrictMono c) :
    quantizationError n (natPosMeasure p) ≤ natCutpointError p n c :=
  (quantizationError_le_distortionError
    ⟨natCutpointMeans p n c ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    ((Finset.card_image_le).trans (by simp))).trans
    (distortionError_natCutpointMeans_le hp hsq hn hc0 hc)

/-- Converse midpoint-separation identity: if midpoints separate adjacent blocks, then
`distortionError` equals `natCutpointError`. -/
theorem distortionError_natCutpointMeans_eq {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℕ}
    (hc0 : c ⟨0, hn⟩ = 1) (hc : StrictMono c)
    (hsep : ∀ (i : Fin n) (hi : i.val + 1 < n),
      ((c ⟨i.val + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans p n c i + natCutpointMeans p n c ⟨i.val + 1, hi⟩) / 2 ∧
      (natCutpointMeans p n c i + natCutpointMeans p n c ⟨i.val + 1, hi⟩) / 2 ≤
        (c ⟨i.val + 1, hi⟩ : ℝ)) :
    distortionError (natPosMeasure p) (Finset.univ.image (natCutpointMeans p n c)) =
      natCutpointError p n c := by
  let b : Fin n → ℝ := natCutpointMeans p n c; let α : Finset ℝ := Finset.univ.image b
  have hc1 : ∀ i : Fin n, 1 ≤ c i := fun i ↦ hc0 ▸ hc.monotone (Fin.le_def.2 (by dsimp; omega))
  have hb_mono := strictMono_natCutpointMeans hp (hp.summable_mul_natCast_of_sq hsq) hc1 hc
  have hα : α.Nonempty := ⟨b ⟨0, hn⟩, Finset.mem_image_of_mem b (Finset.mem_univ _)⟩
  let u : Fin (n - 1) → ℕ := fun i ↦ c ⟨i.val, by omega⟩
  let v : Fin (n - 1) → ℕ := fun i ↦ c ⟨i.val + 1, by omega⟩ - 1
  have hmem_block : ∀ i : Fin (n - 1), ∀ j ∈ Finset.Icc (u i) (v i),
      (j : ℝ) ∈ voronoiRegion α (b ⟨i.val, by omega⟩) := fun i j hj ↦ by
    rw [mem_voronoiRegion_real_fin_iff hb_mono ⟨i.val, by omega⟩]; refine ⟨fun hi0 ↦ ?_, fun _ ↦ ?_⟩
    · have hsep_prev := (hsep ⟨i.val - 1, by simp at hi0 ⊢; omega⟩ (by simp at hi0 ⊢; omega)).2
      rw [show (⟨i.val - 1 + 1, by simp at hi0 ⊢; omega⟩ : Fin n) = ⟨i.val, by omega⟩ from by
        ext; simp at hi0 ⊢; omega] at hsep_prev
      exact hsep_prev.trans (by exact_mod_cast (Finset.mem_Icc.1 hj).1)
    · exact (by exact_mod_cast (Finset.mem_Icc.1 hj).2 : (j : ℝ) ≤ _).trans
        (hsep ⟨i.val, by omega⟩ (by simp; omega)).1
  have hmem_tail : ∀ j : ℕ, c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ j →
      (j : ℝ) ∈ voronoiRegion α (b ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := fun j hj ↦ by
    rw [mem_voronoiRegion_real_fin_iff hb_mono ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
    refine ⟨fun hn0 ↦ ?_, fun hbad ↦ by simp at hbad; omega⟩
    have hsep_last := (hsep ⟨n - 1 - 1, by simp at hn0 ⊢; omega⟩ (by simp at hn0 ⊢; omega)).2
    rw [show (⟨n - 1 - 1 + 1, by simp at hn0 ⊢; omega⟩ : Fin n) =
        ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ from by ext; simp at hn0 ⊢; omega] at hsep_last
    exact hsep_last.trans (by exact_mod_cast hj)
  have hdisj : Pairwise fun i k : Fin (n - 1) ↦ Disjoint (Finset.Icc (u i) (v i))
      (Finset.Icc (u k) (v k)) := by
    have hlt_disj : ∀ {i k : Fin (n - 1)}, i < k →
        Disjoint (Finset.Icc (u i) (v i)) (Finset.Icc (u k) (v k)) := fun {i k} hik ↦ by
      rw [Finset.disjoint_left]; intro j hji hjk; have hpos := hc1 ⟨i.val + 1, by omega⟩
      have hle := hc.monotone (Fin.le_def.2 (by dsimp; omega :
        (⟨i.val + 1, by omega⟩ : Fin n).val ≤ (⟨k.val, by omega⟩ : Fin n).val))
      have h1 := (Finset.mem_Icc.1 hji).2; have h2 := (Finset.mem_Icc.1 hjk).1
      dsimp only [u, v] at h1 h2; omega
    intro i k hik
    exact (lt_or_gt_of_ne hik).elim hlt_disj fun h ↦ (hlt_disj h).symm
  have hge : natCutpointError p n c ≤ distortionError (natPosMeasure p) α := by
    rw [natCutpointError_eq hn]
    exact sum_natIntervalEr_add_natTailEr_le_distortionError hp hsq hα (u := u) (v := v)
      (fun i ↦ hc1 ⟨i.val, by omega⟩)
      (fun i ↦ Nat.le_sub_one_of_lt (hc (Fin.lt_def.2 (by dsimp; omega))))
      hdisj (fun i ↦ Finset.mem_image_of_mem b (Finset.mem_univ ⟨i.val, by omega⟩)) hmem_block
      (fun i j hj ↦ by
        have h1 := hc.monotone (Fin.le_def.2 (by dsimp; omega :
          (⟨i.val + 1, by omega⟩ : Fin n).val ≤ (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).val))
        have h2 := hc (Fin.lt_def.2 (by dsimp; omega :
          (⟨i.val, by omega⟩ : Fin n).val < (⟨i.val + 1, by omega⟩ : Fin n).val))
        have h3 := hc1 ⟨i.val, by omega⟩; have h4 :=
            (Finset.mem_Icc.1 hj).2; dsimp only [u, v] at h4
        exact lt_of_le_of_lt h4
          (lt_of_lt_of_le (Nat.sub_lt (lt_trans zero_lt_one (h3.trans_lt h2)) zero_lt_one) h1))
      (Finset.mem_image_of_mem b (Finset.mem_univ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) hmem_tail
  exact le_antisymm (distortionError_natCutpointMeans_le hp hsq hn hc0 hc) hge
private lemma real_voronoiRegion_measure_pos {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) P) (hsupp : P.support.Infinite) {n : ℕ}
    {α : Finset ℝ} (hopt : IsOptimalNMeans n P α) {a : ℝ} (ha : a ∈ α) :
    0 < P (voronoiRegion α a) := by
  have hcard := hopt.card_eq_of_infinite_support hP hsupp
  rcases Nat.eq_or_lt_of_le (hopt.nonempty.card_pos.trans_eq hcard) with hn1 | _
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 (hcard.trans hn1.symm)
    rw [Finset.mem_singleton.1 ha, voronoiRegion_singleton, measure_univ]; exact zero_lt_one
  · by_contra hle; have hzero : P (voronoiRegion α a) = 0 := le_antisymm (not_lt.1 hle) bot_le
    let β : Finset ℝ := α.erase a
    have hβ : β.Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha, hcard]; omega)
    have hae : (fun x : ℝ ↦ (β.inf' hβ fun c ↦ dist x c) ^ 2) =ᵐ[P]
        fun x : ℝ ↦ (α.inf' hopt.nonempty fun c ↦ dist x c) ^ 2 := by
      refine ae_iff.2 (measure_mono_null (fun x hx ↦ ?_) hzero); by_contra hnot
      obtain ⟨c, hcα, hceq⟩ := Finset.exists_mem_eq_inf' hopt.nonempty (fun b ↦ dist x b)
      have hne : c ≠ a := by
        rintro rfl; exact hnot ((mem_voronoiRegion_iff_dist_eq_inf' hopt.nonempty ha).2 hceq.symm)
      have hle1 : α.inf' hopt.nonempty (fun b ↦ dist x b) ≤ β.inf' hβ (fun b ↦ dist x b) :=
        Finset.le_inf' hβ _ fun b hb ↦
          Finset.inf'_le (fun y ↦ dist x y) (Finset.erase_subset _ _ hb)
      have hle2 : β.inf' hβ (fun b ↦ dist x b) ≤ α.inf' hopt.nonempty (fun b ↦ dist x b) :=
        (Finset.inf'_le (fun b ↦ dist x b) (Finset.mem_erase.2 ⟨hne, hcα⟩)).trans_eq hceq.symm
      exact hx (congrArg (· ^ 2) (le_antisymm hle2 hle1))
    have hdist_eq : distortionError P β = distortionError P α := by
      rw [distortionError_of_nonempty P hβ, distortionError_of_nonempty P hopt.nonempty]
      exact integral_congr_ae hae
    have hβ_opt : IsOptimalNMeans n P β :=
      isOptimalNMeans_iff_distortionError_eq_quantizationError.2
        ⟨hβ, by rw [Finset.card_erase_of_mem ha, hcard]; omega,
          hdist_eq.trans hopt.distortionError_eq_quantizationError⟩
    have hcard' := hβ_opt.card_eq_of_infinite_support hP hsupp
    rw [Finset.card_erase_of_mem ha, hcard] at hcard'; omega
private lemma real_voronoi_fin_partition_integral_sub_eq_zero {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) P) {n : ℕ}
    {α : Finset ℝ} (hopt : IsOptimalNMeans n P α) {a : Fin n → ℝ}
    (hα : Finset.univ.image a = α) {C : Fin n → Set ℝ} (hmeas : ∀ k, MeasurableSet (C k))
    (hsub : ∀ k, C k ⊆ voronoiRegion α (a k)) (hdisj : Pairwise (Disjoint on C))
    (hcov : (⋃ k : Fin n, C k) = Set.univ) (i : Fin n) :
    ∫ x in C i, (x - a i) ∂P = 0 := by
  have hα_ne := hopt.nonempty
  have hsum_iUnion : ∀ f : ℝ → ℝ, Integrable f P → ∫ x, f x ∂P = ∑ k : Fin n, ∫ x in C k, f x ∂P :=
    fun f hf ↦ by
      rw [← setIntegral_univ]; conv_lhs => rw [← hcov]
      exact integral_iUnion_fintype hmeas hdisj fun _ ↦ hf.integrableOn
  have hsub_sq : ∀ z : ℝ, Integrable (fun x : ℝ ↦ (x - z) ^ 2) P := fun z ↦
    ((hP.const_mul 2).add (integrable_const (2 * z ^ 2))).mono'
      (((continuous_id.sub continuous_const).pow 2).measurable.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (x + z)])
  have hα_sum : distortionError P α = ∑ k : Fin n, ∫ x in C k, (x - a k) ^ 2 ∂P := by
    rw [distortionError_of_nonempty P hα_ne, hsum_iUnion _ (integrable_inf'_dist_sq hP hα_ne)]
    refine Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun (hmeas k) fun x hx ↦ ?_
    have hak : a k ∈ α := hα ▸ Finset.mem_image_of_mem a (Finset.mem_univ k)
    rw [← (mem_voronoiRegion_iff_dist_eq_inf' hα_ne hak).1 (hsub k hx), Real.dist_eq, sq_abs]
  have hmin : ∀ y : ℝ, ∫ x in C i, (x - a i) ^ 2 ∂P ≤ ∫ x in C i, (x - y) ^ 2 ∂P := fun y ↦ by
    let a' : Fin n → ℝ := Function.update a i y; let γ : Finset ℝ := Finset.univ.image a'
    have hγ : γ.Nonempty := ⟨a' i, Finset.mem_image_of_mem a' (Finset.mem_univ i)⟩
    have hint_γ := integrable_inf'_dist_sq hP hγ
    have hγ_le : distortionError P γ ≤ ∑ k : Fin n, ∫ x in C k, (x - a' k) ^ 2 ∂P := by
      rw [distortionError_of_nonempty P hγ, hsum_iUnion _ hint_γ]
      refine Finset.sum_le_sum fun k _ ↦
        setIntegral_mono_on hint_γ.integrableOn (hsub_sq _).integrableOn (hmeas k) fun x _ ↦ ?_
      have hinf :=
        Finset.inf'_le (fun b ↦ dist x b) (Finset.mem_image_of_mem a' (Finset.mem_univ k))
      have hnonneg : 0 ≤ γ.inf' hγ fun b ↦ dist x b := Finset.le_inf' hγ _ fun _ _ ↦ dist_nonneg
      simpa [Real.dist_eq, sq_abs] using sq_le_sq' (by linarith) hinf
    have hle_opt :=
      (hopt.distortionError_le hγ ((Finset.card_image_le).trans (by simp))).trans hγ_le
    rw [hα_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hle_opt
    have hrest : (∑ k ∈ Finset.univ.erase i, ∫ x in C k, (x - a k) ^ 2 ∂P) =
        ∑ k ∈ Finset.univ.erase i, ∫ x in C k, (x - a' k) ^ 2 ∂P :=
      Finset.sum_congr rfl fun k hk ↦ by simp [a', Function.update_of_ne (Finset.mem_erase.1 hk).1]
    simp only [a', Function.update_self] at hle_opt; linarith
  by_cases hCi : P (C i) = 0
  · exact setIntegral_measure_zero (f := fun x : ℝ ↦ x - a i) hCi
  · have hCi_pos := ENNReal.toReal_pos hCi (measure_ne_top P _)
    have hpy := setIntegral_norm_sub_sq_eq_setAverage_add (hmeas i) (measure_ne_top P _)
      hP.integrableOn (a i)
    simp_rw [Real.norm_eq_abs, sq_abs] at hpy; have hle := hmin (⨍ z in C i, z ∂P)
    have hsq_le : P.real (C i) * ((⨍ z in C i, z ∂P) - a i) ^ 2 ≤ 0 := by linarith
    have hmu_eq : (⨍ z in C i, z ∂P) = a i := sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm
      (nonpos_of_mul_nonpos_right hsq_le hCi_pos) (sq_nonneg _)))
    simpa [hmu_eq] using setAverage_sub_setAverage (μ := P) (measure_ne_top P (C i)) (id : ℝ → ℝ)
private noncomputable def disjointVoronoi {n : ℕ} (a : Fin n → ℝ) (σ : Fin n ≃ Fin n)
    (k : Fin n) : Set ℝ := voronoiRegion (Finset.univ.image a) (a k) \
    ⋃ (j : Fin n) (_ : σ j < σ k), voronoiRegion (Finset.univ.image a) (a j)
private lemma disjointVoronoi_measurableSet {n : ℕ} (a : Fin n → ℝ) (σ : Fin n ≃ Fin n)
    (k : Fin n) : MeasurableSet (disjointVoronoi a σ k) := (measurableSet_voronoiRegion _ _).diff
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_voronoiRegion _ _)
private lemma disjointVoronoi_pairwiseDisjoint {n : ℕ} (a : Fin n → ℝ) (σ : Fin n ≃ Fin n) :
    Pairwise (Disjoint on disjointVoronoi a σ) := by
  have hstep : ∀ u v : Fin n, σ u < σ v →
      Disjoint (disjointVoronoi a σ u) (disjointVoronoi a σ v) := fun u v huv ↦
    Set.disjoint_left.2 fun _ hxu hxv ↦ hxv.2 (Set.mem_iUnion₂.2 ⟨u, huv, hxu.1⟩)
  exact fun k₁ k₂ hne ↦
    (lt_or_gt_of_ne (σ.injective.ne hne)).elim (hstep k₁ k₂) fun h ↦ (hstep k₂ k₁ h).symm
private lemma disjointVoronoi_iUnion {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (σ : Fin n ≃ Fin n) :
    (⋃ k : Fin n, disjointVoronoi a σ k) = Set.univ := by
  classical
  refine Set.eq_univ_iff_forall.2 fun x ↦ Set.mem_iUnion.2 ?_
  have hx : x ∈ ⋃ b ∈ Finset.univ.image a, voronoiRegion (Finset.univ.image a) b := by
    rw [biUnion_voronoiRegion (α := Finset.univ.image a)
      ⟨a ⟨0, hn⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩]; trivial
  rcases Set.mem_iUnion₂.1 hx with ⟨_, hb, hxb⟩; rcases Finset.mem_image.1 hb with ⟨k₀, _, rfl⟩
  let S : Finset (Fin n) :=
    Finset.univ.filter fun r ↦ x ∈ voronoiRegion (Finset.univ.image a) (a (σ.symm r))
  have hk₀_mem : x ∈ voronoiRegion (Finset.univ.image a) (a (σ.symm (σ k₀))) := by
    rwa [σ.symm_apply_apply]
  have hS : S.Nonempty := ⟨σ k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₀_mem⟩⟩
  refine ⟨σ.symm (S.min' hS), (Finset.mem_filter.1 (Finset.min'_mem S hS)).2, ?_⟩
  simp only [Set.mem_iUnion, not_exists]; intro j hj hxj
  have hj_mem : x ∈ voronoiRegion (Finset.univ.image a) (a (σ.symm (σ j))) := by
    rwa [σ.symm_apply_apply]
  rw [σ.apply_symm_apply] at hj
  exact not_lt_of_ge (Finset.min'_le S (σ j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_mem⟩)) hj
private lemma real_voronoi_1d_cvt {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) P) (hsupp : P.support.Infinite) {n : ℕ} (hn : 1 ≤ n)
    {α : Finset ℝ} (hopt : IsOptimalNMeans n P α) {a : Fin n → ℝ} (ha : StrictMono a)
    (hα : Finset.univ.image a = α) :
    (∀ i : Fin n, 0 < P (voronoiRegion α (a i)) ∧ a i = ⨍ x in voronoiRegion α (a i), x ∂P) ∧
    (∀ (i : Fin n) (hi : i.val + 1 < n), P {(a i + a ⟨i.val + 1, hi⟩) / 2} = 0) := by
  have hpart_int : ∀ (σ : Fin n ≃ Fin n) (i : Fin n),
      ∫ x in disjointVoronoi a σ i, (x - a i) ∂P = 0 := fun σ i ↦
    real_voronoi_fin_partition_integral_sub_eq_zero hP hopt hα (disjointVoronoi_measurableSet a σ)
      (fun _ ↦ hα ▸ Set.sdiff_subset) (disjointVoronoi_pairwiseDisjoint a σ)
      (disjointVoronoi_iUnion hn a σ) i
  have hfull_int : ∀ i : Fin n, ∫ x in voronoiRegion α (a i), (x - a i) ∂P = 0 := fun i ↦ by
    classical
    let σ₁ := Equiv.swap (⟨0, hn⟩ : Fin n) i
    have hd : disjointVoronoi a σ₁ i = voronoiRegion α (a i) := by
      ext x; simp [disjointVoronoi, σ₁, Fin.lt_def, hα]
    simpa [hd] using hpart_int σ₁ i
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hpos := real_voronoiRegion_measure_pos hP hsupp hopt
      (hα ▸ Finset.mem_image_of_mem a (Finset.mem_univ i))
    have hpos_real := ENNReal.toReal_pos hpos.ne' (measure_ne_top P _); have hint := hfull_int i
    have hid : IntegrableOn (fun x : ℝ ↦ x) (voronoiRegion α (a i)) P :=
      (integrable_id_of_integrable_norm_sq hP).integrableOn
    rw [integral_sub hid (integrable_const (a i)).integrableOn, setIntegral_const,
      smul_eq_mul] at hint
    rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
    exact ⟨hpos, eq_div_of_mul_eq hpos_real.ne' (by rw [mul_comm]; linarith)⟩
  · let i' : Fin n := ⟨i.val + 1, hi⟩; let m : ℝ := (a i + a i') / 2
    have hlt_ii' : i < i' := Fin.lt_def.2 (Nat.lt_succ_self i.val)
    have hm_mem_i' : m ∈ voronoiRegion (Finset.univ.image a) (a i') := by
      rw [mem_voronoiRegion_real_fin_iff ha i']; refine ⟨fun _ ↦ ?_, fun hi2 ↦ ?_⟩
      · rw [show (⟨i'.val - 1, by omega⟩ : Fin n) = i from Fin.ext rfl]
      · have := ha (Fin.lt_def.2 (show i.val < (⟨i'.val +
          1, hi2⟩ : Fin n).val by dsimp [i']; omega))
        dsimp [m]; linarith
    have hm_mem_i : m ∈ voronoiRegion (Finset.univ.image a) (a i) := by
      rw [mem_voronoiRegion_real_fin_iff ha i]; exact ⟨fun hi0 ↦ by
        have h1 := ha (show (⟨i.val - 1, by omega⟩ : Fin n) < i from Fin.lt_def.2 (by simp; omega))
        have h2 := ha hlt_ii'; dsimp [m]; linarith, fun _ ↦ le_rfl⟩
    have hd : disjointVoronoi a (Equiv.refl (Fin n)) i' = voronoiRegion α (a i') \ {m} := by
      ext x; simp only [disjointVoronoi, Equiv.refl_apply, Set.mem_sdiff, Set.mem_iUnion,
        not_exists, Set.mem_singleton_iff, ← hα]
      refine ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, fun hxm ↦ hx2 i hlt_ii' (hxm ▸ hm_mem_i)⟩,
        fun ⟨hx1, hxm⟩ ↦ ⟨hx1, fun j hji' hxj ↦ ?_⟩⟩
      have hji'_val : j.val < i.val + 1 := hji'; have hm_le : m ≤ x := by
        have hL := ((mem_voronoiRegion_real_fin_iff ha i').1 hx1).1 (by dsimp [i']; omega)
        rwa [show (⟨i'.val - 1, by omega⟩ : Fin n) = i from Fin.ext rfl] at hL
      have hx_le := ((mem_voronoiRegion_real_fin_iff ha j).1 hxj).2 (by omega)
      have hj_le1 := ha.monotone (Fin.le_def.2 (show j.val ≤ i.val by omega))
      have hj_le2 := ha.monotone (Fin.le_def.2
        (show (⟨j.val + 1, by omega⟩ : Fin n).val ≤ i'.val by dsimp [i']; omega))
      exact hxm (by dsimp [m] at *; linarith)
    have hint_diff : ∫ x in voronoiRegion α (a i') \ {m}, (x - a i') ∂P = 0 := by
      simpa [hd] using hpart_int (Equiv.refl _) i'
    have hunion : voronoiRegion α (a i') = (voronoiRegion α (a i') \ {m}) ∪ {m} := by
      ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by by_cases hx : x = m <;> tauto,
        fun h ↦ h.elim And.left fun hx ↦ hx ▸ hα ▸ hm_mem_i'⟩
    have hint_sub : ∀ S : Set ℝ, IntegrableOn (fun x : ℝ ↦ x - a i') S P := fun S ↦
      ((integrable_id_of_integrable_norm_sq hP).sub (integrable_const (a i'))).integrableOn
    have hadd := setIntegral_union (μ := P)
      (disjoint_sdiff_self_left : Disjoint (voronoiRegion α (a i') \ {m}) {m})
      (measurableSet_singleton m) (hint_sub _) (hint_sub {m})
    rw [← hunion, hfull_int i', hint_diff, zero_add, integral_singleton, smul_eq_mul] at hadd
    have hne : m - a i' ≠ 0 := sub_ne_zero.2 (by have := ha hlt_ii'; dsimp [m]; linarith)
    exact (measureReal_eq_zero_iff (measure_ne_top P {m})).1
      ((mul_eq_zero.1 hadd.symm).resolve_right hne)
private lemma exists_posNat_of_pos {p : ℕ → ℝ} (hp : IsPosNatPMF p) {S : Set ℝ}
    (hS : MeasurableSet S) (hpos : 0 < natPosMeasure p S) : ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ∈ S := by
  by_contra hnone; push Not at hnone
  exact hpos.ne' (natPosMeasure_eq_zero_of_forall_posNat hp.zero_eq hS hnone)
private lemma natPosMeasure_ae_eq_of_posNat_iff {p : ℕ → ℝ} (hp : IsPosNatPMF p) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hiff : ∀ j : ℕ, 1 ≤ j → ((j : ℝ) ∈ S ↔ (j : ℝ) ∈ T)) : S =ᵐ[natPosMeasure p] T := ae_eq_set.2
    ⟨natPosMeasure_eq_zero_of_forall_posNat hp.zero_eq (hS.diff hT) fun j hj1 h ↦
        h.2 ((hiff j hj1).1 h.1),
      natPosMeasure_eq_zero_of_forall_posNat hp.zero_eq (hT.diff hS) fun j hj1 h ↦
        h.2 ((hiff j hj1).2 h.1)⟩
private noncomputable def optCutpoints {m : ℕ} (a : Fin (m + 2) → ℝ) (i : Fin (m + 2)) : ℕ :=
  if h : i.val = 0 then 1 else ⌊(a ⟨i.val - 1, by omega⟩ + a i) / 2⌋₊ + 1
private lemma optCutpoints_strict {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {m : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalNMeans (m + 2) (natPosMeasure p) α) {a : Fin (m + 2) → ℝ}
    (ha : StrictMono a) (hα : Finset.univ.image a = α) :
    optCutpoints a 0 = 1 ∧ StrictMono (optCutpoints a) ∧
    (∀ (i : Fin (m + 2)) (hi : i.val + 1 < m + 2),
      ((optCutpoints a ⟨i.val + 1, hi⟩ - 1 : ℕ) : ℝ) < (a i + a ⟨i.val + 1, hi⟩) / 2 ∧
      (a i + a ⟨i.val + 1, hi⟩) / 2 < (optCutpoints a ⟨i.val + 1, hi⟩ : ℝ)) ∧
    (∀ (i : Fin (m + 2)) (hi : i.val + 1 < m + 2) (j : ℕ), 1 ≤ j →
      ((j : ℝ) ≤ (a i + a ⟨i.val + 1, hi⟩) / 2 ↔ j ≤ optCutpoints a ⟨i.val + 1, hi⟩ - 1) ∧
      ((a i + a ⟨i.val + 1, hi⟩) / 2 ≤ (j : ℝ) ↔ optCutpoints a ⟨i.val + 1, hi⟩ ≤ j)) := by
  have := isProbabilityMeasure_natPosMeasure hp
  obtain ⟨hcvt, hmid_zero⟩ := real_voronoi_1d_cvt
    ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq) (infinite_support_natPosMeasure hp)
    (by omega) hopt ha hα
  have hne_mid : ∀ (i : Fin (m + 2)) (hi : i.val + 1 < m + 2) (j : ℕ), 1 ≤ j →
      (j : ℝ) ≠ (a i + a ⟨i.val + 1, hi⟩) / 2 := fun i hi j hj1 heq ↦ by
    have hz := hmid_zero i hi; rw [← heq, natPosMeasure_singleton] at hz
    exact (ENNReal.ofReal_pos.2 (hp.pos hj1)).ne' hz
  have hc0 : optCutpoints a 0 = 1 := by simp [optCutpoints]
  have hm0_gt : (1 : ℝ) < (a 0 + a 1) / 2 := by
    have hpos0 := (hcvt 0).1
    rw [← hα, show (0 : Fin (m + 2)) = ⟨0, by omega⟩ from rfl,
      voronoiRegion_real_fin_zero (by omega : 2 ≤ m + 2) ha] at hpos0
    obtain ⟨j, hj1, hjmem⟩ := exists_posNat_of_pos hp measurableSet_Iic hpos0
    exact lt_of_le_of_ne ((by exact_mod_cast hj1 : (1 : ℝ) ≤ j).trans (Set.mem_Iic.1 hjmem))
      (by simpa using hne_mid 0 (by simp) 1 le_rfl)
  have hmid_pos : ∀ (i : Fin (m + 2)) (hi : i.val + 1 < m + 2), 1 < (a i + a ⟨i.val +
      1, hi⟩) / 2 := by
    intro ⟨iv, ih⟩ hi; rcases Nat.eq_zero_or_pos iv with rfl | hiv
    · simpa [show (⟨0, ih⟩ : Fin (m + 2)) = 0 from rfl,
        show (⟨1, hi⟩ : Fin (m + 2)) = 1 from rfl] using hm0_gt
    · have h1 := ha (show (0 : Fin (m + 2)) < ⟨iv, ih⟩ from Fin.lt_def.2 hiv)
      have h2 := ha.monotone (show (1 : Fin (m + 2)) ≤ ⟨iv + 1, hi⟩ from Fin.le_def.2 (by simp))
      linarith
  have hc_succ : ∀ (i : Fin (m + 2)) (hi : i.val + 1 < m + 2),
      optCutpoints a ⟨i.val + 1, hi⟩ = ⌊(a i + a ⟨i.val + 1, hi⟩) / 2⌋₊ + 1 := fun i hi ↦ by
    simp only [optCutpoints, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
    rw [show (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 2)) = i from Fin.ext rfl]
  have hc_strict : StrictMono (optCutpoints a) := Fin.strictMono_iff_lt_succ.2 fun k ↦ by
    have hk1 : k.val + 1 < m + 2 := by omega
    have hck_succ := hc_succ k.castSucc hk1
    rw [show (⟨k.castSucc.val + 1, hk1⟩ : Fin (m + 2)) = k.succ from Fin.ext rfl] at hck_succ
    rcases Nat.eq_zero_or_pos k.val with hk0 | hk0
    · have h0 : k.castSucc = 0 := Fin.ext (by simp [Fin.val_castSucc, hk0])
      have h1 : k.succ = 1 := Fin.ext (by simp [Fin.val_succ, hk0])
      rw [h0, hc0, hck_succ, h0, h1]
      exact Nat.lt_add_of_pos_left ((Nat.one_le_floor_iff _).2 hm0_gt.le)
    · have hck_cast : optCutpoints a k.castSucc =
          ⌊(a ⟨k.val - 1, by omega⟩ + a k.castSucc) / 2⌋₊ + 1 := by
        simp only [optCutpoints, Fin.val_castSucc, hk0.ne', ↓reduceDIte]
      have hposk := (hcvt ⟨k.val, by omega⟩).1
      rw [← hα, voronoiRegion_real_fin_mid ha hk0 hk1] at hposk
      obtain ⟨j, hj1, hj_L, hj_R⟩ := exists_posNat_of_pos hp measurableSet_Icc hposk
      have heq_idx : (⟨k.val - 1 + 1, by omega⟩ : Fin (m + 2)) = k.castSucc :=
        Fin.ext (Nat.sub_add_cancel hk0)
      have hne_L : (j : ℝ) ≠ (a ⟨k.val - 1, by omega⟩ + a k.castSucc) / 2 := by
        have hm := hne_mid ⟨k.val - 1, by omega⟩ (by simp) j hj1; rwa [heq_idx] at hm
      rw [show (⟨k.val, by omega⟩ : Fin (m + 2)) = k.castSucc from Fin.ext rfl] at hj_L hj_R
      rw [show (⟨k.val + 1, hk1⟩ : Fin (m + 2)) = k.succ from Fin.ext rfl] at hj_R
      have hm_pos_prev : 0 ≤ (a ⟨k.val - 1, by omega⟩ + a k.castSucc) / 2 := by
        have hm' := hmid_pos ⟨k.val - 1, by omega⟩ (by simp); rw [heq_idx] at hm'; linarith
      have hfl_lt := (Nat.floor_lt hm_pos_prev).2 (lt_of_le_of_ne hj_L hne_L.symm)
      rw [hck_cast, hck_succ]
      exact Nat.add_lt_add_right (lt_of_lt_of_le hfl_lt (Nat.le_floor hj_R)) 1
  refine ⟨hc0, hc_strict, fun i hi ↦ ?_, fun i hi j hj1 ↦ ?_⟩
  · rw [hc_succ i hi, Nat.add_sub_cancel]
    exact ⟨lt_of_le_of_ne (Nat.floor_le (by linarith [hmid_pos i hi]))
        (hne_mid i hi _ ((Nat.one_le_floor_iff _).2 (hmid_pos i hi).le)),
      by simpa using Nat.lt_floor_add_one ((a i + a ⟨i.val + 1, hi⟩) / 2)⟩
  · rw [hc_succ i hi, Nat.add_sub_cancel]
    exact ⟨(Nat.le_floor_iff (by linarith [hmid_pos i hi])).symm,
      ⟨fun h ↦ (Nat.floor_lt (by linarith [hmid_pos i hi])).2
          (lt_of_le_of_ne h (hne_mid i hi j hj1).symm),
        fun h ↦ (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast h)⟩⟩
private def IsOptimalCutpointSeq (p : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (α : Finset ℝ)
    (a : Fin n → ℝ) (c : Fin n → ℕ) : Prop := c ⟨0, hn⟩ = 1 ∧ StrictMono c ∧
    (∀ (i : Fin n) (hi : i.val + 1 < n),
      {j : ℕ | 1 ≤ j ∧ (j : ℝ) ∈ voronoiRegion α (a i)} = Set.Icc (c i) (c ⟨i.val + 1, hi⟩ - 1)) ∧
    {j : ℕ | 1 ≤ j ∧ (j : ℝ) ∈ voronoiRegion α (a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)} =
      Set.Ici (c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧ (∀ (i : Fin n) (hi : i.val + 1 < n),
      a i = natIntervalAv p (c i) (c ⟨i.val + 1, hi⟩ - 1) ∧
        ((c ⟨i.val + 1, hi⟩ - 1 : ℕ) : ℝ) < (a i + a ⟨i.val + 1, hi⟩) / 2 ∧
        (a i + a ⟨i.val + 1, hi⟩) / 2 < (c ⟨i.val + 1, hi⟩ : ℝ)) ∧
    a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = natTailAv p (c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
    (1 : ℝ) ≤ a ⟨0, hn⟩ ∧ quantizationError n (natPosMeasure p) = natCutpointError p n c ∧
    0 < quantizationError n (natPosMeasure p)
private lemma setAverage_natPosMeasure_congr {p : ℕ → ℝ} (hp : IsPosNatPMF p) {V W : Set ℝ}
    (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hiff : ∀ j : ℕ, 1 ≤ j → ((j : ℝ) ∈ V ↔ (j : ℝ) ∈ W)) :
    (⨍ x in V, x ∂natPosMeasure p) = ⨍ x in W, x ∂natPosMeasure p := by
  have hae := natPosMeasure_ae_eq_of_posNat_iff hp hV hW hiff
  rw [setAverage_eq, setIntegral_congr_set hae, measureReal_congr hae, ← setAverage_eq]
private lemma cutpoints_succ_case {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {m : ℕ} {α : Finset ℝ}
    (hopt : IsOptimalNMeans (m + 2) (natPosMeasure p) α) {a : Fin (m + 2) → ℝ}
    (ha : StrictMono a) (hα : Finset.univ.image a = α) :
    ∃! c : Fin (m + 2) → ℕ, IsOptimalCutpointSeq p (by omega : 1 ≤ m + 2) α a c := by
  have := isProbabilityMeasure_natPosMeasure hp
  have hint := (integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq
  have hsupp := infinite_support_natPosMeasure hp; have hlin := hp.summable_mul_natCast_of_sq hsq
  obtain ⟨hcvt, _⟩ := real_voronoi_1d_cvt hint hsupp (by omega : 1 ≤ m + 2) hopt ha hα
  obtain ⟨hc0, hc_strict, hsep_strict, hbounds⟩ := optCutpoints_strict hp hsq hopt ha hα
  have hc1 : ∀ i : Fin (m + 2), 1 ≤ optCutpoints a i := fun i ↦ by
    have h := hc_strict.monotone (Fin.zero_le i); rwa [hc0] at h
  have hV_block : ∀ (i : Fin (m + 2)) (hi : i.val + 1 < m + 2),
      {j : ℕ | 1 ≤ j ∧ (j : ℝ) ∈ voronoiRegion α (a i)} =
        Set.Icc (optCutpoints a i) (optCutpoints a ⟨i.val + 1, hi⟩ - 1) := fun i hi ↦ by
    ext j; simp only [Set.mem_ofPred_eq, ← hα, mem_voronoiRegion_real_fin_iff ha i, Set.mem_Icc]
    constructor
    · rintro ⟨hj1, hL, hR⟩; refine ⟨?_, (hbounds i hi j hj1).1.1 (hR hi)⟩
      rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
      · rw [show i = 0 from Fin.ext hi0, hc0]; exact hj1
      · have hi' : (⟨i.val - 1, by omega⟩ : Fin (m + 2)).val + 1 < m + 2 := by simp; omega
        have h2 := (hbounds ⟨i.val - 1, by omega⟩ hi' j hj1).2
        rw [show (⟨(⟨i.val - 1, by omega⟩ : Fin (m + 2)).val + 1, hi'⟩ : Fin (m + 2)) = i
          from Fin.ext (by simp; omega)] at h2; exact h2.1 (hL hi0)
    · rintro ⟨hL, hR⟩; have hj1 := (hc1 i).trans hL
      refine ⟨hj1, fun hi0 ↦ ?_, fun _ ↦ (hbounds i hi j hj1).1.2 hR⟩
      have hi' : (⟨i.val - 1, by omega⟩ : Fin (m + 2)).val + 1 < m + 2 := by simp; omega
      have h2 := (hbounds ⟨i.val - 1, by omega⟩ hi' j hj1).2
      rw [show (⟨(⟨i.val - 1, by omega⟩ : Fin (m + 2)).val + 1, hi'⟩ : Fin (m + 2)) = i
        from Fin.ext (by simp; omega)] at h2; exact h2.2 hL
  have hV_tail : {j : ℕ | 1 ≤ j ∧ (j : ℝ) ∈ voronoiRegion α (a ⟨m + 1, by omega⟩)} =
      Set.Ici (optCutpoints a ⟨m + 1, by omega⟩) := by
    ext j; simp only [Set.mem_ofPred_eq, ← hα,
      mem_voronoiRegion_real_fin_iff ha ⟨m + 1, by omega⟩, Set.mem_Ici]
    have hm_lt : (⟨m, by omega⟩ : Fin (m + 2)).val + 1 < m + 2 := by simp
    have hm_eq : (⟨(⟨m + 1, by omega⟩ : Fin (m + 2)).val - 1, by omega⟩ : Fin (m + 2)) =
        ⟨m, by omega⟩ := Fin.ext (by simp)
    have hm1_eq : (⟨(⟨m, by omega⟩ : Fin (m + 2)).val + 1, hm_lt⟩ : Fin (m + 2)) =
        ⟨m + 1, by omega⟩ := Fin.ext (by simp)
    constructor
    · rintro ⟨hj1, hL, _⟩; have h2 := (hbounds ⟨m, by omega⟩ hm_lt j hj1).2
      rw [hm1_eq] at h2; have hL0 := hL (by simp); rw [hm_eq] at hL0; exact h2.1 hL0
    · intro hj; refine ⟨(hc1 _).trans hj, fun _ ↦ ?_, fun hbad ↦ by simp at hbad⟩
      have h2 := (hbounds ⟨m, by omega⟩ hm_lt j ((hc1 _).trans hj)).2
      rw [hm1_eq] at h2; rw [hm_eq]; exact h2.2 hj
  have hmeans_block : ∀ (i : Fin (m + 2)) (hi : i.val + 1 < m + 2),
      a i = natIntervalAv p (optCutpoints a i) (optCutpoints a ⟨i.val + 1, hi⟩ - 1) := fun i hi ↦ by
    rw [(hcvt i).2, setAverage_natPosMeasure_congr hp (measurableSet_voronoiRegion α _)
      (measurableSet_Icc (a := (optCutpoints a i : ℝ))
        (b := ((optCutpoints a ⟨i.val + 1, hi⟩ - 1 : ℕ) : ℝ))) fun j hj1 ↦ by
        have := Set.ext_iff.1 (hV_block i hi) j
        simp only [Set.mem_ofPred_eq, Set.mem_Icc] at this ⊢
        exact ⟨fun h ↦ ⟨by exact_mod_cast (this.1 ⟨hj1, h⟩).1,
            by exact_mod_cast (this.1 ⟨hj1, h⟩).2⟩,
          fun ⟨h1, h2⟩ ↦ (this.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩).2⟩,
      ← natIntervalAv_eq_setAverage hp]
  have hmeans_tail : a ⟨m + 1, by omega⟩ = natTailAv p (optCutpoints a ⟨m + 1, by omega⟩) := by
    rw [(hcvt ⟨m + 1, by omega⟩).2,
      setAverage_natPosMeasure_congr hp (measurableSet_voronoiRegion α _)
      (measurableSet_Ici (a := (optCutpoints a ⟨m + 1, by omega⟩ : ℝ))) fun j hj1 ↦ by
        have := Set.ext_iff.1 hV_tail j
        simp only [Set.mem_ofPred_eq, Set.mem_Ici] at this ⊢
        exact ⟨fun h ↦ by exact_mod_cast this.1 ⟨hj1, h⟩,
          fun h ↦ (this.2 (by exact_mod_cast h)).2⟩,
      ← natTailAv_eq_setAverage hp hlin]
  have ha_eq_cut : a = natCutpointMeans p (m + 2) (optCutpoints a) := funext fun i ↦ by
    by_cases hi : i.val + 1 < m + 2
    · rw [natCutpointMeans_of_lt (optCutpoints a) hi, hmeans_block i hi]
    · have hi2 := i.isLt
      rw [show i = ⟨(m + 2) - 1, Nat.sub_lt (by omega : 1 ≤ m + 2) zero_lt_one⟩ from
          Fin.ext (by simp; omega), natCutpointMeans_last (by omega : 1 ≤ m + 2) (optCutpoints a),
        show (⟨(m + 2) - 1, Nat.sub_lt (by omega : 1 ≤ m + 2) zero_lt_one⟩ : Fin (m + 2)) =
          ⟨m + 1, by omega⟩ from rfl, hmeans_tail]
  have hsep' : ∀ (i : Fin (m + 2)) (hi : i.val + 1 < m + 2),
      ((optCutpoints a ⟨i.val + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans p (m + 2) (optCutpoints a) i +
          natCutpointMeans p (m + 2) (optCutpoints a) ⟨i.val + 1, hi⟩) / 2 ∧
      (natCutpointMeans p (m + 2) (optCutpoints a) i +
          natCutpointMeans p (m + 2) (optCutpoints a) ⟨i.val + 1, hi⟩) / 2 ≤
        (optCutpoints a ⟨i.val + 1, hi⟩ : ℝ) := fun i hi ↦ by
    rw [← ha_eq_cut]; exact ⟨(hsep_strict i hi).1.le, (hsep_strict i hi).2.le⟩
  have hq_eq : quantizationError (m + 2) (natPosMeasure p) =
      natCutpointError p (m + 2) (optCutpoints a) := by
    conv_lhs => rw [← hopt.distortionError_eq_quantizationError, ← hα, ha_eq_cut]
    exact distortionError_natCutpointMeans_eq hp hsq (by omega) hc0 hc_strict hsep'
  have ha0_ge : (1 : ℝ) ≤ a 0 := by
    rw [hmeans_block 0 (by simp), hc0]
    have h1 := hc_strict (show (0 : Fin (m + 2)) < 1 from Fin.lt_def.2 (by simp)); rw [hc0] at h1
    exact_mod_cast (natIntervalAv_mem_Icc hp le_rfl (Nat.le_sub_one_of_lt h1)).1
  refine ⟨optCutpoints a, ⟨hc0, hc_strict, hV_block, hV_tail,
    fun i hi ↦ ⟨hmeans_block i hi, hsep_strict i hi⟩, hmeans_tail, ha0_ge, hq_eq,
    quantizationError_pos_of_infinite_support hint hsupp (by omega)⟩, ?_⟩
  rintro c' ⟨hc'0, hc'_strict, hV'_block, _, _⟩; ext i; induction hidx : i.val generalizing i with
  | zero => rw [show i = ⟨0, by omega⟩ from Fin.ext hidx, hc'0]; exact hc0.symm
  | succ k ih =>
      have hk_lt : k < m + 2 := by omega
      have hprev := ih ⟨k, hk_lt⟩ rfl
      have hik : (⟨k, hk_lt⟩ : Fin (m + 2)) < i := Fin.lt_def.2 (by simp; omega)
      have hset := (hV'_block ⟨k, hk_lt⟩ (by simp; omega)).symm.trans
        (hV_block ⟨k, hk_lt⟩ (by simp; omega))
      rw [show (⟨(⟨k, hk_lt⟩ : Fin (m + 2)).val + 1, by simp; omega⟩ : Fin (m + 2)) = i
        from Fin.ext (by simp; omega), hprev] at hset
      have hlt1 := hc'_strict hik; have hlt2 := hc_strict hik
      have hm1 := (Set.ext_iff.1 hset (c' i - 1)).1
        (Set.mem_Icc.2 ⟨by rw [← hprev]; exact Nat.le_sub_one_of_lt hlt1, le_rfl⟩)
      have hm2 := (Set.ext_iff.1 hset (optCutpoints a i - 1)).2
        (Set.mem_Icc.2 ⟨Nat.le_sub_one_of_lt hlt2, le_rfl⟩)
      have := hm1.2; have := hm2.2; omega

/-- **Contiguous integer cut-point theorem** (part (a)): for `n ≥ 1`, every optimal set of
`n`-means `α` induces unique strictly increasing integer cut-points `1 = c₀ < ... < c_{n-1}`
partitioning `{1, 2, ...}` into contiguous Voronoi intervals with strict midpoint separation,
exact centroidal means `a i`, and exact quantization error `natCutpointError p n c > 0`. -/
theorem exists_cutpoints_of_isOptimalNMeans_natPosMeasure {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {n : ℕ} (hn : 1 ≤ n) {α : Finset ℝ}
    (hopt : IsOptimalNMeans n (natPosMeasure p) α) {a : Fin n → ℝ} (ha : StrictMono a)
    (hα : Finset.univ.image a = α) :
    ∃! c : Fin n → ℕ,
      c ⟨0, hn⟩ = 1 ∧ StrictMono c ∧ (∀ (i : Fin n) (hi : i.val + 1 < n),
        {j : ℕ | 1 ≤ j ∧ (j : ℝ) ∈ voronoiRegion α (a i)} = Set.Icc (c i) (c ⟨i.val + 1, hi⟩ - 1)) ∧
      {j : ℕ | 1 ≤ j ∧ (j : ℝ) ∈ voronoiRegion α (a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)} =
        Set.Ici (c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧ (∀ (i : Fin n) (hi : i.val + 1 < n),
        a i = natIntervalAv p (c i) (c ⟨i.val + 1, hi⟩ - 1) ∧
          ((c ⟨i.val + 1, hi⟩ - 1 : ℕ) : ℝ) < (a i + a ⟨i.val + 1, hi⟩) / 2 ∧
          (a i + a ⟨i.val + 1, hi⟩) / 2 < (c ⟨i.val + 1, hi⟩ : ℝ)) ∧
      a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = natTailAv p (c ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
      (1 : ℝ) ≤ a ⟨0, hn⟩ ∧ quantizationError n (natPosMeasure p) = natCutpointError p n c ∧
      0 < quantizationError n (natPosMeasure p) := by
  change ∃! c : Fin n → ℕ, IsOptimalCutpointSeq p hn α a c
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hlin := hp.summable_mul_natCast_of_sq hsq
    have hq_pos : 0 < quantizationError 1 (natPosMeasure p) := by
      rw [quantizationError_one_natPosMeasure hp hsq]; exact natTailEr_pos hp hsq le_rfl
    have ha0 : a 0 = natTailAv p 1 :=
      Finset.mem_singleton.1 (((isOptimalNMeans_one_natPosMeasure_iff hp hsq).1 hopt) ▸
        hα ▸ Finset.mem_image_of_mem a (Finset.mem_univ _))
    refine ⟨fun _ ↦ 1, ⟨rfl, fun i j hij ↦ by omega, fun i hi ↦ by omega, ?_,
      fun i hi ↦ by omega, by rw [show (⟨1 - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin 1) = 0 from
        Fin.ext rfl, ha0], by rw [show (⟨0, hn⟩ : Fin 1) = 0 from Fin.ext rfl, ha0]
                              exact_mod_cast (natTailAv_gt hp 1 hlin).le, ?_, hq_pos⟩,
      fun c' ⟨hc'0, _⟩ ↦ funext fun i ↦ by rw [show i = ⟨0, hn⟩ from Fin.ext (by omega), hc'0]⟩
    · ext j; rw [← hα, Finset.univ_unique, Finset.image_singleton,
        show (⟨1 - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin 1) = default from rfl,
        voronoiRegion_singleton]; simp
    · rw [quantizationError_one_natPosMeasure hp hsq, natCutpointError_eq hn (fun _ ↦ 1)]; simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn2
    have hm' : n = m + 2 := by omega
    subst hm'; exact cutpoints_succ_case hp hsq hopt ha hα
theorem quantizationError_natPosMeasure_eq_sInf_cutpoints {p : ℕ → ℝ} (hp : IsPosNatPMF p)
    (hsq : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2) {n : ℕ} (hn : 1 ≤ n) :
    quantizationError n (natPosMeasure p) =
      sInf {v : ℝ | ∃ c : Fin n → ℕ, c ⟨0, hn⟩ = 1 ∧ StrictMono c ∧
        v = natCutpointError p n c} := by
  let S : Set ℝ :=
    {v : ℝ | ∃ c : Fin n → ℕ, c ⟨0, hn⟩ = 1 ∧ StrictMono c ∧ v = natCutpointError p n c}
  have := isProbabilityMeasure_natPosMeasure hp
  obtain ⟨α, hopt⟩ := exists_isOptimalNMeans ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq) hn
  have hcard : α.card = n := hopt.card_eq_of_infinite_support
    ((integrable_sq_natPosMeasure_iff hp.nonneg).2 hsq) (infinite_support_natPosMeasure hp)
  let e : Fin n ≃o α := α.orderIsoOfFin hcard
  have hα : Finset.univ.image (fun i ↦ (e i).val) = α := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property,
      fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
  obtain ⟨c, ⟨hc0, hc_strict, _, _, _, _, _, hq_eq, _⟩, _⟩ :=
    exists_cutpoints_of_isOptimalNMeans_natPosMeasure hp hsq hn hopt
      (fun _ _ hij ↦ e.strictMono hij) hα
  have hmem : quantizationError n (natPosMeasure p) ∈ S := ⟨c, hc0, hc_strict, hq_eq⟩
  have hlb : ∀ v ∈ S, quantizationError n (natPosMeasure p) ≤ v := by
    rintro v ⟨c', hc'0, hc'_strict, rfl⟩
    exact quantizationError_le_natCutpointError hp hsq hn hc'0 hc'_strict
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb)
    (csInf_le ⟨quantizationError n (natPosMeasure p), hlb⟩ hmem)
end CutPoints

/-! ### 5. Dyadic geometric-tail identities -/
section DyadicTail

theorem summable_mul_sq_of_eventually_dyadic {p : ℕ → ℝ} {k : ℕ}
    (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) : Summable fun j : ℕ ↦ p j * (j : ℝ) ^ 2 := by
  refine (summable_congr_atTop (eventually_atTop.2 ⟨k, fun j hj ↦ by rw [hdy j hj]⟩)).2 ?_
  simpa [mul_comm] using summable_pow_mul_geometric_of_norm_lt_one 2 (r := (2 : ℝ)⁻¹) (by norm_num)
private def iciShiftEquiv (a : ℕ) : ℕ ≃ {j : ℕ // a ≤ j} :=
  ⟨fun m ↦ ⟨a + m, Nat.le_add_right a m⟩, fun j ↦ j.val - a,
    fun _ ↦ by simp, fun j ↦ Subtype.ext (Nat.add_sub_cancel' j.property)⟩
private lemma tsum_dyadic_moments :
    (∑' m : ℕ, (m : ℝ) * (2 : ℝ)⁻¹ ^ m = 2) ∧ (∑' m : ℕ, (m : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ m = 6) := by
  have h1 := tsum_coe_mul_geometric_of_norm_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
  have h2 := tsum_sq_mul_geometric_of_norm_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
  norm_num at h1 h2; exact ⟨by simpa [one_div] using h1, by simpa [one_div] using h2⟩
theorem natTailAv_dyadic {p : ℕ → ℝ} {k a : ℕ} (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j)
    (ha : k ≤ a) : natTailAv p a = (a : ℝ) + 1 := by
  have hnum : (∑' j : {j : ℕ // a ≤ j}, p j.val * (j.val : ℝ)) =
      ((a : ℝ) + 1) * (2 * (2 : ℝ)⁻¹ ^ a) := by
    rw [tsum_congr fun j ↦ by rw [hdy j.val (ha.trans j.property)], ← (iciShiftEquiv a).tsum_eq]
    have hs0 : Summable fun m : ℕ ↦ (a : ℝ) * (2 : ℝ)⁻¹ ^ m :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hs1 : Summable fun m : ℕ ↦ (m : ℝ) * (2 : ℝ)⁻¹ ^ m := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2 : ℝ)⁻¹) (by norm_num)
    simp only [iciShiftEquiv, Equiv.coe_fn_mk]
    rw [show (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (a + m) * ((a + m : ℕ) : ℝ)) = fun m : ℕ ↦
        (2 : ℝ)⁻¹ ^ a * ((a : ℝ) * (2 : ℝ)⁻¹ ^ m + (m : ℝ) * (2 : ℝ)⁻¹ ^ m) from
        funext fun m ↦ by push_cast; rw [pow_add]; ring,
      tsum_mul_left, hs0.tsum_add hs1, tsum_mul_left, tsum_geometric_inv_two,
      tsum_dyadic_moments.1]; ring
  have hden : (∑' j : {j : ℕ // a ≤ j}, p j.val) = 2 * (2 : ℝ)⁻¹ ^ a := by
    rw [tsum_congr (fun j : {j : ℕ // a ≤ j} ↦ hdy j.val (ha.trans j.property)),
      ← (iciShiftEquiv a).tsum_eq]
    simp only [iciShiftEquiv, Equiv.coe_fn_mk, pow_add]
    rw [tsum_mul_left, tsum_geometric_inv_two, mul_comm]
  rw [natTailAv_def, hnum, hden]; field_simp [(by positivity : (0 : ℝ) < 2 * (2 : ℝ)⁻¹ ^ a).ne']
theorem natTailEr_dyadic {p : ℕ → ℝ} {k a : ℕ} (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j)
    (ha : k ≤ a) : natTailEr p a = 4 * (2 : ℝ)⁻¹ ^ a := by
  have heq : (∑' j : {j : ℕ // a ≤ j}, p j.val * ((j.val : ℝ) - natTailAv p a) ^ 2) =
      ∑' j : {j : ℕ // a ≤ j}, (2 : ℝ)⁻¹ ^ j.val * ((j.val : ℝ) - ((a : ℝ) + 1)) ^ 2 :=
    tsum_congr fun j ↦ by rw [hdy j.val (ha.trans j.property), natTailAv_dyadic hdy ha]
  rw [natTailEr_def, heq, ← (iciShiftEquiv a).tsum_eq]
  have hs0 : Summable fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs1 : Summable fun m : ℕ ↦ (m : ℝ) * (2 : ℝ)⁻¹ ^ m := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2 : ℝ)⁻¹) (by norm_num)
  have hs2 : Summable fun m : ℕ ↦ (m : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ m := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 2 (r := (2 : ℝ)⁻¹) (by norm_num)
  simp only [iciShiftEquiv, Equiv.coe_fn_mk]
  rw [show (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (a + m) * (((a + m : ℕ) : ℝ) - ((a : ℝ) + 1)) ^ 2) =
      fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ a *
        ((m : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ m - 2 * ((m : ℝ) * (2 : ℝ)⁻¹ ^ m) + (2 : ℝ)⁻¹ ^ m) from
        funext fun m ↦ by push_cast; rw [pow_add]; ring,
    tsum_mul_left, (hs2.sub (hs1.mul_left 2)).tsum_add hs0, hs2.tsum_sub (hs1.mul_left 2),
    tsum_mul_left, tsum_dyadic_moments.2, tsum_dyadic_moments.1, tsum_geometric_inv_two]; ring
private lemma sum_Icc_two (f : ℕ → ℝ) (a : ℕ) :
    ∑ j ∈ Finset.Icc a (a + 1), f j = f a + f (a + 1) := by
  rw [Finset.sum_Icc_succ_top (Nat.le_succ a), Finset.Icc_self, Finset.sum_singleton]
private lemma sum_Icc_three (f : ℕ → ℝ) (a : ℕ) :
    ∑ j ∈ Finset.Icc a (a + 2), f j = f a + f (a + 1) + f (a + 2) := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_two]
private lemma sum_Icc_four (f : ℕ → ℝ) (a : ℕ) :
    ∑ j ∈ Finset.Icc a (a + 3), f j = f a + f (a + 1) + f (a + 2) + f (a + 3) := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_three]
theorem natIntervalAv_pair_dyadic {p : ℕ → ℝ} {k a : ℕ}
    (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (ha : k ≤ a) :
    natIntervalAv p a (a + 1) = (a : ℝ) + 1 / 3 := by
  rw [natIntervalAv_def, sum_Icc_two, sum_Icc_two, hdy a ha, hdy (a + 1) (by omega)]
  push_cast; rw [pow_succ]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ a).ne']; ring
theorem natIntervalEr_pair_dyadic {p : ℕ → ℝ} {k a : ℕ}
    (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (ha : k ≤ a) :
    natIntervalEr p a (a + 1) = (2 : ℝ)⁻¹ ^ a / 3 := by
  rw [natIntervalEr_def, sum_Icc_two, natIntervalAv_pair_dyadic hdy ha, hdy a ha,
    hdy (a + 1) (by omega)]; push_cast; rw [pow_succ]; ring
theorem natIntervalAv_triple_dyadic {p : ℕ → ℝ} {k a : ℕ}
    (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (ha : k ≤ a) :
    natIntervalAv p a (a + 2) = (a : ℝ) + 4 / 7 := by
  rw [natIntervalAv_def, sum_Icc_three, sum_Icc_three, hdy a ha, hdy (a + 1) (by omega),
    hdy (a + 2) (by omega)]; push_cast; rw [pow_succ, pow_succ]
  field_simp [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ a).ne']; ring
theorem natIntervalEr_triple_dyadic {p : ℕ → ℝ} {k a : ℕ}
    (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (ha : k ≤ a) :
    natIntervalEr p a (a + 2) = (13 / 7 : ℝ) * (2 : ℝ)⁻¹ ^ (a + 1) := by
  rw [natIntervalEr_def, sum_Icc_three, natIntervalAv_triple_dyadic hdy ha, hdy a ha,
    hdy (a + 1) (by omega), hdy (a + 2) (by omega)]
  push_cast; rw [show a + 2 = (a + 1) + 1 by omega, pow_succ _ (a + 1), pow_succ _ a]; ring
theorem natIntervalAv_quad_dyadic {p : ℕ → ℝ} {k a : ℕ}
    (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (ha : k ≤ a) :
    natIntervalAv p a (a + 3) = (a : ℝ) + 11 / 15 := by
  rw [natIntervalAv_def, sum_Icc_four, sum_Icc_four, hdy a ha, hdy (a + 1) (by omega),
    hdy (a + 2) (by omega), hdy (a + 3) (by omega)]
  push_cast; rw [pow_succ _ (a + 2), pow_succ _ (a + 1), pow_succ _ a]
  field_simp [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ a).ne']; ring
theorem natIntervalEr_quad_dyadic {p : ℕ → ℝ} {k a : ℕ}
    (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (ha : k ≤ a) :
    natIntervalEr p a (a + 3) = (97 / 15 : ℝ) * (2 : ℝ)⁻¹ ^ (a + 2) := by
  rw [natIntervalEr_def, sum_Icc_four, natIntervalAv_quad_dyadic hdy ha, hdy a ha,
    hdy (a + 1) (by omega), hdy (a + 2) (by omega), hdy (a + 3) (by omega)]
  push_cast; rw [show a + 3 = (a + 2) + 1 by omega, pow_succ _ (a + 2),
    show a + 2 = (a + 1) + 1 by omega, pow_succ _ (a + 1), pow_succ _ a]; ring
end DyadicTail
/-! ### 6. Non-vacuity and sharpness witnesses -/
section Witnesses
/-- **Positive non-vacuity witness**: geometric distribution `p j = 2⁻¹ ^ j` (`j ≥ 1`),
`p 0 = 0`. -/
theorem exists_dyadicPosNatPMF_witness :
    let p : ℕ → ℝ := fun j ↦ if j = 0 then 0 else (2 : ℝ)⁻¹ ^ j
    IsPosNatPMF p ∧ Summable (fun j : ℕ ↦ p j * (j : ℝ) ^ 2) ∧
      IsProbabilityMeasure (natPosMeasure p) ∧
      (natPosMeasure p).support = (Nat.cast : ℕ → ℝ) '' {j : ℕ | 1 ≤ j} ∧
      natTailAv p 1 = 2 ∧ natTailEr p 1 = 2 ∧ natIntervalEr p 1 2 = 1 / 6 ∧
      IsOptimalNMeans 1 (natPosMeasure p) ({2} : Finset ℝ) ∧
      quantizationError 1 (natPosMeasure p) = 2 ∧
      quantizationError 2 (natPosMeasure p) ≤ 2 / 3 := by
  intro p
  have hdy : ∀ j : ℕ, 1 ≤ j → p j = (2 : ℝ)⁻¹ ^ j := fun j hj ↦ by simp [p, Nat.ne_of_gt hj]
  have hp_hasSum : HasSum p 1 := by
    have hadd := hasSum_geometric_two.add (hasSum_ite_eq 0 (-1 : ℝ)); norm_num at hadd
    exact hadd.congr_fun fun j ↦ by rcases j with _ | j <;> simp [p, one_div]
  have hp : IsPosNatPMF p := ⟨by simp [p], fun j hj ↦ by rw [hdy j hj]; positivity, hp_hasSum⟩
  have hsq := summable_mul_sq_of_eventually_dyadic hdy
  have hav1 : natTailAv p 1 = 2 := by rw [natTailAv_dyadic hdy le_rfl]; norm_num
  have her1 : natTailEr p 1 = 2 := by rw [natTailEr_dyadic hdy le_rfl]; norm_num
  have her12 : natIntervalEr p 1 2 = 1 / 6 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, natIntervalEr_pair_dyadic hdy le_rfl]; norm_num
  have hq2 : quantizationError 2 (natPosMeasure p) ≤ 2 / 3 := by
    let c : Fin 2 → ℕ := ![1, 3]
    have hle := quantizationError_le_natCutpointError hp hsq (by omega : 1 ≤ 2)
      (rfl : c ⟨0, by omega⟩ = 1)
      (Fin.strictMono_iff_lt_succ.2 fun i ↦ by fin_cases i; norm_num [c])
    have hcut : natCutpointError p 2 c = 2 / 3 := by
      rw [natCutpointError_eq (by omega : 1 ≤ 2), Fin.sum_univ_one]
      change natIntervalEr p 1 (3 - 1) + natTailEr p 3 = 2 / 3
      rw [show (3 : ℕ) - 1 = 2 by rfl, her12, natTailEr_dyadic hdy (by omega)]; norm_num
    linarith
  exact ⟨hp, hsq, isProbabilityMeasure_natPosMeasure hp, support_natPosMeasure hp, hav1, her1,
    her12, by rw [isOptimalNMeans_one_natPosMeasure_iff hp hsq, hav1],
    by rw [quantizationError_one_natPosMeasure hp hsq, her1], hq2⟩
/-- **Negative sharpness witness for `0 < p j` (`1 ≤ j`)**: the Dirac sequence at `1`. -/
theorem exists_nonpos_tail_zero_er_witness :
    let q : ℕ → ℝ := fun j ↦ if j = 1 then 1 else 0
    q 0 = 0 ∧ (∀ j : ℕ, 0 ≤ q j) ∧ HasSum q 1 ∧ ¬ IsPosNatPMF q ∧ natTailEr q 1 = 0 ∧
      (natPosMeasure q).support ≠ (Nat.cast : ℕ → ℝ) '' {j : ℕ | 1 ≤ j} := by
  intro q
  have hnot : ¬ IsPosNatPMF q := fun h ↦ by have := h.pos (show 1 ≤ 2 by omega); simp [q] at this
  have hden : (∑' j : {j : ℕ // 1 ≤ j}, q j.val) = 1 := by
    rw [tsum_eq_single (⟨1, le_rfl⟩ : {j : ℕ // 1 ≤ j}) fun j hj ↦ by
      simp [q, show j.val ≠ 1 from fun h ↦ hj (Subtype.ext h)]]; simp [q]
  have hnum : (∑' j : {j : ℕ // 1 ≤ j}, q j.val * (j.val : ℝ)) = 1 := by
    rw [tsum_eq_single (⟨1, le_rfl⟩ : {j : ℕ // 1 ≤ j}) fun j hj ↦ by
      simp [q, show j.val ≠ 1 from fun h ↦ hj (Subtype.ext h)]]; simp [q]
  have her : natTailEr q 1 = 0 := by
    rw [natTailEr_def, show natTailAv q 1 = 1 by rw [natTailAv_def, hnum, hden, div_one],
      show (∑' j : {j : ℕ // 1 ≤ j}, q j.val * ((j.val : ℝ) - 1) ^ 2) =
        ∑' _ : {j : ℕ // 1 ≤ j}, (0 : ℝ) from tsum_congr fun j ↦ by
          by_cases hj : j.val = 1 <;> simp [q, hj], tsum_zero]
  have hsupp_ne : (natPosMeasure q).support ≠ (Nat.cast : ℕ → ℝ) '' {j : ℕ | 1 ≤ j} := by
    intro hsupp
    have h2 : (2 : ℝ) ∈ (natPosMeasure q).support := hsupp ▸ ⟨2, (by omega : 1 ≤ 2), by norm_num⟩
    have hball : natPosMeasure q (Metric.ball (2 : ℝ) (1 / 2)) = 0 := by
      rw [natPosMeasure_apply q measurableSet_ball, tsum_eq_zero_iff]; intro j; by_cases hj : j = 1
      · subst hj; exact Set.indicator_of_notMem (by norm_num [Metric.mem_ball, Real.dist_eq]) _
      · simp [q, hj]
    exact ((Measure.mem_support_iff_forall (2 : ℝ)).1 h2 _
      (Metric.ball_mem_nhds (2 : ℝ) (by norm_num))).ne' hball
  exact ⟨by simp [q], fun j ↦ by by_cases hj : j = 1 <;> simp [q, hj], hasSum_ite_eq 1 1, hnot,
    her, hsupp_ne⟩
/-- **Negative sharpness witness for finite second moment**: `r j = 1 / (j * (j + 1))` (`j ≥ 1`). -/
theorem exists_posNatPMF_infinite_second_moment_witness :
    let r : ℕ → ℝ := fun j ↦ if j = 0 then 0 else ((j : ℝ) * ((j : ℝ) + 1))⁻¹
    IsPosNatPMF r ∧ ¬ Summable (fun j : ℕ ↦ r j * (j : ℝ) ^ 2) ∧
      ¬ Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) (natPosMeasure r) := by
  intro r
  have hr0 : r 0 = 0 := by simp [r]
  have hr_pos : ∀ j : ℕ, 1 ≤ j → 0 < r j := fun j hj ↦ by
    dsimp only [r]; rw [ite_eq_right_iff.2 fun h ↦ absurd h (by omega)]; positivity
  have hr_nonneg : ∀ j : ℕ, 0 ≤ r j := fun j ↦
    Nat.eq_zero_or_pos j |>.elim (fun h ↦ h ▸ hr0.symm.le) fun h ↦ (hr_pos j h).le
  have hr_tele : ∀ N : ℕ, 1 ≤ N → ∑ j ∈ Finset.range N, r j = 1 - (N : ℝ)⁻¹ := fun N hN ↦ by
    induction N with
    | zero => omega
    | succ N ih =>
        rw [Finset.sum_range_succ]; rcases Nat.eq_zero_or_pos N with rfl | hN1
        · simp [hr0]
        · rw [ih hN1]; dsimp only [r]; rw [ite_eq_right_iff.2 fun h ↦ absurd h (by omega)]
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          push_cast; field_simp [hN_pos.ne']; ring
  have hr_tend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, r j) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (N : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hinv
    exact hinv.congr' (eventually_atTop.2 ⟨1, fun N hN ↦ (hr_tele N hN).symm⟩)
  have hnot_sq : ¬ Summable (fun j : ℕ ↦ r j * (j : ℝ) ^ 2) := fun hsum ↦ by
    have hge : ∀ᶠ j : ℕ in atTop, (1 / 2 : ℝ) ≤ r j * (j : ℝ) ^ 2 :=
      eventually_atTop.2 ⟨1, fun j hj ↦ by
        simp only [r, show j ≠ 0 by omega, ↓reduceIte]
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; nlinarith⟩
    have hlim : (1 / 2 : ℝ) ≤ (0 : ℝ) := ge_of_tendsto hsum.tendsto_atTop_zero hge; norm_num at hlim
  exact ⟨⟨hr0, hr_pos, (hasSum_iff_tendsto_nat_of_nonneg hr_nonneg 1).2 hr_tend⟩, hnot_sq,
    by rw [integrable_sq_natPosMeasure_iff hr_nonneg]; exact hnot_sq⟩
end Witnesses
end ProbabilityTheory
